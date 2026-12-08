module

public import NegSSSP.Dijkstra.Start
public import NegSSSP.Dijkstra.Step

/-!
# Full Dijkstra run on a nonnegative-weight graph (`dijRun`)

`dijRun (startP, stepP) (o, b, wt, n, s, h)` runs Dijkstra's algorithm from source `s < n` to
completion on a valid nonnegative-weight graph `G` stored in weighted adjacency arrays
`wadj o b wt n W`.

It allocates `dijRunScratch n = 9 * n + 11` words from the tank at `h` and returns `h + 9 * n + 11`:
* `h`: `D` (length `n`), holding the distances from `s` (`((D[v] : ℝ) : EReal) = G.dist s v` for
  every reachable `v < n`);
* `h + n`: `P` (length `n`), a shortest-path tree (`G.IsSPT s (fun v => P.getD v 0)`);
* `h + 2 * n`: `R` (length `n`), reachability flags (`R[v] = 2 ↔ G.Reaches s v`,
  `R[v] = 0 ↔ ¬ G.Reaches s v`);
* `h + 3 * n`: `6 * n + 11` scratch words (`Assn.block`).

Running time: `O((n + m + 1) * (log₂ n + 1))` steps (`dijRun_meetsO`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Dijkstra

private lemma sett_length_le {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n) :
    l.length ≤ n := by
  have hsub : l.toFinset ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

open NegSSSP

/-- Total scratch words taken from the tank by `dijRun`. -/
def dijRunScratch (n : ℕ) : ℕ := 9 * n + 11

/-- Output predicate of a full Dijkstra run from `s` on `G`:
`D` holds exact distances for reachable vertices, `P` is a shortest-path tree (`G.IsSPT`), and
`R[v] = 2` iff `G.Reaches s v` (and `0` otherwise). -/
def DijFullResult (G : Graph) (s : ℕ) (D P R : List ℕ) : Prop :=
  D.length = G.n ∧ P.length = G.n ∧ R.length = G.n ∧
  G.IsSPT s (fun v => P.getD v 0) ∧
  (∀ v < G.n, (R.getD v 0 = 2 ↔ G.Reaches s v) ∧ (R.getD v 0 = 0 ↔ ¬ G.Reaches s v)) ∧
  (∀ v < G.n, G.Reaches s v → G.dist s v = ((D.getD v 0 : ℝ) : EReal)) ∧
  (∀ v < G.n, ¬ G.Reaches s v → G.dist s v = ⊤)

/-- Separation-logic assertion owning the three output arrays `(D, P, R)` at `h`, `h + n`,
`h + 2 * n`. -/
def dijResult (h : ℕ) (G : Graph) (s : ℕ) : Assn :=
  ⨆ (D : List ℕ) (P : List ℕ) (R : List ℕ),
    ⌜DijFullResult G s D P R⌝ *
    Assn.list h D * Assn.list (h + G.n) P * Assn.list (h + 2 * G.n) R

theorem noDebt_dijResult (h : ℕ) (G : Graph) (s : ℕ) : Assn.NoDebt (dijResult h G s) :=
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
    (((Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)

instance affine_dijResult {h : ℕ} {G : Graph} {s : ℕ} : Affine (dijResult h G s) :=
  ⟨noDebt_dijResult h G s⟩

/-- Full Dijkstra from `s` on a graph in weighted adjacency arrays `(o, b, wt)` using tank `h`. -/
wram_def dijRun (startP stepP : ℕ) (o, b, wt, n, s, h) {
  mark := h + n + n + n + n + n + n + n + 10
  zOff := mark + n
  for i in 0 .. n {
    mem[mark + i] := 1
  }
  x := startP(h, n, s)
  go := 1
  while go {
    go := stepP(o, b, wt, zOff, mark, h, n)
  }
  return zOff + n + 1
}

/-- Prefix-of-ones list helper for initializing `mark`. -/
def fillOne (n i : ℕ) : List ℕ := List.replicate i 1 ++ List.replicate (n - i) 0

@[simp, sep_len]
theorem length_fillOne {n i : ℕ} (hi : i ≤ n) : (fillOne n i).length = n := by
  simp [fillOne]; omega

theorem fillOne_zero (n : ℕ) : fillOne n 0 = List.replicate n 0 := by
  simp [fillOne]

theorem fillOne_full (n : ℕ) : fillOne n n = List.replicate n 1 := by
  simp [fillOne]

theorem fillOne_set {n i : ℕ} (hi : i < n) : (fillOne n i).set i 1 = fillOne n (i + 1) := by
  refine List.ext_getElem (by simp [fillOne]; omega) fun j hj1 hj2 => ?_
  simp only [List.length_set, length_fillOne (le_of_lt hi)] at hj1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem_set_self]
    simp only [fillOne, List.getElem_append_left (by simp : j < (List.replicate (j + 1) 1).length),
      List.getElem_replicate]
  · rw [List.getElem_set_ne (Ne.symm hji)]
    by_cases hlt : j < i
    · simp only [fillOne, List.getElem_append_left (by simp; omega : j < (List.replicate i 1).length),
        List.getElem_append_left (by simp; omega : j < (List.replicate (i + 1) 1).length),
        List.getElem_replicate]
    · simp only [fillOne, List.getElem_append_right (by simp; omega : (List.replicate i 1).length ≤ j),
        List.getElem_append_right (by simp; omega : (List.replicate (i + 1) 1).length ≤ j),
        List.getElem_replicate]

/-- Extract `dijResult` and scratch `block` from a completed `dijState` plus `mark` and `zOff`. -/
theorem dijState_to_result {h : ℕ} {G : Graph} {W : ℕ → List (ℕ × ℕ)} {s : ℕ} {core : DijCore}
    (hinv : DijInv G W (fun _ => 0) (Finset.range G.n) s core)
    (hns : core.scanning = false) (hemp : core.heapEmpty) :
    dijState h G.n W core * Assn.list (h + dijStateSize G.n) (List.replicate G.n 1) *
      Assn.list (h + dijStateSize G.n + G.n) (List.replicate (G.n + 1) 0) ≤
    dijResult h G s * Assn.block (h + 3 * G.n) (6 * G.n + 11) * Assn.gc := by
  unfold dijState
  rw [Assn.iSup_mul, Assn.iSup_mul]
  refine iSup_le fun raw => ?_
  intro g c hgc
  -- Pull out `DijRep`
  have hle : (⌜DijRep G.n W core raw⌝ * dijRawAssn h G.n core raw *
      Assn.list (h + dijStateSize G.n) (List.replicate G.n 1) *
      Assn.list (h + dijStateSize G.n + G.n) (List.replicate (G.n + 1) 0)) ≤
      dijResult h G s * Assn.block (h + 3 * G.n) (6 * G.n + 11) * Assn.gc := by
    rw [mul_assoc, mul_assoc]
    refine Assn.pure_mul_le.mpr fun hrep => ?_
    rw [← mul_assoc]
    -- Prove `DijFullResult G s raw.dist raw.par raw.state`
    obtain ⟨hspt, hreach_iff, hdist_sett, hdist_unsett⟩ := hinv.isSPT_full_of_empty hns hemp
    have hpar_eq : ∀ v, G.Reaches s v → raw.par.getD v 0 = core.par v := by
      intro v hv
      have hvs : v ∈ core.sett := by
        obtain ⟨p, hp⟩ := hv
        have hvlt : v < G.n := by
          have hmem : v ∈ p := List.mem_of_getLast? hp.2.2
          exact hp.1.2.1 v hmem
        exact (hreach_iff v hvlt).mpr ⟨p, hp⟩
      have hvlt : v < G.n := hinv.sett_lt v hvs
      obtain ⟨d, hd, -, -⟩ := hinv.sett_tent v hvs
      exact (hrep.settled_spec v hvlt d hd hvs).2.2.1
    have hspt' : G.IsSPT s (fun v => raw.par.getD v 0) := by
      intro v hv
      obtain ⟨p, hp, hnd, hw, hpar⟩ := hspt v hv
      refine ⟨p, hp, hnd, hw, fun i hi => ?_⟩
      have hreach_i : G.Reaches s p[i + 1] := by
        -- Prefix of `p` up to `i + 1` reaches `p[i + 1]`
        have htake : G.IsPathFromTo s p[i + 1] (p.take (i + 2)) := by
          refine ⟨⟨by intro hc; simp [hp.1.1] at hc, fun x hx => hp.1.2.1 x (List.mem_of_mem_take hx),
            hp.1.2.2.take (i + 2)⟩, ?_, ?_⟩
          · cases hpe : p with
            | nil => exact absurd hpe hp.1.1
            | cons a t => simpa [hpe] using hp.2.1
          · rw [List.getLast?_eq_getElem?]
            simp only [List.length_take, Nat.min_eq_left (show i + 2 ≤ p.length by omega)]
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_take]
            simp
        exact ⟨p.take (i + 2), htake⟩
      dsimp only; rw [hpar_eq p[i + 1] hreach_i, hpar i hi]
    have hfull : DijFullResult G s raw.dist raw.par raw.state := by
      refine ⟨hrep.dist_len, hrep.par_len, hrep.state_len, hspt', ?_, ?_, ?_⟩
      · intro v hv
        constructor
        · constructor
          · intro h2
            rw [← hreach_iff v hv]
            by_contra hns'
            cases htv : core.tent v with
            | none => have := (hrep.unseen_spec v hv htv).1; omega
            | some d => rw [hemp v hns'] at htv; simp at htv
          · intro hr'
            have hvs := (hreach_iff v hv).mpr hr'
            obtain ⟨d, hd, -, -⟩ := hinv.sett_tent v hvs
            exact (hrep.settled_spec v hv d hd hvs).1
        · constructor
          · intro h0 hr'
            have hvs := (hreach_iff v hv).mpr hr'
            obtain ⟨d, hd, -, -⟩ := hinv.sett_tent v hvs
            have := (hrep.settled_spec v hv d hd hvs).1; omega
          · intro hnr
            have hns' : v ∉ core.sett := fun hvs => hnr ((hreach_iff v hv).mp hvs)
            exact (hrep.unseen_spec v hv (hemp v hns')).1
      · intro v hv hr'
        have hvs := (hreach_iff v hv).mpr hr'
        obtain ⟨d, hd, -, -⟩ := hinv.sett_tent v hvs
        rw [hdist_sett v d hvs hd, (hrep.settled_spec v hv d hd hvs).2.1]
      · intro v hv hnr
        have hns' : v ∉ core.sett := fun hvs => hnr ((hreach_iff v hv).mp hvs)
        exact hdist_unsett v hns'
    -- Package `(D, P, R)` into `dijResult` and the remaining 7 lists into `Assn.block`
    have hres : Assn.list h raw.dist * Assn.list (h + G.n) raw.par *
        Assn.list (h + 2 * G.n) raw.state ≤ dijResult h G s := by
      refine le_trans ?_
        (Assn.le_iSup_of raw.dist (Assn.le_iSup_of raw.par (Assn.le_iSup_of raw.state le_rfl)))
      rw [Assn.pure_of_holds hfull, one_mul]
    have hblk : Assn.list (h + 3 * G.n) raw.arr * Assn.list (h + 4 * G.n) raw.pos *
        Assn.list (h + 5 * G.n) raw.settled * Assn.list (h + 6 * G.n) raw.touched *
        Assn.list (h + 7 * G.n) (dijHdr core raw) *
        Assn.list (h + dijStateSize G.n) (List.replicate G.n 1) *
        Assn.list (h + dijStateSize G.n + G.n) (List.replicate (G.n + 1) 0) ≤
        Assn.block (h + 3 * G.n) (6 * G.n + 11) := by
      have hb1 := Assn.list_le_block (a := h + 3 * G.n) hrep.heap_bij.arr_len
      have hb2 := Assn.list_le_block (a := h + 4 * G.n) hrep.heap_bij.pos_len
      have hb3 := Assn.list_le_block (a := h + 5 * G.n) hrep.settled_len
      have hb4 := Assn.list_le_block (a := h + 6 * G.n) hrep.touched_len
      have hb5 := Assn.list_le_block (a := h + 7 * G.n) (length_dijHdr core raw)
      have hb6 := Assn.list_le_block (a := h + dijStateSize G.n) (List.length_replicate (n := G.n) (a := 1))
      have hb7 := Assn.list_le_block (a := h + dijStateSize G.n + G.n)
        (List.length_replicate (n := G.n + 1) (a := 0))
      calc Assn.list (h + 3 * G.n) raw.arr * Assn.list (h + 4 * G.n) raw.pos *
            Assn.list (h + 5 * G.n) raw.settled * Assn.list (h + 6 * G.n) raw.touched *
            Assn.list (h + 7 * G.n) (dijHdr core raw) *
            Assn.list (h + dijStateSize G.n) (List.replicate G.n 1) *
            Assn.list (h + dijStateSize G.n + G.n) (List.replicate (G.n + 1) 0)
          ≤ Assn.block (h + 3 * G.n) (4 * G.n) *
            Assn.block (h + 7 * G.n) 10 *
            Assn.block (h + dijStateSize G.n) G.n *
            Assn.block (h + dijStateSize G.n + G.n) (G.n + 1) := by
            have h12 : Assn.list (h + 3 * G.n) raw.arr * Assn.list (h + 4 * G.n) raw.pos ≤
                Assn.block (h + 3 * G.n) (2 * G.n) := by
              refine (Assn.mul_le_mul_of_le hb1 hb2).trans (le_of_eq ?_)
              rw [show h + 4 * G.n = (h + 3 * G.n) + G.n by omega, ← Assn.block_add]
              congr 1; omega
            have h123 : Assn.block (h + 3 * G.n) (2 * G.n) * Assn.list (h + 5 * G.n) raw.settled ≤
                Assn.block (h + 3 * G.n) (3 * G.n) := by
              refine (Assn.mul_le_mul_of_le le_rfl hb3).trans (le_of_eq ?_)
              rw [show h + 5 * G.n = (h + 3 * G.n) + 2 * G.n by omega, ← Assn.block_add]
              congr 1; omega
            have h1234 : Assn.block (h + 3 * G.n) (3 * G.n) * Assn.list (h + 6 * G.n) raw.touched ≤
                Assn.block (h + 3 * G.n) (4 * G.n) := by
              refine (Assn.mul_le_mul_of_le le_rfl hb4).trans (le_of_eq ?_)
              rw [show h + 6 * G.n = (h + 3 * G.n) + 3 * G.n by omega, ← Assn.block_add]
              congr 1; omega
            have h4 : Assn.list (h + 3 * G.n) raw.arr * Assn.list (h + 4 * G.n) raw.pos *
                Assn.list (h + 5 * G.n) raw.settled * Assn.list (h + 6 * G.n) raw.touched ≤
                Assn.block (h + 3 * G.n) (4 * G.n) :=
              ((Assn.mul_le_mul_of_le h12 le_rfl).trans h123 |> fun h' =>
                (Assn.mul_le_mul_of_le h' le_rfl).trans h1234)
            exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h4 hb5) hb6) hb7
        _ = Assn.block (h + 3 * G.n) (6 * G.n + 11) := by
            rw [show h + 7 * G.n = (h + 3 * G.n) + 4 * G.n by omega, ← Assn.block_add]
            rw [show h + dijStateSize G.n = (h + 3 * G.n) + (4 * G.n + 10) by unfold dijStateSize; omega,
              ← Assn.block_add]
            rw [show h + 3 * G.n + (4 * G.n + 10) + G.n = (h + 3 * G.n) + (4 * G.n + 10 + G.n) by omega,
              ← Assn.block_add]
            congr 1; omega
    have hre : dijRawAssn h G.n core raw *
        Assn.list (h + dijStateSize G.n) (List.replicate G.n 1) *
        Assn.list (h + dijStateSize G.n + G.n) (List.replicate (G.n + 1) 0) =
        (Assn.list h raw.dist * Assn.list (h + G.n) raw.par * Assn.list (h + 2 * G.n) raw.state) *
        (Assn.list (h + 3 * G.n) raw.arr * Assn.list (h + 4 * G.n) raw.pos *
          Assn.list (h + 5 * G.n) raw.settled * Assn.list (h + 6 * G.n) raw.touched *
          Assn.list (h + 7 * G.n) (dijHdr core raw) *
          Assn.list (h + dijStateSize G.n) (List.replicate G.n 1) *
          Assn.list (h + dijStateSize G.n + G.n) (List.replicate (G.n + 1) 0)) := by
      unfold dijRawAssn; ac_rfl
    rw [hre]
    exact le_trans (Assn.mul_le_mul_of_le hres hblk) (Assn.le_mul_gc _)
  exact hle g c hgc

/-- Specification of full Dijkstra `dijRun`. -/
def dijRunSpec (w : ℕ) : Spec (Graph × (ℕ → List (ℕ × ℕ)) × ℕ × ℕ) where
  pre := fun (G, W, s, r) args =>
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
      ⌜args = [o, b, wt, G.n, s, h] ∧
        G.IsValid ∧ G.IsNonneg ∧ RepresentsGraph G W ∧ s < G.n ∧
        h + dijRunScratch G.n < 2 ^ w ∧
        G.n * G.maxWeight < 2 ^ w ∧
        G.m + 1 < 2 ^ w⌝ *
      wadj o b wt G.n W *
      Assn.tank h (dijRunScratch G.n + r)
  post := fun (G, W, s, r) args ret =>
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
      ⌜args = [o, b, wt, G.n, s, h] ∧ ret = h + dijRunScratch G.n⌝ *
      wadj o b wt G.n W *
      dijResult h G s *
      Assn.block (h + 3 * G.n) (6 * G.n + 11) *
      Assn.tank (h + dijRunScratch G.n) r

/-- Explicit step bound for `dijRun` (with `dijStep` cost `Tstep n`). -/
def dijRunCost (Tstep : ℕ → ℕ) (n m : ℕ) : ℕ :=
  (Tstep n + 40) * (n + m + 1) + 25 * n + dijStartCost + 100

theorem dijRun_meets {w : ℕ} {p : Program} {f startP stepP : ℕ} {Tstep : ℕ → ℕ}
    (hp : p.procs[f]? = some (dijRun startP stepP))
    (hstart : Meets w p startP ((dijStartSpec w).withCost fun _ _ => dijStartCost))
    (hstep : Meets w p stepP ((dijStepSpec w).withCost fun x _ => Tstep x.1.n)) :
    Meets w p f ((dijRunSpec w).withCost fun x _ => dijRunCost Tstep x.1.n x.1.m) := by
  sep_enter ⟨G, W, s, r⟩ with hv hn hrep hs hfit hmw hm
  have hfit' : h + (9 * G.n + 11) < 2 ^ w := by simpa [dijRunScratch] using hfit
  have hst_fit : h + dijStateSize G.n < 2 ^ w := by unfold dijStateSize; wr_omega
  sep_apply Assn.tank_take h (dijRunScratch G.n) r
  have hsplit : Assn.list h (List.replicate (dijRunScratch G.n) 0) =
      Assn.list h (List.replicate (dijStateSize G.n) 0) *
      Assn.list (h + dijStateSize G.n) (List.replicate G.n 0) *
      Assn.list (h + dijStateSize G.n + G.n) (List.replicate (G.n + 1) 0) := by
    unfold dijRunScratch dijStateSize
    have h1 : 9 * G.n + 11 = (7 * G.n + 10 + G.n) + (G.n + 1) := by omega
    rw [h1, list_replicate_split, list_replicate_split]
    congr 1; congr 1; omega
  sep_apply hsplit
  sep_step; sep_step
  have hmark_eq : mark = h + dijStateSize G.n := by unfold dijStateSize; wr_omega
  have hzoff_eq : zOff = h + dijStateSize G.n + G.n := by unfold dijStateSize; wr_omega
  subst hmark_eq hzoff_eq
  -- Initialize `mark` to all `1`s
  sep_apply (congrArg (Assn.list (h + dijStateSize G.n)) (fillOne_zero G.n)).symm
  sep_for fun i => ⟨[o, b, wt, G.n, s, h, h + dijStateSize G.n, h + dijStateSize G.n + G.n, i, 0, 0],
      i ≤ G.n,
    (((Tstep G.n + 40) * (G.n + G.m + 1) + 15 * (G.n - i) + dijStartCost + 60 : ℕ) : ℤ),
    [wadj o b wt G.n W,
     Assn.list h (List.replicate (dijStateSize G.n) 0),
     Assn.list (h + dijStateSize G.n) (fillOne G.n i),
     Assn.list (h + dijStateSize G.n + G.n) (List.replicate (G.n + 1) 0),
     Assn.tank (h + dijRunScratch G.n) r]⟩
  · have hlfo : (fillOne G.n i).length = G.n := length_fillOne (by wr_omega)
    sep_run
    exact fillOne_set hhi
  · rw [fillOne_full G.n]
    -- Call `dijStart`
    sep_step from (G.n, W, s)
    sep_step
    have hinv0 : DijInv G W (fun _ => 0) (Finset.range G.n) s (dijCoreInit s) :=
      dijInv_init (fun _ => 0) hv hn hrep hs (Finset.mem_range.mpr hs)
    have hoff2 : ValidOff2 G.n (List.replicate (G.n + 1) 0) (fun _ => 0) := validOff2_zero G.n
    have hmarks : ValidMarks G.n (Finset.range G.n) (List.replicate G.n 1) := validMarks_all G.n
    have htot : G.m + (List.replicate (G.n + 1) 0).getD G.n 0 + 1 < 2 ^ w := by
      simp [List.getD_eq_getElem?_getD]; wr_omega
    have hinit_len : (dijCoreInit s).sett.length = 0 := rfl
    have hinit_acc : (dijCoreInit s).accesses = 0 := rfl
    have hinit_scan : (dijCoreInit s).scanning = true → (dijCoreInit s).hasWork W := by
      simp [dijCoreInit]
    -- Main `while go` loop calling `dijStep`
    sep_while (fun (q : ℕ × DijCore) =>
        (⟨[o, b, wt, G.n, s, h, h + dijStateSize G.n, h + dijStateSize G.n + G.n, G.n, 0, q.1],
          q.1 ≤ 1 ∧ DijInv G W (fun _ => 0) (Finset.range G.n) s q.2 ∧
          (q.2.scanning = true → q.2.hasWork W) ∧
          (q.1 = 0 → q.2.scanning = false ∧ q.2.heapEmpty),
          (((Tstep G.n + 40) * (G.n + G.m - (q.2.sett.length + q.2.accesses) + q.1) + 20 : ℕ) : ℤ),
          [wadj o b wt G.n W,
           dijState h G.n W q.2,
           Assn.list (h + dijStateSize G.n) (List.replicate G.n 1),
           Assn.list (h + dijStateSize G.n + G.n) (List.replicate (G.n + 1) 0),
           Assn.tank (h + dijRunScratch G.n) r]⟩ : SInv))
      (fun q => G.n + G.m - (q.2.sett.length + q.2.accesses) + q.1)
      from (1, dijCoreInit s) with ⟨go, core⟩
    · have hgo1 : go = 1 := by wr_omega
      subst hgo1
      have hsett_le : core.sett.length ≤ G.n := sett_length_le hinv_1_1.sett_nodup hinv_1_1.sett_lt
      have hacc_le : core.accesses ≤ G.m := by
        have := hinv_1_1.accesses_le_total hoff2
        simpa [List.getD_eq_getElem?_getD] using this
      have hpre_step : DijStepPre w G W (List.replicate (G.n + 1) 0) (fun _ => 0) (Finset.range G.n)
          s (List.replicate G.n 1) core o b wt (h + dijStateSize G.n + G.n) (h + dijStateSize G.n) h
          [o, b, wt, h + dijStateSize G.n + G.n, h + dijStateSize G.n, h, G.n] :=
        ⟨rfl, hst_fit, hoff2, hmarks, hinv_1_1, hinv_1_2, hmw, htot⟩
      sep_step from (G, W, List.replicate (G.n + 1) 0, fun _ => 0, Finset.range G.n, s,
          List.replicate G.n 1, core)
      all_goals
        obtain ⟨hinv', hhw', hret, hret0, hret1⟩ := h_1
      · have hsett_le' : core'.sett.length ≤ G.n :=
          sett_length_le hinv'.sett_nodup hinv'.sett_lt
        have hacc_le' : core'.accesses ≤ G.m := by
          have := hinv'.accesses_le_total hoff2
          simpa [List.getD_eq_getElem?_getD] using this
        have hmeas_lt : G.n + G.m - (core'.sett.length + core'.accesses) + go <
            G.n + G.m - (core.sett.length + core.accesses) + 1 := by
          rcases hret with rfl | rfl
          · obtain ⟨rfl, _, _⟩ := hret0 rfl; wr_omega
          · have := (hret1 rfl).1; wr_omega
        have hcr : (Tstep G.n + 40) * (G.n + G.m - (core'.sett.length + core'.accesses) + go) +
            (Tstep G.n + 40) ≤
            (Tstep G.n + 40) * (G.n + G.m - (core.sett.length + core.accesses) + 1) := by
          rw [← Nat.mul_add_one]
          exact Nat.mul_le_mul_left _ (by wr_omega)
        have hcr' : (((Tstep G.n + 40) * (G.n + G.m - (core'.sett.length + core'.accesses) + go) +
              (Tstep G.n + 40) : ℕ) : ℤ) ≤
              (((Tstep G.n + 40) * (G.n + G.m - (core.sett.length + core.accesses) + 1) : ℕ) : ℤ) := by
            exact_mod_cast hcr
        push_cast at hcr' ⊢; wr_omega
      · rcases hret with rfl | rfl <;> wr_omega
      · have hsett_le' : core'.sett.length ≤ G.n :=
          sett_length_le hinv'.sett_nodup hinv'.sett_lt
        have hacc_le' : core'.accesses ≤ G.m := by
          have := hinv'.accesses_le_total hoff2
          simpa [List.getD_eq_getElem?_getD] using this
        rcases hret with rfl | rfl
        · obtain ⟨rfl, _, _⟩ := hret0 rfl; wr_omega
        · have := (hret1 rfl).1; wr_omega
      · exact hinv'
      · exact hhw'
      · intro h0; obtain ⟨rfl, h1, h2⟩ := hret0 h0; exact ⟨h1, h2⟩
    · -- Loop exit (`go = 0`): extract `dijResult` and `Assn.block`
      obtain ⟨hns, hemp⟩ := hinv_1_3 rfl
      sep_apply dijState_to_result hinv_1_1 hns hemp
      sep_run
      unfold dijRunScratch dijStateSize; wr_omega
  · simp only [dijRunCost]; push_cast; wr_omega

/-- Full Dijkstra runs in `O((n + m + 1) * (log₂ n + 1))` steps. -/
theorem dijRun_meetsO {w : ℕ} {p : Program}
    {f startP stepP popSettleP stepWorkP popP siftDownP bestP relaxEdgeP unseenP decKeyP checkFinP pushP siftUpP : ℕ}
    (hp : p.procs[f]? = some (dijRun startP stepP))
    (hstart : p.procs[startP]? = some dijStart)
    (hstep : p.procs[stepP]? = some (dijStep popSettleP stepWorkP))
    (hpopS : p.procs[popSettleP]? = some (dijPopSettle popP))
    (hpop : p.procs[popP]? = some (heapPop siftDownP))
    (hsd : p.procs[siftDownP]? = some (heapSiftDown bestP))
    (hbest : p.procs[bestP]? = some heapBestChild)
    (hwork : p.procs[stepWorkP]? = some (dijStepWork relaxEdgeP checkFinP))
    (hrel : p.procs[relaxEdgeP]? = some (dijRelaxEdge unseenP decKeyP))
    (hunseen : p.procs[unseenP]? = some (dijRelaxUnseen pushP))
    (hdec : p.procs[decKeyP]? = some (dijRelaxDecKey siftUpP))
    (hpush : p.procs[pushP]? = some (heapPush siftUpP))
    (hsu : p.procs[siftUpP]? = some heapSiftUp)
    (hfin : p.procs[checkFinP]? = some dijCheckFinish) :
    MeetsO w p f (dijRunSpec w) fun x _ => (x.1.n + x.1.m + 1) * (Nat.log 2 x.1.n + 1) := by
  obtain ⟨K, hK⟩ := dijStep_meetsO (w := w) hstep hpopS hpop hsd hbest hwork hrel hunseen hdec hpush hsu hfin
  refine MeetsO.of_meets
    (dijRun_meets (Tstep := fun n => K * (Nat.log 2 n + 1)) hp (dijStart_meets hstart) hK)
    ⟨K + 265, fun ⟨⟨G, W, s, r⟩, args⟩ => ?_⟩
  simp only [dijRunCost, dijStartCost]
  have h1 : (K * (Nat.log 2 G.n + 1) + 40) * (G.n + G.m + 1) ≤
      (K + 40) * ((G.n + G.m + 1) * (Nat.log 2 G.n + 1)) := by
    have : K * (Nat.log 2 G.n + 1) + 40 ≤ (K + 40) * (Nat.log 2 G.n + 1) := by
      have : 1 ≤ Nat.log 2 G.n + 1 := Nat.succ_pos _
      nlinarith
    calc (K * (Nat.log 2 G.n + 1) + 40) * (G.n + G.m + 1)
        ≤ ((K + 40) * (Nat.log 2 G.n + 1)) * (G.n + G.m + 1) := Nat.mul_le_mul_right _ this
      _ = (K + 40) * ((G.n + G.m + 1) * (Nat.log 2 G.n + 1)) := by ring
  have h2 : 25 * G.n + 100 + 100 ≤ 225 * ((G.n + G.m + 1) * (Nat.log 2 G.n + 1)) := by
    have : 1 ≤ Nat.log 2 G.n + 1 := Nat.succ_pos _
    have : G.n + 1 ≤ (G.n + G.m + 1) * (Nat.log 2 G.n + 1) := by nlinarith
    omega
  have h3 : (K + 40) * ((G.n + G.m + 1) * (Nat.log 2 G.n + 1)) +
      225 * ((G.n + G.m + 1) * (Nat.log 2 G.n + 1)) =
      (K + 265) * ((G.n + G.m + 1) * (Nat.log 2 G.n + 1)) := by ring
  omega

end NegSSSP.Dijkstra
