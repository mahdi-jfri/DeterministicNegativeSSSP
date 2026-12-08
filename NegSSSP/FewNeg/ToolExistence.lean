module

public import NegSSSP.FewNeg.Lemma54
public import NegSSSP.FewNeg.Lemma55
import NegSSSP.Graph.SPT

/-!
# Existence of tool outputs for Lemmas 5.4 and 5.5

The models of Lemma 5.4 (`NegSSSP/FewNeg/Lemma54.lean`) and Lemma 5.5
(`NegSSSP/FewNeg/Lemma55.lean`) take the SCC topological numbering (`IsTopoSCC`) and Dijkstra's
output (`dist` and `IsSPT` on a nonnegative graph) as parameters through their specifications.

This file proves that those specifications are always satisfiable on every valid graph:
- `exists_isTopoSCC`: every valid graph `G` admits a topological SCC numbering `comp` with values
  in `{0, …, G.n - 1}`.
- `exists_isSPT_of_isNonneg`: every valid graph `G` with nonnegative edge weights admits a
  shortest-path tree `par` from any source `s` (by `Graph.exists_isSPT_of_no_negCycle` and
  `Graph.no_negCycle_of_isNonneg`).
- `lemma_5_4_hypotheses_exist` and `lemma_5_5_hypotheses_exist`: the tool hypotheses of `lemma_5_4`
  and `lemma_5_5` always hold simultaneously, so neither theorem is vacuous.
-/

namespace NegSSSP.FewNeg

open NegSSSP

/-! ## Public existence theorems -/

public section

/-- Every valid graph admits a topological SCC numbering `comp` with values in `{0, …, n - 1}`. -/
theorem exists_isTopoSCC {G : Graph} (_hG : G.IsValid) :
    ∃ comp : ℕ → ℕ, G.IsTopoSCC comp ∧ ∀ v < G.n, comp v < G.n :=
  Graph.exists_isTopoSCC G

/-- Every valid graph with nonnegative edge weights has a shortest-path tree from any source `s`. -/
theorem exists_isSPT_of_isNonneg {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) (s : ℕ) :
    ∃ par : ℕ → ℕ, G.IsSPT s par :=
  let _ := hG
  Graph.exists_isSPT_of_no_negCycle (Graph.no_negCycle_of_isNonneg hnn) s

/-- Non-vacuity of `lemma_5_4`: for every valid graph `G` with nonnegative intra-SCC edges and any
source `s`, there exist a topological SCC numbering `comp` (with values `< G.n`) and Dijkstra
outputs `(dφ, par)` on `G_φ` satisfying all hypotheses of `lemma_5_4`. -/
theorem lemma_5_4_hypotheses_exist {G : Graph} (hG : G.IsValid)
    (hscc : ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2) (s : ℕ) :
    ∃ (comp : ℕ → ℕ) (dφ : ℕ → EReal) (par : ℕ → ℕ),
      G.IsTopoSCC comp ∧ (∀ v < G.n, comp v < G.n) ∧
      (∀ u < G.n, dφ u = (G.adjust (lemma54Potential G comp)).dist s u) ∧
      (G.adjust (lemma54Potential G comp)).IsSPT s par := by
  obtain ⟨comp, htopo, hlt⟩ := exists_isTopoSCC hG
  have hG' := lemma54_adjust_isValid hG (lemma54Potential G comp)
  have hnn := lemma54Potential_adjust_isNonneg hG hscc htopo
  obtain ⟨par, hpar⟩ := exists_isSPT_of_isNonneg hG' hnn s
  exact ⟨comp, (G.adjust (lemma54Potential G comp)).dist s, par,
    htopo, hlt, fun _ _ => rfl, hpar⟩

/-- Non-vacuity of `lemma_5_5`: for every valid graph `G`, `k : ℕ`, and source `s`, there exist a
topological SCC numbering `comp'` of `layeredGraph G k` (with values `< (layeredGraph G k).n`) and
Dijkstra distances `dφ'` on `(layeredGraph G k)_φ'` satisfying all tool hypotheses of
`lemma_5_5`. -/
theorem lemma_5_5_hypotheses_exist {G : Graph} (hG : G.IsValid) (s k : ℕ) :
    ∃ (comp' : ℕ → ℕ) (dφ' : ℕ → EReal),
      (layeredGraph G k).IsTopoSCC comp' ∧
      (∀ x < (layeredGraph G k).n, comp' x < (layeredGraph G k).n) ∧
      (∀ x < (layeredGraph G k).n,
        dφ' x = ((layeredGraph G k).adjust
          (lemma54Potential (layeredGraph G k) comp')).dist (layerVertex G.n 0 s) x) := by
  obtain ⟨comp', htopo', hlt'⟩ := exists_isTopoSCC (layeredGraph_isValid hG k)
  exact ⟨comp',
    ((layeredGraph G k).adjust (lemma54Potential (layeredGraph G k) comp')).dist
      (layerVertex G.n 0 s),
    htopo', hlt', fun _ _ => rfl⟩

end

end NegSSSP.FewNeg
