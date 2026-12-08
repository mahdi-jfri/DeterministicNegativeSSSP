module

public import NegSSSP.Link.Chain

/-!
# Assembly of Theorem 1.1 from a path-cover implementation

This file proves `theorem_1_1_of_pathCover`: given `pc : PathCoverInput` (the path-cover module
list with blowup constant `100`, polynomial space bound `spacePC`, and uniform-in-`w` placement
theorem for `pathCoverSpec w 100 pc.spacePC`), the linked deterministic program
`link (allMods kssspLamC pc)` proves **Theorem 1.1** (`SSSPStatement`) via
`ssspStatement_of_callees` (`NegSSSP/Reduction/Prog/Main.lean`), using the uniform-in-`w` callee
chain of `NegSSSP/Link/Chain.lean`.

It also proves `coreChain_nonvacuous`, showing that all linked-module, determinism, placement,
polynomial space bound, Dijkstra, Lemma 5.4, and Lemma 5.5 hypotheses hold simultaneously on the
concrete linked core program.
-/

@[expose] public section

open WordRAM WordRAM.Sep
open NegSSSP.Wram NegSSSP.Spec NegSSSP.Reduction NegSSSP.KSSSP

namespace NegSSSP.Link

/-- **Theorem 1.1 from a path-cover implementation (`PathCoverInput`)**: given deterministic
path-cover modules meeting `pathCoverSpec w 100 spacePC` with polynomial space bound `spacePC` and
uniform-in-`w` cost constant `K_PC`, the linked program `link (allMods kssspLamC pc)` satisfies
`SSSPStatement`. -/
theorem theorem_1_1_of_pathCover (pc : PathCoverInput) : SSSPStatement :=
  ssspStatement_of_callees
    (rsName := "restrictedSSSP")
    (dijName := "dijNonnegSSSP")
    (extra := allExtraMods kssspLamC pc)
    (allMods_nodup kssspLamC pc)
    (allExtraMods_noRand kssspLamC pc)
    (restrictedSSSPSpace_polySpaceBounded pc.S_pc pc.E_pc)
    (fun _ hw => restrictedSSSP_linked_meets pc hw)
    (fun w _ => dij_linked_meets kssspLamC pc w)

/-- Non-vacuity witness: on the concrete linked core program (the Lemma 5.2 reduction, shared
library, Dijkstra, Lemma 5.4, Lemma 5.5, Lemma 5.3, and `sccRunnerMod`), the distinct-names,
determinism, placement, polynomial space bound, and uniform-in-`w` Dijkstra, Lemma 5.4, and
Lemma 5.5 specifications all hold simultaneously. -/
theorem coreChain_nonvacuous :
    let ms := coreNonPCMods 0 0 0 0 0 0 ++ [sccRunnerMod]
    (linkNames ms).Nodup ∧
    (link ms).IsDeterministic ∧
    SSSPReductionPlaced (link ms) (linkIndex ms) "restrictedSSSP" "dijNonnegSSSP" ∧
    linkIndex ms "ssspEntry" = 0 ∧
    PolySpaceBounded (restrictedSSSPSpace 1 2) 1001 (kssspSpaceExp 2 + 1) ∧
    (∀ w, Meets w (link ms) (linkIndex ms "dijNonnegSSSP")
      ((nonnegSSSPSpec w).withCost fun x _ => dijConst * nonnegSSSPCost x.1)) ∧
    (∀ w, Meets w (link ms) (linkIndex ms "lemma54")
      ((lemma54Spec w).withCost fun x _ => lemma54Const * nonnegSSSPCost x.1)) ∧
    (∀ w, Meets w (link ms) (linkIndex ms "lemma55")
      ((lemma55Spec w).withCost fun x _ => lemma55Const * lemma55Cost x.1 x.2.2.1)) := by
  intro ms
  obtain ⟨hnd, hdet, hred, h0, hshared, h54Pl, h55Pl, _⟩ := coreMods_nonvacuous
  have hdij : ∀ w, Meets w (link ms) (linkIndex ms "dijNonnegSSSP")
      ((nonnegSSSPSpec w).withCost fun x _ => dijConst * nonnegSSSPCost x.1) :=
    fun _ => dijNonnegSSSP_meets_uniform hshared.dij
  have h54 : ∀ w, Meets w (link ms) (linkIndex ms "lemma54")
      ((lemma54Spec w).withCost fun x _ => lemma54Const * nonnegSSSPCost x.1) := fun w => by
    dsimp only [lemma54Const]
    exact NegSSSP.FewNeg.lemma54Mod_meets_const h54Pl hred.scc hred.sccRunner hred.array
      hred.weightOps hred.signedInt (hdij w)
  have h55 : ∀ w, Meets w (link ms) (linkIndex ms "lemma55")
      ((lemma55Spec w).withCost fun x _ => lemma55Const * lemma55Cost x.1 x.2.2.1) := fun w => by
    dsimp only [lemma55Const, lemma54Const]
    exact NegSSSP.FewNeg.lemma55Mod_meets_const h55Pl h54Pl hred.scc hred.sccRunner hred.array
      hred.weightOps hred.signedInt (hdij w)
  exact ⟨hnd, hdet, hred, h0, restrictedSSSPSpace_polySpaceBounded 1 2, hdij, h54, h55⟩

end NegSSSP.Link
