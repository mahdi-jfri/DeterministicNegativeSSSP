module

public import NegSSSP.Link.Theorem11
public import NegSSSP.PathCover.Prog.TopLevel

/-!
# The path-cover program as the input of Theorem 1.1

`pathCoverInput` packages the word-RAM program of Theorem 4.5 (`NegSSSP/PathCover/Prog/`) as the
`PathCoverInput` that `theorem_1_1_of_pathCover` asks for. Its modules are `pathCoverOnlyMod` and
`reverseMod`; the modules it shares with the rest of the program (`arrayMod`, `adjMod`,
`inputBuildMod`, `dijMod`) are linked once, in the core. `theorem_1_1` is Theorem 1.1.
-/

@[expose] public section

open WordRAM WordRAM.Sep
open NegSSSP.Wram NegSSSP.Spec NegSSSP.PathCover

namespace NegSSSP.Link

/-- The modules of the path-cover program that the core does not already link. -/
def pathCoverMods : List (Module String) := [pathCoverOnlyMod, reverseMod]

/-- The program of Theorem 4.5, as the input of `theorem_1_1_of_pathCover`. -/
def pathCoverInput : PathCoverInput where
  pcName := "pathCoverProg"
  pcMods := pathCoverMods
  spacePC := pathCoverSpace
  S_pc := 8000
  E_pc := 3
  K_PC := pathCoverConst
  noRand := by
    intro m hm
    simp only [pathCoverMods, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact pathCoverOnlyMod_noRand
    · unfold reverseMod; wram_no_rand
  nodup_pc := by decide +kernel
  disj_core := by decide +kernel
  disj_scc := by decide +kernel
  space_bound := pathCoverSpace_poly_bound
  meets := fun _ _ _ _ hpl hsh =>
    pathCoverOnlyMod_meets_const (hpl _ (by simp [pathCoverMods])) hsh.array hsh.adj
      hsh.inputBuild (hpl _ (by simp [pathCoverMods])) hsh.dij

/-- **Theorem 1.1** (Deterministic SSSP). -/
theorem theorem_1_1 : SSSPStatement := theorem_1_1_of_pathCover pathCoverInput

end NegSSSP.Link
