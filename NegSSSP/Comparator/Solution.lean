module

public import NegSSSP.Link.PathCover

/-!
# Theorem 1.1, proved

The proof of the theorem that `Comparator/Challenge.lean` states, over the library's definitions:
the program is `link (allMods kssspLamC pathCoverInput)` (`NegSSSP/Link/`), the scaling reduction
of Lemma 5.2 around the restricted solver of Lemma 5.3, which uses Lemmas 5.4 and 5.5, Dijkstra's
algorithm and the path covers of Theorem 4.5.
-/

public section

namespace NegSSSP

/-- **Theorem 1.1** (Deterministic SSSP). -/
theorem theorem_1_1 : SSSPStatement := Link.theorem_1_1

end NegSSSP
