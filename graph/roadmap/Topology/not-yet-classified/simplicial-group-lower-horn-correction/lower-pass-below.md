# Lower Pass below

For `G : SimplicialObject GrpCat.{u}`, `n : ℕ`, `i : Fin (n + 3)`, and `h : Fin (n + 3) →
(underlying G) _⦋n + 1⦌` satisfying the pairwise face equations below `i`, namely
`(underlying G).δ k (h j) = (underlying G).δ (j.pred _) (h (Fin.castSucc k))` whenever
`Fin.castSucc k < j < i`, every `k : Fin (n + 3)` with `k < i` satisfies
`(underlying G).δ k (lowerPass G h i) = h k`.
This describes the faces of the `(n + 2)`-simplex at the missing-index stage. Compatibility away
from `i` (`FaceCompatible G i h`) is a special case.
