# Lower Pass faces

Let `G : SimplicialObject GrpCat.{u}`, `n : ℕ`, `i : Fin (n + 3)`, and `h : Fin (n + 3) →
(underlying G) _⦋n + 1⦌` satisfy the pairwise simplicial face equations below `i`:
`(underlying G).δ k (h j) = (underlying G).δ (j.pred _) (h (Fin.castSucc k))` for all
`k : Fin (n + 2)` and `j : Fin (n + 3)` with `Fin.castSucc k < j < i`. For a stage
`r : Fin (n + 3)` with `r ≤ i` and any `k : Fin (n + 3)` with `k < r`,
`(underlying G).δ k (lowerPass G h r) = h k`.
Thus all faces strictly before the stage have their prescribed values. Compatibility away from
`i` (`FaceCompatible G i h`) is a special case.
