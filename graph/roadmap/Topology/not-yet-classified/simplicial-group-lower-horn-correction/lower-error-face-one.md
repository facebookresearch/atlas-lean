# Lower Error face one

Let `G : SimplicialObject GrpCat.{u}`, `n : ℕ`, `k, j : Fin (n + 2)`, and `hkj : k < j`. For
`x ∈ (underlying G) _⦋n + 2⦌` and `a, b ∈ (underlying G) _⦋n + 1⦌`, suppose
`δ (lowerPairPred hkj) (δ (Fin.castSucc k) x) = δ (lowerPairPred hkj) b` and
`δ k a = δ (lowerPairPred hkj) b`, where `δ` denotes the face maps of `underlying G`. Then
`δ k (lowerError G j x a) = 1`. The case `δ (Fin.castSucc k) x = b` is a special case.
