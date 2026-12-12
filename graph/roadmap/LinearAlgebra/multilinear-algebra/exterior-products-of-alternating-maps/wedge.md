# Wedge

The *wedge product* of two scalar-valued alternating maps `a` on `ιa → M` and `b` on
`ιb → M`: the alternating map on `ιa ⊕ ιb → M` obtained from `AlternatingMap.domCoprod a b` by
multiplying the two factors. It is the signed sum over the permutations of `ιa ⊕ ιb` modulo
those preserving `ιa` and `ιb` of `a(v ∘ σ ∘ inl) * b(v ∘ σ ∘ inr)`; with this normalisation
`(|ιa|! * |ιb|!) • a.wedge b` is the alternatization of the pointwise product
(`factorial_mul_factorial_smul_wedge`).
