# There is a finite unitary `1`-design realising the completely depolarizing channel

(Nielsen & Chuang, Exercise 11.19, existential form). On any finite-dimensional inner product
space of dimension `d = finrank 𝕜 E`, there exist a finite family of unitaries
`Uⱼ : E ≃ₗᵢ[𝕜] E` and a probability distribution `pⱼ` such that for **every** operator `A`,

`∑ⱼ pⱼ Uⱼ A Uⱼ† = (tr A / d) • I`.

The exercise's nontrivial case, `d ≥ 1`, is the special case of interest; on the zero space,
`d = 0`, both sides are `0`.

## Sources

- Nielsen and Chuang, *Quantum Computation and Quantum Information*, Exercise 11.19; formalized by Axiomatic AI as `LinearIsometryEquiv.exists_conjStarAlgEquiv_oneDesign` in `AxQM/ToMathlib/Analysis/InnerProductSpace/DepolarizingTwirl.lean` (Axiomatic-AI/AxQM, branch `independent`, 2ccf167; difficulty band moderate).
