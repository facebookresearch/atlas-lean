# Normalizers and inverse images under surjective homomorphisms

Let $f:G\to Q$ be a surjective [group homomorphism](../../semigroups-and-monoids/group-homomorphism.md) and let $B$ be a subgroup of $Q$.
The [normalizer](../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md) of its inverse image satisfies

$$
N_G(f^{-1}(B))=f^{-1}(N_Q(B)).
$$

## Sources

- Mathlib, [`Subgroup.comap_normalizer_eq_of_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Basic.lean#L845 "Subgroup.comap_normalizer_eq_of_surjective").
