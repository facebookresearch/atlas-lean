# Coset Representative

Let p, q : ℕ, B = Fin p ⊕ Fin q, and e : B ≃ Fin (p + q) be finSumFinEquiv. Let H be the
subgroup of permutations of B that permute each block separately. An ordered shuffle s with
permutation σ on Fin (p + q) determines the block-sum permutation e⁻¹ ∘ σ ∘ e. The separate
lemma cosetRepresentative_congr identifies its transport along e with σ; cosetEquiv_symm_apply
identifies the coset of this representative with the inverse coset-to-shuffle image.
