# The inverse comparison on the differential of a pure tensor

Let $S$ and $A$ be commutative algebras over a commutative ring $R$, all with identity. Here take $B=S\otimes_R A$ itself, with $S$ acting through the first factor and $A$ through the second. Denote the universal derivations by $d_{A/R}$ and $d_{B/S}$. For the canonical $B$-linear isomorphism $\beta:B\otimes_A\Omega_{A/R}\to\Omega_{B/S}$ and any $s\in S$, $a\in A$,

$$\beta^{-1}\bigl(d_{B/S}(s\otimes_R a)\bigr)=(s\otimes_R 1_A)\otimes_A d_{A/R}a.$$

The inner tensor on the right is the image of $s$ in $B$; the outer tensor is over $A$. The derivation does not differentiate $s$, since $s$ is a base scalar.

## Sources

- The Stacks Project, [Lemma 10.131.12 (Tag 00RV)](https://stacks.math.columbia.edu/tag/00RV), statement revision `ca002a3be7da6a8fd965fdedd75e93f59aa160c7`, proof, for differentiating the algebra factor of a pure tensor while keeping the new scalar fixed. The pinned formula is expressed in the tensor product over $A$.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [KaehlerDifferential.tensorKaehlerEquiv_symm_D_tmul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/TensorProduct.lean#L281 "KaehlerDifferential.tensorKaehlerEquiv_symm_D_tmul").
