# Extending differential coefficients to the pushout algebra

Let $R\to S$ and $R\to A$ be maps of commutative rings with identity. Suppose $B$ is a commutative ring with compatible maps $S\to B$ and $A\xrightarrow{i} B$: the two composites from $R$ give its specified $R$-algebra structure. Assume this square is a pushout, so the canonical map $S\otimes_R A\to B$ is an isomorphism. Regard $B$ as an $A$-algebra by $i$ and write $\Omega$ for Kähler differentials. There is a canonical isomorphism **of $B$-modules**

$$\beta:B\otimes_A\Omega_{A/R}\;\xrightarrow{\ \sim\ }\;\Omega_{B/S}.$$

The source tensors over $A$ with $B$, rather than over $R$ with $S$. On the target $B$ acts by multiplication on forms, but the universal derivation is still relative to $S$. No further coefficient algebra is chosen.

## Related results

- [Coefficient Pushout Equiv](coefficient-pushout-equiv.md)

## Sources

- The Stacks Project, [Lemma 10.131.12 (Tag 00RV)](https://stacks.math.columbia.edu/tag/00RV), statement revision `ca002a3be7da6a8fd965fdedd75e93f59aa160c7`, for the base-change theorem in the form with tensor product over the old base ring. The pinned declaration states the displayed isomorphism over the pushout algebra.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [KaehlerDifferential.tensorKaehlerEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/TensorProduct.lean#L237 "KaehlerDifferential.tensorKaehlerEquiv").
