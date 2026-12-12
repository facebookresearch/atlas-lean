# Extending the base ring of relative differentials

Let $R\to S$ and $R\to A$ be maps of commutative rings with identity. Suppose $B$ is a commutative ring with compatible maps $S\to B$ and $A\xrightarrow{i} B$: the two composites from $R$ give its specified $R$-algebra structure. Assume this square is a pushout, so the canonical map $S\otimes_R A\to B$ is an isomorphism. Write $\Omega_{A/R}$ for the module of Kähler differentials and $d_{A/R}$ for its universal derivation. The canonical comparison is an $S$-linear isomorphism

$$\alpha:S\otimes_R\Omega_{A/R}\;\xrightarrow{\ \sim\ }\;\Omega_{B/S}.$$

It identifies $1\otimes d_{A/R}a$ with $d_{B/S}(i(a))$ for $a\in A$. On the right the elements of the new base $S$ have zero differential, and the $S$-module structure is obtained from $S\to B$. The base map $R\to S$ need not be flat.

## Sources

- The Stacks Project, [Lemma 10.131.12 (Tag 00RV)](https://stacks.math.columbia.edu/tag/00RV), statement revision `ca002a3be7da6a8fd965fdedd75e93f59aa160c7`, for the canonical comparison when the pushout is the tensor product, with its two factors written in the opposite order.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [KaehlerDifferential.tensorKaehlerEquivBase](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/TensorProduct.lean#L181 "KaehlerDifferential.tensorKaehlerEquivBase").
