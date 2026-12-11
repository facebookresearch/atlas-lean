# A scalar tensored with an arbitrary differential

Let $R\to S$ and $R\to A$ be maps of commutative rings with identity. Suppose $B$ is a commutative ring with compatible maps $S\to B$ and $A\xrightarrow{i} B$: the two composites from $R$ give its specified $R$-algebra structure. Assume this square is a pushout, so the canonical map $S\otimes_R A\to B$ is an isomorphism. Let $u:\Omega_{A/R}\to\Omega_{B/S}$ denote the natural map, which carries $d_{A/R}a$ to $d_{B/S}(i(a))$. Let $\alpha:S\otimes_R\Omega_{A/R}\to\Omega_{B/S}$ denote the canonical $S$-linear comparison. For every $s\in S$ and every $\omega\in\Omega_{A/R}$,

$$\alpha(s\otimes_R\omega)=s\cdot u(\omega).$$

The scalar on the right acts through $S\to B$. The identity applies to any $\omega$, not only to a differential of the form $d_{A/R}a$.

## Sources

- The Stacks Project, [Lemma 10.131.12 (Tag 00RV)](https://stacks.math.columbia.edu/tag/00RV), statement revision `ca002a3be7da6a8fd965fdedd75e93f59aa160c7`, proof, for the pure-tensor formula extending a map on the differential module.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [KaehlerDifferential.tensorKaehlerEquivBase_tmul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/TensorProduct.lean#L204 "KaehlerDifferential.tensorKaehlerEquivBase_tmul").
