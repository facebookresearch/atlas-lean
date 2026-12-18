# Polite combination theorem for non-stably-infinite theories

If $T_1$ and $T_2$ are signature-disjoint many-sorted theories with shared sorts $S$ and $T_2$ is strongly polite on $S$, then quantifier-free $(T_1 \cup T_2)$-satisfiability reduces to guessing a many-sorted per-sort arrangement over the $S$-sorted variables of $\mathrm{wit}(\varphi_2)$, with no stable-infiniteness assumption on $T_1$.

Let $\Sigma_1$ and $\Sigma_2$ be many-sorted signatures sharing no function or predicate symbols and sharing a set of sorts $S = \Sigma_{1,S} \cap \Sigma_{2,S}$. Let $T_1$ be any $\Sigma_1$-theory (possibly non-stably-infinite) and let $T_2$ be a $\Sigma_2$-theory that is strongly polite with respect to $S$ with computable strong witness function $\mathrm{wit}$.

**Theorem (Ranise–Ringeissen–Zarba; Jovanović–Barrett).** Let $\varphi_1$ and $\varphi_2$ be purified finite conjunctions of $\Sigma_1$-literals and $\Sigma_2$-literals respectively, and let $\psi_2 := \mathrm{wit}(\varphi_2)$ with its newly introduced witness variables $\bar{w} = \mathrm{vars}(\psi_2) \setminus \mathrm{vars}(\varphi_2)$ chosen fresh also with respect to $\varphi_1$ (that is, $\bar{w} \cap \mathrm{vars}(\varphi_1) = \emptyset$). Define $V_\sigma := \mathrm{vars}_\sigma(\psi_2)$ for each $\sigma \in S$ and

$$
V := \bigcup_{\sigma \in S} V_\sigma
$$

to be the finite set of all $S$-sorted variables occurring in $\psi_2$. Then $\varphi_1 \wedge \varphi_2$ is $(T_1 \cup T_2)$-satisfiable if and only if there exists a many-sorted (per-sort) arrangement $\delta_V = \bigwedge_{\sigma \in S} \delta_\sigma$ over $V$ (Jovanović–Barrett 2010, Definition 3) such that:

1. $\varphi_1 \wedge \delta_V$ is $T_1$-satisfiable; and
2. $\psi_2 \wedge \delta_V$ is $T_2$-satisfiable.

Consequently, if quantifier-free satisfiability is decidable in $T_1$ and in $T_2$, then it is decidable in $T_1 \cup T_2$. Furthermore, if $T_1$ is strongly polite on $S_1$ and $T_2$ on $S_2$ with $S \subseteq S_2$, then $T_1 \cup T_2$ is strongly polite with respect to $S_1 \cup (S_2 \setminus \Sigma_{1,S})$.

## Depends on

- [Polite and strongly polite theories](polite-and-strongly-polite-theories.md)
- [Arrangements of shared variables in theory combination](../../satisfiability-modulo-theories/arrangements-of-shared-variables-in-theory.md)
- [Purification into separate form](../../satisfiability-modulo-theories/purification-into-separate-form.md)

## Proof depends on

- [Smooth and strongly finitely witnessable many-sorted theories](smooth-and-finitely-witnessable-theories.md)
- [Polite and strongly polite theories](polite-and-strongly-polite-theories.md)
- [Purification into separate form](../../satisfiability-modulo-theories/purification-into-separate-form.md)

## Sources

- S. Ranise, C. Ringeissen, and C. G. Zarba, "Combining data structures with nonstably infinite theories using many-sorted logic", in *FroCoS 2005*, LNCS 3717, Springer, 2005, pp. 48–64, [doi:10.1007/11559306_3](https://doi.org/10.1007/11559306_3) (Proposition 12: original polite theory combination).
- D. Jovanović and C. Barrett, "Polite theories revisited", in *LPAR-17*, LNCS 6397, Springer, 2010, pp. 402–416, [doi:10.1007/978-3-642-16242-8_29](https://doi.org/10.1007/978-3-642-16242-8_29), author's copy [https://theory.stanford.edu/~barrett/pubs/JB10-LPAR.pdf](https://theory.stanford.edu/~barrett/pubs/JB10-LPAR.pdf) (Definition 3, Definition 6, Section 3 Proposition 2, and Theorems 1–3: per-sort arrangements, fresh witness variables, corrected strong polite combination, and preservation of politeness on $S_1 \cup (S_2 \setminus \Sigma_{1,S})$).
