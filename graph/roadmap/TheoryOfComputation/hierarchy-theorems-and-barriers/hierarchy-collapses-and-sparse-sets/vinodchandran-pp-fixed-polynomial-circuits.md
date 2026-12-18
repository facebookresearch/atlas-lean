# Vinodchandran: PP lacks fixed-polynomial-size circuits

Vinodchandran proved that for every fixed exponent k, the class PP contains a language without circuits of size n to the k.

**Theorem (Vinodchandran, 2005).** For every integer $k \ge 1$ there is a language $L_k \in \mathrm{PP}$ such that $L_k \notin \mathrm{SIZE}(n^k)$, that is, no family of Boolean circuits of size $O(n^k)$ decides $L_k$.

## Expansion

Case $\mathrm{PP} \subseteq \mathrm{P/poly}$: then every $\#\mathrm{P}$ function has polynomial-size circuits (its bits are computed by binary search with a $\mathrm{PP}$ oracle, and each $\mathrm{PP}$ query has polynomial-size circuits), so $\mathrm{P}^{\mathrm{PP}} = \mathrm{P}^{\#\mathrm{P}} \subseteq \mathrm{P/poly}$. The Lund–Fortnow–Karloff–Nisan interactive proof for the permanent has an honest prover computable in $\mathrm{P}^{\#\mathrm{P}}$; Merlin sends a polynomial-size circuit for that prover and Arthur simulates the protocol, so $\mathrm{P}^{\#\mathrm{P}} \subseteq \mathrm{MA} \subseteq \mathrm{PP}$. By Toda's theorem $\Sigma_2^p \subseteq \mathrm{PH} \subseteq \mathrm{P}^{\mathrm{PP}} \subseteq \mathrm{PP}$, and Kannan's language $L_k \in \Sigma_2^p \cap \Pi_2^p$ outside $\mathrm{SIZE}(O(n^k))$ lies in $\mathrm{PP}$. Case $\mathrm{PP} \not\subseteq \mathrm{P/poly}$: some language in $\mathrm{PP}$ has no polynomial-size circuits, in particular none of size $O(n^k)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Kannan's theorem: $\Sigma_2^p \not\subseteq \mathrm{SIZE}(n^k)$.
- Toda's theorem and the interactive proof for the permanent with a $\mathrm{PP}$-computable prover.

## Depends on

- [Probabilistic polynomial time with unbounded error](../../complexity-classes/time-and-space-complexity-classes/pp.md)

## Proof depends on

- [Probabilistic polynomial time with unbounded error](../../complexity-classes/time-and-space-complexity-classes/pp.md)
- [Kannan's theorem: Σ₂ᵖ ∩ Π₂ᵖ lacks fixed-polynomial-size circuits](kannan-sigma2-not-in-fixed-polynomial-size.md)
- [Toda's theorem: PH is contained in $\mathsf{P}^{\#\mathsf{P}}$](../../counting-complexity/toda.md)

## Sources

- N. V. Vinodchandran, "A note on the circuit complexity of PP", Theoretical Computer Science 347(1–2) (2005), 415–418, [doi:10.1016/j.tcs.2005.07.032](https://doi.org/10.1016/j.tcs.2005.07.032) (main theorem, stated in the abstract and Section 1).
