# An ultraproduct of the finite chain models satisfies a ∧ φ₀ for a suitable b

Formulas, constant-domain models and truth are as on the page [One-variable first-order modal logics Q¹K and Q¹S5](../one-variable-first-order-modal-logics-q1k-and.md). Let $a$, $p_1$, $p_2$ and $b$ be pairwise distinct predicate symbols, let $\varphi_0$ be the formula of the page [Chain formulas entailed by a ∧ φ₀ in Q¹S5](chain-formulas-entailed-by-a-and-phi-0-in-q1s5.md), and let $\mathfrak M_r$, $r > 0$, be the finite chain models of the page [Chain formulas in the finite chain models of Q¹S5](chain-formulas-in-finite-q1s5-chain-models.md).

Let $U$ be a non-principal ultrafilter on $\omega \setminus \{0\}$, that is, one with no finite member. Let $\mathfrak M = (W, R, D, I)$ be the ultraproduct of the models $\mathfrak M_r$ over $U$, as on the page [Łoś's theorem for one-variable formulas in constant-domain models](../los-theorem-for-constant-domain-models.md), and let $w_0 \in W$ and $d_0 \in D$ be the classes of the sequences that are constantly $0$.

Then the interpretation of $b$ in $\mathfrak M$ can be changed so that $a(x) \wedge \varphi_0$ is true at $(w_0, d_0)$: there is a constant-domain model $\mathfrak M' = (W, R, D, I')$ with $p^{I'(w)} = p^{I(w)}$ for every $w \in W$ and every predicate symbol $p \ne b$ such that $\mathfrak M', w_0, d_0 \models a(x) \wedge \varphi_0$.

## Depends on

- [One-variable first-order modal logics Q¹K and Q¹S5](../one-variable-first-order-modal-logics-q1k-and.md)
- [Chain formulas entailed by a ∧ φ₀ in Q¹S5](chain-formulas-entailed-by-a-and-phi-0-in-q1s5.md), for the formula $\varphi_0$
- [Chain formulas in the finite chain models of Q¹S5](chain-formulas-in-finite-q1s5-chain-models.md), for the models $\mathfrak M_r$
- [Łoś's theorem for one-variable formulas in constant-domain models](../los-theorem-for-constant-domain-models.md), for ultraproducts of constant-domain models
- [Ultrafilters](../../../../Order/filters/filter-bases/ultrafilters/ultrafilters.md)

## Proof depends on

None.

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, "Deciding the existence of interpolants and definitions in first-order modal logic", *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; read as [arXiv:2303.04598v4](https://arxiv.org/abs/2303.04598v4), the version the journal published, which carries its header and page numbers 6:1–6:51: Section 5, p. 6:28 (Example 5.4 and its proof).
