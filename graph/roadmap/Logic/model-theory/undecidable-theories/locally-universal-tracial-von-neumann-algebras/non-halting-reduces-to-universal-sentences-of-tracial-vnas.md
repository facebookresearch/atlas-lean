# Computable reduction from the non-halting problem to universal sentences of tracial von Neumann algebras

**Theorem (Arulseelan and Manzoor).** For every Turing machine description $M$, there is a restricted universal $\mathcal{L}_{\mathrm{Tr}}$-sentence $\sigma_M$, computable from the description of $M$, such that:

- if $M$ does not halt, then

$$\sup_{\mathcal{N}} \sigma_M^{\mathcal{N}} = 1;$$

- if $M$ halts, then

$$\sup_{\mathcal{N}} \sigma_M^{\mathcal{N}} \le \frac{1}{2}.$$

Here the supremum ranges over all tracial von Neumann algebras $(\mathcal{N}, \tau)$ (equivalently, all separable tracial von Neumann algebras). In particular, there is a computable reduction from the non-halting problem to approximating the supremum of restricted universal $\mathcal{L}_{\mathrm{Tr}}$-sentences over tracial von Neumann algebras.

## Remarks

The source's claims beyond the statement above. In Section 1 (p. 2) of arXiv:2508.21709v2, Arulseelan and Manzoor state this theorem conditionally on $\mathrm{MIP}^{\mathrm{co}} = \mathrm{coRE}$, and in Section 3 (Fact 3.2 and Theorem 3.5, pp. 4-6) they derive it from Lin's synchronous commuting-operator value gap theorem (STOC 2026 (not read; unverified); read as arXiv:2510.07162v1), Lemma 3.4, and Goldbring and Hart's uniform approximation by restricted universal sentences (Proposition 2.2 of arXiv:2006.05629v3).

## Depends on

- [Continuous logic of tracial von Neumann algebras](tracial-von-neumann-algebras-and-continuous-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Synchronous commuting-operator value gap problem is coRE-complete](synchronous-commuting-operator-value-gap-problem-is-core-complete.md)
- [Synchronous commuting-operator game value as a supremum over tracial von Neumann algebras](synchronous-commuting-operator-value-as-tracial-supremum.md)
- [Computable approximation of distance to a definable set by restricted formulas](computable-approximation-of-definable-set-distance.md)

## Sources

- J. Arulseelan and A. Manzoor, "The universal theory of locally universal tracial von Neumann algebras is not computable", *International Mathematics Research Notices* 2026(7), article rnag060, 2026, doi:10.1093/imrn/rnag060 (not read; unverified); read as arXiv:2508.21709v2, <https://arxiv.org/abs/2508.21709v2>: Section 1 (p. 2) and Section 3.2, Theorem 3.5 (p. 6).
- I. Goldbring and B. Hart, "The universal theory of the hyperfinite $\mathrm{II}_1$ factor is not computable", *Bulletin of Symbolic Logic* 30(2):181-198, 2024, doi:10.1017/bsl.2024.7 (not read; unverified); read as arXiv:2006.05629v3, <https://arxiv.org/abs/2006.05629v3>: Section 2, Proposition 2.2, p. 4.
