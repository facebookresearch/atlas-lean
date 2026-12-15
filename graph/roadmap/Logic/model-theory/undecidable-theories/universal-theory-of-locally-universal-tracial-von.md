# Non-computability of the universal theory of locally universal tracial von Neumann algebras, assuming MIP^co = coRE

In continuous logic, if $\mathrm{MIP}^{\mathrm{co}}=\mathrm{coRE}$, then the universal theory of any tracial von Neumann algebra into whose ultrapower every separable tracial von Neumann algebra embeds is not computable; consequently no such algebra has a computable presentation.

**Setting.** Tracial von Neumann algebras are treated as metric structures in continuous first-order logic, in the language of tracial von Neumann algebras (operator-norm balls, the algebra operations, the adjoint and the trace). A sentence $\sigma$ takes a real value $\sigma^{\mathcal N}$ in each algebra $\mathcal N$; a *universal* sentence has the form $\sup_{\bar x}\varphi(\bar x)$ with $\varphi$ quantifier-free. The *universal theory* of $\mathcal N$ is the function $\sigma\mapsto\sigma^{\mathcal N}$ on universal sentences, and it is *computable* if there is an algorithm that, given a restricted universal sentence (a universal sentence built from atomic formulas using only continuous connectives from a computable dense set that includes truncated subtraction $a \mathbin{\dot-} b = \max(a - b, 0)$ and rational scalings; Section 2 of the source) and a precision (Definition 2.0.1), outputs a rational approximation of $\sigma^{\mathcal N}$ within that precision. A tracial von Neumann algebra $\mathcal S$ is *locally universal* if every separable tracial von Neumann algebra embeds in an ultrapower of $\mathcal S$. Such algebras exist (Farah, Hart and Sherman), and all of them have the same universal theory, with $\sigma^{\mathcal S}=\sup_{\mathcal N}\sigma^{\mathcal N}$ over all separable $\mathrm{II}_1$ factors $\mathcal N$.

**Theorem (Arulseelan and Manzoor).** If $\mathrm{MIP}^{\mathrm{co}}=\mathrm{coRE}$, then the universal theory of any locally universal tracial von Neumann algebra is not computable; consequently, no locally universal tracial von Neumann algebra admits a computable presentation.

By the Pavelka-style completeness theorem of continuous logic, $\sup_{\mathcal N}\sigma^{\mathcal N}$ is also the infimum of the rationals $r$ for which the theory of tracial von Neumann algebras proves $r\ge\sigma$, so, if $\mathrm{MIP}^{\mathrm{co}}=\mathrm{coRE}$, this value cannot be approximated by any algorithm. If [the Connes embedding conjecture fails](../../../QuantumInformation/quantum-foundations/tsirelson-problem-and-connes-embedding/negation-of-the-connes-embedding-conjecture.md), the hyperfinite $\mathrm{II}_1$ factor is not locally universal; the theorem concerns the algebras that are.

## Remarks

**The source's version.** Arulseelan and Manzoor, Section 1 (Introduction): "The Connes Embedding Problem (CEP), first posed as an offhand comment in [6], asked whether the hyperfinite tracial von Neumann algebra $\mathcal{R}$ is locally universal for tracial von Neumann algebras." (emphasis not reproduced).

Lin (STOC 2026) states in the abstract: "We show that the class MIPco, a complexity class defined similarly to MIP\*, except with provers sharing the commuting operator model of entanglement, is equal to the class coRE."

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Deciding whether the commuting-operator value of a nonlocal game is 1 or at most 1/2 is coRE-complete](../../../QuantumInformation/quantum-foundations/tsirelson-problem-and-connes-embedding/commuting-operator-value-gap-problem-is-core-complete.md)

## Sources

- J. Arulseelan and A. Manzoor, "The universal theory of locally universal tracial von Neumann algebras is not computable", *International Mathematics Research Notices* 2026(7), article rnag060, 2026, doi:[10.1093/imrn/rnag060](https://doi.org/10.1093/imrn/rnag060), read on the journal's page: the two theorems stated in Section 1 (Introduction) and its description of the Connes Embedding Problem; Section 2 and Definition 2.0.1 (computable theories); the definition of local universality in Section 4.1; and Theorems 4.2.1 and 4.2.2 with their proofs, and the remark after Theorem 4.2.1, in Section 4.2.
- J. Lin, "MIPᶜᵒ=coRE", *Proceedings of the 58th Annual ACM Symposium on Theory of Computing (STOC 2026)*, 314–322, <https://doi.org/10.1145/3798129.3800751>: abstract, as printed in the proceedings' table of contents, <https://acm-stoc.org/stoc2026/toc.html>.
