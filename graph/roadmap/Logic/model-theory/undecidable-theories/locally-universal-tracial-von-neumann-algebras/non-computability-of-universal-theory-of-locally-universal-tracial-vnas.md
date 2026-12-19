# Universal theory of a locally universal tracial von Neumann algebra is not computable

**Theorem (Arulseelan and Manzoor).** Let $\mathcal{S}$ be any locally universal tracial von Neumann algebra (separable or not). The universal theory $\mathrm{Th}_\forall(\mathcal{S})$ in the continuous first-order language $\mathcal{L}_{\mathrm{Tr}}$ is not computable: there is no algorithm that, given a restricted universal $\mathcal{L}_{\mathrm{Tr}}$-sentence $\sigma$ and a rational number $\delta > 0$, outputs rational numbers $a < b$ with $b - a < \delta$ and $\sigma^{\mathcal{S}} \in (a, b)$.

Furthermore, by Pavelka-style completeness for continuous first-order logic and the equality $\sigma^{\mathcal{S}} = \sup_{\mathcal{N}} \sigma^{\mathcal{N}}$ over all tracial von Neumann algebras (equivalently, all $\mathrm{II}_1$ factors), for every nonnegative restricted universal $\mathcal{L}_{\mathrm{Tr}}$-sentence $\sigma$, the common value

$$\sigma^{\mathcal{S}} = \sup_{\mathcal{N}} \sigma^{\mathcal{N}} = \inf\{r \in \mathbb{Q}^{>0} : T_{\mathrm{Tr}} \vdash \sigma \mathbin{\dot-} r\} = \inf\{r \in \mathbb{Q}^{>0} : T_{\mathrm{II}_1} \vdash \sigma \mathbin{\dot-} r\}$$

cannot be approximated within arbitrary rational precision by any algorithm uniformly in $\sigma$.

## Remarks

The source's claims beyond the statement above. Arulseelan and Manzoor (arXiv:2508.21709v2, Section 1, pp. 1-2, and Section 4.2, Theorem 4.2, p. 7) prove this from Lin's synchronous commuting-operator value theorem $\mathrm{MIP}^{\mathrm{co}} = \mathrm{coRE}$ (STOC 2026 (not read; unverified); read as arXiv:2510.07162v1). In the Pavelka-style completeness display after Theorem 4.2 (p. 7 of arXiv:2508.21709v2), the source writes $r \mathbin{\dot-} \sigma$ while explaining in words that $r$ is the smallest rational for which the theory proves $r \ge \sigma$; in continuous logic with $0$ representing truth, the inequality $\sigma \le r$ is expressed by $\sigma \mathbin{\dot-} r = 0$ (Ben Yaacov and Pedersen, Corollary 9.8, p. 24; Goldbring and Hart, Fact 2.5, p. 5).

If [the Connes embedding conjecture fails](../../../../QuantumInformation/quantum-foundations/tsirelson-problem-and-connes-embedding/negation-of-the-connes-embedding-conjecture.md), the hyperfinite $\mathrm{II}_1$ factor $\mathcal{R}$ is not locally universal; Goldbring and Hart (Corollary 3.9, p. 8 of arXiv:2006.05629v3) proved the parallel non-computability of $\mathrm{Th}_\forall(\mathcal{R})$ from $\mathrm{MIP}^* = \mathrm{RE}$, whereas this theorem concerns the tracial von Neumann algebras that are locally universal.

## Depends on

- [Continuous logic of tracial von Neumann algebras](tracial-von-neumann-algebras-and-continuous-logic.md)
- [Computable universal theory, upper computable enumerability, and computable presentations](computable-universal-theory-and-presentations.md)
- [Locally universal tracial von Neumann algebra](locally-universal-tracial-von-neumann-algebra.md)

## Proof depends on

- [Computable reduction from the non-halting problem to universal sentences of tracial von Neumann algebras](non-halting-reduces-to-universal-sentences-of-tracial-vnas.md)
- [Existence and universal theory of locally universal tracial von Neumann algebras](existence-and-universal-theory-of-locally-universal-tracial-vnas.md)
- [Pavelka-style completeness for continuous first-order logic](pavelka-completeness-for-continuous-logic.md)
- [Recursive axiomatizability of tracial von Neumann algebras and II₁ factors](recursive-axiomatizability-of-tracial-von-neumann-algebras.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- J. Arulseelan and A. Manzoor, "The universal theory of locally universal tracial von Neumann algebras is not computable", *International Mathematics Research Notices* 2026(7), article rnag060, 2026, doi:10.1093/imrn/rnag060 (not read; unverified); read as arXiv:2508.21709v2, <https://arxiv.org/abs/2508.21709v2>: Section 1 (pp. 1-2) and Section 4.2, Theorem 4.2 and following discussion (pp. 7-8).
- I. Ben Yaacov and A. P. Pedersen, "A proof of completeness for continuous first-order logic", *Journal of Symbolic Logic* 75(1):168-190, 2010, doi:10.2178/jsl/1264433914 (not read; unverified); read as arXiv:0903.4051v1, <https://arxiv.org/abs/0903.4051v1>: Section 9, Corollary 9.8, p. 24.
- I. Goldbring and B. Hart, "The universal theory of the hyperfinite $\mathrm{II}_1$ factor is not computable", *Bulletin of Symbolic Logic* 30(2):181-198, 2024, doi:10.1017/bsl.2024.7 (not read; unverified); read as arXiv:2006.05629v3, <https://arxiv.org/abs/2006.05629v3>: Section 2, Fact 2.5 (p. 5), and Section 3, Corollary 3.9 (p. 8).
