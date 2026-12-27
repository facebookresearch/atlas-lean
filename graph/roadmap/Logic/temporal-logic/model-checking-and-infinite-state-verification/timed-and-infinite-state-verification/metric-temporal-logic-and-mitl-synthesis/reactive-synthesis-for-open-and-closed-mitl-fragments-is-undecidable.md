# Reactive synthesis for open and closed unary MITL fragments is undecidable

Reactive synthesis, implementable reactive synthesis, bounded-precision synthesis, and bounded-clocks synthesis are all undecidable over finite and infinite timed words, for both desired and undesired specifications, already for the unary non-strict lower-bound fragments $\mathsf{Open}\text{-}\mathrm{MITL}^{\mathrm{ns}}[\lozenge_\infty]$ and $\mathsf{Closed}\text{-}\mathrm{MITL}^{\mathrm{ns}}[\lozenge_\infty]$.

**Theorem (Brihaye, Estiévenart, Geeraerts, Ho, Monmege and Sznajder).** For each fragment $\mathsf{L} \in \{\mathsf{Open}\text{-}\mathrm{MITL}^{\mathrm{ns}}[\lozenge_\infty], \mathsf{Closed}\text{-}\mathrm{MITL}^{\mathrm{ns}}[\lozenge_\infty]\}$ of [metric interval temporal logic](metric-interval-temporal-logic-and-fragments.md), each polarity $s \in \{u, d\}$, and each $b \in \{\star, \omega\}$, the [reactive synthesis problems](reactive-synthesis-problems-for-timed-logics.md) $\mathrm{RS}^b_s(\mathsf{L})$, $\mathrm{IRS}^b_s(\mathsf{L})$, $\mathrm{BPrecRS}^b_s(\mathsf{L})$, and $\mathrm{BClockRS}^b_s(\mathsf{L})$ are undecidable.

## Depends on

- [Metric interval temporal logic and its fragments](metric-interval-temporal-logic-and-fragments.md)
- [Reactive synthesis problems for timed logics](reactive-synthesis-problems-for-timed-logics.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting for deterministic channel machines is undecidable](halting-for-deterministic-channel-machines-is-undecidable.md)

## Expansion

Appendix C (p. 17) and Appendix D (pp. 19-20) of arXiv:1606.07124v1 outline a reduction from deterministic channel machine halting (with $s_0 \neq s_{\mathrm{halt}}$, an outgoing write from $s_0$, and $s_{\mathrm{halt}}$ the unique state without outgoing transitions) using a one-clock timed automaton $\mathcal{P}$ and two pairs of formulas:

- $(\Psi_2, \Psi'_2)$ for $\mathsf{Closed}\text{-}\mathrm{MITL}^{\mathrm{ns}}[\lozenge_\infty]$ as desired specification (Appendix D, Proposition 6, p. 19), rewriting the until and upper-bounded modalities into lower-bounded non-strict unary ones;
- $(\Psi_1, \Psi'_1)$ using a $d$-open channel encoding for $\mathsf{Open}\text{-}\mathrm{MITL}^{\mathrm{ns}}[\lozenge_\infty]$ as desired specification (Appendix D, Proposition 7, p. 20).

Several gaps must be settled from a corrected or additional source before expanding this node into ready pages. First, Proposition 6 as printed on p. 19 does not yield the claimed closed-fragment reduction, so that step needs a corrected source. Second, the Appendix C automaton $\mathcal{P}$ (p. 17) has only $x = 0$ exits from each $q_\delta$, so it does not satisfy the every-valuation enabledness condition for a plant on unreachable valuations with $x > 0$ (Section 2, footnote 6, p. 5); an expansion needs a sourced completion of $\mathcal{P}$ or a matching plant convention. Third, the infinite-word problems ($b = \omega$) in the statement have no formal definition in the source (Section 2, footnote 5, p. 3, and p. 8), so an expansion first adds a settled definition of them that rules out Zeno strategies before splitting out the $b = \omega$ cases. Fourth, the STS-restricted variants $\mathrm{IRS}^b_s$, $\mathrm{BPrecRS}^b_s$, and $\mathrm{BClockRS}^b_s$ use atomic $(X, m, K)$-granular clock constraints at general $m$, where Brihaye et al. (p. 5) print $[\![g]\!] = [\![g']\!]$ and Estiévenart (Section 7.1, pp. 282-283, Definition 7.4) fixes $m = 1$; an expansion needs a settling source for inclusion-based atomicity at general $m$ before formalizing those variants. Once those prerequisites are settled, a good expansion separates the plant construction and the closed and open encodings into individual pages and splits the desired/undesired and finite/infinite-word cases to an atomic granularity.

## Sources

- T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, "Real-Time Synthesis is Hard!", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2016)*, Lecture Notes in Computer Science 9884, pp. 105-120, Springer, 2016, doi:10.1007/978-3-319-44878-7_7 (not read; unverified); read as the authors' copy [hal-01344684v1](https://hal.sorbonne-universite.fr/hal-01344684v1), dated 19 July 2016, and the authors' full version [arXiv:1606.07124v1](https://arxiv.org/abs/1606.07124v1), dated 22 June 2016, whose page numbers are used: Section 3, Theorem 2, p. 12; Appendix C, p. 17; and Appendix D (Proof of Theorem 2), Propositions 6 and 7, pp. 19-20 of arXiv:1606.07124v1.
