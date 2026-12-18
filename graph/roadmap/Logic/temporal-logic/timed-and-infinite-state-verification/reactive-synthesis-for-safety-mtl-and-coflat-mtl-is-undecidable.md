# Reactive synthesis for Safety-MTL and coFlat-MTL is undecidable

Reactive synthesis, implementable reactive synthesis, bounded-precision synthesis, and bounded-clocks synthesis are all undecidable over finite and infinite timed words, for both desired and undesired specifications, for the metric temporal logic fragments $\mathsf{Safety}\text{-}\mathrm{MTL}$ and $\mathsf{coFlat}\text{-}\mathrm{MTL}$.

**Theorem (Brihaye, Estiévenart, Geeraerts, Ho, Monmege and Sznajder).** For each fragment $\mathsf{L} \in \{\mathsf{Safety}\text{-}\mathrm{MTL}, \mathsf{coFlat}\text{-}\mathrm{MTL}\}$ of [metric temporal logic](metric-interval-temporal-logic-and-fragments.md), each polarity $s \in \{u, d\}$, and each $b \in \{\star, \omega\}$, the [reactive synthesis problems](reactive-synthesis-problems-for-timed-logics.md) $\mathrm{RS}^b_s(\mathsf{L})$, $\mathrm{IRS}^b_s(\mathsf{L})$, $\mathrm{BPrecRS}^b_s(\mathsf{L})$, and $\mathrm{BClockRS}^b_s(\mathsf{L})$ are undecidable.

## Depends on

- [Metric interval temporal logic and its fragments](metric-interval-temporal-logic-and-fragments.md)
- [Reactive synthesis problems for timed logics](reactive-synthesis-problems-for-timed-logics.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting for deterministic channel machines is undecidable](halting-for-deterministic-channel-machines-is-undecidable.md)

## Expansion

Appendix C (pp. 17-18) of arXiv:1606.07124v1 reduces deterministic channel machine halting using a one-clock plant $\mathcal{P}$ and base formulas $(\Psi_0, \Psi'_0)$, then rewrites subformulas over $\mathcal{L}(\mathcal{P})$ via two equivalences:

- Proposition 4 (p. 18), yielding formulas whose negations lie in $\mathsf{Safety}\text{-}\mathrm{MTL}$ (giving $\mathrm{BPrecRS}^b_u(\mathsf{Safety}\text{-}\mathrm{MTL})$ and $\mathrm{BClockRS}^b_u(\mathsf{Safety}\text{-}\mathrm{MTL})$ for $b \in \{\star, \omega\}$) and also in $\mathsf{coFlat}\text{-}\mathrm{MTL}$ (giving $\mathrm{BPrecRS}^\star_u(\mathsf{coFlat}\text{-}\mathrm{MTL})$ and $\mathrm{BClockRS}^\star_u(\mathsf{coFlat}\text{-}\mathrm{MTL})$);
- Proposition 5 (p. 18), yielding $\mathsf{coFlat}\text{-}\mathrm{MTL}$ formulas (giving $\mathrm{BPrecRS}^b_d(\mathsf{coFlat}\text{-}\mathrm{MTL})$ and $\mathrm{BClockRS}^b_d(\mathsf{coFlat}\text{-}\mathrm{MTL})$ for $b \in \{\star, \omega\}$).

The source states that the remaining cases follow from existing results [4, 5] (Appendix C, p. 17), where [4] (Bouyer, Bozzelli and Chevalier, CONCUR 2006 (not read; unverified)) covers desired $\mathsf{Safety}\text{-}\mathrm{MTL}$ specifications (Section 3, p. 8) and [5] (Bouyer, Markey, Ouaknine and Worrell, LICS 2007, Section 3.2, p. 5 of hal-01194604v1) states that infinite-word satisfiability of $\mathsf{coFlat}\text{-}\mathrm{MTL}$ is undecidable. The infinite-word problems ($b = \omega$) in the statement have no formal definition in the source (Section 2, footnote 5, p. 3, and p. 8), so an expansion first adds a settled definition of them that rules out Zeno strategies before splitting out the $b = \omega$ cases. A good expansion also splits out the Appendix C plant and Propositions 4 and 5 and adds planned pages for the external prerequisites covering desired $\mathsf{Safety}\text{-}\mathrm{MTL}$ synthesis and infinite-word $\mathsf{coFlat}\text{-}\mathrm{MTL}$ satisfiability.

## Sources

- T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, "Real-Time Synthesis is Hard!", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2016)*, Lecture Notes in Computer Science 9884, pp. 105-120, Springer, 2016, doi:10.1007/978-3-319-44878-7_7 (not read; unverified); read as the authors' copy [hal-01344684v1](https://hal.sorbonne-universite.fr/hal-01344684v1), dated 19 July 2016, and the authors' full version [arXiv:1606.07124v1](https://arxiv.org/abs/1606.07124v1), dated 22 June 2016, whose page numbers are used: Section 3, Theorem 3, p. 12, and Appendix C (Proof of Theorem 3), Propositions 4 and 5, pp. 17-18 of arXiv:1606.07124v1.
- P. Bouyer, N. Markey, J. Ouaknine and J. Worrell, "The Cost of Punctuality", in *22nd Annual IEEE Symposium on Logic in Computer Science (LICS 2007)*, pp. 109-120, IEEE, 2007, doi:10.1109/LICS.2007.49 (not read; unverified); read as the authors' copy [hal-01194604v1](https://hal.science/hal-01194604v1), dated 7 September 2015, whose page numbers are used: Section 3.2, p. 5 (undecidability of infinite-word satisfiability for coFlat-MTL).
- P. Bouyer, L. Bozzelli and F. Chevalier, "Controller Synthesis for MTL Specifications", in *CONCUR 2006*, Lecture Notes in Computer Science 4137, Springer, 2006, doi:10.1007/11817949_30 (not read; unverified; cited as reference [4] by Brihaye et al.).
