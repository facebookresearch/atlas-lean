# Reactive synthesis for Safety-MTL and coFlat-MTL is undecidable

Reactive synthesis, implementable reactive synthesis, bounded-precision synthesis, and bounded-clocks synthesis are all undecidable over finite and infinite timed words, for both desired and undesired specifications, for the metric temporal logic fragments $\mathsf{Safety}\text{-}\mathrm{MTL}$ and $\mathsf{coFlat}\text{-}\mathrm{MTL}$.

**Theorem (Brihaye, Estiévenart, Geeraerts, Ho, Monmege and Sznajder).** For each fragment $\mathsf{L} \in \{\mathsf{Safety}\text{-}\mathrm{MTL}, \mathsf{coFlat}\text{-}\mathrm{MTL}\}$ of [metric temporal logic](metric-interval-temporal-logic-and-fragments.md), each polarity $s \in \{u, d\}$, and each $b \in \{\star, \omega\}$, the [reactive synthesis problems](reactive-synthesis-problems-for-timed-logics.md) $\mathrm{RS}^b_s(\mathsf{L})$, $\mathrm{IRS}^b_s(\mathsf{L})$, $\mathrm{BPrecRS}^b_s(\mathsf{L})$, and $\mathrm{BClockRS}^b_s(\mathsf{L})$ are undecidable.

## Depends on

- [Metric interval temporal logic and its fragments](metric-interval-temporal-logic-and-fragments.md)
- [Reactive synthesis problems for timed logics](reactive-synthesis-problems-for-timed-logics.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting for deterministic channel machines is undecidable](halting-for-deterministic-channel-machines-is-undecidable.md)

## Expansion

Appendix C (pp. 17-18) of arXiv:1606.07124v1 outlines a reduction from deterministic channel machine halting using a one-clock timed automaton $\mathcal{P}$ and base formulas $(\Psi_0, \Psi'_0)$, together with two rewriting propositions:

- Proposition 4 (p. 18), stated for words $\rho \in \mathcal{L}(\mathcal{P})$ ending in $\mathit{Check}^\rightarrow$, to rewrite subformulas toward negations of $\mathsf{Safety}\text{-}\mathrm{MTL}$ (and $\mathsf{coFlat}\text{-}\mathrm{MTL}$) formulas;
- Proposition 5 (p. 18), proposed to rewrite $\psi^\leftarrow$ and $\psi^\leftarrow[\mathit{Check}^\rightarrow / \mathit{Check}^\leftarrow]$ into $\mathsf{coFlat}\text{-}\mathrm{MTL}$ formulas over $\mathcal{L}(\mathcal{P})$.

Several gaps must be settled from corrected or additional sources before expanding this node into ready pages. First, Proposition 4 covers only words ending in $\mathit{Check}^\rightarrow$, and the equivalences printed in Proposition 5 (p. 18) fail on accepted words of $\mathcal{P}$, so the $\mathsf{coFlat}\text{-}\mathrm{MTL}$ rewrite step needs a corrected source. Second, the Appendix C automaton $\mathcal{P}$ (p. 17) has only $x = 0$ exits from each $q_\delta$, so it does not satisfy the every-valuation enabledness condition for a plant on unreachable valuations with $x > 0$ (Section 2, footnote 6, p. 5); an expansion needs a sourced completion of $\mathcal{P}$ or a matching plant convention. Third, the source states that the remaining cases follow from existing results [4, 5] (Appendix C, p. 17), where [4] (Bouyer, Bozzelli and Chevalier, CONCUR 2006 (not read; unverified)) covers desired $\mathsf{Safety}\text{-}\mathrm{MTL}$ specifications (Section 3, p. 8) and [5] (Bouyer, Markey, Ouaknine and Worrell, LICS 2007, Section 3.2, p. 5 of the Oxford authors' copy) states that infinite-word satisfiability of $\mathsf{coFlat}\text{-}\mathrm{MTL}$ is undecidable. Fourth, the infinite-word problems ($b = \omega$) in the statement have no formal definition in the source (Section 2, footnote 5, p. 3, and p. 8), so an expansion first adds a settled definition of them that rules out Zeno strategies before splitting out the $b = \omega$ cases. Fifth, the STS-restricted variants $\mathrm{IRS}^b_s$, $\mathrm{BPrecRS}^b_s$, and $\mathrm{BClockRS}^b_s$ use atomic $(X, m, K)$-granular clock constraints at general $m$, where Brihaye et al. (p. 5) print $[\![g]\!] = [\![g']\!]$ and Estiévenart (Section 7.1, pp. 282-283, Definition 7.4) fixes $m = 1$; an expansion needs a settling source for inclusion-based atomicity at general $m$ before formalizing those variants. Once those prerequisites are settled, a good expansion splits out the plant and corrected rewrites and adds planned pages for the external prerequisites covering desired $\mathsf{Safety}\text{-}\mathrm{MTL}$ synthesis and infinite-word $\mathsf{coFlat}\text{-}\mathrm{MTL}$ satisfiability.

## Sources

- T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, "Real-Time Synthesis is Hard!", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2016)*, Lecture Notes in Computer Science 9884, pp. 105-120, Springer, 2016, doi:10.1007/978-3-319-44878-7_7 (not read; unverified); read as the authors' copy [hal-01344684v1](https://hal.sorbonne-universite.fr/hal-01344684v1), dated 19 July 2016, and the authors' full version [arXiv:1606.07124v1](https://arxiv.org/abs/1606.07124v1), dated 22 June 2016, whose page numbers are used: Section 3, Theorem 3, p. 12, and Appendix C (Proof of Theorem 3), Propositions 4 and 5, pp. 17-18 of arXiv:1606.07124v1.
- P. Bouyer, N. Markey, J. Ouaknine and J. Worrell, "The Cost of Punctuality", in *22nd Annual IEEE Symposium on Logic in Computer Science (LICS 2007)*, pp. 109-120, IEEE, 2007, doi:10.1109/LICS.2007.49 (not read; unverified); read as the authors' copy hosted at Oxford ([cop.pdf](https://www.cs.ox.ac.uk/people/james.worrell/cop.pdf), 10 pages), whose page numbers are used: Section 3.2, p. 5 (undecidability of infinite-word satisfiability for coFlat-MTL).
- P. Bouyer, L. Bozzelli and F. Chevalier, "Controller Synthesis for MTL Specifications", in *CONCUR 2006*, Lecture Notes in Computer Science 4137, Springer, 2006, doi:10.1007/11817949_30 (not read; unverified; cited as reference [4] by Brihaye et al.).
