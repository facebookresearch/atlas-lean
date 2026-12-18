# Reactive synthesis for MITL over finite words is undecidable

Synthesizing a controller for a time-deterministic timed plant so that every nonempty finite behavior accepted by the plant satisfies a metric interval temporal logic specification is undecidable.

**Theorem (Brihaye, Estiévenart, Geeraerts, Ho, Monmege and Sznajder).** The problem [$\mathrm{RS}^\star_d(\mathrm{MITL})$](reactive-synthesis-problems-for-timed-logics.md) is undecidable: there is no algorithm that, given a partitioned finite alphabet $\Sigma = \Sigma_C \uplus \Sigma_E$, an [$\mathrm{MITL}$ formula](metric-interval-temporal-logic-and-fragments.md) $\varphi$ over $\Sigma$, and a plant $\mathcal{P}$ over $\Sigma$, decides whether there exists a controller strategy $f$ such that $T\Sigma^\star_{f, \mathcal{P}} \cap \mathcal{L}(\mathcal{P}) \subseteq \mathcal{L}(\varphi) \cup \{\varepsilon\}$.

## Remarks

The source's claims beyond the statement above.

- The reduction uses the trivial plant accepting $T\Sigma^\star$, so finite-word realizability without a plant restriction is already undecidable (Section 3, footnote 9, p. 11).
- If the channel machine halts, the channel holds at most some finite bound $N$ of messages during the computation, so the controller's winning strategy can be implemented with precision $(m, K) = (1, 1)$ and $N$ clocks, or with a single clock and precision written as $(1/N, 1)$ in the source; hence $\mathrm{BPrecRS}^\star_d(\mathrm{MITL})$ and $\mathrm{BClockRS}^\star_d(\mathrm{MITL})$ (and therefore $\mathrm{IRS}^\star_d(\mathrm{MITL})$) are also undecidable (Section 3, pp. 8 and 12).
- Rewriting the component formulas into $\mathsf{Safety}\text{-}\mathrm{MTL}[\mathsf{U}_{0,\infty}]$ shows that $\mathrm{RS}^\omega_d$ is undecidable for implications $\Phi \implies \Psi$ where $\Phi$ and $\Psi$ are conjunctions of $\mathsf{Safety}\text{-}\mathrm{MTL}[\mathsf{U}_{0,\infty}]$ formulas (Section 3, Remark 1, p. 11, and Appendix B, p. 17 of arXiv:1606.07124v1).
- Related undecidability results of the same paper cover [open and closed unary MITL fragments](reactive-synthesis-for-open-and-closed-mitl-fragments-is-undecidable.md) (Section 3, Theorem 2, p. 12) and [Safety-MTL and coFlat-MTL](reactive-synthesis-for-safety-mtl-and-coflat-mtl-is-undecidable.md) (Section 3, Theorem 3, p. 12).
- The source recalls prior undecidability of reactive synthesis over finite and infinite words for timed-automaton specifications, citing D'Souza and Madhusudan, STACS 2002 (not read; unverified), and for $\mathrm{MTL}$ specifications, citing Bouyer, Bozzelli and Chevalier, CONCUR 2006 (not read; unverified), and over infinite words for $\mathrm{MITL}$ specifications, citing Doyen, Geeraerts, Raskin and Reichert, FORMATS 2009 (not read; unverified) (Section 1, p. 2, and Section 3, p. 12).
- When the granularity $\mu = (X, m, K)$ of the controller is fixed, the source presents an on-the-fly $3\text{-}\mathrm{EXPTIME}$ decision procedure for $\mathrm{BResRS}^\star_d(\mathrm{MITL})$ based on one-clock alternating timed automata under the interval semantics (Section 4, pp. 12-14, and Appendix E, Lemma 1 and Proposition 8, pp. 20-23 of arXiv:1606.07124v1).

## Depends on

- [Metric interval temporal logic and its fragments](metric-interval-temporal-logic-and-fragments.md)
- [Reactive synthesis problems for timed logics](reactive-synthesis-problems-for-timed-logics.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting for deterministic channel machines is undecidable](halting-for-deterministic-channel-machines-is-undecidable.md)
- [Channel-machine halting reduces to finite-word MITL realizability](channel-machine-halting-reduces-to-mitl-realizability.md)

## Sources

- T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, "Real-Time Synthesis is Hard!", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2016)*, Lecture Notes in Computer Science 9884, pp. 105-120, Springer, 2016, doi:10.1007/978-3-319-44878-7_7 (not read; unverified); read as the authors' copy [hal-01344684v1](https://hal.sorbonne-universite.fr/hal-01344684v1), dated 19 July 2016, and the authors' full version [arXiv:1606.07124v1](https://arxiv.org/abs/1606.07124v1), dated 22 June 2016, whose page numbers are used: Section 3, Theorem 1 and footnote 9, p. 11; Remarks from Section 1 (p. 2), Section 3 (Remark 1, pp. 11-12), Section 4 (pp. 12-14), Appendix B (p. 17), and Appendix E (Lemma 1 and Proposition 8, pp. 20-23).
