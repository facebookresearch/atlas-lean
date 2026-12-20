# Halting for deterministic channel machines is undecidable

No algorithm decides, given a deterministic channel machine, whether its computation from the initial state with an empty FIFO channel reaches the halting state.

**Theorem.** The halting problem for [deterministic channel machines](deterministic-channel-machines.md) is undecidable: there is no algorithm that, given a deterministic channel machine $\mathcal{S} = \langle S, s_0, s_{\mathrm{halt}}, M, \Delta \rangle$, decides whether its transition graph $G(\mathcal{S})$ contains a finite path from $(s_0, \varepsilon)$ to $(s_{\mathrm{halt}}, x)$ for some $x \in M^\star$.

## Depends on

- [Deterministic channel machines](deterministic-channel-machines.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, "Real-Time Synthesis is Hard!", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2016)*, Lecture Notes in Computer Science 9884, pp. 105-120, Springer, 2016, doi:10.1007/978-3-319-44878-7_7 (not read; unverified); read as the authors' copy [hal-01344684v1](https://hal.sorbonne-universite.fr/hal-01344684v1), dated 19 July 2016, and the authors' full version [arXiv:1606.07124v1](https://arxiv.org/abs/1606.07124v1), dated 22 June 2016, whose page numbers are used: Section 3, Proposition 1, p. 9 (which cites Brand and Zafiropulo, 1983, as reference [6]).
- D. Brand and P. Zafiropulo, "On Communicating Finite-State Machines", *Journal of the ACM* 30(2):323-342, 1983, doi:10.1145/322374.322380 (not read; unverified).
- H.-M. Ho, R. Zhou and T. M. Jones, "On Verifying Timed Hyperproperties", in *26th International Symposium on Temporal Representation and Reasoning (TIME 2019)*, LIPIcs 147, article 20, pp. 20:1-20:18, 2019, doi:[10.4230/LIPIcs.TIME.2019.20](https://doi.org/10.4230/LIPIcs.TIME.2019.20): Section 4, p. 20:11 (stating undecidability of the DCM halting problem).
