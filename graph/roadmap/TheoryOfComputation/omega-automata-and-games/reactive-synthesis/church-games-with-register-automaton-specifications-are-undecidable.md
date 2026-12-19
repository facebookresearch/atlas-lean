# Church games with register-automaton specifications over the naturals are undecidable

When both players of a Church synthesis game pick natural numbers and the specification is a deterministic register automaton that compares data with the order of $\mathbb N$, no algorithm decides whether the system player wins.

**Theorem (Exibard, Filiot and Khalimov).** There is no algorithm that decides, given a [deterministic register automaton](church-synthesis-games-on-register-automata-over-the-naturals.md) $S$ over $(\mathbb N, \le)$, whether Eve has a winning strategy in the Church synthesis game $G_S$.

## Remarks

The source's claims beyond the statement above.

- Definition 1: “A one-sided deterministic register automaton, or simply one-sided register automaton $S = (\Sigma, Q, q_\iota, R, \delta, \alpha)$ is a deterministic register automaton that additionally has a finite alphabet $\Sigma$ of Eve labels.”
- Theorem 2: “Let $S = (\Sigma, Q, q_\iota, R, \delta, \alpha)$ be a one-sided register automaton over $(\mathbb{N}, \le)$ or $(\mathbb{Q}, \le)$. 1. The problem of determining the winner of the Church synthesis game $G = (\mathcal{D}, \mathcal{D}, S)$ is decidable in time polynomial in $|Q|$ and exponential in $c$ and $|R|$. 2. $G_S$ is determined, i.e. either Eve or Adam has a winning strategy in $G_S$.”

## Depends on

- [Church synthesis games on register automata over the naturals](church-synthesis-games-on-register-automata-over-the-naturals.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- L. Exibard, E. Filiot and A. Khalimov, "Church synthesis on register automata over linearly ordered data domains", *Formal Methods in System Design* 61(2–3):290–337, 2022, doi:[10.1007/s10703-023-00435-w](https://doi.org/10.1007/s10703-023-00435-w); read as arXiv:2004.12141v7, whose numbering is used here: Theorem 1 with its proof idea and proof (Section 3.1), Definition 1, and Theorem 2. A conference version appeared in *38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021)*, Leibniz International Proceedings in Informatics 187.
