# Church games with register-automaton specifications over the naturals are undecidable

When both players of a Church synthesis game pick natural numbers and the specification is a deterministic register automaton that compares data with the order of $\mathbb N$, no algorithm decides whether the system player wins.

**Theorem (Exibard, Filiot and Khalimov).** A *test* over a finite set $R$ of registers is a maximal consistent conjunction of atoms $\ast \bowtie r$ with $r \in R$ and $\bowtie \in \{=, <, >\}$, where $\ast$ stands for the incoming datum. A *deterministic register automaton* over $(\mathbb N, \le)$ is a tuple $S = (Q, q_\iota, R, \delta, \alpha)$ where $Q = Q_A \uplus Q_E$ is a finite set of states split into Adam and Eve states, $q_\iota \in Q_A$ is initial, $\delta$ is a total deterministic transition function mapping a state of $Q_A$ (of $Q_E$) and a test to a set of registers to overwrite and a state of $Q_E$ (of $Q_A$), and $\alpha : Q \to \{1, \dots, c\}$ is a priority function. On an infinite sequence $d_0 d_1 \cdots$ of natural numbers it runs from the state $q_\iota$ with all registers $0$: at each step it takes the unique test satisfied by the current datum and register contents, stores the datum in the registers named by $\delta$ and moves to the next state; the sequence is accepted if the largest priority visited infinitely often is even. In the *Church synthesis game* with specification $S$, Adam and Eve alternately choose natural numbers $i_0, o_0, i_1, o_1, \ldots$, Adam first, each seeing all previous choices; Eve wins the play if $i_0 o_0 i_1 o_1 \cdots$ is accepted by $S$. There is no algorithm that decides, given $S$, whether Eve has a winning strategy.

## Remarks

The source's claims beyond the statement above.

- Definition 1: “A one-sided deterministic register automaton, or simply one-sided register automaton $S = (\Sigma, Q, q_\iota, R, \delta, \alpha)$ is a deterministic register automaton that additionally has a finite alphabet $\Sigma$ of Eve labels.”
- Theorem 2: “Let $S = (\Sigma, Q, q_\iota, R, \delta, \alpha)$ be a one-sided register automaton over $(\mathbb{N}, \le)$ or $(\mathbb{Q}, \le)$. 1. The problem of determining the winner of the Church synthesis game $G = (\mathcal{D}, \mathcal{D}, S)$ is decidable in time polynomial in $|Q|$ and exponential in $c$ and $|R|$. 2. $G_S$ is determined, i.e. either Eve or Adam has a winning strategy in $G_S$.”

## Depends on

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Even max-parity condition](../parity-condition-on-infinite-sequences/parity-even.md)

## Proof depends on

- [Two-counter machines are universal](../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- L. Exibard, E. Filiot and A. Khalimov, "Church synthesis on register automata over linearly ordered data domains", *Formal Methods in System Design* 61(2–3):290–337, 2022, doi:[10.1007/s10703-023-00435-w](https://doi.org/10.1007/s10703-023-00435-w); read as arXiv:2004.12141v7, whose numbering is used here: Section 2 (tests and deterministic register automata), Section 3 (Church synthesis games), Theorem 1 with its proof idea and proof, Definition 1, and Theorems 2, 9 and 18. A conference version appeared in *38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021)*, Leibniz International Proceedings in Informatics 187.
