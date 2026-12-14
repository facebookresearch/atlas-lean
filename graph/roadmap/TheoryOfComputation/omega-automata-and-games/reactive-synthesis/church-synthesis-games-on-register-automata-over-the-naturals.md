# Church synthesis games on register automata over the naturals

Two players, Adam and Eve, alternately pick natural numbers, and the play is accepted or rejected by a deterministic register automaton that compares the numbers with the order of $\mathbb N$.

**Tests and automata.** Let $R$ be a finite set of *registers*. A *test* over $R$ is a maximal consistent conjunction of atoms $\ast \bowtie r$ with $r \in R$ and $\bowtie \in \{=, <, >\}$, where $\ast$ stands for the incoming datum; a register valuation $\nu : R \to \mathbb N$ and a datum $d \in \mathbb N$ satisfy a test if all its atoms hold when $\ast$ is replaced by $d$ and each register $r$ by $\nu(r)$. A *deterministic register automaton* over $(\mathbb N, \le)$ is a tuple $S = (Q, q_\iota, R, \delta, \alpha)$ where $Q = Q_A \uplus Q_E$ is a finite set of states split into Adam states and Eve states, $q_\iota \in Q_A$ is the initial state, $R$ is a finite set of registers, $\delta$ is a total deterministic transition function that maps a state of $Q_A$ (of $Q_E$) and a test to a set of registers to overwrite and a state of $Q_E$ (of $Q_A$), and $\alpha : Q \to \{1, \dots, c\}$ is a priority function.

**Runs and acceptance.** On an infinite sequence $d_0 d_1 \cdots$ of natural numbers, $S$ runs from the configuration $(q_\iota, \nu_0)$ with all registers $0$: at step $i$, in state $q_i$ with register valuation $\nu_i$, it takes the unique test $\mathit{tst}_i$ satisfied by $(\nu_i, d_i)$, looks up $\delta(q_i, \mathit{tst}_i) = (\mathit{asgn}_i, q_{i+1})$, and the next valuation $\nu_{i+1}$ stores $d_i$ in the registers of $\mathit{asgn}_i$ and leaves the others unchanged. The sequence is *accepted* if the largest priority visited infinitely often is even (the [even max-parity condition](../parity-condition-on-infinite-sequences/parity-even.md)); the language $L(S)$ is the set of accepted sequences.

**Church synthesis game.** The game $G_S$ has Adam, who provides inputs, and Eve, who provides outputs. A strategy of Eve is a map $\lambda_\exists : \mathbb N^+ \to \mathbb N$ and a strategy of Adam is a map $\lambda_\forall : \mathbb N^* \to \mathbb N$. Given them, the *outcome* is the infinite sequence $i_0 o_0 i_1 o_1 \cdots$ with $i_j = \lambda_\forall(o_0 \cdots o_{j-1})$ and $o_j = \lambda_\exists(i_0 \cdots i_j)$. Eve wins the play if the outcome is in $L(S)$, and *Eve wins the game* $G_S$ if she has a strategy $\lambda_\exists$ such that for every strategy $\lambda_\forall$ of Adam the outcome is won by Eve.

## Depends on

- [Even max-parity condition](../parity-condition-on-infinite-sequences/parity-even.md)

## Sources

- L. Exibard, E. Filiot and A. Khalimov, "Church synthesis on register automata over linearly ordered data domains", *Formal Methods in System Design* 61(2–3):290–337, 2022, doi:[10.1007/s10703-023-00435-w](https://doi.org/10.1007/s10703-023-00435-w); read as arXiv:2004.12141v7, whose numbering is used here: Section 2 (data domains, registers, tests, assignments, register automata, runs and acceptance) and Section 3 (Church synthesis games, strategies, outcomes and winning), with the data domain $(\mathbb N, \le)$. A conference version appeared in *38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021)*, Leibniz International Proceedings in Informatics 187.
