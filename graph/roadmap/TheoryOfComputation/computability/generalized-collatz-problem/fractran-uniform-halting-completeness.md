# Uniform halting of Fractran programs is Π⁰₂-complete

Given a finite Fractran program $P$, deciding whether $P$ halts on **every positive integer** is $\Pi^0_2$-complete under computable many-one reductions. In terms of its partial step function $f_P$, the condition is that for every $n_0>0$ there exists $i\in\mathbb N$ such that $f_P^i(n_0)$ is undefined.

The hardness reduction sends a unary Turing machine $M$ to a Fractran program $P_M$ such that

$$
M\text{ halts from every configuration}
\quad\Longleftrightarrow\quad
P_M\text{ halts on every positive integer}.
$$

The construction assumes each transition changes state; when needed, the source replaces each state by two alternating copies. A nonhalting computation of $M$ gives a nonhalting computation on the code of its starting configuration. The converse must also cover numbers that are not configuration codes. Starting at an arbitrary positive integer, the first group of fractions removes pairs until at most one control prime, one state prime and one head prime remain, counted with multiplicity within each group. The proof then treats the move and copy fractions and the transitions that can start a new move. A simulation restricted to initialized inputs is not the reduction used here.

## Depends on

- [Fractran programs](fractran-programs.md)
- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Uniform halting of unary Turing machines is $\Pi^0_2$-complete](unary-uniform-halting-completeness.md)
- [The Fractran program of a unary Turing machine](fractran-program-of-a-unary-machine.md)
- [Fractran simulation of a Turing machine step and of halting](fractran-simulation-of-configurations.md)

## Sources

- J. Endrullis, C. Grabmayer and D. Hendriks, [“Complexity of Fractran and Productivity”](https://doi.org/10.1007/978-3-642-02959-2_28), *CADE-22*, LNCS 5663 (2009), 371–387. [Author version, arXiv:0903.4366v3](https://arxiv.org/pdf/0903.4366v3#page=5), Definition 2.1 and Theorem 2.2; Section 2 on uniform versus initialized halting, the paragraph before Definition 2.5, and the proof of Theorem 2.2 following Lemma 2.8.
