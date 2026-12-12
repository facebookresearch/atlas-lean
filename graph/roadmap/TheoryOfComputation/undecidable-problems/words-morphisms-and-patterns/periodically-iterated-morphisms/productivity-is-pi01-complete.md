# Productivity of PD0L systems is Π⁰₁-complete

Given a PD0L system $(\Gamma,H,s)$, the problem of deciding whether its generated word $H^\omega(s)$ is infinite is $\Pi^0_1$-complete under computable many-one reductions. The input ranges over all such finite systems; the morphisms may erase letters. Completeness means that productivity belongs to $\Pi^0_1$ and that every $\Pi^0_1$ predicate reduces to it.

For hardness, Endrullis and Hendriks translate a Fractran program into an erasing PD0L system that is productive exactly when the program fails to halt on $2$. For the upper bound, their productivity criterion requires a nonempty new suffix at each iteration of the finite morphism table.

## Depends on

- [Periodically iterated morphisms (PD0L systems)](periodically-iterated-morphisms-pd0l-systems.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Halting on input 2 for Fractran programs](fractran-halting-on-two.md)
- [Productivity of the erasing Fractran simulation](productivity-of-the-fractran-simulation.md)
- [Finite generation stabilizes](../exists-stable-iterate.md)

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), CSL-LICS 2014; [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), Remark 1.3 (productivity criterion), Proposition 2.3, Lemma 3.5 and Theorem 3.6.
