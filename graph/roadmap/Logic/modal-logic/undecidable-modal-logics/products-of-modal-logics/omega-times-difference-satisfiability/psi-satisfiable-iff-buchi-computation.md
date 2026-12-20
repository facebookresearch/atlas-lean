# A counter machine has a computation visiting a state infinitely often exactly when its formula ψ is satisfiable over products of ω with difference frames

For every [counter machine](counter-machines-given-by-labelled-transitions.md) $\mathcal M = (Q, q_{\mathsf{init}}, n, \Delta, H)$ and every state $\ell \in Q - H$, the [formula $\psi_{\mathcal M, \ell}$](buchi-formula-of-a-counter-machine.md) is $\{\langle\omega, <\rangle\} \times \mathcal C_{\mathrm{diff}}$-satisfiable, that is, true at some point of some model whose frame is the [product](../products-of-linear-orders-and-difference-frames.md) of $\langle\omega, <\rangle$ with a difference frame, if and only if $\mathcal M$ has a [reliable computation](reliable-computations-of-a-counter-machine.md) that visits $\ell$ infinitely often.

## Remarks

The thesis states, as its Theorem 8.14 (Section 8.3.2, p. 125), that whenever $\langle\omega, <\rangle$ belongs to a class $\mathcal C$ all of whose members are modally discrete strict linear orders, the logic of the products of members of $\mathcal C$ with frames for the logic of difference frames has a $\Pi^1_1$-hard decision problem, and proves it by showing that $\psi_{\mathcal M}$ is satisfiable over these products exactly when $\mathcal M$ has a computation visiting $\ell$ infinitely often (pp. 125–126). The page states this equivalence for $\mathcal C = \{\langle\omega, <\rangle\}$ and products with difference frames.

## Depends on

- [Counter machines given by labelled transitions](counter-machines-given-by-labelled-transitions.md)
- [Reliable computations of a counter machine](reliable-computations-of-a-counter-machine.md)
- [Products of linear orders and difference frames](../products-of-linear-orders-and-difference-frames.md)
- [The formula ψ of a counter machine and a state](buchi-formula-of-a-counter-machine.md)

## Proof depends on

- [The forward grid formula yields a staircase of immediate successors](forward-grid-staircase.md)
- [A model of the grid, counter and machine formulas yields a non-terminating computation](emulation-lemma-for-counter-machines.md)
- [A computation visiting a state infinitely often gives a model of ψ on ω × ω](buchi-computation-gives-a-model.md)

## Sources

- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 8.3.2, p. 124, modally discrete linear orders; p. 125, Theorem 8.14; pp. 125–126, its proof.
