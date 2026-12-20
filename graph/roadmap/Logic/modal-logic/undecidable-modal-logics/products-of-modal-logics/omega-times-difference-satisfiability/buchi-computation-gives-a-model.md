# A computation visiting a state infinitely often gives a model of ψ on ω × ω

Let $\mathcal M = (Q, q_{\mathsf{init}}, n, \Delta, H)$ be a [counter machine](counter-machines-given-by-labelled-transitions.md) and $\ell \in Q - H$. If $\mathcal M$ has a [reliable computation](reliable-computations-of-a-counter-machine.md) that visits $\ell$ infinitely often, then the [formula $\psi_{\mathcal M, \ell}$](buchi-formula-of-a-counter-machine.md) is true at the point $\langle 0, 0\rangle$ of some model whose frame is the [product](../products-of-linear-orders-and-difference-frames.md) $\langle\omega, <\rangle \times \langle\omega, \neq\rangle$ of the natural numbers with their order and the difference frame on the natural numbers.

## Remarks

The thesis proves this as the second half of the proof of its Theorem 8.14 (Section 8.3.2, p. 126), with the model it defines in the proof of its Theorem 8.8 (pp. 123–124), and concludes that the formula is true at $\langle 0, 0\rangle$ with the words that this is straightforward to check (p. 126).

## Depends on

- [Counter machines given by labelled transitions](counter-machines-given-by-labelled-transitions.md)
- [Reliable computations of a counter machine](reliable-computations-of-a-counter-machine.md)
- [Products of linear orders and difference frames](../products-of-linear-orders-and-difference-frames.md)
- [The formula ψ of a counter machine and a state](buchi-formula-of-a-counter-machine.md)

## Proof depends on

None.

## Sources

- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 8.3.1, pp. 123–124, the model in the proof of Theorem 8.8; Section 8.3.2, p. 126, the second half of the proof of Theorem 8.14.
