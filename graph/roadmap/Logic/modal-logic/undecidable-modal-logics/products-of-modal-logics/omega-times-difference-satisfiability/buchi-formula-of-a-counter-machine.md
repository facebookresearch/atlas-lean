# The formula ψ of a counter machine and a state

Let $\mathcal M = (Q, q_{\mathsf{init}}, n, \Delta, H)$ be a [counter machine](counter-machines-given-by-labelled-transitions.md) and $\ell \in Q$. With the [forward grid formula](forward-grid-formula.md) $\mathsf{grid}^{fw}$, the conjunction $\mathsf{counter}$ of the [counter formulas](counter-formulas.md) for the $n$ counters of $\mathcal M$, and the [formula $\varphi_{\mathcal M}$](emulation-formula-of-a-counter-machine.md) with its variables $S_q$ and formulas $\widehat S_q$, let

$$
\psi_{\mathcal M, \ell} := \mathsf{grid}^{fw} \wedge \mathsf{counter} \wedge \varphi_{\mathcal M} \wedge \Box_0^+\Diamond_0\Box_1^+(c \to \widehat S_\ell).
$$

## Remarks

The thesis writes the formula as $\psi_{\mathcal M}$, with $\Box^+_h\Diamond_h\Box^+_v$ for $\Box^+_0\Diamond_0\Box^+_1$, in the proof of its Theorem 8.14 (Section 8.3.2, p. 125).

## Depends on

- [Counter machines given by labelled transitions](counter-machines-given-by-labelled-transitions.md)
- [The forward grid formula](forward-grid-formula.md)
- [The counter formulas](counter-formulas.md)
- [The formula φ of a counter machine](emulation-formula-of-a-counter-machine.md)

## Proof depends on

None.

## Sources

- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 8.3.2, p. 125, the formula $\psi_{\mathcal M}$ in the proof of Theorem 8.14.
