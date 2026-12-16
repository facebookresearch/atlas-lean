# An infinite reliable run gives a model of the linear grid and run formulas on the δ-product of ⟨ω, <⟩ with any ω-fan

Let $M$ be a [counter machine](../delta-products-with-a-k-component/counter-machines-with-terminal-states.md), $\psi_M$ its [run formula for a linear component](linear-run-formula-of-a-counter-machine.md) and $\mathsf{lingrid}$ the [grid formula](linear-grid-formula.md). Let $\langle\omega, < \rangle$ be the frame of the natural numbers with their strict order, and call a frame $\langle\omega, R\rangle$ an $\omega$-fan when $\langle 0, n\rangle \in R$ for every $0 < n < \omega$, as on the page on [δ-products](../delta-products-of-modal-logics.md). Suppose that $M$ has an infinite [reliable run](../delta-products-with-a-k-component/reliable-runs-of-counter-machines.md). Then for every $\omega$-fan $\mathfrak F$ there are a model $\mathfrak N$ based on the δ-product $\langle\omega, < \rangle \times^\delta \mathfrak F$ and a point at which $\mathsf{lingrid} \wedge \psi_M$ is true in $\mathfrak N$.

## Remarks

The source's Lemma 4.4 asserts that $\mathsf{lingrid} \wedge \psi_M$ is true at a point of some model over $\langle\omega, <\rangle \times^\delta \mathfrak F$, for some frame $\mathfrak F$ that is countably infinite and one-step rooted (p. 479). Its proof first assumes that $\mathfrak F = \langle\omega, S\rangle$ with $\{\langle 0, n\rangle : 0 < n < \omega\} \subseteq S$ (p. 479) and ends by showing that $\mathsf{lingrid} \wedge \psi_M$ holds in its model $\mathfrak N_\infty$ at $\langle 0, 0\rangle$ (p. 480); the source then derives Theorem 4 from Proposition 3 and Lemmas 4.3 and 4.4 (p. 480). The source does not define one-step rooted frames; its introduction refers to infinite rooted frames in which every point is reachable from the root in at most one step (p. 457).

The page states the lemma for every $\omega$-fan $\mathfrak F$, where the source's statement asks only for one frame that is countably infinite and one-step rooted.

## Depends on

- [Counter machines with terminal states](../delta-products-with-a-k-component/counter-machines-with-terminal-states.md)
- [Reliable runs of a counter machine along an instruction sequence](../delta-products-with-a-k-component/reliable-runs-of-counter-machines.md)
- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The grid formula for δ-products with a linear component](linear-grid-formula.md)
- [The run formula of a counter machine for a linear component](linear-run-formula-of-a-counter-machine.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, *The decision problem of modal product logics with a diagonal, and faulty counter machines*, *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 1, p. 457, the rooted frames whose points all lie within one step of the root; Section 5, p. 468, the definition (5) of $k$-fans, and p. 472, the notation (15)–(17) used in the proof; Section 6, p. 479, Lemma 4.4, and pp. 479–480, its proof.
