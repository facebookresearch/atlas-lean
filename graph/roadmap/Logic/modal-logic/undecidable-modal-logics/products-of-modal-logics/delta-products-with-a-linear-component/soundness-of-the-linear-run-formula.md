# An infinite reliable run gives a model of the linear grid and run formulas on the δ-product of ⟨ω, <⟩ with any ω-fan

Let $M$ be a [counter machine](../delta-products-with-a-k-component/counter-machines-with-terminal-states.md), $\psi_M$ its [run formula for a linear component](linear-run-formula-of-a-counter-machine.md) and $\mathsf{lingrid}$ the [grid formula](linear-grid-formula.md). Let $\langle\omega, < \rangle$ be the frame of the natural numbers with their strict order, and call a frame $\langle\omega, R\rangle$ an $\omega$-fan when $\langle 0, n\rangle \in R$ for every $0 < n < \omega$, as on the page on [δ-products](../delta-products-of-modal-logics.md). If $M$ has an infinite [reliable run](../delta-products-with-a-k-component/reliable-runs-of-counter-machines.md), then for every $\omega$-fan $\mathfrak F$ there are a model $\mathfrak N$ based on the δ-product $\langle\omega, < \rangle \times^\delta \mathfrak F$ and a point at which $\mathsf{lingrid} \wedge \psi_M$ is true in $\mathfrak N$.

## Remarks

The source states: "**Lemma 4.4.** (soundness) If $M$ has an infinite reliable run, then $\mathsf{lingrid} \wedge \psi_M$ is satisfiable in a model over $\langle\omega, <\rangle \times^\delta \mathfrak F$ for some countably infinite one-step rooted frame $\mathfrak F$." (p. 479). Its proof begins "We may assume that $\mathfrak F = \langle\omega, S\rangle$ and $\{\langle 0, n\rangle : 0 < n < \omega\} \subseteq S$." (p. 479) and ends "and so $\mathfrak N_\infty, \langle 0, 0\rangle \models \mathsf{lingrid} \wedge \psi_M$." (p. 480); the source then concludes "Now Theorem 4 follows from Proposition 3, Lemmas 4.3 and 4.4." (p. 480). The source does not define one-step rooted frames; its introduction speaks of "an infinite rooted frame where each point can be accessed by at most one step from the root" (p. 457).

The page states the lemma for every $\omega$-fan $\mathfrak F$, where the source's statement reads "for some countably infinite one-step rooted frame $\mathfrak F$".

## Depends on

- [Counter machines with terminal states](../delta-products-with-a-k-component/counter-machines-with-terminal-states.md)
- [Reliable runs of a counter machine along an instruction sequence](../delta-products-with-a-k-component/reliable-runs-of-counter-machines.md)
- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The grid formula for δ-products with a linear component](linear-grid-formula.md)
- [The run formula of a counter machine for a linear component](linear-run-formula-of-a-counter-machine.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 1, p. 457, the frames in which each point is at most one step from the root; Section 5, p. 468, the definition (5) of $k$-fans, and p. 472, the notation (15)–(17) used in the proof; Section 6, p. 479, Lemma 4.4, and pp. 479–480, its proof.
