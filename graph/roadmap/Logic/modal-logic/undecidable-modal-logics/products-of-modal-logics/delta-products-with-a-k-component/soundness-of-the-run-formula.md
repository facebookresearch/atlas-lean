# An infinite reliable run gives a model of the grid and run formulas on the δ-product of the spy-point successor frame with any ω-fan

Let $M$ be a [counter machine](counter-machines-with-terminal-states.md), $\varphi_M$ its [run formula](run-formula-of-a-counter-machine.md) and $\mathsf{grid}$ the [grid formula](delta-product-grid-formula.md). Let $\mathfrak H_\omega = \langle \omega + 1, S_\omega\rangle$, where $S_\omega = \{\langle\omega, n\rangle : n < \omega\} \cup \{\langle n-1, n\rangle : 0 < n < \omega\}$, be the successor frame on $\omega$ with the added spy point $\omega$, and call a frame $\langle\omega, R\rangle$ an $\omega$-fan when $\langle 0, n\rangle \in R$ for every $0 < n < \omega$, as on the page on [δ-products](../delta-products-of-modal-logics.md). If $M$ has an infinite [reliable run](reliable-runs-of-counter-machines.md), then for every $\omega$-fan $\mathfrak F$ there are a model $\mathfrak M$ based on the δ-product $\mathfrak H_\omega \times^\delta \mathfrak F$ and a point at which $\mathsf{grid} \wedge \varphi_M$ is true in $\mathfrak M$.

## Remarks

The source states: "**Lemma 2.4.** (soundness) If $M$ has an infinite reliable run, then $\mathsf{grid} \wedge \varphi_M$ is satisfiable in a model over $\mathfrak H_\omega \times^\delta \mathfrak F$ for some $\omega$-fan $\mathfrak F$." (p. 471). Its proof begins "We define a model $\mathfrak M_\infty = \langle \mathfrak H_\omega \times^\delta \mathfrak F, \mu\rangle$ as follows." (p. 471) and ends "Using this and (14), it is easy to check that $\mathfrak M_\infty, \langle\omega, 0\rangle \models \mathsf{grid} \wedge \varphi_M$." (p. 472); the source then concludes "Now Theorem 2 follows from Proposition 3, Lemmas 2.3 and 2.4." (p. 472).

The page states the lemma for every $\omega$-fan $\mathfrak F$, where the source's statement reads "for some $\omega$-fan $\mathfrak F$".

## Depends on

- [Counter machines with terminal states](counter-machines-with-terminal-states.md)
- [Reliable runs of a counter machine along an instruction sequence](reliable-runs-of-counter-machines.md)
- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The grid formula for δ-products with a K component](delta-product-grid-formula.md)
- [The run formula of a counter machine](run-formula-of-a-counter-machine.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 5, p. 468, the definition (5) of $k$-fans; p. 471, the frames $\mathfrak H_k$ (formula (13)) and Lemma 2.4; pp. 471–472, its proof.
