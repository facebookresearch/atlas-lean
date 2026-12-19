# Lossy and insertion-error counter formulas for a linear component

Let $M$ be a [counter machine](../delta-products-with-a-k-component/counter-machines-with-terminal-states.md) with counters $c_0, \dots, c_{N-1}$, and take the variables $\mathsf{In}^\circ_i$, $\mathsf{Out}^\circ_i$, $\mathsf{In}^\bullet_i$ and $\mathsf{Out}^\bullet_i$, for $i < N$, of the page on the [persistence formula](persistence-formula-of-a-counter-machine.md). With the abbreviations of the page on the [grid formula](linear-grid-formula.md), define, in the formulas of [δ-products](../delta-products-of-modal-logics.md), for each $i < N$,

$$
\begin{aligned}
\mathsf{lin\_fix}^\circ_i &:= \Box^+_v(\Box_h\mathsf{In}^\circ_i \to \mathsf{In}^\circ_i),\\
\mathsf{lin\_inc}^\circ_i &:= \Box^+_v\bigl(\Box_h\mathsf{In}^\circ_i \to (\mathsf{In}^\circ_i \vee \delta)\bigr),\\
\mathsf{lin\_dec}^\circ_i &:= \Box^+_v(\Box_h\mathsf{In}^\circ_i \to \mathsf{In}^\circ_i) \wedge \Diamond^+_v(\mathsf{In}^\circ_i \wedge \neg\mathsf{Out}^\circ_i \wedge \Box_h\mathsf{Out}^\circ_i),
\end{aligned}
$$

for the lossy run, and

$$
\begin{aligned}
\mathsf{lin\_fix}^\bullet_i &:= \Box^+_v(\Box_h\mathsf{Out}^\bullet_i \to \mathsf{Out}^\bullet_i),\\
\mathsf{lin\_inc}^\bullet_i &:= \Box^+_v(\Box_h\mathsf{Out}^\bullet_i \to \mathsf{Out}^\bullet_i) \wedge \Diamond^+_v(\neg\mathsf{In}^\bullet_i \wedge \neg\mathsf{Out}^\bullet_i \wedge \Box_h\mathsf{In}^\bullet_i),\\
\mathsf{lin\_dec}^\bullet_i &:= \Box^+_v\bigl(\Box_h\mathsf{Out}^\bullet_i \to (\mathsf{Out}^\bullet_i \vee \delta)\bigr),
\end{aligned}
$$

for the insertion-error run.

## Remarks

The source's claims beyond the statement above. The source presents the first three formulas as governing how counter $c_i$ may change in the lossy run, and the other three as governing how it may change in the insertion-error run (p. 476).

## Depends on

- [Counter machines with terminal states](../delta-products-with-a-k-component/counter-machines-with-terminal-states.md)
- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The grid formula for δ-products with a linear component](linear-grid-formula.md)
- [The persistence formula of a counter machine](persistence-formula-of-a-counter-machine.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, *The decision problem of modal product logics with a diagonal, and faulty counter machines*, *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 6, p. 476, the formulas $\mathsf{lin\_fix}^\circ_i$, $\mathsf{lin\_inc}^\circ_i$, $\mathsf{lin\_dec}^\circ_i$, $\mathsf{lin\_fix}^\bullet_i$, $\mathsf{lin\_inc}^\bullet_i$ and $\mathsf{lin\_dec}^\bullet_i$.
