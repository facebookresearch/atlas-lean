# Lossy and insertion-error counter formulas

Let $M$ be a [counter machine](counter-machines-with-terminal-states.md) with counters $c_0, \dots, c_{N-1}$, and take $2N$ distinct propositional variables $\mathsf C^\circ_i$ and $\mathsf C^\bullet_i$, for $i < N$. With the abbreviations of the page on the [grid formula](delta-product-grid-formula.md), define, in the formulas of [δ-products](../delta-products-of-modal-logics.md), for each $i < N$,

$$
\begin{aligned}
\mathsf{fix}^\circ_i &:= \Box^+_v(\Box_h\mathsf C^\circ_i \to \mathsf C^\circ_i),\\
\mathsf{inc}^\circ_i &:= \Box^+_v\bigl(\Box_h\mathsf C^\circ_i \to (\mathsf C^\circ_i \vee \delta)\bigr),\\
\mathsf{dec}^\circ_i &:= \Box^+_v(\Box_h\mathsf C^\circ_i \to \mathsf C^\circ_i) \wedge \Diamond^+_v(\mathsf C^\circ_i \wedge \Box_h\neg\mathsf C^\circ_i),
\end{aligned}
$$

for the lossy run, and

$$
\begin{aligned}
\mathsf{fix}^\bullet_i &:= \Box^+_v(\mathsf C^\bullet_i \to \Box_h\mathsf C^\bullet_i),\\
\mathsf{inc}^\bullet_i &:= \Box^+_v(\mathsf C^\bullet_i \to \Box_h\mathsf C^\bullet_i) \wedge \Diamond^+_v(\neg\mathsf C^\bullet_i \wedge \Box_h\mathsf C^\bullet_i),\\
\mathsf{dec}^\bullet_i &:= \Box^+_v\bigl(\mathsf C^\bullet_i \to (\Box_h\mathsf C^\bullet_i \vee \delta)\bigr),
\end{aligned}
$$

for the insertion-error run.

## Remarks

The source's claims beyond the statement above. The source introduces two fresh variables $\mathsf C^\circ_i$ and $\mathsf C^\bullet_i$ for each counter index $i < N$ and explains that $\mathsf{fix}^\circ_i$, $\mathsf{inc}^\circ_i$ and $\mathsf{dec}^\circ_i$ constrain how the counters may change along the lossy run, and $\mathsf{fix}^\bullet_i$, $\mathsf{inc}^\bullet_i$ and $\mathsf{dec}^\bullet_i$ along the insertion-error run (p. 469).

## Depends on

- [Counter machines with terminal states](counter-machines-with-terminal-states.md)
- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The grid formula for δ-products with a K component](delta-product-grid-formula.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 5, p. 469, the variables $\mathsf C^\circ_i$, $\mathsf C^\bullet_i$ and the formulas $\mathsf{fix}^\circ_i$, $\mathsf{inc}^\circ_i$, $\mathsf{dec}^\circ_i$, $\mathsf{fix}^\bullet_i$, $\mathsf{inc}^\bullet_i$ and $\mathsf{dec}^\bullet_i$.
