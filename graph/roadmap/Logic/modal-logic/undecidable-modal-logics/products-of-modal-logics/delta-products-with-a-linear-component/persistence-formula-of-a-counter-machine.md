# The persistence formula of a counter machine

Let $M$ be a [counter machine](../delta-products-with-a-k-component/counter-machines-with-terminal-states.md) with counters $c_0, \dots, c_{N-1}$, and take $4N$ distinct propositional variables $\mathsf{In}^\circ_i$, $\mathsf{Out}^\circ_i$, $\mathsf{In}^\bullet_i$ and $\mathsf{Out}^\bullet_i$, for $i < N$. With the abbreviations of the page on the [grid formula](linear-grid-formula.md), define, in the formulas of [δ-products](../delta-products-of-modal-logics.md),

$$
\xi_M := \bigwedge_{i < N} \Box^+_h\Box^+_v\Bigl((\mathsf{In}^\circ_i \to \Box_h\mathsf{In}^\circ_i) \wedge (\mathsf{Out}^\circ_i \to \Box_h\mathsf{Out}^\circ_i) \wedge (\mathsf{In}^\bullet_i \to \Box_h\mathsf{In}^\bullet_i) \wedge (\mathsf{Out}^\bullet_i \to \Box_h\mathsf{Out}^\bullet_i)\Bigr).
$$

## Remarks

The source's claims beyond the statement above. To apply (22), the statement of the page on [horizontal next-time for persistent formulas](horizontal-next-time-for-persistent-formulas.md), the source gives each counter $i < N$ two pairs of variables, $\mathsf{In}^\circ_i$ and $\mathsf{Out}^\circ_i$ to emulate lossy behaviour, and $\mathsf{In}^\bullet_i$ and $\mathsf{Out}^\bullet_i$ to emulate insertion-error behaviour, and says that $\xi_M$ makes the hypothesis of (22) true for each of them at every point of the model that the construction uses (p. 476).

## Depends on

- [Counter machines with terminal states](../delta-products-with-a-k-component/counter-machines-with-terminal-states.md)
- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The grid formula for δ-products with a linear component](linear-grid-formula.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, *The decision problem of modal product logics with a diagonal, and faulty counter machines*, *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 6, p. 476, the variables $\mathsf{In}^\circ_i$, $\mathsf{Out}^\circ_i$, $\mathsf{In}^\bullet_i$, $\mathsf{Out}^\bullet_i$ and the formula $\xi_M$.
