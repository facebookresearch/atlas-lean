# Horizontal next-time for persistent formulas along the grid of a linear component

Let $\mathfrak F_h = \langle W_h, R_h\rangle$ and $\mathfrak F_v = \langle W_v, R_v\rangle$ be unimodal frames such that $R_h$ is transitive and weakly connected, let $\mathfrak M$ be a model based on their [δ-product](../delta-products-of-modal-logics.md) $\mathfrak F_h \times^\delta \mathfrak F_v$ such that $\mathfrak M, \langle r_h, r_v\rangle \models \mathsf{lingrid}$ for the [grid formula](linear-grid-formula.md) $\mathsf{lingrid}$, and let $x_n \in W_h \cap W_v$, for $n < \omega$, be points satisfying conditions (i)–(iv) of [grid generation](grid-generation-with-a-linear-component.md). Then for every formula $\psi$, every $w \in W_v$ and every $n < \omega$: if $\mathfrak M, \langle x_{n+1}, w\rangle \models \psi \to \Box_h\psi$, then

$$
\mathfrak M, \langle x_n, w\rangle \models \Box_h\psi
\quad\text{if and only if}\quad
\mathfrak M, \langle x_{n+1}, w\rangle \models \psi.
$$

## Remarks

The source states: "As $R_h$ is transitive, we do not have a general ‘horizontal next-time’ operator in our grid, like we had in (8). However, because of Claim 4.1(iii) and (iv), we still can have the following: For any formula $\psi$ and any $w \in W_v$, if $\psi$ is such that $\mathfrak M, \langle x_{n+1}, w\rangle \models \psi \to \Box_h\psi$, then $\mathfrak M, \langle x_n, w\rangle \models \Box_h\psi$ iff $\mathfrak M, \langle x_{n+1}, w\rangle \models \psi$, for all $n < \omega$. (22)" (pp. 475–476). The page adds the reading that the final "for all $n < \omega$" also binds the $n$ of the hypothesis.

The source states (22) in the proof of Theorem 4, for the points of Claim 4.1 in a model "based on the δ-product of a frame $\mathfrak F_h = \langle W_h, R_h\rangle$ for $L_h$ (so $R_h$ is transitive and weakly connected), and some frame $\mathfrak F_v = \langle W_v, R_v\rangle$ for $L_v$" (p. 475); the page states it for any two unimodal frames whose horizontal relation is transitive and weakly connected.

## Depends on

- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The grid formula for δ-products with a linear component](linear-grid-formula.md)
- [Grid generation in δ-products with a transitive and weakly connected horizontal component](grid-generation-with-a-linear-component.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 6, pp. 475–476, formula (22) and the sentence introducing it.
