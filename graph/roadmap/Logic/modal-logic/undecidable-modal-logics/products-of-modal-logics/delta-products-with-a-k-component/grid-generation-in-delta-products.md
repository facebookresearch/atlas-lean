# Grid generation in δ-products

Let $\mathfrak F_h = \langle W_h, R_h\rangle$ and $\mathfrak F_v = \langle W_v, R_v\rangle$ be unimodal frames, and let $\mathfrak M$ be a model based on their [δ-product](../delta-products-of-modal-logics.md) $\mathfrak F_h \times^\delta \mathfrak F_v$, whose points are the pairs $\langle x, y\rangle$ with $x \in W_h$ and $y \in W_v$, and in which $\delta$ holds exactly at the pairs $\langle x, x\rangle$ with $x \in W_h \cap W_v$. If $\mathfrak M, \langle r_h, r_v\rangle \models \mathsf{grid}$ for the [grid formula](delta-product-grid-formula.md) $\mathsf{grid}$, then there are points $x_n \in W_h \cap W_v$, for $n < \omega$, such that for every $n < \omega$:

- (i) $r_h \mathrel{R_h} x_n$;
- (ii) $x_0 = r_v$, and if $n > 0$, then $x_0 \mathrel{R_v} x_n$;
- (iii) if $n > 0$, then $x_{n-1} \mathrel{R_h} x_n$;
- (iv) if $n > 0$, then $x_n$ is the only $R_h$-successor of $x_{n-1}$.

## Remarks

The source states: "**Claim 2.1.** (grid generation) If $\mathfrak M, \langle r_h, r_v\rangle \models \mathsf{grid}$ then there exist points $\langle x_n \in W_h \cap W_v : n < \omega\rangle$ such that, for all $n < \omega$, (i) $r_h R_h x_n$, (ii) $x_0 = r_v$, and if $n > 0$ then $x_0 R_v x_n$, (iii) if $n > 0$ then $x_{n-1} R_h x_n$, (iv) if $n > 0$ then $x_n$ is the only $R_h$-successor of $x_{n-1}$. (We do not claim that all the $x_n$ are distinct.)" (p. 468). The source's claims beyond the statement above: "Observe that because of Claim 2.1(iii) and (iv), $\Box_h$ in fact expresses ‘horizontal next-time’ in our grid. For any formula $\psi$ and any $w \in W_v$, $\mathfrak M, \langle x_n, w\rangle \models \Box_h\psi$ iff $\mathfrak M, \langle x_{n+1}, w\rangle \models \psi$, for all $n < \omega$. (8)" (p. 469).

The source states the claim in the proof of Theorem 2, for a model based on "the δ-product of some frame $\mathfrak F_h = \langle W_h, R_h\rangle$ in $\mathrm{Fr}\,L_h$ and some frame $\mathfrak F_v = \langle W_v, R_v\rangle$ in $\mathrm{Fr}\,L_v$" (p. 468); the page states it for any two unimodal frames.

## Depends on

- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The grid formula for δ-products with a K component](delta-product-grid-formula.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 2, pp. 460–461, δ-frames, models and δ-products; Section 5, p. 468, Claim 2.1 and its proof; p. 469, formula (8).
