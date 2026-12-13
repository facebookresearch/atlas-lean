# Grid generation in δ-products with a transitive and weakly connected horizontal component

Let $\mathfrak F_h = \langle W_h, R_h\rangle$ and $\mathfrak F_v = \langle W_v, R_v\rangle$ be unimodal frames such that $R_h$ is transitive and weakly connected (for all $x, y, z \in W_h$, if $x \mathrel{R_h} y$ and $x \mathrel{R_h} z$, then $y = z$, $y \mathrel{R_h} z$ or $z \mathrel{R_h} y$), and let $\mathfrak M$ be a model based on their [δ-product](../delta-products-of-modal-logics.md) $\mathfrak F_h \times^\delta \mathfrak F_v$, whose points are the pairs $\langle x, y\rangle$ with $x \in W_h$ and $y \in W_v$, and in which $\delta$ holds exactly at the pairs $\langle x, x\rangle$ with $x \in W_h \cap W_v$. If $\mathfrak M, \langle r_h, r_v\rangle \models \mathsf{lingrid}$ for the [grid formula](linear-grid-formula.md) $\mathsf{lingrid}$, then there are points $x_n \in W_h \cap W_v$, for $n < \omega$, such that for every $n < \omega$:

- (i) $x_0 = r_v$, and if $n > 0$, then $x_0 \mathrel{R_v} x_n$;
- (ii) if $n > 0$, then $\mathfrak M, \langle x_{n-1}, x_n\rangle \models \Diamond_h\delta \wedge \Box_h\Box_h\neg\delta$;
- (iii) if $n > 0$, then for every $z \in W_h$, $x_{n-1} \mathrel{R_h} z$ implies that $z = x_n$ or $x_n \mathrel{R_h} z$;
- (iv) $x_0 = r_h$, and $x_m \mathrel{R_h} x_n$ for every $m < n$.

## Remarks

The source states: "**Claim 4.1.** (grid generation) If $\mathfrak M, \langle r_h, r_v\rangle \models \mathsf{lingrid}$ then there exist points $\langle x_n \in W_h \cap W_v : n < \omega\rangle$ such that, for all $n < \omega$, (i) $x_0 = r_v$, and if $n > 0$ then $x_0 R_v x_n$, (ii) if $n > 0$ then $\mathfrak M, \langle x_{n-1}, x_n\rangle \models \Diamond_h\delta \wedge \Box_h\Box_h\neg\delta$, (iii) if $n > 0$ then, for every $z$, $x_{n-1} R_h z$ implies that $z = x_n$ or $x_n R_h z$, (iv) $x_0 = r_h$ and $x_m R_h x_n$ for all $m < n$." (p. 475).

The source states the claim in the proof of Theorem 4, for a model "based on the δ-product of a frame $\mathfrak F_h = \langle W_h, R_h\rangle$ for $L_h$ (so $R_h$ is transitive and weakly connected), and some frame $\mathfrak F_v = \langle W_v, R_v\rangle$ for $L_v$" (p. 475), and its proof uses "the weak connectedness of $R_h$" and "the transitivity of $R_h$" (p. 475); the page states it for any two unimodal frames whose horizontal relation is transitive and weakly connected.

## Depends on

- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The grid formula for δ-products with a linear component](linear-grid-formula.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 2, pp. 460–461, δ-frames, models and δ-products; Section 6, p. 475, Claim 4.1 and its proof.
