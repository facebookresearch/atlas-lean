# Lossy and insertion-error counting in δ-product models with a linear component

Let $M$ be a [counter machine](../delta-products-with-a-k-component/counter-machines-with-terminal-states.md) with counters $c_0, \dots, c_{N-1}$, and take the formula $\xi_M$ and the variables of the page on the [persistence formula](persistence-formula-of-a-counter-machine.md) and the formulas of the page on [lossy and insertion-error counter formulas for a linear component](linear-counter-formulas.md). Let $\mathfrak F_h = \langle W_h, R_h\rangle$ and $\mathfrak F_v = \langle W_v, R_v\rangle$ be unimodal frames such that $R_h$ is transitive and weakly connected, let $\mathfrak M$ be a model based on their [δ-product](../delta-products-of-modal-logics.md) $\mathfrak F_h \times^\delta \mathfrak F_v$, and write $R^+_v$ for the reflexive closure of $R_v$. Suppose that $\mathfrak M, \langle r_h, r_v\rangle \models \mathsf{lingrid} \wedge \xi_M$ for the [grid formula](linear-grid-formula.md) $\mathsf{lingrid}$, and let $x_n \in W_h \cap W_v$, for $n < \omega$, be points satisfying conditions (i)–(iv) of [grid generation](grid-generation-with-a-linear-component.md). For $i < N$ and $n < \omega$, let

$$
\begin{aligned}
\Delta^\circ_i(n) &:= \{w \in W_v : x_0 \mathrel{R^+_v} w \text{ and } \mathfrak M, \langle x_n, w\rangle \models \mathsf{In}^\circ_i \wedge \neg\mathsf{Out}^\circ_i\},\\
\Delta^\bullet_i(n) &:= \{w \in W_v : x_0 \mathrel{R^+_v} w \text{ and } \mathfrak M, \langle x_n, w\rangle \models \mathsf{In}^\bullet_i \wedge \neg\mathsf{Out}^\bullet_i\}.
\end{aligned}
$$

Then for all $n < \omega$ and $i < N$:

- (i) if $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{lin\_fix}^\circ_i$, then $\Delta^\circ_i(n+1) \subseteq \Delta^\circ_i(n)$;
- (ii) if $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{lin\_inc}^\circ_i$, then $\Delta^\circ_i(n+1) \subseteq \Delta^\circ_i(n) \cup \{x_n\}$;
- (iii) if $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{lin\_dec}^\circ_i$, then $\Delta^\circ_i(n+1) \subseteq \Delta^\circ_i(n) - \{z\}$ for some $z \in \Delta^\circ_i(n)$;
- (iv) if $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{lin\_fix}^\bullet_i$, then $\Delta^\bullet_i(n+1) \supseteq \Delta^\bullet_i(n)$;
- (v) if $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{lin\_inc}^\bullet_i$, then there is $z$ with $x_0 \mathrel{R^+_v} z$ and $z \notin \Delta^\bullet_i(n)$ such that $\Delta^\bullet_i(n+1) \supseteq \Delta^\bullet_i(n) \cup \{z\}$;
- (vi) if $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{lin\_dec}^\bullet_i$, then $\Delta^\bullet_i(n+1) \supseteq \Delta^\bullet_i(n) - \{x_n\}$.

## Remarks

The source states the six items as "**Claim 4.2.** (lossy and insertion-error counting) Suppose that $\mathfrak M, \langle r_h, r_v\rangle \models \mathsf{lingrid} \wedge \xi_M$. Then for all $n < \omega$, $i < N$:" (p. 476), with the sets $\Delta^\circ_i(n)$ and $\Delta^\bullet_i(n)$ defined on the same page for the points $x_n$ of Claim 4.1. Its proof begins "We show items (iii) and (vi). The proofs of the other items are similar and left to the reader." (p. 477). The source's claims beyond the statement above: "At each moment $n$ of time, the actual content of counter $c_i$ during the lossy run will be represented by the set of points $\Delta^\circ_i(n)$" (p. 476).

The source states the claim in the proof of Theorem 4, for a model "based on the δ-product of a frame $\mathfrak F_h = \langle W_h, R_h\rangle$ for $L_h$ (so $R_h$ is transitive and weakly connected), and some frame $\mathfrak F_v = \langle W_v, R_v\rangle$ for $L_v$" (p. 475); the page states it for any two unimodal frames whose horizontal relation is transitive and weakly connected.

## Depends on

- [Counter machines with terminal states](../delta-products-with-a-k-component/counter-machines-with-terminal-states.md)
- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The grid formula for δ-products with a linear component](linear-grid-formula.md)
- [Grid generation in δ-products with a transitive and weakly connected horizontal component](grid-generation-with-a-linear-component.md)
- [The persistence formula of a counter machine](persistence-formula-of-a-counter-machine.md)
- [Lossy and insertion-error counter formulas for a linear component](linear-counter-formulas.md)

## Proof depends on

- [Horizontal next-time for persistent formulas along the grid of a linear component](horizontal-next-time-for-persistent-formulas.md)

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 2, p. 462, the notation $R^+$ for the reflexive closure; Section 6, p. 476, the sets $\Delta^\circ_i(n)$ and $\Delta^\bullet_i(n)$ and Claim 4.2, items (i)–(iv); p. 477, items (v) and (vi) and the proof, which uses formula (22).
