# Lossy and insertion-error counting in δ-product models with a linear component

Let $M$ be a [counter machine](../delta-products-with-a-k-component/counter-machines-with-terminal-states.md) with counters $c_0, \dots, c_{N-1}$, and take the formula $\xi_M$ and the variables of the page on the [persistence formula](persistence-formula-of-a-counter-machine.md) and the formulas of the page on [lossy and insertion-error counter formulas for a linear component](linear-counter-formulas.md). Let $\mathfrak F_h = \langle W_h, R_h\rangle$ and $\mathfrak F_v = \langle W_v, R_v\rangle$ be unimodal frames such that $R_h$ is transitive and weakly connected, let $\mathfrak M$ be a model based on their [δ-product](../delta-products-of-modal-logics.md) $\mathfrak F_h \times^\delta \mathfrak F_v$, and write $R^+_v$ for the reflexive closure of $R_v$. Suppose that $\mathfrak M, \langle r_h, r_v\rangle \models \mathsf{lingrid} \wedge \xi_M$ for the [grid formula](linear-grid-formula.md) $\mathsf{lingrid}$, and let $x_n \in W_h \cap W_v$, for $n < \omega$, be points satisfying conditions (i)–(iv) of [grid generation](grid-generation-with-a-linear-component.md). For $i < N$ and $n < \omega$, let

$$
\begin{aligned}
\Delta^\circ_i(n) &:= \{w \in W_v : x_0 \mathrel{R^+_v} w \text{ and } \mathfrak M, \langle x_n, w\rangle \models \mathsf{In}^\circ_i \wedge \neg\mathsf{Out}^\circ_i\},\\
\Delta^\bullet_i(n) &:= \{w \in W_v : x_0 \mathrel{R^+_v} w \text{ and } \mathfrak M, \langle x_n, w\rangle \models \mathsf{In}^\bullet_i \wedge \neg\mathsf{Out}^\bullet_i\}.
\end{aligned}
$$

Then the following six implications hold for every $n < \omega$ and every $i < N$:

- (i) $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{lin\_fix}^\circ_i$ implies $\Delta^\circ_i(n+1) \subseteq \Delta^\circ_i(n)$;
- (ii) $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{lin\_inc}^\circ_i$ implies $\Delta^\circ_i(n+1) \subseteq \Delta^\circ_i(n) \cup \{x_n\}$;
- (iii) $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{lin\_dec}^\circ_i$ implies that some $z \in \Delta^\circ_i(n)$ satisfies $\Delta^\circ_i(n+1) \subseteq \Delta^\circ_i(n) - \{z\}$;
- (iv) $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{lin\_fix}^\bullet_i$ implies $\Delta^\bullet_i(n+1) \supseteq \Delta^\bullet_i(n)$;
- (v) $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{lin\_inc}^\bullet_i$ implies that some $z$ with $x_0 \mathrel{R^+_v} z$ and $z \notin \Delta^\bullet_i(n)$ satisfies $\Delta^\bullet_i(n+1) \supseteq \Delta^\bullet_i(n) \cup \{z\}$;
- (vi) $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{lin\_dec}^\bullet_i$ implies $\Delta^\bullet_i(n+1) \supseteq \Delta^\bullet_i(n) - \{x_n\}$.

## Remarks

The source states the six items as Claim 4.2, under the hypothesis that $\mathsf{lingrid} \wedge \xi_M$ holds at $\langle r_h, r_v\rangle$ (pp. 476–477), with the sets $\Delta^\circ_i(n)$ and $\Delta^\bullet_i(n)$ defined on p. 476 for the points $x_n$ of Claim 4.1. Its proof treats items (iii) and (vi) and leaves the other four to the reader as similar (p. 477). The source's claims beyond the statement above: $\Delta^\circ_i(n)$ represents the content of counter $c_i$ at time $n$ of the lossy run, and $\Delta^\bullet_i(n)$ its content at time $n$ of the insertion-error run (p. 476).

The source states the claim within the proof of Theorem 4, for a model over $\mathfrak F_h \times^\delta \mathfrak F_v$, where $\mathfrak F_h = \langle W_h, R_h\rangle$ is a frame for $L_h$, whose relation $R_h$ the source notes to be transitive and weakly connected, and $\mathfrak F_v = \langle W_v, R_v\rangle$ is a frame for $L_v$ (p. 475); the page states it for any two unimodal frames whose horizontal relation is transitive and weakly connected.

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

- C. Hampson, S. Kikot and A. Kurucz, *The decision problem of modal product logics with a diagonal, and faulty counter machines*, *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 2, p. 462, the notation $R^+$ for the reflexive closure; Section 6, p. 476, the sets $\Delta^\circ_i(n)$ and $\Delta^\bullet_i(n)$ and Claim 4.2, items (i)–(iv); p. 477, items (v) and (vi) and the proof, which uses formula (22).
