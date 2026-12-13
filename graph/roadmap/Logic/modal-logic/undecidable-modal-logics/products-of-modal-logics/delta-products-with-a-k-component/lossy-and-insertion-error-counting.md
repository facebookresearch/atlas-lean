# Lossy and insertion-error counting in δ-product models

Let $M$ be a [counter machine](counter-machines-with-terminal-states.md) with counters $c_0, \dots, c_{N-1}$, and take the variables $\mathsf C^\circ_i$, $\mathsf C^\bullet_i$ and the formulas of the page on [lossy and insertion-error counter formulas](lossy-and-insertion-error-counter-formulas.md). Let $\mathfrak F_h = \langle W_h, R_h\rangle$ and $\mathfrak F_v = \langle W_v, R_v\rangle$ be unimodal frames, let $\mathfrak M$ be a model based on their [δ-product](../delta-products-of-modal-logics.md) $\mathfrak F_h \times^\delta \mathfrak F_v$, and write $R^+_v$ for the reflexive closure of $R_v$. Suppose that $\mathfrak M, \langle r_h, r_v\rangle \models \mathsf{grid}$ for the [grid formula](delta-product-grid-formula.md), and let $x_n \in W_h \cap W_v$, for $n < \omega$, be points satisfying conditions (i)–(iv) of [grid generation](grid-generation-in-delta-products.md). For $i < N$ and $n < \omega$, let

$$
\begin{aligned}
\Sigma^\circ_i(n) &:= \{w \in W_v : x_0 \mathrel{R^+_v} w \text{ and } \mathfrak M, \langle x_n, w\rangle \models \mathsf C^\circ_i\},\\
\Sigma^\bullet_i(n) &:= \{w \in W_v : x_0 \mathrel{R^+_v} w \text{ and } \mathfrak M, \langle x_n, w\rangle \models \mathsf C^\bullet_i\}.
\end{aligned}
$$

Then for all $n < \omega$ and $i < N$:

- (i) if $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{fix}^\circ_i$, then $\Sigma^\circ_i(n+1) \subseteq \Sigma^\circ_i(n)$;
- (ii) if $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{inc}^\circ_i$, then $\Sigma^\circ_i(n+1) \subseteq \Sigma^\circ_i(n) \cup \{x_n\}$;
- (iii) if $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{dec}^\circ_i$, then $\Sigma^\circ_i(n+1) \subseteq \Sigma^\circ_i(n) - \{z\}$ for some $z \in \Sigma^\circ_i(n)$;
- (iv) if $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{fix}^\bullet_i$, then $\Sigma^\bullet_i(n+1) \supseteq \Sigma^\bullet_i(n)$;
- (v) if $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{inc}^\bullet_i$, then there is $z$ with $x_0 \mathrel{R^+_v} z$ and $z \notin \Sigma^\bullet_i(n)$ such that $\Sigma^\bullet_i(n+1) \supseteq \Sigma^\bullet_i(n) \cup \{z\}$;
- (vi) if $\mathfrak M, \langle x_n, x_0\rangle \models \mathsf{dec}^\bullet_i$, then $\Sigma^\bullet_i(n+1) \supseteq \Sigma^\bullet_i(n) - \{x_n\}$.

## Remarks

The source states the six items as "**Claim 2.2.** (lossy and insertion-error counting) Suppose that $\mathfrak M, \langle r_h, r_v\rangle \models \mathsf{grid}$. Then for all $n < \omega$ and $i < N$:" (p. 469), with the sets $\Sigma^\circ_i(n)$ and $\Sigma^\bullet_i(n)$ defined on the same page for the points $x_n$ of Claim 2.1. Its proof begins "We show items (ii) and (v). The proofs of the other items are similar and left to the reader." (p. 469). The source's claims beyond the statement above: "At each moment $n$ of time, the actual content of counter $c_i$ during the lossy run will be represented by the set of points $\Sigma^\circ_i(n)$" (p. 469).

The source states the claim in the proof of Theorem 2, for a model based on "the δ-product of some frame $\mathfrak F_h = \langle W_h, R_h\rangle$ in $\mathrm{Fr}\,L_h$ and some frame $\mathfrak F_v = \langle W_v, R_v\rangle$ in $\mathrm{Fr}\,L_v$" (p. 468); the page states it for any two unimodal frames.

## Depends on

- [Counter machines with terminal states](counter-machines-with-terminal-states.md)
- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The grid formula for δ-products with a K component](delta-product-grid-formula.md)
- [Grid generation in δ-products](grid-generation-in-delta-products.md)
- [Lossy and insertion-error counter formulas](lossy-and-insertion-error-counter-formulas.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 2, p. 462, the notation $R^+$ for the reflexive closure; Section 5, p. 469, the sets $\Sigma^\circ_i(n)$ and $\Sigma^\bullet_i(n)$ and Claim 2.2; pp. 469–470, its proof, which uses formula (8).
