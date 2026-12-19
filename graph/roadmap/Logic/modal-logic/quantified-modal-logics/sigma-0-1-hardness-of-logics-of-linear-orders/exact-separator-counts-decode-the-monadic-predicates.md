# Exact separator counts decode the monadic predicates

**Lemma (Rybakov and Shkatov, Section 3.3, equation (8) in the proof of Lemma 3.3, p. 16).** Let $s\in\mathbb N$, with $0\in\mathbb N$. The input model $M'_0$ is on $(\mathbb N,\leq)$ with constant domain $D=\mathbb N\cup\{-1\}$ and unary predicates $P_0,\ldots,P_{s+2}$. The decoding uses only that, for all $m\in\mathbb N$ and $i\in\{0,\ldots,s+2\}$, the extension of $P_i$ at $2m$ is a proper subset of $D$. This is the property used in the proof of (7): the auxiliary predicates have singleton extensions (p. 15), and the tile predicates omit $-1$ (p. 16).

In the coding model $M_0^*$ on the same frame and domain, enumerate all worlds of $(\mathbb N,\leq)$ in ascending order, starting at $w_0=0$, by concatenating the following blocks for $m=0,1,2,\ldots$:

$$
w_m,\ \bar w_m,\ v_m^{s+2},\ \bar v_m^{s+2},\ \ldots,\ v_m^0,\ \bar v_m^0.
$$

The proposition $q$ holds exactly at the worlds $w_j$ for $j\in\mathbb N$, and at each $w_j$ the unary predicate $P$ holds exactly of $j$. At every $v_m^i$, for $m\in\mathbb N$ and $i\in\{0,\ldots,s+2\}$, $P$ has the interpretation of $P_i$ at $2m$ in $M'_0$. At every barred world $P$ holds of all of $D$. Thus $H=\forall x\,P(x)$ holds exactly at the barred worlds: at $w_j$ the element $-1$ falsifies $P$, and at $v_m^i$ the copied extension is proper. These barred worlds are the separators (definition of $M_0^*$ and equations (6)–(7), pp. 15–16).

For any formula $\varphi$, put $\Delta\varphi=\Diamond(H\land\Diamond(\neg H\land\varphi))$, and for $r\in\mathbb N$ let $\Delta^r$ mean $r$ iterations of $\Delta$, with $\Delta^0$ leaving the formula unchanged. Write $B(y)=q\land P(y)$. For $n\in\{0,\ldots,s+2\}$, the decoding formula from pp. 12–13 is

$$
\beta_n(x)=\exists y\,\bigl(\Delta^{s+4}B(y)\land\neg\Delta^{s+5}B(y)\land\Delta(\Delta^{n+1}B(y)\land\neg\Delta^{n+2}B(y)\land P(x))\bigr).
$$

For every $m\in\mathbb N$, $n\in\{0,\ldots,s+2\}$ and $a\in D$, $\beta_n(a)$ holds at $w_m$ in $M_0^*$ if and only if $P_n(a)$ holds at $2m$ in $M'_0$.

## Proof

A $\Delta$ step crosses a separator and ends at an unbarred world. Between two unbarred worlds in this alternating sequence, the largest possible number of steps is the number of intervening separators: one can cross them singly, or group crossings into fewer steps. From $w_m$ to $w_{m+1}$ there are $s+4$ separators. No world $w_j$ with $j\leq m$ can be reached in a positive number of steps. Each $w_j$ with $j\geq m+2$ can be reached in $s+5$ steps, since at least $2(s+4)\geq s+5$ separators intervene. For a fixed value of $y$, $B(y)$ holds only at the world marked by that value, if any. Thus the first two conjuncts select $w_{m+1}$ and force $y=m+1$.

For this value of $y$, $B(y)$ holds only at $w_{m+1}$. The last conjunct requires an unbarred world reachable from $w_m$ in one step, from which $w_{m+1}$ is reachable in $n+1$ steps but not in $n+2$. The only such world is $v_m^n$: the separators after it and before $w_{m+1}$ are $\bar v_m^n,\ldots,\bar v_m^0$. The last conjunct therefore tests $P(a)$ at $v_m^n$, which by construction is the test for $P_n(a)$ at $2m$ in $M'_0$ (p. 16, proof of equation (8)).

## Depends on

- [First-order modal logics of single Kripke frames](../first-order-modal-logics-of-linear-frames.md)

## Sources

- M. Rybakov and D. Shkatov, “Algorithmic properties of first-order modal logics of linear Kripke frames in restricted languages,” *Journal of Logic and Computation* 31(5):1266–1288, 2021, doi:[10.1093/logcom/exab030](https://doi.org/10.1093/logcom/exab030); [arXiv:2105.11811v1](https://arxiv.org/abs/2105.11811v1), Section 3.3, definition of $\beta_n$ (pp. 12–13), and proof of Lemma 3.3, equations (6)–(8) (pp. 15–16).
