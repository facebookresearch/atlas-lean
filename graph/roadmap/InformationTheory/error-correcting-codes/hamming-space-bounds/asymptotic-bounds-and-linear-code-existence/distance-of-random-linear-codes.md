# Random linear codes have distance near the Gilbert-Varshamov bound with high probability

Let $H_2(\delta) = -\delta\log_2\delta - (1-\delta)\log_2(1-\delta)$ be the binary entropy in bits, for $0\le\delta\le 1$, with $0\log_2 0=0$. Let $k,n,d,t\in\mathbb N$ satisfy

$$
d\ge 1,\qquad 2d\le n,\qquad k+t\le n\bigl(1-H_2(d/n)\bigr).
$$

Choose $G$ uniformly among the $2^{kn}$ matrices of size $k\times n$ over $\mathbb F_2$. The encoder sends a row vector $x\in\mathbb F_2^k$ to $xG$, and the code is $C_G=\{xG:x\in\mathbb F_2^k\}$.

The fraction of matrices satisfying all three conditions below is strictly greater than $1-2^{-t}$:

1. $G$ has rank $k$.
2. For every $x,y\in\mathbb F_2^k$ with $x\ne y$, the words $xG$ and $yG$ differ in at least $d$ coordinates.
3. The minimum Hamming distance between distinct codewords of $C_G$ is at least $d$.

The minimum distance is $\infty$ for a code with at most one word. In particular, when $k=0$ there is just one message and $C_G=\{0\}$.

## Proof sketch

For a fixed nonzero $x$, the map $G \mapsto xG$ is additive and onto, so $xG$ is uniform on $\mathbb{F}_2^n$. Hence it has weight below $d$ with probability at most $\mathrm{Vol}_2(n, d-1)/2^n \le 2^{-n(1 - H_2(d/n))}$ by the entropy bound on the ball volume. A union bound over the $2^k - 1$ nonzero messages gives failure probability below $2^{k - n(1 - H_2(d/n))} \le 2^{-t}$.

## Remarks

The source's claims beyond the statement above. Goldreich's Proposition E.1 (the first result of Section E.1.2; Eq. (E.1)) (not read; unverified) is asymptotic: for functions $n$, $d$ and $t$ of $k$ satisfying (E.1) for all sufficiently large $k$, it gives, for all sufficiently large $k$ and with probability greater than $1 - 2^{-t(k)}$, a random linear code of distance $d(k)$, with no full-rank clause and no assumption $d \ge 1$.

## Sources

- O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge University Press, 2008, Appendix E, Section E.1.2, "A Few Popular Codes", listed in the book's contents as starting on p. 547 (not read; unverified), Proposition E.1 and Eq. (E.1) (not read; unverified); the author's draft of the appendix, "Apdx+Refs", <https://www.wisdom.weizmann.ac.il/~oded/CC/r6.pdf>, draft p. 604 (not read; unverified).
