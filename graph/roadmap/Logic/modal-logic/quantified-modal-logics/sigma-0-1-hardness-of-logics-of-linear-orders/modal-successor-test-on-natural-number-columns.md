# The modal successor test on natural-number columns

**Lemma (Rybakov and Shkatov, calculation in the proof of Lemma 3.2, Section 3.2, pp. 11–12).** Work on the frame $(\mathbb N,\leq)$ with constant domain $D=\mathbb N\cup\{-1\}$, where $\mathbb N$ starts at $0$. The only valuations needed from the model $M_0$ of Lemma 3.1 (Section 3.1, p. 10) are these: at any world $w\in\mathbb N$, the binary letter satisfies $a\triangleright b$ for $a,b\in D$ if and only if $w$ is even and $b=a+1$, and the proposition letter $p$ is true if and only if $w$ is odd. For any formula $\varphi$, write

$$
\Delta\varphi=\Diamond(p\land\Diamond(\neg p\land\varphi)).
$$

Let $s\in\mathbb N$ and let $P_{s+1}$ and $P_{s+2}$ be fresh unary letters. Let $\alpha_k$ be entry $k\in\mathbb N$, starting at $0$, of the sequence formed by concatenating the blocks $(0),(0,1),(0,1,2),\ldots$. On the same frame and domain, let $M'_0$ retain the valuation of $p$ and interpret the two unary letters on natural-number arguments as follows. For every $w,c\in\mathbb N$, $P_{s+1}(c)$ holds at $w$ if and only if $w=2k$ and $c=\alpha_k$ for some $k\in\mathbb N$; $P_{s+2}(c)$ holds at $w$ if and only if $w=2k$ and $c=\alpha_k+1$ for some $k\in\mathbb N$.

For every $m,a,b\in\mathbb N$, the test $\Delta(P_{s+1}(a)\land P_{s+2}(b))$ holds at $2m$ in $M'_0$ if and only if $b=a+1$, which is exactly when $a\triangleright b$ holds at $2m$ in $M_0$.

## Proof

If $b=a+1$, choose $k>m$ with $\alpha_k=a$, which is possible because every natural number occurs in every block from some point on. The two diamonds can go through the odd world $2k-1$ to the even world $2k$, where both unary instances hold. Conversely, any witnesses for the diamonds starting at $2m$ go through an odd world to an even world $2k$ with $k>m$. The unary valuations there give $a=\alpha_k$ and $b=\alpha_k+1$ (Lemma 3.2, p. 12).

## Scope

The printed proof asks for agreement on all of $D^2$, not just on natural-number arguments. At every even world the original letter holds of $(-1,0)$, by the definition of $M_0$ on p. 10. But the displayed unary valuations on p. 12 specify only natural-number arguments, and there is no entry $\alpha_k=-1$ to use in the printed forward argument. Thus the calculation does not establish agreement at this pair.

## Depends on

- [First-order modal logics of single Kripke frames](../first-order-modal-logics-of-linear-frames.md)

## Sources

- M. Rybakov and D. Shkatov, “Algorithmic properties of first-order modal logics of linear Kripke frames in restricted languages,” *Journal of Logic and Computation* 31(5):1266–1288, 2021, doi:[10.1093/logcom/exab030](https://doi.org/10.1093/logcom/exab030); [arXiv:2105.11811v1](https://arxiv.org/abs/2105.11811v1), Section 3.1, proof of Lemma 3.1, p. 10, and Section 3.2, proof of Lemma 3.2, pp. 11–12.
