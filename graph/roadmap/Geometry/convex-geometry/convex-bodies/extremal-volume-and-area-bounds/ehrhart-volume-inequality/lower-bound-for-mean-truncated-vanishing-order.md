# Lower bound for the mean truncated vanishing order

**Lemma (Chapter 8, §3, equation (18)).** Let $K\subset\mathbb R^n$ be a lattice-centered body, $n\ge 1$. Write $V$ for its Lebesgue volume and set $c_K=(n!V)^{1/n}$. For each integer $k\ge 1$, write $H_k$ for its lattice Bergman space formed using a real transport potential and $d_k=\dim_{\mathbb C}H_k$. Fix $p=(1,\ldots,1)$ in the complex torus. Choose an orthonormal basis $s_{k,1},\ldots,s_{k,d_k}$ of $H_k$ adapted to vanishing at $p$: for each $j\ge 1$, the basis vectors vanishing to order at least $j$ span the subspace of functions vanishing to order at least $j$. For a nonzero function $s$, let $\operatorname{ord}_p(s)$ be the least total degree of a nonzero Taylor coefficient at $p$. Then

$$ \liminf_{k\to\infty}\frac{1}{k d_k}\sum_{a=1}^{d_k}\min\{\operatorname{ord}_p(s_{k,a}),\lfloor c_K k\rfloor\}\ge\frac{n}{n+1}c_K. $$

The sum of truncated orders counts the dimension of each vanishing subspace once, from order $1$ through $\lfloor c_K k\rfloor$. The Taylor codimension bound and $d_k/k^n\to V$ give the lower bound as the integral $V^{-1}\int_0^{c_K}(V-t^n/n!)\,dt$.

## Depends on

- [Lattice-centered body](is-lattice-centered-body.md)
- [Laurent monomial basis for lattice Bergman spaces](laurent-monomial-basis-for-lattice-bergman-spaces.md)

## Proof depends on

- [Taylor codimension bound for lattice Bergman spaces](taylor-codimension-bound-for-lattice-bergman-spaces.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), preprint, Chapter 8, §2, p. 222, equation (8), and §3, pp. 224–225, equations (16)–(18) and the averaging identity immediately before (18).
