# A finite reversible computation path carries a hopping Hamiltonian

Let $X$ be a nonempty finite set of configurations, let $f$ be a partially defined injective successor map on $X$, and let $\{|x\rangle:x\in X\}$ be the standard orthonormal basis of $\mathbb C^X$. Define the transition Hamiltonian by

$$
H=\sum_{x\in\operatorname{dom}(f)}\bigl(|f(x)\rangle\langle x|+|x\rangle\langle f(x)|\bigr).
$$

Let $J\ge 1$ and let $x_1,\ldots,x_J$ be distinct configurations with $f(x_k)=x_{k+1}$ for $1\le k<J$. Suppose $x_1$ has no predecessor under $f$ and $f$ is undefined at $x_J$. Then the span of $|x_1\rangle,\ldots,|x_J\rangle$ is invariant under $H$, and in this ordered basis the restriction has entry $1$ between adjacent indices and $0$ elsewhere.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Shiraishi and K. Matsumoto, "Undecidability in quantum thermalization", Nature Communications 12 (2021), article 5084, doi:10.1038/s41467-021-25053-0, arXiv:2012.13889v2, "Hamiltonian construction and its eigenstates", pp. 4–5, equations (4)–(5).
