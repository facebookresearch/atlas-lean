# Grimmett-Marstrand theorem: percolation in slabs

In dimensions three and higher, the critical probability of percolation in thick two-dimensional slabs converges to that of the whole lattice.

**Theorem (Grimmett–Marstrand).** Let $d\ge3$ and for $k\ge1$ let $S_k=\mathbb Z^2\times\{0,1,\dots,k\}^{d-2}$ with the induced nearest-neighbour bond structure, with critical probability $p_c(S_k)$ for bond percolation. Then $p_c(S_k)$ is nonincreasing in $k$ and

$$\lim_{k\to\infty}p_c(S_k)=p_c(\mathbb Z^d).$$

Consequently, for every $p>p_c(\mathbb Z^d)$ there are $c(p)>0$ and $k$ such that the infinite cluster in $\mathbb Z^d$ contains an infinite cluster of the slab $S_k$, and the truncated connectivity satisfies $\Pr_p(0\leftrightarrow\partial B(n),\ |C(0)|<\infty)\le e^{-c(p)n}$ for all $n$.

## Expansion

Set up a dynamic renormalization: show that for p > p_c(Z^d), in a large box one can, with high probability, connect a seed of open edges to many seeds on the boundary of neighbouring boxes using sprinkling of the parameter. Use these connections to build a supercritical oriented site percolation of good boxes inside a slab of fixed thickness. Deduce the slab limit, and derive exponential decay of the truncated connectivity by comparison with the slab percolation.

## Depends on

- [Positivity of the critical probability (Hammersley's bound)](../phase-transition/bounds-on-the-critical-probability/pc-pos.md)

## Proof depends on

- [FKG inequality](../../correlation-inequalities/harris-fkg-bk/fkg-and-holley-inequalities/fkg-inequality.md)
- [Exponential decay below $p_c$](../sharpness/sharpness-of-the-phase-transition-for-bernoulli/cross-prob-exp-decay-of-lt-pc.md)

## Sources

- G. R. Grimmett and J. M. Marstrand, The supercritical phase of percolation is well behaved, Proceedings of the Royal Society of London A 430 (1990), 439-457, <https://doi.org/10.1098/rspa.1990.0100>.
- G. Grimmett, Percolation, 2nd ed., Springer (1999), Chapter 7, <https://doi.org/10.1007/978-3-662-03981-6>.
