# Local RFIM ground states in a fixed rectangle

Fix a large finite rectangle $\Lambda$ in $\mathbb Z^3$ and a realization of the site fields $\xi_i$.
Here $\xi_i$ denotes the field itself, with law $\mathcal N(0,\epsilon^2)$ independently at each site,
for small $\epsilon>0$. Imbrie uses the following energy convention for a finite region $U$:

$$
H_U^+(\sigma)=
\sum_{\substack{\langle i,j\rangle\\ i\in U\ \text{or}\ j\in U}}
\frac{1-\sigma_i\sigma_j}{2}-\frac12\sum_{i\in U}\xi_i\sigma_i.
$$

The first sum counts each unordered nearest-neighbor pair meeting $U$ once. The spins take
values in $\{-1,+1\}$ and are fixed to $+1$ outside $U\cap\Lambda$, even when $U$ extends
past the rectangle. Write $s_U^+$ for a minimizing configuration. Among minimizers choose one
with the fewest minus sites, breaking any remaining tie using only $U$ and the fields in $U$.
For $s_U^-$ fix the exterior spins to $-1$ instead and use the analogous choice with signs
interchanged.

## Depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md)
- [Set of minus sites](../../gibbs-states-and-phase-transitions/peierls-argument-for-the-ising-model/contours-of-minus-clusters/minus-set.md)

## Proof depends on

None.

## Sources

- J. Z. Imbrie, [The Ground State of the Three-Dimensional Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/groundstate.pdf), *Communications in Mathematical Physics* **98** (1985), 145–176, published version, §1, (1.1)–(1.2), pp. 145, 147; §2, pp. 149–150 and (2.5) with the boundary and tie conventions, p. 152; §3, the sign change at (3.9), p. 158, and proof of Lemma 3.4, p. 160.
