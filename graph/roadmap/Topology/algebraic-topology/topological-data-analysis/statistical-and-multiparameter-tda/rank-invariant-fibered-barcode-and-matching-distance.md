# Rank invariant, fibered barcode, and matching distance stability

On strictly comparable pairs $u < v$ (and globally for finitely presented modules), the rank invariant of a pointwise finite-dimensional $n$-parameter persistence module is equivalent to its family of one-dimensional barcodes along positive-slope affine lines, and the matching distance is bounded above by the interleaving distance.

Let $M, N \colon (\mathbb{R}^n, \le) \to \mathrm{Vect}_k$ be pointwise finite-dimensional $n$-parameter persistence modules ($n \ge 1$). The *rank invariant* of $M$ is the function $\rho_M$ defined on $\{(u, v) \in \mathbb{R}^n \times \mathbb{R}^n : u \le v\}$ by

$$\rho_M(u, v) = \operatorname{rank}\bigl(\varphi_M(u, v) \colon M_u \to M_v\bigr) \in \mathbb{N}.$$

For every affine line $L(t) = a t + b$ with strictly positive direction $a = (a_1, \dots, a_n) \in (0, +\infty)^n$ and basepoint $b \in \mathbb{R}^n$, restricting $M$ to $L$ yields a pointwise finite-dimensional $1$-parameter persistence module $M|_L$ whose barcode $\mathcal{B}(M|_L)$ is the *fibered barcode* along $L$. On the open cone of *strictly comparable* pairs $\{(u, v) : u_i < v_i \text{ for all } 1 \le i \le n\}$ (and on all $u \le v$ when $M$ is finitely presented, hence right-continuous), the restriction of $\rho_M$ determines and is determined by the collection $\{\mathcal{B}(M|_L)\}_L$. Normalizing $\max_{1 \le i \le n} a_i = 1$, the *matching distance* is

$$d_{\mathrm{match}}(M, N) = \sup_{\substack{a \in (0, 1]^n \\ \max_i a_i = 1}} \sup_{b \in \mathbb{R}^n} \Bigl(\min_{1 \le i \le n} a_i\Bigr)\, d_B\bigl(\mathcal{B}(M|_{a t + b}),\, \mathcal{B}(N|_{a t + b})\bigr).$$

Then $d_{\mathrm{match}}$ is a stable extended pseudometric satisfying

$$d_{\mathrm{match}}(M, N) \le d_I(M, N),$$

and for $n = 1$ the matching distance coincides with $d_B = d_I$, whereas for $n \ge 2$ the rank invariant is incomplete (non-isomorphic modules can share identical rank invariants and have $d_{\mathrm{match}}(M, N) = 0$).

## Depends on

- [Rank function of a barcode](../persistence-modules-and-barcodes/barcode-rank.md)
- [Bottleneck distance between barcodes](../persistence-modules-and-barcodes/bottleneck-dist.md)
- [Isometry theorem for interleaving and bottleneck distances](../persistence-stability-and-filtrations/interleaving-distance-and-isometry-theorem.md)
- [Multiparameter persistence modules and interleaving distance](multiparameter-persistence-modules-and-interleaving.md)

## Proof depends on

- [Crawley-Boevey's decomposition theorem](../persistence-modules-and-barcodes/exists-iso-sigma-interval-module.md)
- [Isometry theorem for interleaving and bottleneck distances](../persistence-stability-and-filtrations/interleaving-distance-and-isometry-theorem.md)
- [Multiparameter persistence modules and interleaving distance](multiparameter-persistence-modules-and-interleaving.md)

## Sources

- G. Carlsson and A. Zomorodian, [The theory of multidimensional persistence](https://doi.org/10.1007/s00454-009-9176-0), *Discrete & Computational Geometry* 42 (2009), 71–93, §4 (Rank Invariant, Theorem 3).
- A. Cerri, B. Di Fabio, M. Ferri, P. Frosini, and C. Landi, [Betti numbers in multidimensional persistent homology are stable functions](https://doi.org/10.1002/mma.2704), *Mathematical Methods in the Applied Sciences* 36 (2013), 1543–1557, Theorem 4.3.
- M. Lesnick, [The theory of the interleaving distance on multidimensional persistence modules](https://doi.org/10.1007/s10208-015-9255-y), *Foundations of Computational Mathematics* 15 (2015), 613–650, §5.
