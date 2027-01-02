# Ising spins and plane rotators have long-range order for couplings bounded below

Let $d \ge 3$ and $n \in \{1, 2\}$, and let

$$
I_d = \frac{1}{(2\pi)^d} \int_{(-\pi, \pi]^d} \frac{dk}{2 \sum_{j=1}^d (1 - \cos k_j)} < \infty .
$$

For every $\kappa > n I_d$ there is $c > 0$ such that, in the notation of [Long-range order of O(n) spins with couplings bounded below](long-range-order-for-couplings-bounded-below.md),

$$
\frac{1}{|T_L|^2} \sum_{x, y \in T_L} \mathbb{E}_{L, n, K} \langle \sigma_x, \sigma_y \rangle \ge c
$$

for every even $L \ge 4$ and all couplings with $K_e \ge \kappa$ for every $e \in E_L$. So the statement on that page is true for $n = 1$ and
for $n = 2$.

## Depends on

- [Long-range order of O(n) spins with couplings bounded below](long-range-order-for-couplings-bounded-below.md)

## Proof depends on

- [Lower bound on the zero mode of the O(N) spin field on the periodic torus](lower-bound-on-the-o-n-torus-zero-mode.md)
- [Correlations of plane rotators increase with the couplings](plane-rotator-correlations-increase-with-the-couplings.md)
- [Griffiths' second inequality for inhomogeneous couplings](../../correlation-inequalities/griffiths-inequalities/gks-second-j.md)

## Expansion

A good expansion adds the bound for finite $L$ with equal couplings, with an explicit error term, so that $c$ becomes explicit.

## Sources

- The result, with one constant for all sizes and couplings, is derived here from the linked pages. For $n = 2$, long-range order of disordered
  ferromagnets by comparison with the translation invariant case is mentioned in C. Garban and T. Spencer, "Continuous symmetry breaking
  along the Nishimori line", *Journal of Mathematical Physics* 63(9) (2022), 093302, <https://doi.org/10.1063/5.0087024>, Section 1.1,
  pp. 1–2 in the numbering of arXiv:2109.01617v3 (not read; unverified).
