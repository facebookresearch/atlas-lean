# Uniqueness for water waves with unit surface tension

Fix $d\ge 1$, $g>0$, and $s>2+d/2$, and set the surface-tension coefficient to one. Let $T>0$. Here $H^r(\mathbb{R}^d)$ is the [Sobolev space of order $r$](../../../Analysis/function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md), and $C^0([0,T];X)$ denotes continuous functions from $[0,T]$ to a space $X$. Use the [water-wave Cauchy problem with unit surface tension](unit-surface-tension-water-wave-cauchy-problem.md) and the [domain condition $\mathbf{H_t}$](surface-strip-separation-condition.md).

Let

$$
(\eta_j,\psi_j)\in C^0\bigl([0,T];H^{s+1/2}(\mathbb{R}^d)\times H^s(\mathbb{R}^d)\bigr),\qquad j\in\{1,2\},
$$

be two solutions with the same initial data, both satisfying $\mathbf{H_t}$ for every $t\in[0,T]$. Then

$$
(\eta_1,\psi_1)=(\eta_2,\psi_2)\quad\text{on }[0,T].
$$

## Depends on

- [The Fourier Sobolev space $H^s(\mathbb R^n)$](../../../Analysis/function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md)
- [Irrotational free-boundary Euler water-wave system](incompressible-euler-free-boundary-water-waves.md)
- [Dirichlet–Neumann operator for a free-surface fluid domain](dirichlet-neumann-operator-for-fluid-domains.md)
- [Zakharov–Craig–Sulem Hamiltonian formulation of water waves](zakharov-craig-sulem-hamiltonian-formulation.md)
- [Strip-separation condition for a free-surface fluid domain](surface-strip-separation-condition.md)
- [Mean curvature of a water-wave surface](mean-curvature-of-a-water-wave-surface.md)
- [Water-wave Cauchy problem with unit surface tension](unit-surface-tension-water-wave-cauchy-problem.md)

## Proof depends on

- [Sobolev norms for water-wave states and their differences](water-wave-pair-and-difference-norms.md), for the sizes $M_1,M_2$ and the weaker difference norm $N$.
- [Good unknown for a difference of water-wave solutions](good-unknown-for-water-wave-differences.md), for the variable $\delta U$ used in symmetrizing the difference system.

## Expansion

- Isolate the difference system of Lemma 6.5 with coefficients taken from the first solution. Break down the remainder bound in $X^{s-3/2}(T)$ in terms of $N$, including the coefficient estimates of Lemma 6.6 and the differentiated remainder estimate of Lemma 6.8.
- Form the symmetrized system using $\delta U$. Justify the use of the energy estimate (5.20) at regularization parameter zero and Sobolev index $s-3/2$, including the required time regularity.
- Establish the short-time bound $N\le T C(M_1,M_2)N$ for equal initial data, with the constant controlled by the two solution norms. Account for the passage from short intervals to the whole interval of existence.

## Sources

- T. Alazard, N. Burq and C. Zuily, [*On the Water Waves Equations with Surface Tension*](https://arxiv.org/pdf/0906.4406v1#page=44), [arXiv:0906.4406v1](https://arxiv.org/abs/0906.4406v1), §1, pp. 2–3, assumption $\mathbf{H_t}$, (1.2) and Theorem 1.1; §6.2, Lemma 6.4, p. 44, for uniqueness; Lemmas 6.5–6.6, Corollary 6.7 and Lemma 6.8, pp. 44–48, and §5.6, Proposition 5.4, (5.20), p. 41, for the proof steps.
- Journal edition: T. Alazard, N. Burq and C. Zuily, *On the water-wave equations with surface tension*, *Duke Mathematical Journal* 158 (2011), no. 3, 413–499 (not read; unverified).
