# Validity and attainment of Benders cuts

Let $m,n,d$ be nonnegative integers. Fix real matrices $W$ of size $m\times d$ and $T$ of
size $m\times n$, and vectors $h\in\mathbb R^m$ and $q\in\mathbb R^d$. All vector
inequalities are componentwise. For each $x\in\mathbb R^n$, define the feasible recourse
set and its value by

$$
Y(x)=\{y\in\mathbb R^d : Wy=h-Tx,\ y\ge 0\},\qquad
Q(x)=\inf_{y\in Y(x)} q^{\mathsf T}y.
$$

Take the infimum in the extended reals: $Q(x)=+\infty$ if $Y(x)$ is empty and
$Q(x)=-\infty$ if the costs are unbounded below. The dual feasible set is
$D=\{\pi\in\mathbb R^m : W^{\mathsf T}\pi\le q\}$, with no sign restriction on $\pi$.

- **Validity.** Each $\pi\in D$ gives an affine lower cut
  $\pi^{\mathsf T}(h-Tx)\le Q(x)$ for every $x\in\mathbb R^n$.
  If $D$ is nonempty, $Q(x)>-\infty$ for every $x$.
- **Attainment.** For each $\bar x\in\mathbb R^n$ with $Q(\bar x)$ finite, there is a
  $\pi\in D$ with $\pi^{\mathsf T}(h-T\bar x)=Q(\bar x)$. This multiplier may depend on
  $\bar x$; no feasibility assumption is made at other points.

The statement concerns the cuts, not finite termination of a cutting-plane algorithm.

## Depends on

- [Feasible recourse decisions](../../finite-scenario-linear-recourse/recourse-feasible.md): the set $Y(x)$ for a fixed scenario.
- [Primal optimal value](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/lagrange-duality/primal-value.md): the extended-real infimum convention for $Q(x)$.

## Proof depends on

- [Weak duality](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/lagrange-duality/dual-value-le-primal-value.md): validity of the lower cut.
- [Strong linear programming duality](../duality-and-certificates/strong-linear-programming-duality.md): attainment at a point of finite value.

## Expansion

Formalize validity for every dual feasible multiplier, including when $Y(x)$ is empty,
and attainment under the sole assumption that $Q(\bar x)$ is finite. Keep the infimum
extended-real throughout.

## Sources

The main result is derived here. The references supply only definitions and terminology.

- A. Shapiro and T. Homem-de-Mello, [*A simulation-based approach to two-stage stochastic programming with recourse*](https://sites.gatech.edu/alexander-shapiro/files/2021/03/sim2.pdf), *Mathematical Programming* **81** (1998), §2, p. 303, (4)–(6): the recourse problem for a fixed realization and the dual feasible set.
- J. N. Hooker, [*Logic-based Benders decomposition for large-scale optimization*](https://arxiv.org/abs/1910.11944v1), arXiv:1910.11944v1 (2019), §3, p. 7, (10) and the following discussion: the term *Benders cut* for an inequality-form subproblem.
