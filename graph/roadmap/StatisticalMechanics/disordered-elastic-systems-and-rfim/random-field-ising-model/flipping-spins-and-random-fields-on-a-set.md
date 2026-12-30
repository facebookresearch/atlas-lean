# Flipping the spins and the random fields on a finite set

Consider the [random-field Ising model](random-field-ising-hamiltonian-and-gibbs-measure.md) on $\mathbb Z^d$ with $\beta, J > 0$ and $\epsilon \ge 0$, in a finite nonempty set $\Lambda \subset \mathbb Z^d$ with the boundary condition $+1$ everywhere. Write $H_h$, $Z(h)$ and $\mu_h$ for
the energy, the partition function and the Gibbs measure for the fields $\epsilon h$. For $A \subseteq \Lambda$ let $h^A$ be the family with $h^A_x = -h_x$ for $x \in A$ and $h^A_x = h_x$ otherwise, and let $|\partial A|$ be the number of
pairs $\{x, y\}$ of nearest neighbors with $x \in A$ and $y \notin A$. Put

$$
\Delta_A(h) = \frac1\beta \log \frac{Z(h)}{Z(h^A)} .
$$

1. Let $E_A$ be the set of the spin configurations with $\sigma_x = -1$ and $\sigma_y = +1$ for all pairs of nearest neighbors $x \in A$, $y \notin A$. For every $h$,

    $$
    \mu_h(E_A) \le \exp\bigl(-2 \beta J |\partial A| - \beta \Delta_A(h)\bigr) .
    $$

2. Let the $h_x$ be independent standard Gaussian variables and $\epsilon > 0$. For nonempty $A \subseteq \Lambda$ and $s \ge 0$, almost surely

    $$
    \mathbb P\bigl(|\Delta_A(h)| \ge s \,\big|\, (h_x)_{x \in \Lambda \setminus A}\bigr) \le 2 \exp\Bigl(-\frac{s^2}{8 \epsilon^2 |A|}\Bigr) .
    $$

3. Under the same assumptions, for $A, B \subseteq \Lambda$ with symmetric difference $D \ne \emptyset$ and $s \ge 0$,

    $$
    \mathbb P\bigl(|\Delta_A(h) - \Delta_B(h)| \ge s\bigr) \le 2 \exp\Bigl(-\frac{s^2}{8 \epsilon^2 |D|}\Bigr) .
    $$

## Depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md)

## Proof depends on

- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md)

## Expansion

A good expansion adds the bound for the supremum of $|\Delta_A(h)|/|\partial A|$ over the connected sets $A$ with connected complement that contain a given site, for $d \ge 3$.

## Sources

- J. Ding and Z. Zhuang, "Long range order for random field Ising and Potts models", *Communications on Pure and Applied Mathematics* 77 (2024), 37–51, [doi:10.1002/cpa.22127](https://doi.org/10.1002/cpa.22127), in the numbering of arXiv:2110.04531v1, <https://arxiv.org/abs/2110.04531v1>: Section 3.1, Lemma 3.1, (10) and (11), for items 2 and 3, and Section 3.2, (16), for the identity behind item 1 (not read; unverified).

Item 1 follows from (16) by a sum over the configurations in $E_A$. Item 3 is the unconditional form of (11).
