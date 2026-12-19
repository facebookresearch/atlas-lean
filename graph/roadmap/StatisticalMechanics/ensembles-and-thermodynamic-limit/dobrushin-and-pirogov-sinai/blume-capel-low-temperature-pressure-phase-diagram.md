# Low-temperature pressure phase diagram of the Blume–Capel model

At sufficiently low temperature, the Blume–Capel pressure is the maximum of three $C^1$ truncated pressures, and their $C^1$ crossing curves are first-order coexistence lines.

Use the Blume–Capel Hamiltonian and Peierls constant $\rho=5^{-d}$. Its constant zero-field ground states are $\eta^+$, $\eta^0$, and $\eta^-$. Let

$$
U=\{(\lambda,h):|\lambda|\le\rho/8,\ |h|\le\rho/8\}.
$$

For the constants from the stable-weight construction, let $\ell_0$ be the smallest support size among the Blume–Capel contours used in the expansions and put

$$
\varepsilon=D3^d\eta(\tau,\ell_0).
$$

Take $\beta$ large enough that $\varepsilon<\rho/32$, choose

$$
2\varepsilon<\delta<\rho/16,
$$

and set

$$
\breve U
 =\{(\lambda,h):|\lambda|<\rho/8-\delta,\ |h|<\rho/8\}.
$$

Restrict $U_\beta^q$ to $\breve U$. The equality $\widehat\psi^+=\widehat\psi^-$ is exactly $h=0$. There is a unique $C^1$ function

$$
h_*(\lambda),
\qquad
-\rho/8+\delta<\lambda<\rho/8-\delta,
$$

such that $\widehat\psi^+(\lambda,h_*(\lambda))=\widehat\psi^0(\lambda,h_*(\lambda))$, with

$$
|h_*(\lambda)+\lambda|<\delta,
\qquad
|h_*'(\lambda)+1|\le2\varepsilon.
$$

By spin-flip symmetry, $\widehat\psi^-=\widehat\psi^0$ on $h=-h_*(\lambda)$. More precisely,

$$
U_\beta^+
 =\{(\lambda,h)\in\breve U:h\ge\max\{h_*(\lambda),0\}\},
\qquad
U_\beta^-
 =\{(\lambda,h)\in\breve U:(\lambda,-h)\in U_\beta^+\},
$$

and $U_\beta^0$ is the closure in $\breve U$ of
$\breve U\setminus(U_\beta^+\cup U_\beta^-)$. The three $C^1$ coexistence curves bound these regions and meet at one triple point.

**Theorem (low-temperature pressure phase diagram).** There is $\beta_0<\infty$ such that, for every $\beta>\beta_0$ and $(\lambda,h)\in\breve U$,

$$
\psi(\lambda,h)
 =\max_{q\in\{+,0,-\}}\widehat\psi^q(\lambda,h).
$$

The pressure is $C^1$ in the interior of each $U_\beta^q$. Along every coexistence line, its right derivative in $h$ is strictly larger than its left derivative. Along each $+$/0 and $-$/0 coexistence line, its right derivative in $\lambda$ is also strictly larger than its left derivative. Thus all three lines are first-order transitions. Their position and slope relative to the zero-temperature lines obey the displayed bounds $|h_*(\lambda)+\lambda|<\delta$ and $|h_*'(\lambda)+1|\le2\varepsilon$.

## Depends on

- [Blume–Capel model, ground-state energies, and Peierls constant](blume-capel-model-ground-state-energies-and-peierls-constant.md): the Hamiltonian, thermodynamic pressure, ground states, $\rho$, and $U$
- [A maximizing truncated phase recovers the original contour model](maximizing-truncated-phase-recovers-original-contour-weights.md): equality of the physical pressure with the maximizing truncated pressure
- [Truncated Blume–Capel weights are uniformly stable](truncated-blume-capel-weights-are-uniformly-stable.md): $C^1$ bounds for the truncated pressures

## Proof depends on

- [A maximizing truncated phase recovers the original contour model](maximizing-truncated-phase-recovers-original-contour-weights.md): identification of the physical and truncated pressures in stable regions
- [Truncated Blume–Capel weights are uniformly stable](truncated-blume-capel-weights-are-uniformly-stable.md): construction and convergence of the truncated pressures
- [Exponentially stable contour weights give a convergent pressure](tau-stable-contour-weights-give-a-convergent-pressure.md): equation (7.95), the derivative bound $|\partial\widehat g^q|\le\varepsilon$
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): the $C^1$ graphs solving the equal-pressure equations after (7.96)

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 7, §§7.4.4–7.4.5, Theorem 7.36, and equations (7.91)–(7.97), [public Chapter 7 PDF](https://www.unige.ch/~velenik/smbook/Pirogov-Sinai_Theory.pdf), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
