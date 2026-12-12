# Canonical energy of one Ising bond

Let the simple graph have vertices $1,2$ and precisely the undirected edge $\{1,2\}$ (open ends). A state is an ordered pair $s=(s_1,s_2)\in\{-1,+1\}^2$. The field is zero; fix $J>0$ and $k_B>0$. The energy of the whole pair is $E(s)=-J s_1s_2$. At inverse temperature $b>0$ let $Z_J(b)$ be the sum of its four Boltzmann weights and $U_J(b)$ its canonical mean energy. Then

$$
Z_J(b)=4\cosh(bJ),\qquad U_J(b)=-J\tanh(bJ)=-\frac{d}{db}\log Z_J(b).
$$

For $T>0$ set $\beta(T)=1/(k_BT)$. As $T\to\infty$, $U_J(\beta(T))\to0$; as $T\to0^+$, $U_J(\beta(T))\to-J$. The pair's free energy $-k_BT\log Z_J(\beta(T))$ is real analytic on $T>0$, so there is no finite-temperature thermodynamic singularity in this model.

## Enumeration

The [finite-graph Hamiltonian](ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/hamiltonian.md) uses unit coupling and represents each spin by a Boolean: true is $+1$, false is $-1$. On this one-edge graph at zero field, $E(s)$ is $J$ times that Hamiltonian. Thus the [finite-graph partition function](ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-z.md) is evaluated at $bJ$, not $b$. Equivalently, the [Hamiltonian with explicit coupling](ising-hamil-general.md) takes coupling $J$ and the identically zero field. In either convention each edge occurs once: there is no wraparound bond.

| Microstate $(s_1,s_2)$ | Energy | Weight |
|---|---:|---:|
| $(+1,+1)$ | $-J$ | $e^{bJ}$ |
| $(+1,-1)$ | $+J$ | $e^{-bJ}$ |
| $(-1,+1)$ | $+J$ | $e^{-bJ}$ |
| $(-1,-1)$ | $-J$ | $e^{bJ}$ |

Use the [energy histogram](canonical-energy-histogram.md) with two labels: equal spins have energy $-J$, and unequal spins have energy $+J$. The table gives counts $(2,2)$. Summing weights gives $Z_J(b)=2e^{bJ}+2e^{-bJ}>0$. Multiplying each level energy by its total weight and normalizing gives the direct mean:

$$
U_J(b)=\frac{2(-J)e^{bJ}+2(+J)e^{-bJ}}{2e^{bJ}+2e^{-bJ}}=-J\tanh(bJ).
$$

Independently, differentiate the log of the normalizer with respect to $b$, holding $J$ fixed. The chain rule contributes the factor $J$:

$$
-\frac{Z_J'(b)}{Z_J(b)}=-\frac{4J\sinh(bJ)}{4\cosh(bJ)}=-J\tanh(bJ).
$$

For an interior check, take $bJ=\log 2$. The aligned level has total weight $4$, the unequal level has total weight $1$, so $Z_J=5$ and $U_J=-3J/5$. Dividing by the number of sites here would give the energy per site, a different observable.

## Temperature checks

Put $q=e^{-2bJ}$. The direct mean is $-J(1-q)/(1+q)$. For $b=\beta(T)$, high temperature gives $b\to0^+$ and $q\to1$; low temperature gives $b\to\infty$ and $q\to0$. In the first limit all four states have probability $1/4$. In the second, the two aligned ground states each approach mass $1/2$ and the unequal states approach zero. The low-temperature assertion is a one-sided limit, not substitution of $T=0$.

The two exponential terms defining $Z_J$ are real analytic and their sum is strictly positive on the real axis. Composing with $T\mapsto1/(k_BT)$ and then the real logarithm is therefore analytic on $T>0$. This argument says nothing about the limit of a growing sequence of lattices.

## Depends on

- [Finite-graph Ising Hamiltonian](ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/hamiltonian.md)
- [Finite-graph Ising partition function](ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-z.md)
- [Mean energy in a finite canonical ensemble](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/mean-energy.md)
- [Helmholtz free energy](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/helmholtz-free-energy.md)

## Proof depends on

- [Finite-graph Ising Hamiltonian](ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/hamiltonian.md)
- [Finite-graph Gibbs weights](ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-weight.md)
- [Canonical probabilities from an energy histogram](canonical-energy-histogram.md): specialize to the equality label and its complement.
- [Ising and canonical partition functions agree](ising-model-on-a-finite-graph/bridges-between-the-statmech-ising-model-and-phy/ising-z-eq-mathematical-partition-functi.md)
- [Log partition derivative equals minus mean energy](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/deriv-log-partition-function.md)

## Sources

- David Tong, *Statistical Physics*, [§5.2, equations (5.192)–(5.193)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S5.html#SS2): Ising pair energy, ferromagnetic sign and configuration sum. The table specializes those equations to a graph with just one edge.
- Tong, [§1.3.1–1.3.2, equations (1.21)–(1.25)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS1): canonical weights and log differentiation; [§5.2.3, “Validity of Mean Field Theory”](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S5.html#SS2.SSS3): finite sums and analyticity versus the thermodynamic limit.
