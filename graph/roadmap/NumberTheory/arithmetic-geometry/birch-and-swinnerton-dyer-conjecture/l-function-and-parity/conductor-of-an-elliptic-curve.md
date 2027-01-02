# Conductor of an elliptic curve over Q

The conductor $N_E = \prod_p p^{f_p(E)}$ of an elliptic curve $E/\mathbb{Q}$ measures ramification of its $\ell$-adic Tate module at bad primes, combining the tame exponent $\varepsilon_p \in \{0, 1, 2\}$ and the wild Swan exponent $\delta_p$.

Let $E$ be an elliptic curve over $\mathbb{Q}$ with minimal discriminant $\Delta_{\min}(E) \in \mathbb{Z} \setminus \{0\}$. For each rational prime $p$, choose an auxiliary prime $\ell \ne p$ and let $V_\ell = T_\ell(E) \otimes_{\mathbb{Z}_\ell} \mathbb{Q}_\ell$ be the rational $\ell$-adic Tate module, regarded as a representation of the decomposition group $G_{\mathbb{Q}_p}$ with inertia subgroup $I_p$. The **local conductor exponent** of $E$ at $p$ is the nonnegative integer

$$
f_p(E) = \varepsilon_p(E) + \delta_p(E),
$$

where $\varepsilon_p(E) = \dim_{\mathbb{Q}_\ell}(V_\ell / V_\ell^{I_p})$ is the tame part and $\delta_p(E) \ge 0$ is the Swan (wild ramification) conductor exponent of $V_\ell(E)$ at $p$. Both $f_p(E)$ and $\delta_p(E)$ are independent of the choice of $\ell \ne p$:

- $f_p(E) = 0$ if and only if $E$ has good reduction at $p$;
- $f_p(E) = 1$ if and only if $E$ has multiplicative reduction at $p$;
- $f_p(E) = 2 + \delta_p(E) \ge 2$ if and only if $E$ has additive reduction at $p$, with $\delta_p(E) = 0$ for every prime $p \ge 5$ (and $f_p(E) \le 5$ for $p = 3$, $f_p(E) \le 8$ for $p = 2$).

The **conductor** of $E$ is the positive integer

$$
N_E = \prod_{p} p^{f_p(E)},
$$

which has the same prime divisors as $\Delta_{\min}(E)$ and satisfies Ogg–Saito's formula $f_p(E) = v_p(\Delta_{\min}(E)) + 1 - m_p$ at every prime $p$, where $m_p$ is the number of irreducible components (without multiplicity) of the special fiber over $\bar{\mathbb{F}}_p$ of the minimal regular model of $E/\mathbb{Q}_p$.

## Depends on

- [Artin Conductor](../../../../RingTheory/ramification/finite-ramification-conductors/artin-conductor.md), for the Artin conductor of a local Galois representation
- [Swan Conductor](../../../../RingTheory/ramification/finite-ramification-conductors/swan-conductor.md), for the wild Swan conductor exponent $\delta_p$
- [Rational Tate modules](../../../algebraic-number-theory/galois-representations/tate-modules/rational-tate-module.md), for the rational $\ell$-adic Tate module $V_\ell(E)$
- [Global minimal Weierstrass model over Q](../invariants-and-conjecture/global-minimal-weierstrass-model-over-q.md), for the minimal discriminant $\Delta_{\min}(E)$
- [Kodaira–Néron classification of special fibers and Tate's algorithm](../invariants-and-conjecture/kodaira-neron-reduction-classification.md), for the number $m_p$ of components of the special fiber of the minimal regular model

## Proof depends on

- [Artin Conductor](../../../../RingTheory/ramification/finite-ramification-conductors/artin-conductor.md), for $f_p = \varepsilon_p + \delta_p$
- [Swan Conductor](../../../../RingTheory/ramification/finite-ramification-conductors/swan-conductor.md), for vanishing of wild ramification when $p \ge 5$
- [Néron–Ogg–Shafarevich criterion, easy direction](../../../../AlgebraicGeometry/elliptic-curves/reduction-and-integral-models/good-reduction-torsion-unramified.md), showing $f_p(E) = 0$ at primes of good reduction
- [Kodaira–Néron classification of special fibers and Tate's algorithm](../invariants-and-conjecture/kodaira-neron-reduction-classification.md), for Ogg–Saito's formula and the multiplicative/additive cases

## Sources

- Joseph H. Silverman, [*Advanced Topics in the Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-1-4612-0851-8), GTM 151, Springer, 1994, Chapter IV, §§10–11, Definition IV.10.2, Theorem IV.10.4, and Theorem IV.11.1, pp. 380–393.
