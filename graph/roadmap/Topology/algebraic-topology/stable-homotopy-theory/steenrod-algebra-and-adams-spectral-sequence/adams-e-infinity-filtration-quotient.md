# Adams E-infinity identification for towers with trivial homotopy limit

Let $p$ be a prime. Let $X$ be a spectrum with a [mod-$p$ Adams resolution](classical-adams-spectral-sequence.md) $(X_s, g_s)$ such that the homotopy inverse limit $\operatorname{holim}_s X_s$ is contractible. Write $u = t - s$ for integers $s \ge 0$ and $t \in \mathbb{Z}$. Then $\bigcap_{s \ge 0} \operatorname{im}(\pi_u(X_s) \to \pi_u(X)) = 0$ in $\pi_u(X)$, and for every $s \ge 0$ and $t \in \mathbb{Z}$,

$$
E_\infty^{s,t} \cong \operatorname{im}(\pi_u(X_s) \to \pi_u(X)) \big/ \operatorname{im}(\pi_u(X_{s+1}) \to \pi_u(X)).
$$

## Depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)

## Proof depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Milnor exact sequence for a tower of spectra](../milnor-exact-sequence-of-a-tower.md)

## Expansion

- Define the homotopy inverse limit $\operatorname{holim}_i X_i$ of a tower of spectra (Ravenel, Section 2.1, Definition 2.1.10).

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 2, Section 2.1, Definition 2.1.10, pp. 44–45, and Lemma 2.1.12, p. 46.
