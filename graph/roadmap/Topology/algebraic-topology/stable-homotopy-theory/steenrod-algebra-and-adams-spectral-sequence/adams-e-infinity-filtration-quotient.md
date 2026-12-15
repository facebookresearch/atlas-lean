# Adams E-infinity identification for towers with trivial homotopy limit

Let $p$ be a prime, with $p \ge 2$ including $p = 2$ and excluding $0$, $1$ and composite integers. Given a tower of spectra $X_0 \xleftarrow{f_1} X_1 \xleftarrow{f_2} X_2 \xleftarrow{f_3} \cdots$ indexed by $i \ge 0$ with maps $f_{i+1} \colon X_{i+1} \to X_i$ for $i \ge 0$, define its homotopy inverse limit $\operatorname{holim}_i X_i$ as the fiber of the map $g \colon \prod_i X_i \to \prod_i X_i$ whose $i$th component is the difference between the projection $p_i \colon \prod_j X_j \to X_i$ and the composite $\prod_j X_j \xrightarrow{p_{i+1}} X_{i+1} \xrightarrow{f_{i+1}} X_i$ (Ravenel, Chapter 2, Section 2.1, Definition 2.1.10, pp. 44–45). The empty tower does not occur; the index set includes $0$.

Let $X$ be a spectrum with a [mod-$p$ Adams resolution](classical-adams-spectral-sequence.md) $(X_s, g_s)$ such that $\operatorname{holim}_s X_s$ is contractible. Write $u = t - s$ for integers $s \ge 0$ and $t \in \mathbb{Z}$, including $s = 0$, $t = 0$, negative $t$ and $u = 0$. Then $\bigcap_{s \ge 0} \operatorname{im}(\pi_u(X_s) \to \pi_u(X)) = 0$ in $\pi_u(X)$, and for every $s \ge 0$ and $t \in \mathbb{Z}$,

$$
E_\infty^{s,t} \cong \operatorname{im}(\pi_u(X_s) \to \pi_u(X)) \big/ \operatorname{im}(\pi_u(X_{s+1}) \to \pi_u(X)).
$$

## Depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)

## Proof depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Milnor exact sequence for a tower of spectra](../milnor-exact-sequence-of-a-tower.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 2, Section 2.1, Definition 2.1.10, pp. 44–45, and Lemma 2.1.12, p. 46.
