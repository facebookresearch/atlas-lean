# Adams filtration detection of multiplication by p

In the mod-$p$ Adams spectral sequence for $\mathbb{S}$, the class $h_0 \in \operatorname{Ext}^{1,1}$ ($p = 2$) or $a_0 = [\tau_0] \in \operatorname{Ext}^{1,1}$ ($p > 2$) detects multiplication by $p \in \pi_0^s$, so $h_0$- or $a_0$-towers on $E_\infty$ witness nontrivial order-$p$ extensions.

Let $p$ be a prime, and write $q_0 \in E_2^{1,1} = \operatorname{Ext}_{\mathcal{A}_p}^{1,1}(\mathbb{F}_p, \mathbb{F}_p)$ for $h_0 = [\xi_1]$ when $p = 2$ and $a_0 = [\tau_0]$ when $p$ is odd.

1. In the canonical Adams resolution $Y_1 = \operatorname{fib}(\mathbb{S} \to H\mathbb{F}_p) \to \mathbb{S}$, the map $p \cdot \mathrm{id}_{\mathbb{S}} \colon \mathbb{S} \to \mathbb{S}$ induces zero on $H^*(-; \mathbb{F}_p)$ and therefore lifts to $\mathbb{S} \to Y_1$, where its image in $E_1^{1,1} = \pi_0(K_1) = \operatorname{Hom}_{\mathcal{A}_p}^1(F_1, \mathbb{F}_p)$ represents $q_0$ (corresponding to the Bockstein $\operatorname{Sq}^1$ for $p=2$ or $\beta$ for odd $p$ on the mod-$p$ Moore spectrum $\mathbb{S}/p$).
2. Consequently, $q_0$ is a permanent cycle detecting $p \in (\pi_0^s)_p^\wedge$, and for any class $x \in F^s (\pi_k^s)_p^\wedge$ detected by $\bar{x} \in E_\infty^{s, s+k}$, the element $p x$ lies in $F^{s+1} (\pi_k^s)_p^\wedge$ with image

$$
\overline{px} = q_0 \cdot \bar{x} \in E_\infty^{s+1, s+k+1}.
$$

3. In particular, if $E_\infty^{s, s+k}$ consists of $m$ nonzero copies of $\mathbb{F}_p$ in consecutive filtrations $s_0, s_0+1, \dots, s_0+m-1$ linked by $q_0$-multiplications ($q_0 \cdot \bar{x}_i = \bar{x}_{i+1}$ for $0 \le i < m - 1$), then $(\pi_k^s)_p^\wedge \cong \mathbb{Z}/p^m$ (and an infinite $q_0$-tower $\{q_0^s : s \ge 0\}$ with no other classes in that stem yields $\mathbb{Z}_p$).

## Depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Convergence and vanishing line of the Adams spectral sequence](adams-spectral-sequence-convergence.md)
- [Mod-p Adams resolution of a spectrum](adams-resolution.md)

## Proof depends on

- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Convergence and vanishing line of the Adams spectral sequence](adams-spectral-sequence-convergence.md)
- [Mod-p Adams resolution of a spectrum](adams-resolution.md)

## Sources

- J. F. Adams, [“On the structure and applications of the Steenrod algebra”](https://doi.org/10.1007/BF02564578), *Commentarii Mathematici Helvetici* **32** (1958), 180–214, Section 2 and Section 3.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 2, Section 2.1, and Chapter 3, Section 3.1.
