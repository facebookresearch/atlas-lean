# Low-stem odd-prime Adams E2-page

For every odd prime $p$, $\operatorname{Ext}_{\mathcal{A}_p}^{s,t}(\mathbb{F}_p, \mathbb{F}_p)$ has $\mathbb{F}_p\{a_0^s\}$ in stem $0$, vanishes for $0 < t - s < 2p - 3$, and equals $\mathbb{F}_p\{[\xi_1]\}$ in $(1, 2p-2)$. Thus stem $3$ is $\mathbb{F}_3$ at $p = 3$ and vanishes for all $p \ge 5$.

Let $p$ be an odd prime. In the Milnor dual Steenrod algebra $\mathcal{A}_* = \mathbb{F}_p[\xi_1, \xi_2, \dots] \otimes \Lambda_{\mathbb{F}_p}(\tau_0, \tau_1, \dots)$, the lowest-degree positive generators are $\tau_0$ in degree $1$ (primitive, dual to $\beta$), $\xi_1$ in degree $2p - 2$ (primitive, dual to $P^1$), and $\tau_1$ in degree $2p - 1$ (with $\bar{\Delta}(\tau_1) = \xi_1 \otimes \tau_0$). Computing the cohomology of the cobar complex $C^*(\mathcal{A}_*)$ in low stems gives:

1. **Stem $t - s = 0$:** $\operatorname{Ext}_{\mathcal{A}_p}^{s, s}(\mathbb{F}_p, \mathbb{F}_p) = \mathbb{F}_p\{a_0^s\}$ for every $s \ge 0$, where $a_0 = [\tau_0] \in \operatorname{Ext}_{\mathcal{A}_p}^{1, 1}(\mathbb{F}_p, \mathbb{F}_p)$.
2. **First vanishing gap:** for every integer $k$ with $1 \le k < 2p - 3$ and every $s \ge 0$,

$$
\operatorname{Ext}_{\mathcal{A}_p}^{s, s+k}(\mathbb{F}_p, \mathbb{F}_p) = 0.
$$

3. **First positive odd-primary stem $t - s = 2p - 3$ and second gap:** $\operatorname{Ext}_{\mathcal{A}_p}^{1, 2p-2}(\mathbb{F}_p, \mathbb{F}_p) = \mathbb{F}_p\{h_0\}$ where $h_0 = [\xi_1]$, and $\operatorname{Ext}_{\mathcal{A}_p}^{s, s + 2p - 3}(\mathbb{F}_p, \mathbb{F}_p) = 0$ for all $s \neq 1$ (because $d[\tau_1] = \pm [\xi_1 \mid \tau_0]$ kills $a_0 h_0$ at $s = 2$). Moreover, for every integer $k$ in the range $2p - 3 < k < 4p - 5$ and every $s \ge 0$, $\operatorname{Ext}_{\mathcal{A}_p}^{s, s+k}(\mathbb{F}_p, \mathbb{F}_p) = 0$ (blocking all incoming differentials to stem $2p - 3$).
4. **Specializations to stems $1, 2, 3$:**
   - For $p = 3$ ($2p - 3 = 3$): stems $1, 2, 4, 5$ vanish identically for all $s \ge 0$, and stem $3$ has the single nonzero group $E_2^{1, 4} = E_\infty^{1, 4} = \mathbb{F}_3\{[\xi_1]\}$, representing the first odd-primary element $\alpha_1 \in (\pi_3^s)_3^\wedge \cong \mathbb{Z}/3$.
   - For every prime $p \ge 5$ ($2p - 3 \ge 7 > 3$): $\operatorname{Ext}_{\mathcal{A}_p}^{s, s+k}(\mathbb{F}_p, \mathbb{F}_p) = 0$ for all $k \in \{1, 2, 3\}$ and all $s \ge 0$, so $(\pi_k^s)_p^\wedge = 0$ for $k \in \{1, 2, 3\}$.

## Depends on

- [Milnor dual Steenrod algebra](milnor-dual-steenrod-algebra.md)
- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Convergence and vanishing line of the Adams spectral sequence](adams-spectral-sequence-convergence.md)

## Proof depends on

- [Milnor dual Steenrod algebra](milnor-dual-steenrod-algebra.md)
- [Odd-prime Steenrod reduced powers and Adem relations](steenrod-reduced-powers-odd-prime.md)
- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)
- [Convergence and vanishing line of the Adams spectral sequence](adams-spectral-sequence-convergence.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 1, Section 1.2, and Chapter 3, Section 3.2.
- J. W. Milnor, [“The Steenrod algebra and its dual”](https://doi.org/10.2307/1969932), *Annals of Mathematics* **67** (1958), 150–171, Section 4.
