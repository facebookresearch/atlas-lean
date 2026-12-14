# Uniform approximation by a finite-range long attraction

A physical attraction of sufficiently large finite range approximates the ideal quadratic-attraction transform uniformly on compact parameter sets. The error is quantitative and uniform over all earlier attraction ranges and over arbitrarily small positive added masses.

Fix an admissible core parameter $t$ and a compact set $D\subset(0,\infty)\times\mathbb{R}$. Let

$$
\phi_0=\psi_t-t\sum_j\alpha_jw_{R_j},
\qquad
1\leq R_j\leq R_0,
\qquad
\alpha_j\geq0,
$$

where the sum may be empty, finite, or countably infinite. Let $a>0$ satisfy

$$
\sum_j\alpha_j+a\leq A+1.
$$

There are constants $C_{D,t},K_{D,t}<\infty$ such that, whenever $R_0\geq2$ and $R/R_0\geq K_{D,t}$,

$$
\sup_{(\beta,h)\in D}
\left|Q_{\phi_0-taw_R}(\beta,h)-(T_aQ_{\phi_0})(\beta,h)\right|
\leq C_{D,t}\sqrt{\frac{R_0}{R}}.
$$

The constants are independent of $R_0$, the number and values of the reference ranges, the reference masses, and the positive mass $a$.

The comparison partitions space into boxes of an intermediate side $s\asymp\sqrt{R_0R}$. Deleting reference interactions between boxes costs $O(R_0/s)$ in pressure, while replacing the new kernel by cellwise suprema or infima costs $O(s/R)$. The occupation and perturbation bounds control both errors uniformly, including at coexistence parameters and without selecting a maximizing phase.

## Depends on

- [Stable bounded radial potential family and thermodynamic functions](stable-bounded-radial-family-and-thermodynamic-functions.md)
- [Ideal-attraction transform and pressure supports](ideal-attraction-transform-and-pressure-supports.md)

## Proof depends on

- [Uniform occupation and attraction-perturbation bounds](uniform-occupation-and-attraction-perturbation-bounds.md)

## Sources

- OpenAI, *A radial continuum phase transition with algebraic decay* (24 September 2026), Section 5 and Theorem 5.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-radial-continuum-phase-transition-with-algebraic-decay-September-24-2026/paper.pdf). The source is a preprint; no published version is listed.
