# Uniform occupation and attraction-perturbation bounds

The quadratic stability of the bounded-core radial family gives volume-independent exponential moments for local particle counts. These moments control arbitrary signed changes of the interaction by the absolute cellwise interaction difference and make attraction tails uniformly small in pressure.

Partition space into half-open cubes $C_i$ of side $1/4$, and let $n_i$ be the number of particles in $C_i$. Consider finite-volume pair interactions

$$
v(x,y)=c(x,y)\psi_t(|x-y|)-K(x,y),
$$

where $0\leq c\leq1$, $c(x,y)=1$ within each small cell, $K\geq0$, and the matrix

$$
J_{ij}:=\sup_{x\in C_i,\,y\in C_j}K(x,y)
$$

has uniformly bounded row sums as in the stable radial family. For every compact parameter set $D\subset(0,\infty)\times\mathbb{R}$, there are constants $C_{\exp},C_1<\infty$ such that every corresponding grand-canonical measure satisfies

$$
\sup_i\mathbb{E}\exp\!\left(\frac{\beta t^2}{32}n_i^2\right)\leq C_{\exp},
\qquad
\sup_{i,j}\mathbb{E}[n_in_j]\leq C_1,
$$

uniformly over the volume and all permitted deletions and interpolations of the interaction.

If $v_\theta=(1-\theta)v_0+\theta v_1$ stays in this class and

$$
|v_1(x,y)-v_0(x,y)|\leq J^{\mathrm{diff}}_{ij}
\quad(x\in C_i,\ y\in C_j),
$$

then its finite-volume grand partition functions obey

$$
|\log\Xi^{v_1}(\beta,h)-\log\Xi^{v_0}(\beta,h)|
\leq\frac{\beta C_1}{2}\sum_{i,j}J^{\mathrm{diff}}_{ij}.
$$

In particular, for an admissible attraction series and its truncation

$$
\phi=\psi_t-t\sum_j\alpha_jw_{R_j},
\qquad
\phi_k=\psi_t-t\sum_{j\leq k}\alpha_jw_{R_j},
\qquad
m_k=\sum_{j>k}\alpha_j,
$$

one has, on every compact $D$,

$$
0\leq Q_\phi-Q_{\phi_k}\leq C_{D,t}m_k.
$$

The same normalized bound holds in finite cubes, uniformly in all attraction ranges.

## Depends on

- [Stable bounded radial potential family and thermodynamic functions](stable-bounded-radial-family-and-thermodynamic-functions.md)

## Sources

- OpenAI, *A radial continuum phase transition with algebraic decay* (24 September 2026), Section 3, Proposition 3.1 and Corollaries 3.2 and 3.3, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-radial-continuum-phase-transition-with-algebraic-decay-September-24-2026/paper.pdf). The source is a preprint; no published version is listed.
