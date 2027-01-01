# Uniform occupation and attraction-perturbation bounds

Use the fixed bump, $b=1/4$, and the admissible parameter $t$ from [the stable radial family](stable-bounded-radial-family-and-thermodynamic-functions.md). Its cell majorant has row sums bounded by

$$
M=\|w\|_\infty(2/b+5)^3\,t(A+1),
$$

and admissibility includes $M\leq(t^2/8)/8$.

The estimate has the following finite-cell form. Let $I$ be a nonempty finite set of cells, let each cell space $X_i$ have diameter at most $1$ and carry a finite reference measure $\nu_i$ of mass at most $V$, and let $n_i$ be its particle count. Let $v_{ij}$ be continuous symmetric pair interactions. Suppose a nonnegative symmetric matrix $J$ satisfies

$$
\sum_jJ_{ij}\leq\frac{t^2/8}{8}
$$

for every $i$, and

$$
\psi_t(|x-y|)-J_{ii}\leq v_{ii}(x,y),
\qquad
-J_{ij}\leq v_{ij}(x,y).
$$

For the log-fugacity $z\in\mathbb R$, the reference measure on the particle states $\coprod_{n\geq0}X_i^n$ of cell $i$ gives its $n$-particle sector the measure

$$
\frac{e^{zn}}{n!}\,\nu_i^{\otimes n}.
$$

Let $\Pi_z$ be the product of these cell measures. For a state $x=(x_i)_{i\in I}$, with particles $x_{i,1},\ldots,x_{i,n_i}$ in cell $i$, define

$$
U^v(x)
=\sum_i\sum_{1\leq a<b\leq n_i}v_{ii}(x_{i,a},x_{i,b})
+\frac12\sum_{i\ne j}\sum_{a=1}^{n_i}\sum_{b=1}^{n_j}
  v_{ij}(x_{i,a},x_{j,b}).
$$

For $\beta>0$, set

$$
\mathcal Z_v=\int e^{-\beta U^v(x)}\,d\Pi_z(x),
\qquad
\mu_v(dx)=\mathcal Z_v^{-1}e^{-\beta U^v(x)}\,d\Pi_z(x).
$$

Then, for every cell $i$,

$$
\int\exp\!\left(\frac{\beta(t^2/8)}{4}n_i^2\right)d\mu_v
\leq
\exp\!\left(\frac{16}{15}V e^{z+\beta t^2/2}\right)
$$

and

$$
\int n_i^2\,d\mu_v
\leq
C_2(t,\beta,V,z)
:=\frac{\exp\!\left(\frac{16}{15}V e^{z+\beta t^2/2}\right)}
{\beta(t^2/8)/4}.
$$

If another interaction $\widetilde v$ satisfies the same hypotheses and

$$
|\widetilde v_{ij}(x,y)-v_{ij}(x,y)|\leq K_{ij},
\qquad K_{ij}\geq0,
$$

then their partition functions obey

$$
\left|\log\mathcal Z_v-\log\mathcal Z_{\widetilde v}\right|
\leq\frac{\beta}{2}C_2(t,\beta,V,z)\sum_{i,j}K_{ij}.
$$

Let $c(x)=\lfloor4x\rfloor$, coordinatewise. For a measurable continuum region $A\subset\mathbb R^3$ covered by finitely many cells of this fixed grid, the same bound holds with $V=(1/4)^3=1/64$. Both interactions must be measurable and symmetric, continuous on each pair of cropped cells, and satisfy

$$
\begin{aligned}
\psi_t(|x-y|)-J_{c(x),c(y)}&\leq v(x,y),
&\psi_t(|x-y|)-J_{c(x),c(y)}&\leq\widetilde v(x,y)
&&\text{if }c(x)=c(y),\\
-J_{c(x),c(y)}&\leq v(x,y),
&-J_{c(x),c(y)}&\leq\widetilde v(x,y)
&&\text{for all }x,y,
\end{aligned}
$$

with the same nonnegative symmetric row-sum majorant $J$ as above and with the displayed pointwise $K$-bound.

For the deletion form, partition the fixed grid cells into blocks by a map $g$, and write the full radial interaction as $\phi+\chi$. Suppose $\phi$ and $\chi$ are continuous, $J_0,J_1,W$ are nonnegative cell-pair majorants, $J_0+J_1$ is symmetric with row sums at most $(t^2/8)/8$, and

$$
\psi_t(|x-y|)-(J_0)_{c(x),c(y)}\leq\phi(|x-y|),
\qquad
-(J_1)_{c(x),c(y)}\leq\chi(|x-y|),
\qquad
|\phi(|x-y|)|\leq W_{c(x),c(y)}
$$

for all $x,y$. Keep $\phi+\chi$ within each block and delete only $\phi$ between different blocks. The resulting interaction is

$$
\widetilde v(x,y)=
\begin{cases}
\phi(|x-y|)+\chi(|x-y|),&g(c(x))=g(c(y)),\\
\chi(|x-y|),&g(c(x))\ne g(c(y)),
\end{cases}
$$

and the continuum logarithmic partition-function difference is bounded by the preceding formula with

$$
K_{ij}=
\begin{cases}
0,&g(i)=g(j),\\
W_{ij},&g(i)\ne g(j).
\end{cases}
$$

## Depends on

- [Stable bounded radial potential family and thermodynamic functions](stable-bounded-radial-family-and-thermodynamic-functions.md)

## Expansion

Split this section-level node into separate low-level pages for the finite-cell exponential-moment bound, the finite-cell second-moment bound, the finite-cell logarithmic perturbation bound, the continuum-grid perturbation bound, and the block-deletion bound.

## Sources

- Checked row-sum estimate [`familyCellMajorant_row`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/LatticeStability.lean#L182-L200).
- Checked definitions of the log-fugacity particle measure in [`ParticleMeasure.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/ParticleMeasure.lean#L21-L51), the Gibbs normalizer and measure in [`BoltzmannMeasure.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/BoltzmannMeasure.lean#L14-L18), and the cell energy in [`CellInteractions.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/CellInteractions.lean#L19-L21) and [`CellInteractions.lean` lines 252–253](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/CellInteractions.lean#L252-L253).
- Checked exponential-moment result [`pairCell_exponential_moment`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/CellInteractions.lean#L273-L291), built from [`uniform_cell_exponential_moment`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/CellMoments.lean#L130-L143).
- Checked second-moment and logarithmic perturbation bounds [`pairCell_second_moment` and `pairCell_log_perturbation`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/CellDifferences.lean#L177-L231).
- Checked continuum-grid perturbation and deletion bounds [`pairGrand_grid_perturbation` and `deletedPair_grid_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/DeletedInteractions.lean#L16-L35) and [`DeletedInteractions.lean` lines 103–117](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/DeletedInteractions.lean#L103-L117), with $V=1/64$ in [`localMomentBound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/PressureContinuity.lean#L114-L118).
- OpenAI, *A radial continuum phase transition with algebraic decay* (24 September 2026), Section 3, Proposition 3.1 and Corollaries 3.2 and 3.3, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-radial-continuum-phase-transition-with-algebraic-decay-September-24-2026/paper.pdf). This is an unrefereed preprint and is cited only beside the checked declarations above.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
