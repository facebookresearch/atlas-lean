# Stable bounded radial potential family and thermodynamic functions

Let $M_L$ be the largest number of mutually unit-separated points in $[0,L]^3$. Then the limit

$$
p=\lim_{L\to\infty}\frac{M_L}{L^3}
$$

exists and is positive. Put $A=3/(2p)$ and $b=1/4$.

Define the smooth transition function

$$
\chi(s)=
\begin{cases}
0,&s\leq0,\\
\dfrac{e^{-1/s}}{e^{-1/s}+e^{-1/(1-s)}},&0<s<1,\\
1,&s\geq1,
\end{cases}
$$

and set

$$
I_w=\int_{\mathbb R^3}\chi(2-2|y|^2)\,dy,
\qquad
w(x)=\frac{\chi(2-2|x|^2)}{I_w},
\qquad
w_R(x)=R^{-3}w(x/R).
$$

Thus $I_w>0$, and $w$ is a fixed normalized, nonnegative, smooth radial bump supported in the closed unit ball. This page concerns this fixed bump, not an arbitrary radial kernel.

For $t\geq1$, put $\ell_t=e^{-t}$ and $\Delta=10^{-3}$. The bounded continuous core $\psi_t$ equals $t^2$ on

$$
[0,\ell_t]\cup[(1+\Delta)\ell_t,1],
$$

vanishes on

$$
[(1+\Delta/3)\ell_t,(1+2\Delta/3)\ell_t]
\cup[1+1/t,\infty),
$$

and is affine on the intervening intervals.

For comparison with the construction’s constants, set

$$
M=\|w\|_\infty(2/b+5)^3\,t(A+1).
$$

Here **admissible $t$** means

$$
t>1,\qquad \frac{t^2}{8}\geq8M,
\qquad \frac{t}{3456}>4(A+1).
$$

The potential family is indexed by nonnegative summable masses $(\alpha_j)$ and ranges $R_j\geq1$:

$$
\phi_{t,\alpha,R}(r)
=\psi_t(r)-t\sum_j\alpha_j w_{R_j}(r),
\qquad
\sum_j\alpha_j\leq A+1.
$$

The index set may be empty, finite or countable. Every such potential is bounded, continuous and radial. Under the row condition

$$
\frac{2197\,t\,I_w^{-1}}{2}\sum_j\alpha_j\leq\frac{t^2}{8},
$$

every finite configuration satisfies

$$
U^\phi(x_1,\ldots,x_N)
:=\sum_{1\leq i<j\leq N}\phi(|x_i-x_j|)
\geq-\frac{t^2}{2}N.
$$

If $t\geq1$ and $\sum_j\alpha_jR_j^{1/32}<\infty$, then there is $C>0$ such that

$$
|\phi(r)|\leq Cr^{-3-1/32}\qquad(r\geq1).
$$

For $\Lambda_L=[0,L]^3$, define

$$
Z^\phi_{L,N}(\beta)
:=\frac{1}{N!}\int_{\Lambda_L^N}e^{-\beta U^\phi(x_1,\ldots,x_N)}\,dx_1\cdots dx_N.
$$

The normalized canonical thermodynamic function and pressure are

$$
H_\phi(\beta,d)
=-\lim_{\substack{L\to\infty\\N/L^3\to d}}
\frac{1}{tL^3}\log Z^\phi_{L,N}(\beta),
$$

and

$$
Q_\phi(\beta,h)
=\limsup_{L\to\infty}\frac{1}{tL^3}
\log\sum_{N\geq0}e^{thN}Z^\phi_{L,N}(\beta).
$$

If $t\geq1$, $d\geq0$, $\beta\geq0$ and

$$
\frac{2197\,t\,I_w^{-1}}{2}\sum_j\alpha_j\leq\frac{t^2}{16},
$$

then the canonical limit exists and is finite. For each $d\geq0$, $H_\phi(\cdot,d)$ is concave on $(0,\infty)$; for $d>0$ it satisfies

$$
H_\phi(\beta,d)=\sup_{h\in\mathbb R}\{hd-Q_\phi(\beta,h)\}.
$$

## Depends on

- [Canonical radial Gibbs weight in a finite box](canonical-radial-weight.md)

## Expansion

Split this section-level node into low-level pages for:

- the core, fixed bump, potential family, partition function, canonical thermodynamic function and pressure definitions;
- the positive unit-separated packing-density limit;
- stability of the potential family;
- algebraic decay of the potential family;
- existence and finiteness of the canonical thermodynamic limit;
- concavity of the canonical thermodynamic function; and
- canonical–grand-canonical duality.

Each result page should state one of the checked declarations named below.

## Sources

- Checked Lean definitions of the core in [`BoundedCore.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/BoundedCore.lean#L30-L39), of the fixed normalized bump in [`RadialKernel.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/RadialKernel.lean#L12-L49), and of `familyPotential` together with its continuity, boundedness and outer sign in [`ScaledKernels.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/ScaledKernels.lean#L50-L119).
- Checked packing results [`packingDensity_pos`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/PackingLimit.lean#L208-L212) and [`packingDensity_limit`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/PackingLimit.lean#L244-L270).
- Checked stability and algebraic decay theorems [`stable_familyPotential` and `decay_familyPotential`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/LatticeStability.lean#L232-L256).
- Checked canonical limit and concavity theorems [`familyCanonicalThermo_spec` and `canonicalThermo_concave`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/CanonicalLimit.lean#L277-L308), and the dual formula [`canonical_dual_sup`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/RadialTransition/Main.lean#L10-L22).
- OpenAI, *A radial continuum phase transition with algebraic decay* (24 September 2026), Section 2, Lemma 2.1 and Propositions 2.3 and 2.6, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-radial-continuum-phase-transition-with-algebraic-decay-September-24-2026/paper.pdf). This is an unrefereed preprint and is cited only beside the checked declarations above.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
