# Logarithmic bound on smoothed selected densities with actual rows

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $d,m,r,q$ be natural numbers with $m,r,q\ge1$, $m+r<d-1$ and $r\ge q$. Let $\mathcal W$ be a countable measurable space with measurable singletons, and let $P$ be a probability measure on $(S^{d-1}\times\mathcal W)\times(\mathbb R^d)^m$, the joint law of a signal $S$, a message $W$ and $m$ rows $X$, whose row information

$$
I=D\bigl(P\,\big\|\,P_{S,W}\otimes\gamma_m\bigr)
$$

is finite, where $P_{S,W}$ is the law of $(S,W)$ and $\gamma_m$ the law of $m$ independent standard Gaussian rows. For every $w\in\mathcal W$ let $\rho_w$ be a finite measure on $S^{d-1}$ and $B_w,D_w>0$ constants such that every closed ball of radius $t>0$ centred anywhere in $\mathbb R^d$ has $\rho_w$-mass at most $B_wt^{m+r}$ and at most $D_wt^{d-1}$. Put

$$
C_w=e^{9d}B_w\bigl(1+\max(0,\log(D_w/B_w))\bigr),
$$

and suppose that $(s,w)\mapsto\log(1+C_w)$ is integrable under $P_{S,W}$.

Adjoin $r$ rows $Z\sim\gamma_r$ independent of $(S,W,X)$, and put $G=(X,Z)$ and $Y=GS$. With the cube average $D_\delta$ of [the density models](gaussian-projection-density-model.md), for every $\delta>0$,

$$
\mathbb E\log\bigl(1+D_\delta(\rho_W;G,Y)\bigr)\le\frac Iq+\mathbb E\log(1+C_W),
$$

where both expectations are under the law $P\otimes\gamma_r$ of $(S,W,X,Z)$ and the left one is the integral of a nonnegative function.

## Depends on

- [Noiseless Gaussian row and label density models](gaussian-projection-density-model.md)
- [Relative entropy of measures](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

The prerequisites still to be written are listed under Expansion.

## Expansion

Give pages to the development's two ingredients, and list them under Proof depends on:

- the logarithmic moment bound under finite relative entropy: for a probability measure $P$ on $\mathcal A\times\mathcal X$ with $D(P\,\|\,P_{\mathcal A}\otimes\gamma)<\infty$, an independent probability measure $\eta$ on $\mathcal Z$, a measurable finite-valued $K\ge0$ on $(\mathcal A\times\mathcal X)\times\mathcal Z$ with finite inner integrals, $q\ge1$, and measurable $C\ge0$ on $\mathcal A$ with $\log(1+C)$ integrable and $\int\bigl(\int K((a,x),z)\,d\eta(z)\bigr)^q\,d\gamma(x)\le C(a)^q$ for every $a$, the bound $\int\log(1+K)\,d(P\otimes\eta)\le D(P\,\|\,P_{\mathcal A}\otimes\gamma)/q+\int\log(1+C)\,dP_{\mathcal A}$ (`mixed_entropy_log_bound`);
- the every-signal mixed cube moment with the explicit constant $e^{9d}$ (`mixed_cube_moment`): the first bound of [Mixed Gaussian moments of smoothed and exact projection densities](mixed-projection-density-moments.md) with $C=9$.

## Sources

- [Claimed proof of `OAI.CurrentProjection.actual_smoothed_log_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/ActualRow.lean#L216-L241).
- [*Replacing Gaussian observations in memory-constrained inference*, display (15) of Proposition 3.2, p. 12](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf#page=12), proved on pp. 12–13 and stated there with $I(X;W\mid S)$ in place of $I$ and with the constant $C$ of Theorem 3.1 in place of $9$; claimed (preprint, 27 Sep 2026).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
