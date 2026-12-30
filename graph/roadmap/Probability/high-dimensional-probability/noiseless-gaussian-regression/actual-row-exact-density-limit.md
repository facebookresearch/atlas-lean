# Almost-sure exact-density limit of selected cube averages with actual rows

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Take the setting of [Absolute continuity of the actual-row observation law](actual-row-observation-absolute-continuity.md): natural numbers $d,m,r,q$ with $m,r,q\ge1$, $m+r<d-1$ and $r\ge q$; a countable message space $\mathcal W$ with measurable singletons; a probability measure $P$ of $(S,W,X)$ on $(S^{d-1}\times\mathcal W)\times(\mathbb R^d)^m$ whose $(S,X)$-law is $\nu\otimes\gamma_m$, with $\nu\le H\sigma_d$ for some real $H>0$; independent rows $Z\sim\gamma_r$, $G=(X,Z)$ and $Y=GS$.

Let $(\rho_w)_{w\in\mathcal W}$ be any family of finite measures on $S^{d-1}$. For $\delta>0$ let $D_\delta(\rho;G,y)=(2\delta)^{-(m+r)}\rho\{s:\ |(Gs)_i-y_i|\le\delta\text{ for every }i\}$ be the cube average, and $D_0(\rho;G,y)$ the exact candidate: the real limit of $D_{1/j}(\rho;G,y)$ as $j\to\infty$ if it exists, embedded in $[0,\infty]$, and $0$ otherwise. Then, almost surely under the law $P\otimes\gamma_r$ of $(S,W,X,Z)$,

$$
D_{1/j}(\rho_W;G,Y)\longrightarrow D_0(\rho_W;G,Y)\qquad(j\to\infty)
$$

in $[0,\infty]$.

## Depends on

- [Noiseless Gaussian row and label density models](gaussian-projection-density-model.md)

## Proof depends on

- [Absolute continuity of the actual-row observation law](actual-row-observation-absolute-continuity.md)

## Expansion

Give pages to the development's two other ingredients, and list them under Proof depends on:

- for every finite measure $\rho$ on the sphere and every array $g$ of $k$ rows, $D_{1/j}(\rho;g,y)\to D_0(\rho;g,y)$ for Lebesgue-almost every $y\in\mathbb R^k$ (`volume_ae_cube_limit`);
- for a law on $(\mathcal A\times\mathcal W)\times\mathcal Y$, with $\mathcal W$ countable, that is absolutely continuous with respect to $(R\otimes\#_{\mathcal W})\otimes L$, a property holding $L$-almost everywhere for each fixed message and first coordinate holds almost everywhere under the law (`countable_null_transfer`).

## Sources

- [Claimed proof of `OAI.CurrentProjection.actual_cube_limit`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/ActualRow.lean#L159-L178).
- [*Replacing Gaussian observations in memory-constrained inference*, Proposition 3.2, p. 12](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Replacing-Gaussian-observations-in-memory-constrained-inference-September-27-2026/paper.pdf#page=12), stated there for finite $\rho_w\ll\sigma$ with the growth bounds of the proposition, and proved on p. 13; claimed (preprint, 27 Sep 2026).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
