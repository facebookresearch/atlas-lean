# Stable four-particle-cluster potentials have canonical thermodynamics

Let $s$ be Mathlib's `Real.smoothTransition`, so that

$$
s(x)=
\begin{cases}
0,&x\leq0,\\
\displaystyle\frac{e^{-1/x}}{e^{-1/x}+e^{-1/(1-x)}},&0<x<1,\\
1,&x\geq1,
\end{cases}
$$

and let

$$c=\int_{\mathbb R^3}s(2-2\lVert y\rVert)\,dy,
\qquad
\kappa(r)=\frac{s(2-2r)}{c},
\qquad
\kappa_R(r)=R^{-3}\kappa(r/R),$$

and put $\kappa_0=c^{-1}$. For $t>1$ and positive $r$, define the radial core

$$
\psi_t(r)=
\begin{cases}
t^2+(e^{-t}/r)^{12},&0<r<e^{-t},\\
0,&e^{-t}\le r\le(1+10^{-3})e^{-t},\\
t^2,&(1+10^{-3})e^{-t}<r<1,\\
0,&r\ge1.
\end{cases}
$$

The interaction at collision is $+\infty$. Let $(\sigma_j)$ be a summable sequence of nonnegative reals and let $R_j\ge1$. Define

$$\Phi(r)=\psi_t(r)-t\sum_j\sigma_j\kappa_{R_j}(r).$$

If

$$\frac{2197\,t\kappa_0}{2}\sum_j\sigma_j\le\frac{t^2}{8},$$

then the extended pair energy of every $N$-particle configuration satisfies

$$E_N^\Phi\ge-\frac{t^2}{2}N.$$

Under this condition, let $Z_{L,N}^\Phi(\beta)$ be the canonical partition integral in the centered cube of side $L$. For every $\beta,d>0$, and also for $d=0$, the finite limit

$$H_\Phi(\beta,d)=-\lim_{\substack{L\to\infty\\N/L^3\to d}}
\frac{\log Z_{L,N}^\Phi(\beta)}{tL^3}$$

exists. With

$$\Xi_L^\Phi(\beta,h_0)=\sum_{N\ge0}e^{t h_0N}Z_{L,N}^\Phi(\beta),$$

for every $\beta>0$ and $h_0\in\mathbb R$, the finite pressure

$$Q_\Phi(\beta,h_0)=\lim_{L\to\infty}
\frac{\log\Xi_L^\Phi(\beta,h_0)}{tL^3}$$

exists and satisfies

$$Q_\Phi(\beta,h_0)=\sup_{d\ge0}\{h_0d-H_\Phi(\beta,d)\}.$$

For every $\beta>0$ and $d\ge0$,

$$H_\Phi(\beta,d)=\sup_{h_0\in\mathbb R}\{h_0d-Q_\Phi(\beta,h_0)\}.$$

## Depends on

- [Canonical radial Gibbs weight in a finite box](canonical-radial-weight.md)

## Proof depends on

- [Canonical radial Gibbs weight in a finite box](canonical-radial-weight.md): finite-volume partition functions whose thermodynamic limits are controlled

## Sources

- Formal development at openai/math commit `3344da59`: the exact [`coreProfile`, `baseKernel`, normalized `kernel`, `scaledKernelProfile`, and `kernelHeight`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/RadialKernel.lean#L15-L120); [`attraction` and `physicalProfile`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/ProfileTail.lean); [`physicalProfile_stable`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/Stability.lean#L119-L139); [`finiteCanonical_tendsto` and `hasCanonicalFreeEnergy_of_core`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/CanonicalLimit.lean#L163-L205); [`physicalPressure_tendsto`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/PhysicalPressure.lean#L81-L93); and [`physical_partialConjugate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/PressureDuality.lean#L112-L140).
- OpenAI, *A continuum temperature singularity for a radial pair potential* (24 September 2026), Section 2, especially Lemma 2.1 and Propositions 2.2–2.4, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-continuum-temperature-singularity-for-a-radial-pair-potential-September-24-2026/paper.pdf).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
