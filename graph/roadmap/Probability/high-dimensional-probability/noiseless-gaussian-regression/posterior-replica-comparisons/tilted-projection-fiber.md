# Explicit tilted fibers for Gaussian and spherical priors

Let $d,k$ be natural numbers. Let $A$ be $k$ ordered Euclidean rows in $\mathbb R^d$, let $y\in\mathbb R^k$, and let $G$ be a standard Gaussian in $\mathbb R^d$. Use either the standard Gaussian probability or spherical measure divided by its total mass for the base $\mu_0$. The sphere base is a probability when $d\ge1$ and is zero for the empty sphere at $d=0$. Put $L_A=A^{\mathsf T}(AA^{\mathsf T})^{-1}$ and $v_A(x)=x-L_AAx$, with the matrix inverse zero on singular matrices. The base fiber $F_{A,y}$ is the law of $L_Ay+v_A(G)$ for Gaussian base, and of

$$
L_Ay+\frac{\sqrt{1-\|L_Ay\|^2}}{\|v_A(G)\|}\,v_A(G)
$$

for sphere base. The real square root and division are totalized: a nonpositive square-root argument and division by zero give zero in the respective operation.

For linearly independent rows of $A$, define the Gaussian base factor as $(2\pi)^{-k/2}e^{-\|L_Ay\|^2/2}/\sqrt{\det(AA^{\mathsf T})}$. Define the spherical base factor to be zero unless $\|L_Ay\|<1$, in which case it is

$$
\frac{\Gamma(d/2)(1-\|L_Ay\|^2)^{(d-k-2)/2}}
     {\pi^{k/2}\Gamma((d-k)/2)\sqrt{\det(AA^{\mathsf T})}}.
$$

Evaluate the formulas in the reals with totalized division, then take their nonnegative parts in $[0,\infty]$. In the pinned convention $\Gamma(0)=0$ and division by zero gives zero. Set both factors to zero for linearly dependent rows. Denote the selected pointwise factor by $b(A,y)$.

Given a bounded measurable $f:\mathbb R^d\to[0,\infty]$ with a finite uniform bound, put $\nu=f\mu_0$, $h(A,y)=\int f\,dF_{A,y}$ (the nonnegative lower integral), and $D(A,y)=b(A,y)h(A,y)$. The tilted fiber $F^f_{A,y}$ is the measure with density $f/h(A,y)$ against $F_{A,y}$ if $h(A,y)>0$, and the point mass at the zero vector otherwise. These are pointwise formulas in every dimension, not arbitrary versions of a disintegration. The pinned pushforward identity for either base assumes linearly independent rows and $k<d$: under those hypotheses the pushforward of $\nu$ by $x\mapsto Ax$ is $D(A,y)\,dy$. In particular, the zero spherical factor at $k=d$ is not an assertion that a full-rank spherical projection has a Lebesgue density.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

None.

## Sources

- [Pinned definitions of the base measures, lift, densities and tilted fiber](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L92-L145)
- [The pinned pushforward identity `OAI.PosteriorReplicas.projected_measure`, with $k<d$](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Measures/BaseDisintegration.lean#L114-L128)
- [The real Gamma convention at zero in the pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean#L433-L435)
- [OpenAI, *Posterior replicas and conditional information in Gaussian regression*, 27 September 2026, §3.2, Lemma 3.2, pp. 13–14](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Posterior-replicas-and-conditional-information-in-Gaussian-regression-September-27-2026/paper.pdf) (unrefereed manuscript).
