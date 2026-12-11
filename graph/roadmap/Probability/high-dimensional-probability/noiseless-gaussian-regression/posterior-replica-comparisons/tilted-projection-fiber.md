# Explicit tilted fibers for Gaussian and spherical priors

Let $d,k$ be natural numbers. Let $A$ be $k$ ordered Euclidean rows in $\mathbb R^d$, let $y\in\mathbb R^k$, and let $G$ be a standard Gaussian in $\mathbb R^d$. Use either the standard Gaussian probability or spherical measure divided by its total mass for the base $\mu_0$. The sphere base is a probability when $d\ge1$ and is zero for the empty sphere at $d=0$. Put $L_A=A^{\mathsf T}(AA^{\mathsf T})^{-1}$ and $v_A(x)=x-L_AAx$, with the matrix inverse zero on singular matrices. The base fiber $F_{A,y}$ is the law of $L_Ay+v_A(G)$ for Gaussian base, and of

$$
L_Ay+\frac{\sqrt{1-\|L_Ay\|^2}}{\|v_A(G)\|}\,v_A(G)
$$

for sphere base. The real square root and division are totalized: a nonpositive square-root argument and division by zero give zero in the respective operation.

For independent rows of $A$ the Gaussian base label density is $(2\pi)^{-k/2}e^{-\|L_Ay\|^2/2}/\sqrt{\det(AA^{\mathsf T})}$. The spherical base label density is zero unless $\|L_Ay\|<1$, in which case it is

$$
\frac{\Gamma(d/2)(1-\|L_Ay\|^2)^{(d-k-2)/2}}
     {\pi^{k/2}\Gamma((d-k)/2)\sqrt{\det(AA^{\mathsf T})}}.
$$

Denote the selected base density by $b(A,y)$, extended by zero for deficient row rank. Given a bounded measurable $f:\mathbb R^d\to[0,\infty]$ with a finite uniform bound, put $\nu=f\mu_0$, $h(A,y)=\int f\,dF_{A,y}$ (the nonnegative lower integral), and $D(A,y)=b(A,y)h(A,y)$. The tilted fiber $F^f_{A,y}$ is the measure with density $f/h(A,y)$ against $F_{A,y}$ if $h(A,y)>0$, and the point mass at the zero vector otherwise. These are the specified pointwise formulas, not arbitrary versions of a disintegration.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

None.

## Sources

- [Pinned definitions of the base measures, lift, densities and tilted fiber](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L92-L145)
- [OpenAI, *Posterior replicas and conditional information in Gaussian regression*, 27 September 2026, §3.2, Lemma 3.2, pp. 13–14](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Posterior-replicas-and-conditional-information-in-Gaussian-regression-September-27-2026/paper.pdf) (unrefereed manuscript).
