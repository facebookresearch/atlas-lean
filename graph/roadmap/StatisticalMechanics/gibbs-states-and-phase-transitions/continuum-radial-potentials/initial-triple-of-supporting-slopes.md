# The ideal pressure has three separated groups of supporting slopes

For $L>0$, let $n(L)$ be the largest cardinality of a subset of $[-L/2,L/2]^3$ whose distinct points have pairwise Euclidean distance at least $1$, and let

$$
p=\lim_{L\to\infty}\frac{n(L)}{L^3}>0.
$$

Set $A=3/(2p)$, let $q_t$ be the normalized pressure of the exact divergent core $\psi_t$, and put $P_t=T_Aq_t$, $\lambda_*=(1,-3/4)$, and

$$v_1=(0,0),\qquad v_2=(3p/4,p),\qquad v_3=(12p,4p),\qquad g=(v_1+v_2+v_3)/3.$$

All balls below, in the $(\beta,h)$-plane and in the slope plane, are for the max norm $\lVert(x,y)\rVert=\max\{|x|,|y|\}$.

Let $\tau,\gamma>0$ satisfy

$$\overline B(g,\gamma)\subseteq\operatorname{conv}\{v_1,v_2,v_3\}.$$

For every $r\in(0,1/2)$ and every $T>\max\{1,1024A\}$, there are $t\ge T$ and $\lambda_t\in B(\lambda_*,r)$ such that

$$g\in\partial P_t(\lambda_t)$$

and

$$\partial P_t(\lambda_t)=
\operatorname{conv}\!\bigcup_{i=1}^3
\left(\partial P_t(\lambda_t)\cap\overline B(v_i,\tau/2)\right).$$

If also $\tau\le p/100$, the three displayed groups are nonempty and their density-coordinate projections are pairwise disjoint.

## Depends on

- [Stable four-particle-cluster potentials have canonical thermodynamics](stable-four-particle-cluster-potentials.md)
- [Physical Kac attractions converge to the quadratic pressure transform](physical-kac-approximation.md)

## Proof depends on

- [Stable four-particle-cluster potentials have canonical thermodynamics](stable-four-particle-cluster-potentials.md): stability, thermodynamic limits and partial-conjugate duality for the core pressures $q_t$

## Sources

- Formal development at openai/math commit `3344da59`: [`IsPacking` and `packingNumber`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/PackingGeometry.lean), [`packingNumber_tendsto` and `packingDensity_pos`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/PackingLimit.lean), [`physical_initial_triple`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/InitialTriple.lean#L57-L82), the resulting [`HasVertexTriple`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/TripleState.lean#L11-L29), and [`all_vertex_groups_nonempty`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/TriangleSeparation.lean#L66-L78).
- OpenAI, *A continuum temperature singularity for a radial pair potential* (24 September 2026), Section 4, especially Proposition 4.1, Lemmas 4.2–4.4, and Proposition 4.5, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-continuum-temperature-singularity-for-a-radial-pair-potential-September-24-2026/paper.pdf).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
