# The ideal pressure has three separated groups of supporting slopes

Let $p>0$ be the unit-separated packing-density limit, $A=3/(2p)$, and let $q_t$ be the normalized pressure of the divergent core $\psi_t$. Put $P_t=T_Aq_t$, $\lambda_*=(1,-3/4)$, and

$$v_1=(0,0),\qquad v_2=(3p/4,p),\qquad v_3=(12p,4p),\qquad g=(v_1+v_2+v_3)/3.$$

There are fixed $r_0,\tau,\gamma>0$ such that, for every sufficiently large $t$, some $\lambda_t\in B(\lambda_*,r_0/16)$ and nonempty compact convex sets $K_i\subset B(v_i,\tau/2)$ satisfy

$$g\in\partial P_t(\lambda_t)=\operatorname{conv}(K_1\cup K_2\cup K_3),$$

all density coordinates in the $K_i$ are nonnegative, their density projections are pairwise disjoint, and

$$B(g,\gamma)\subseteq\partial P_t(\lambda_t).$$

Thus the ideal mean-field transform has three separated groups of supporting slopes and a common two-dimensional ball of supports.

## Depends on

- [Stable four-particle-cluster potentials have canonical thermodynamics](stable-four-particle-cluster-potentials.md)

## Sources

- Formal development at openai/math commit `3344da59`: [`physical_initial_triple`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/InitialTriple.lean#L57-L82).
- OpenAI, *A continuum temperature singularity for a radial pair potential* (24 September 2026), Section 4, especially Proposition 4.1, Lemmas 4.2–4.4, and Proposition 4.5, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-continuum-temperature-singularity-for-a-radial-pair-potential-September-24-2026/paper.pdf).
