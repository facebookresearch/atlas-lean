# Three separated supporting-gradient groups persist under a small attraction

Let $\Omega=(0,\infty)\times\mathbb R$, let $F$ be finite and convex on $\Omega$, and fix $g,v_1,v_2,v_3\in\mathbb R^2$ and $b\in\mathbb R$. All balls here, in the $(\beta,h)$-plane and in the slope plane, are for the max norm $\lVert(x,y)\rVert=\max\{|x|,|y|\}$. Suppose $B(\lambda_0,r)\subseteq\Omega$ for some $r>0$. Let $\gamma>0$ and assume

$$\overline B(g,\gamma)\subseteq\partial F(\lambda_0),
\qquad
\partial F(\lambda_0)=\operatorname{conv}\!\bigcup_{i=1}^3K_i,$$

where the $K_i$ are convex, have pairwise disjoint density-coordinate projections, and satisfy $K_i\subseteq\overline B(v_i,b)$. Fix $\varepsilon>0$ and constants $C,D\in\mathbb R$.

There are $S,\delta>0$ such that the following holds whenever $0<a<\delta$. Let $Q$ be finite and convex on $\Omega$, define

$$P(\beta,h)=T_aQ(\beta,h)=\sup_{d\in\mathbb R}
\left\{Q(\beta,h+\beta ad)-\frac{\beta ad^2}{2}\right\},$$

and suppose the supremum is attained at every point. Suppose also that

$$|Q-F|\le a^2\quad\text{on }B(\lambda_0,r),
\qquad
P(\lambda_0)\le Q(\lambda_0)+Ca,$$

and every maximizing density $d$ at a point $y=(\beta,h)\in B(\lambda_0,r)$ for which $\partial Q(\beta,h+\beta ad)$ contains a vector with density coordinate $d$ satisfies $|d|\le D$. Then there is

$$\lambda'\in B(\lambda_0,Sa)\cap B(\lambda_0,r)$$

such that

$$g\in\partial P(\lambda'),
\qquad
\partial P(\lambda')=
\operatorname{conv}\!\bigcup_{i=1}^3
\left(\partial P(\lambda')\cap\overline B(v_i,b+\varepsilon)\right).$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Formal development at openai/math commit `3344da59`: [`three_group_persistence`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ContinuumTransition/Persistence.lean#L11-L68).
- OpenAI, *A continuum temperature singularity for a radial pair potential* (24 September 2026), Section 5, Lemma 5.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-continuum-temperature-singularity-for-a-radial-pair-potential-September-24-2026/paper.pdf).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
