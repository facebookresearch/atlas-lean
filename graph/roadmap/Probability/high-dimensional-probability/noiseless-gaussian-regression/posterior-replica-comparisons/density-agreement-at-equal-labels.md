# Joint measurability and density agreement at an equal replica label

Let $d,k,m$ be natural numbers with $k,m\ge1$ and $k+m\le d-2$. Let $\nu=f\mu_0$ for either Gaussian or sphere base and measurable $f:\mathbb R^d\to[0,\infty]$ bounded by a finite constant. Let $D,D_{\mathrm{ball}},D_{\mathrm{gauss}}$ be the explicit, open-ball lower-limit and Gaussian-convolution lower-limit densities in the linked definitions. All three are jointly measurable in $(A,y)$. For every full-row-rank $A$, the pushforward of $\nu$ under $x\mapsto Ax$ has density $D(A,\cdot)$ with respect to Lebesgue measure, and the other versions agree with it Lebesgue-almost everywhere.

For $\nu^{\otimes(m+1)}$-almost every tuple $u$, its $m$ differences from $u_0$ are linearly independent. For each such tuple and $\gamma_{k,u}$-almost every $A$, the rows are linearly independent, all $Au_i$ equal $y=Au_0$, and for the sphere base $\|L_Ay\|<1$. At that common label,

$$
0<D(A,y)=D_{\mathrm{ball}}(A,y)=D_{\mathrm{gauss}}(A,y)<\infty.
$$

The equality at the common label refers to these pointwise formulas under the constrained rows, not to arbitrary representatives that agree for Lebesgue-almost every label.

## Depends on

- [Explicit tilted fibers for Gaussian and spherical priors](tilted-projection-fiber.md)
- [Gaussian rows constrained to equal replica labels](constrained-replica-rows.md)
- [Open-ball lower density for a Gaussian label map](open-ball-lower-density.md)
- [Gaussian-convolution lower density for a Gaussian label map](gaussian-convolution-lower-density.md)

## Proof depends on

- [Finite equal-label measure identity for posterior replicas](equal-label-measure-identity.md)

## Expansion

Link the projected-measure and differentiation results for both smoothing kernels, the full-rank and positive-finite support result under constrained rows, and the transfer of measurable label events to the equal-label law. Lebesgue-a.e. equality by itself is not the transfer statement.

## Sources

- [Pinned statement of joint measurability and both kinds of agreement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L230-L253)
- [Named proof `equalLabelVersions`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Measures/EqualLabelVersions.lean#L43-L76)
- [Transfer and constrained-row support](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Measures/EqualLabelTransfer.lean#L79-L157)
- [`OAI.PosteriorReplicas.source_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/PosteriorReplicas/Main.lean#L19-L25)
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.json)
- [OpenAI, *Posterior replicas and conditional information in Gaussian regression*, 27 September 2026, §3.3, Theorem 3.3 and Corollary 3.4, pp. 14–17](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Posterior-replicas-and-conditional-information-in-Gaussian-regression-September-27-2026/paper.pdf) (unrefereed manuscript).
