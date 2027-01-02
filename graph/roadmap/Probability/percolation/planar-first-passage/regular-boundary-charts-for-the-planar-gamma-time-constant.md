# Regular boundary charts for the planar Gamma time constant, as a statement

This is the statement that, on a probability space with independent measurable Gamma weights of shape $a>0$ and rate $b>0$ on unoriented nearest-neighbor edges of $\mathbb Z^2$, there exists a deterministic norm $\mu$ with the [directional passage-time limit](gamma-directional-limit/planar-gamma-real-ray-limit.md) and [Fréchet differentiability away from the origin](frechet-differentiability-of-the-planar-gamma-time-constant.md) for which the following chart property also holds.

Put $S=\partial\{z\in\mathbb R^2:\mu(z)\le1\}$. For each $v\in S$ there are an open set $U\subseteq\mathbb R^2$ containing $v$, a $C^1$ map $\gamma:\mathbb R\to\mathbb R^2$ with $\gamma'(t)\ne0$ for every $t\in\mathbb R$, and a function $\theta:\mathbb R^2\to\mathbb R$ continuous on $U$, such that

$$\gamma(\mathbb R)\subseteq S\cap U,\qquad \theta(\gamma(t))=t\ (t\in\mathbb R),\qquad \gamma(\theta(z))=z\ (z\in S\cap U).$$

One norm witnesses the directional limit, differentiability, and charts; no strict convexity claim is made.

Auffinger, Damron and Hanson (2017) record differentiability of the limit shape only at the edges of the percolation cone, for passage-time laws with an atom at their minimum (their Theorem 2.25, due to Auffinger and Damron), and say that the shape has not been determined in the directions outside that cone (their Figure 4). A proof of the statement here has been claimed in an OpenAI preprint, "Strict convexity and differentiability of the planar exponential first-passage limit shape" (September 24, 2026, Theorem 1.2). The source is a preprint; no published version is listed.

## Depends on

- [Directional time-constant norm for planar Gamma weights](gamma-directional-limit/planar-gamma-real-ray-limit.md)
- [Fréchet differentiability of the planar Gamma time constant, as a statement](frechet-differentiability-of-the-planar-gamma-time-constant.md)
- [Limit shape](limit-shape.md)

## Proof depends on

- [Continuous and nonzero derivative at the planar Gamma unit level](gamma-time-constant-regular-unit-level.md)
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

## Expansion

The derivative at $v$ is nonzero and continuous near $v$. Choose linear coordinates $(x,y)$ so the derivative of $\mu$ in the $y$ direction is nonzero there. The implicit function theorem gives an open rectangle $I\times J$ containing the coordinates of $v$, on which $S$ is the graph $y=h(x)$ of a $C^1$ function $h:I\to J$. Use the inverse coordinate map to regard this rectangle as the open neighborhood $U$ in the original plane.

Choose a smooth increasing diffeomorphism $\psi:\mathbb R\to I$, for example by rescaling $\arctan$ after taking a bounded interval $I$. In these coordinates use $\gamma(t)=(\psi(t),h(\psi(t)))$. The first component of its derivative is $\psi'(t)>0$, so the derivative never vanishes. On the whole rectangle define $\theta(x,y)=\psi^{-1}(x)$ and assign any value, say $0$, off $U$. The resulting function on the ambient plane is continuous on $U$, as required, with no continuity asserted across its boundary. The graph description gives both inverse identities. This is the local conclusion of Lemma 7.1 in the chart convention stated above.

## Remarks

**The source's version.** OpenAI, *Strict convexity and differentiability of the planar exponential first-passage limit shape* (September 24, 2026), Theorem 1.2 (Differentiability for Gamma weights), Section 1. Lemma 7.1 (Convex boundary regularity), Section 7.

## Sources

- [Claimed statement: `OAI.GammaFPP.gamma_differentiability`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GammaPassage.lean#L96-L108), in the formal development in the openai/math repository at commit 3344da59, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GammaPassage.json). Public record (development at commit fd4aeeb2, GammaPassage row): <https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json>.
- A. Auffinger, M. Damron and J. Hanson, *50 Years of First-Passage Percolation*, University Lecture Series 68, American Mathematical Society (2017), <https://doi.org/10.1090/ulect/068>: Section 2, Theorem 2.25 and Figure 4 (p. 23); read in the authors’ arXiv version.
- OpenAI, "Strict convexity and differentiability of the planar exponential first-passage limit shape", September 24, 2026, Theorem 1.2, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026/main.pdf>. The source is a preprint; no published version is listed.
