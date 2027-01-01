# Mean-field tails and two-point decay on nonamenable bond graphs, as a statement

This is the statement that, under the infinite, connected, locally finite, quasi-transitive and positive vertex-expansion assumptions of the [critical two-point norm theorem](critical-two-point-norm-on-labelled-bond-graphs.md), the following hold.

* At each vertex $x$ the critical sum $\sum_{a,b}\tau_{p_c}(x,a)\tau_{p_c}(a,b)\tau_{p_c}(b,x)$ is finite and at most $N(p_c)^3$.
* For each $x$, $\chi_p(x)=\sum_y\tau_p(x,y)$ is between positive constant multiples of $(p_c-p)^{-1}$ for $p<p_c$ sufficiently close to $p_c$. The probability that $x$ is in an infinite cluster is between positive constant multiples of $p-p_c$ for $p>p_c$ sufficiently close to $p_c$.
* At $p_c$ the probabilities that the cluster at $x$ has at least $n$ vertices, contains a vertex at intrinsic distance at least $n$, and contains a vertex at ambient graph distance at least $n$ are bounded above and below by positive multiples of $n^{-1/2},n^{-1},n^{-1}$ respectively, for all integers $n\ge1$. Constants may depend on $x$ and on the event. Intrinsic distance uses the open graph, ambient distance the full graph.
* Let $p_{\exp}$ be the supremum of the $p$ admitting $\tau_p(x,y)\le A e^{-a d_G(x,y)}$ for some $A,a>0$ uniformly in $x,y$. Then $p_c<p_2\le p_{\exp}$, and the exponential bound holds for each $p<p_2$.

Duminil-Copin (2019) states the Benjamini–Schramm "$p_c < p_u$ conjecture" for Cayley graphs of finitely generated infinite groups, $p_c<p_u$ if and only if the group is non-amenable (Proc. ICM 2018, Conjecture 2). Hutchcroft (2019) proved $p_c<p_u$ for every nonamenable, Gromov hyperbolic, quasi-transitive graph, and wrote that his proof "also yields that the triangle condition $\nabla_{p_c}<\infty$ holds at criticality on any such graph, which is known to imply that several critical exponents exist and take their mean-field values" (Geom. Funct. Anal. 29 (2019), abstract). As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "Nonuniqueness of percolation on nonamenable quasi-transitive graphs" (September 24, 2026, Corollary 1.3). The source is a preprint; no published version is listed.

**Conventions.** Use extended sums for the triangle diagram and ordinary real sums for the stated subcritical susceptibility.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md)
- [Critical two-point norm on labelled bond graphs](critical-two-point-norm-on-labelled-bond-graphs.md)
- [Operator threshold gap on labelled bond graphs](operator-threshold-gap-on-labelled-bond-graphs.md)

## Expansion

- Add pages, each with its source (the challenge file and the OpenAI preprint cited below), for: the triangle bound; the two near-critical laws; each of the three critical tails; and the exponential bound below the operator threshold.

## Sources

- [Claimed statement: `OAI.Percolation.BenjaminiSchramm.critical_laws`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BenjaminiSchramm.lean#L222-L226), in the formal development in the openai/math repository at commit 3344da59, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BenjaminiSchramm.json).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/214.md)
- H. Duminil-Copin, "Sixty years of percolation", *Proceedings of the International Congress of Mathematicians (ICM 2018)* (2019), 2829–2856, <https://doi.org/10.1142/9789813272880_0162>: Sections 1.2 and 1.3.1, Conjectures 1 and 2; read in [arXiv:1712.04651v1](https://arxiv.org/abs/1712.04651v1).
- T. Hutchcroft, "Percolation on hyperbolic graphs", *Geometric and Functional Analysis* 29 (2019), 766–810, <https://doi.org/10.1007/s00039-019-00498-0>: abstract; read in [arXiv:1804.10191v3](https://arxiv.org/abs/1804.10191v3).
- OpenAI, "Nonuniqueness of percolation on nonamenable quasi-transitive graphs", September 24, 2026, Corollary 1.3, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Nonuniqueness-of-percolation-on-nonamenable-quasi-transitive-graphs-September-24-2026/paper.pdf>. The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
