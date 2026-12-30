# A word-hyperbolic group with no geometric CAT(0) action, as a statement

This is the statement that there exist a finite simplicial complex $K$, a point $x$ in its barycentric realization, and $C\ge0$ such that $|K|$ is connected and all its homotopy groups in degrees $\ge2$ at $x$ are trivial. Every closed edge loop admitting a combinatorial disk has a disk using at most $C$ times its edge length noncollapsed triangles: insertion/removal of stutters and spurs has cost zero and each noncollapsed triangle move costs one.

The group $G=\pi_1(|K|,x)$ is word-hyperbolic for the four-point word-distance inequality of some finite generating set but has no proper cocompact isometric action on any nonempty proper complete geodesic CAT(0) space. No finite simplicial complex homotopy equivalent to $|K|$ admits a topology-compatible geodesic metric with each point having an open ball satisfying CAT($-1$) (the cosh midpoint comparison). No bound on the dimension of $K$ and no locally CAT(0) exclusion are asserted.

Baumslag, Myasnikov and Shpilrain (1999) ask, in their list of open problems in combinatorial group theory: "Does every hyperbolic group act properly discontinuously and cocompactly by isometries on a CAT(k) space, where $k<0$?" Stark (2025, a preprint) poses the CAT($-1$) case as an open problem and adds that "it is also open whether every hyperbolic group acts geometrically on a $\operatorname{CAT}(0)$ metric space". The OpenAI preprint cited below traces the question to Gromov's work on hyperbolic groups and writes that "Both the CAT(−1) and CAT(0) questions appear as open problems in Stark's 2025 survey …". An example has been claimed in that preprint, "A hyperbolic group with no geometric CAT(0) action" (25 September 2026, Theorem 1.1).

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Depends on

- [CAT(0) four-point condition](../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-cat0-four-point.md)
- [Word-hyperbolic groups](is-hyperbolic.md)

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.HyperbolicObstruction.main` in the challenge file [lean/ComparatorChallenges/HyperbolicObstruction.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HyperbolicObstruction.lean#L26-L154), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HyperbolicObstruction.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- G. Baumslag, A. G. Myasnikov and V. Shpilrain, "Open problems in combinatorial group theory", in *Groups, Languages and Geometry* (South Hadley, MA, 1998), Contemp. Math. 250 (1999), 1–27: the question for CAT(k) spaces with $k<0$, Problem (H11) of the list; read in the authors' [second edition](https://shpilrain.ccny.cuny.edu/problems2.pdf), §5 (Hyperbolic and Automatic Groups), and their [online list](https://shpilrain.ccny.cuny.edu/gworld/problems/probhyp.html), Problem (H11).
- E. Stark, *Visual metrics on boundaries of hyperbolic spaces*, [arXiv:2506.10108](https://arxiv.org/abs/2506.10108) (2025): Open Problem 2.15 and the sentence after it. The source is a preprint; no published version is listed.
- OpenAI, *A hyperbolic group with no geometric CAT(0) action* (25 September 2026, released in the openai/math repository), Theorem 1.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-hyperbolic-group-with-no-geometric-CAT0-action-September-25-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
