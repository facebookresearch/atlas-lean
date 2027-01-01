# A 116-generator Artin group without a geometric CAT(0) action, as a statement

Index the generators by $0,\ldots,115$. For $b=0,1,2$, form a chain of 39 positions whose first two letters are $b$ and $(b+1)\bmod3$, while position $i$ for $2\le i\le38$ has letter $5+37b+(i-2)$. The Coxeter matrix has diagonal $1$, label $3$ for a pair adjacent in some chain, label $2$ for remaining pairs at least two positions apart in a common chain or with one letter in $\{3,4\}$ and the other in $\{0,1,2\}$, and infinite label otherwise. It is symmetric and has only $2,3,\infty$ off the diagonal.

This is the statement that the associated Artin group has no isometric, proper, cocompact action on any nonempty proper CAT(0) space. CAT(0) here includes existence of constant-speed segments and Euclidean squared-distance comparison for every pair of segments from a common vertex. Proper means finitely many translates of any compact set meet that set; cocompact means the translates of one compact set exhaust the space.

Haettel (2022) states "Conjecture A. Every Artin-Tits group is CAT(0)", meaning that it acts geometrically on a CAT(0) space, and records the classes for which it was proved. A counterexample, the Artin group stated here, has been claimed in an OpenAI preprint, "An Artin group with no geometric CAT(0) action" (23 September 2026).

## Depends on

- [Artin group](artin-group.md)
- [CAT(0) four-point condition](../../../../Geometry/metric-geometry/nonpositive-curvature/cat-0-spaces/is-cat0-four-point.md)
- [CAT(0) groups](../../../../Geometry/geometric-group-theory/cat-0-groups/cat-0-geometry-and-flat-torus/cat0-group-definition.md)

## Expansion

Haettel’s [compact locally CAT(0) model for XXL Artin groups](xxl-artin-group-locally-cat-zero-model.md) is built from [dihedral blocks with controlled generator-loop angles](dihedral-artin-cat-zero-block.md). The construction assumes that all finite off-diagonal labels are at least $5$, so it does not apply to the presentation here with labels $2$ and $3$. What remains is to identify the geometric obstruction for this presentation and show that it rules out every proper, cocompact isometric action on a nonempty proper CAT(0) space.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.ArtinCAT0.main` in the challenge file [lean/ComparatorChallenges/ArtinCAT0.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ArtinCAT0.lean#L65-L73), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ArtinCAT0.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- T. Haettel, *XXL type Artin groups are CAT(0) and acylindrically hyperbolic*, Ann. Inst. Fourier (Grenoble) 72 (2022), 2541–2555, <https://doi.org/10.5802/aif.3524>: Section 1 (Conjecture A); read in [arXiv:1905.11032v4](https://arxiv.org/abs/1905.11032v4).
- OpenAI, *An Artin group with no geometric CAT(0) action* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-Artin-group-with-no-geometric-CAT-0-action-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
