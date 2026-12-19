# Coarse recognition of virtually polycyclic groups, as a statement

Let finitely generated groups $P,J$ be coarsely equivalent in the group-difference sense below. This is the statement that if $P$ has a finite-index subgroup with a finite subnormal series of cyclic quotients, then $J$ does as well, and that moreover a finite-index subgroup of $J$ is isomorphic to a uniform lattice in some simply connected solvable Lie group. The coarse equivalence consists of maps in both directions such that pairs whose group difference $x^{-1}y$ lies in any fixed finite set have image differences in a fixed finite set, and both inverse-composite errors $x^{-1}g(f(x))$ lie in finite sets. A uniform lattice here is a discrete subgroup $\Lambda$ for which a compact set $K$ satisfies $\Lambda K=S$; the ambient group is a simply connected finite-dimensional real solvable Lie group with Hausdorff second-countable topology.

Eskin, Fisher and Whyte (2007) conjectured the recognition of lattices in solvable Lie groups up to quasi-isometry (their Conjecture 1.2) and remark that "The conjecture is equivalent to saying that any finitely generated group quasi-isometric to a polycyclic group is virtually polycyclic". A proof has been claimed in an OpenAI preprint, "Quasi-isometric Recognition of Virtually Polycyclic Groups" (24 September 2026).

## Depends on

- [Polycyclic group](../../../GroupTheory/group-rings/projective-modules-over-group-rings/is-polycyclic.md), group-difference coarse equivalence and uniform lattice realization.

## Expansion

[Groups quasi-isometric to Sol are virtually lattices in Sol](virtual-lattice-recognition-sol.md) gives a model case: a finite-index subgroup is isomorphic to a lattice in the same Lie group used as the quasi-isometry model. The general arguments that group-difference coarse equivalence preserves virtual polycyclicity and that the resulting group has a uniform lattice realization up to finite index remain to be developed here.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.PolycyclicRecognition.group_recognition` in the challenge file [lean/ComparatorChallenges/PolycyclicRecognition.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PolycyclicRecognition.lean#L209-L216), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PolycyclicRecognition.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- A. Eskin, D. Fisher and K. Whyte, *Quasi-isometries and rigidity of solvable groups*, Pure Appl. Math. Q. 3 (2007), no. 4, 927–947: Conjecture 1.2 and the remarks after it; read in [arXiv:math/0511647](https://arxiv.org/abs/math/0511647).
- OpenAI, *Quasi-isometric Recognition of Virtually Polycyclic Groups* (24 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/quasi-isometric-recognition-of-virtually-polycyclic-groups-September-24-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
