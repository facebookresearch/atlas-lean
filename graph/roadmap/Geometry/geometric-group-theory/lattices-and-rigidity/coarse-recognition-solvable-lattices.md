# Coarse recognition of finite-covolume solvable lattices, as a statement

Let $S$ be a simply connected finite-dimensional real solvable Lie group with Hausdorff second-countable topology. Let $\Lambda$ be a discrete subgroup and require that $S/\Lambda$ carry a Borel $S$-invariant probability measure. This is the statement that if $\Lambda$ is coarsely equivalent to a finitely generated group $J$, then some finite-index subgroup of $J$ is isomorphic to a uniform lattice in a simply connected solvable Lie group, possibly different from $S$. The coarse equivalence consists of maps in both directions such that pairs whose group difference $x^{-1}y$ lies in any fixed finite set have image differences in a fixed finite set, and both inverse-composite errors $x^{-1}g(f(x))$ lie in finite sets. A uniform lattice here is a discrete subgroup $\Lambda$ for which a compact set $K$ satisfies $\Lambda K=S$; the ambient group is a simply connected finite-dimensional real solvable Lie group with Hausdorff second-countable topology.

Eskin, Fisher and Whyte (2007) conjectured the recognition of lattices in solvable Lie groups up to quasi-isometry (their Conjecture 1.2) and remark that "The conjecture is equivalent to saying that any finitely generated group quasi-isometric to a polycyclic group is virtually polycyclic". A proof has been claimed in an OpenAI preprint, "Quasi-isometric Recognition of Virtually Polycyclic Groups" (24 September 2026), including this form for lattices of finite covolume.

## Proof depends on

- [Cocompactness of finite-covolume solvable lattices](cocompactness-of-finite-covolume-solvable-lattices.md)
- [Solvable Lie lattices are weakly commensurable with polycyclic groups](solvable-lie-lattices-weakly-commensurable-with-polycyclic-groups.md)

## Expansion

Cocompactness handles the passage from finite covolume to a compact quotient, and Mostow's theorem relates the input lattice to a polycyclic group up to weak commensurability. The proof still needs to connect the finite-set coarse equivalence with word-metric quasi-isometry, apply general polycyclic recognition, and realize an actual finite-index subgroup of $J$ as a uniform lattice in a simply connected solvable Lie group.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.PolycyclicRecognition.lattice_recognition` in the challenge file [lean/ComparatorChallenges/PolycyclicRecognition.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PolycyclicRecognition.lean#L236-L243), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PolycyclicRecognition.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- A. Eskin, D. Fisher and K. Whyte, *Quasi-isometries and rigidity of solvable groups*, Pure Appl. Math. Q. 3 (2007), no. 4, 927–947: Conjecture 1.2 and the remarks after it; read in [arXiv:math/0511647](https://arxiv.org/abs/math/0511647).
- OpenAI, *Quasi-isometric Recognition of Virtually Polycyclic Groups* (24 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/quasi-isometric-recognition-of-virtually-polycyclic-groups-September-24-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
