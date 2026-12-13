# The existential theory of the reals versus NP and PSPACE

Where does deciding the existential first-order theory of the real field sit between NP and PSPACE? The question asks whether $\mathsf{NP} = \exists\mathbb{R}$, whether $\exists\mathbb{R} = \mathsf{PSPACE}$, or whether both inclusions in $\mathsf{NP} \subseteq \exists\mathbb{R} \subseteq \mathsf{PSPACE}$ are strict.

$\mathrm{ETR}$ is the set of true sentences of the form $\exists x_1 \cdots \exists x_m \, \varphi(x_1, \dots, x_m)$, where $\varphi$ is a quantifier-free Boolean combination of atomic formulas $P = 0$, $P < 0$ and $P \le 0$ with $P$ a polynomial with integer coefficients, built from the constants $0$ and $1$ with $+$, $-$ and $\cdot$, and the variables range over $\mathbb{R}$. The class $\exists\mathbb{R}$ consists of the languages that reduce to $\mathrm{ETR}$ by deterministic polynomial-time many-one reductions.

Known: $\mathsf{NP} \subseteq \exists\mathbb{R}$, by encoding Boolean variables through $x(x - 1) = 0$, and $\exists\mathbb{R} \subseteq \mathsf{PSPACE}$ (Canny).

**Questions.** Is $\mathsf{NP} = \exists\mathbb{R}$? Is $\exists\mathbb{R} = \mathsf{PSPACE}$?

## Depends on

- [The complexity class NP](../../the-classes-p-np-and-conp/np.md)
- [Polynomial space for decision problems](../../time-and-space-complexity-classes/pspace.md)

## Proof depends on

None.

## What would settle it

- $\mathsf{NP} = \exists\mathbb{R}$ would follow from polynomial-length certificates, checkable in polynomial time, for $\mathrm{ETR}$ or for an $\exists\mathbb{R}$-complete problem such as the art gallery problem or the stretchability of pseudoline arrangements.
- $\exists\mathbb{R} = \mathsf{PSPACE}$ would follow from a polynomial-time reduction of quantified Boolean formulas to $\mathrm{ETR}$.
- Either strict inclusion would imply $\mathsf{NP} \ne \mathsf{PSPACE}$, hence $\mathsf{P} \ne \mathsf{PSPACE}$.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Many natural problems are $\exists\mathbb{R}$-complete, including stretchability (Mnëv; Shor), recognition of segment intersection graphs (Matoušek's exposition), the art gallery problem (Abrahamsen, Adamaszek and Miltzow; see [The art gallery problem is complete for the existential theory of the reals](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/the-art-gallery-problem-is-complete-for-the-existential-theory-of-the.md)) and decision problems on Nash equilibria (Schaefer and Štefankovič). Witnesses for such problems can require irrational coordinates or coordinates of exponential bit length, which obstructs the obvious certificates for membership in $\mathsf{NP}$. Renegar gives algorithms for the existential theory whose running time is exponential only in the number of variables.

## Sources

- J. Canny, "Some algebraic and geometric computations in PSPACE", *Proceedings of the 20th Annual ACM Symposium on Theory of Computing (STOC 1988)*, 460–469, https://doi.org/10.1145/62212.62257.
- J. Renegar, "On the computational complexity and geometry of the first-order theory of the reals. Part I", *Journal of Symbolic Computation* 13(3) (1992), 255–299, https://doi.org/10.1016/S0747-7171(10)80003-3.
- M. Schaefer, "Complexity of some geometric and topological problems", *Graph Drawing (GD 2009)*, Lecture Notes in Computer Science 5849 (2010), 334–344, https://doi.org/10.1007/978-3-642-11805-0_32.
- M. Schaefer and D. Štefankovič, "Fixed points, Nash equilibria, and the existential theory of the reals", *Theory of Computing Systems* 60(2) (2017), 172–193, https://doi.org/10.1007/s00224-015-9662-0.
- M. Abrahamsen, A. Adamaszek and T. Miltzow, "The art gallery problem is ∃ℝ-complete", *Journal of the ACM* 69(1) (2022), Article 4, https://doi.org/10.1145/3486220.
- J. Cardinal, "Computational geometry column 62", *ACM SIGACT News* 46(4) (2015), 69–78, https://doi.org/10.1145/2852040.2852053.
- J. Matoušek, "Intersection graphs of segments and ∃ℝ", arXiv:1406.2636v1, lecture notes.
- M. Schaefer, J. Cardinal and T. Miltzow, "The existential theory of the reals as a complexity class: a compendium", arXiv:2407.18006v1, survey.
