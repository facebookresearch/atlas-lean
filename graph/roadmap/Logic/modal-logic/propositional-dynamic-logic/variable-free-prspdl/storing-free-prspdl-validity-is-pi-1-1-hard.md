# Validity of storing-free PRSPDL formulas over ∗-separated models is Π¹₁-hard

Consider [PRSPDL](../pdl-with-parallel-composition-prspdl.md) over a countably infinite set of propositional variables and a countably infinite set of atomic programs, and call a formula *storing-free* when neither of the programs $s_1$ and $s_2$ occurs in it. Formulas are identified with natural numbers through a computable coding, and a set of formulas is *$\Pi^1_1$-hard* when every set in $\Pi^1_1$, a class of the [analytical hierarchy](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), many-one reduces to it, as in [Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/analytical-hierarchy/analytical-class-sigma-1-1.md). A formula is *valid over $\ast$-separated models* when it holds at every state of every [∗-separated model](star-separated-prspdl-models.md). Then the set of storing-free formulas valid over $\ast$-separated models is $\Pi^1_1$-hard.

## Remarks

The source states the result for eight classes of frames, the class of all $\ast$-separated frames among them: "Proposition 6.1 $VAL(\mathcal{L}^{\parallel, r_1, r_2}_{PDL}, \mathcal{C})$ is $\Pi^1_1$-hard for the following classes $\mathcal{C}$ of frames:", the last of which is "the class $\mathcal{C}_{\ast sep}$ of all $\ast$-separated frames." (p. 28), where "Let $\mathcal{L}^{\parallel, r_1, r_2}_{PDL}$ be the set of all storing-free formulas." (p. 28). The page states the case of the class of all $\ast$-separated frames. The source defines validity in a frame and satisfaction in a class of frames: "A formula $\phi$ is said to be valid in the frame $\mathcal{F}$, in symbols $\mathcal{F} \models \phi$, iff for all models $\mathcal{M}$ on $\mathcal{F}$, $\mathcal{M} \models \phi$." and "A formula $\phi$ is said to be satisfied in a class $\mathcal{C}$ of frames iff there exists a frame $\mathcal{F}$ in $\mathcal{C}$ such that $\phi$ is satisfied in $\mathcal{F}$." (p. 20).

The source builds formulas from propositional variables, $\bot$, $\neg$, $\vee$ and boxes, "where $a$ ranges over a countably infinite set of program variables and $p$ ranges over a countably infinite set of propositional variables. The other Boolean constructs for formulas are defined as usual." (p. 18). The page uses the language of PRSPDL with $\bot$ and $\to$, in which $\neg$ and $\vee$ are defined.

The source does not name its reductions. Its proof concludes: "Hence, the $\mathbb{N} \times \mathbb{N}$ recurring tiling problem is reducible to satisfiability in the class $\mathcal{C}$ of $\mathcal{L}^{\parallel, r_1, r_2}_{PDL}$-formulas. Since the $\mathbb{N} \times \mathbb{N}$ recurring tiling problem is $\Sigma^1_1$-hard [18], satisfiability in the class $\mathcal{C}$ of $\mathcal{L}^{\parallel, r_1, r_2}_{PDL}$-formulas is $\Sigma^1_1$-hard. Thus, $VAL(\mathcal{L}^{\parallel, r_1, r_2}_{PDL}, \mathcal{C})$ is $\Pi^1_1$-hard." (p. 30). The page states hardness under many-one reductions. The recurring tiling problem asks, of "a finite set $T$ of tile types which includes some distinguished tile type $t_1$", whether "$T$ can tile $\mathbb{N} \times \mathbb{N}$ in such a way that $t_1$ occurs infinitely often in the first row" (p. 29).

## Depends on

- [PDL with parallel composition (PRSPDL)](../pdl-with-parallel-composition-prspdl.md)
- [∗-separated PRSPDL models](star-separated-prspdl-models.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/analytical-hierarchy/analytical-class-sigma-1-1.md)

## Proof depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Sources

- P. Balbiani and T. Tinchev, "Definability and computability for PRSPDL", in R. Goré, B. Kooi and A. Kurucz (eds.), *Advances in Modal Logic* 10, College Publications, 2014, pp. 16–33, [PDF](http://www.aiml.net/volumes/volume10/Balbiani-Tinchev.pdf): Section 2.1, p. 18 (syntax), Section 2.3, p. 20 (validity and satisfaction), Section 6, Proposition 6.1, p. 28, and its proof, pp. 29–30, which uses the $\Sigma^1_1$-hardness of the $\mathbb{N} \times \mathbb{N}$ recurring tiling problem, credited to D. Harel, "Recurring dominoes: making the highly undecidable highly understandable", *Annals of Discrete Mathematics* 24 (1985), pp. 51–72, as cited by the source.
