# Validity of storing-free PRSPDL formulas over ∗-separated models is Π¹₁-hard

Consider [PRSPDL](../pdl-with-parallel-composition-prspdl.md) over a countably infinite set of propositional variables and a countably infinite set of atomic programs, and call a formula *storing-free* when neither of the programs $s_1$ and $s_2$ occurs in it. Formulas are identified with natural numbers through a computable coding, and a set of formulas is *$\Pi^1_1$-hard* when every set in $\Pi^1_1$, a class of the [analytical hierarchy](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), many-one reduces to it, as in [Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/analytical-hierarchy/analytical-class-sigma-1-1.md). A formula is *valid over $\ast$-separated models* when it holds at every state of every [∗-separated model](star-separated-prspdl-models.md). Then the set of storing-free formulas valid over $\ast$-separated models is $\Pi^1_1$-hard.

## Remarks

The source's Proposition 6.1 (p. 28) gives $\Pi^1_1$-hardness of $VAL(\mathcal{L}^{\parallel, r_1, r_2}_{PDL}, \mathcal{C})$ for eight classes $\mathcal{C}$ of frames, the last being the class $\mathcal{C}_{\ast sep}$ of all $\ast$-separated frames, where $\mathcal{L}^{\parallel, r_1, r_2}_{PDL}$ is the set of storing-free formulas (p. 28). The page states the case of the class of all $\ast$-separated frames. On p. 20 the source calls $\phi$ valid in a frame $\mathcal{F}$, written $\mathcal{F} \models \phi$, when $\mathcal{M} \models \phi$ for each model $\mathcal{M}$ on $\mathcal{F}$, and satisfied in a class $\mathcal{C}$ of frames when it is satisfied in some frame of $\mathcal{C}$.

The source builds formulas from propositional variables, $\bot$, $\neg$, $\vee$ and boxes, with $a$ ranging over a countably infinite set of program variables and $p$ over a countably infinite set of propositional variables, the remaining Boolean connectives being defined in the usual way (p. 18). The page uses the language of PRSPDL with $\bot$ and $\to$, in which $\neg$ and $\vee$ are defined.

The source does not name its reductions. Its proof (p. 30) ends by reducing the $\mathbb{N} \times \mathbb{N}$ recurring tiling problem to satisfiability of $\mathcal{L}^{\parallel, r_1, r_2}_{PDL}$-formulas in $\mathcal{C}$; as that tiling problem is $\Sigma^1_1$-hard [18], this satisfiability problem is $\Sigma^1_1$-hard too, and so $VAL(\mathcal{L}^{\parallel, r_1, r_2}_{PDL}, \mathcal{C})$ is $\Pi^1_1$-hard. The page states hardness under many-one reductions. The recurring tiling problem takes a finite set $T$ of tile types with a distinguished type $t_1$ and asks whether $T$ tiles $\mathbb{N} \times \mathbb{N}$ with $t_1$ appearing infinitely often in the first row (p. 29).

## Depends on

- [PDL with parallel composition (PRSPDL)](../pdl-with-parallel-composition-prspdl.md)
- [∗-separated PRSPDL models](star-separated-prspdl-models.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/analytical-hierarchy/analytical-class-sigma-1-1.md)

## Proof depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Sources

- P. Balbiani and T. Tinchev, "Definability and computability for PRSPDL", in R. Goré, B. Kooi and A. Kurucz (eds.), *Advances in Modal Logic* 10, College Publications, 2014, pp. 16–33, [PDF](http://www.aiml.net/volumes/volume10/Balbiani-Tinchev.pdf): Section 2.1, p. 18 (syntax), Section 2.3, p. 20 (validity and satisfaction), Section 6, Proposition 6.1, p. 28, and its proof, pp. 29–30, which uses the $\Sigma^1_1$-hardness of the $\mathbb{N} \times \mathbb{N}$ recurring tiling problem, credited to D. Harel, "Recurring dominoes: making the highly undecidable highly understandable", *Annals of Discrete Mathematics* 24 (1985), pp. 51–72, as cited by the source.
