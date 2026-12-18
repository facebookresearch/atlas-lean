# The recurring tiling problem for the quadrant is Σ¹₁-complete

An instance of the *recurring tiling problem* is a finite set $T$ of [Wang tiles](../wang-tiles-and-valid-tilings.md) with a designated tile $d \in T$. A *tiling of the quadrant* by $T$ is a function $f : \mathbb N \times \mathbb N \to T$ whose adjacent edges match: $f(i, j)_N = f(i, j + 1)_S$ and $f(i, j)_E = f(i + 1, j)_W$ for all $(i, j) \in \mathbb N \times \mathbb N$, where $t_N, t_E, t_S, t_W$ are the north, east, south and west colours of a tile $t$. The instance $(T, d)$ is a yes-instance when some tiling $f$ of the quadrant by $T$ has $f(0, j) = d$ for infinitely many $j \in \mathbb N$, that is, $d$ occurs infinitely often in the first column. The set of codes of yes-instances is [$\Sigma^1_1$-complete under many-one reductions](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md): it is in $\Sigma^1_1$, and every problem in $\Sigma^1_1$ many-one reduces to it.

The page assumes that colours are natural numbers and that instances $(T, d)$ are coded by natural numbers through a coding computable in both directions: from a number one can compute whether it codes an instance and, if so, the colours of its tiles and which tile is designated, and the code of an instance is computable from these data.

## Remarks

The source defines: "Domino or tiling problems, introduced by Wang [36] (with related independent work done by Buchi [7]), appear repeatedly in the literature, mainly in connection with negative results of undecidability or NP-completeness. The general setting of such problems is the integer grid $G = Z \times Z$ and certain notched tiles or colored dominos with which $G$ or parts of it are to be tiled." and "Geometrically, a domino is a $1 \times 1$ square, fixed in orientation, with edges parallel to the axes of $G$, and with colors associated with its edges. The *type* of a domino is the set of its four colors in the order, say, (*left, right, up, down*). Given a finite set $T$ of domino types and a portion $P$ of the grid $G$, we say that *$T$ can tile $P$* if it is possible to cover $P$ using only dominos of the types appearing in $T$, such that adjacent edges are monochromatic." (Section 2, p. 225). Its survey of the same problems sets "Let $G = Z \times Z$, $G^+ = \mathbb N \times \mathbb N$" (D. Harel, "Recurring dominoes: making the highly undecidable highly understandable", Section 2.1, p. 54). The page reads the first column of $G^+$ as $\{0\} \times \mathbb N$, and the colours *left, right, up, down* of a domino type as the west, east, north and south colours of a Wang tile.

The source states: "R5: Given $T$ and $d \in T$, can $T$ tile $G^+$ with $d$ occurring infinitely often in the first column?" and "THEOREM 6.4. *R4–R6 are all $\Sigma^1_1$-complete.*" (Section 6, p. 236). It describes "the $\Sigma_1^1/\Pi_1^1$ (sometimes called the coinductive/inductive) level" as "the first level of the analytical hierarchy, characterized by formulas over arithmetic with one function (or predicate) quantifier and an arithmetical matrix" (Section 3, p. 227), and the survey as "The class $\Sigma_1^1$ and its complement $\Pi_1^1$ reside low in the analytical hierarchy and represent sets characterizable, respectively, by formulas over $\mathbb N$ of the forms $\exists fR$ and $\forall fR$ for arithmetical $R$." (p. 54), where the problem is R2: "Given $T$; can $T$ tile $G^+$ such that $d_0$ occurs in the tiling infinitely often in the first column?" (p. 54), with "R1, R2 and R3 are $\Sigma_1^1$-complete, [H2]." (p. 55). The page reads this class as the linked class $\Sigma^1_1$. Neither text names the reductions for this completeness; the page adds many-one reductions and the coding of instances.

## Depends on

- [The recurrent tiling problem](recurrent-tiling-problem.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

None.

## Expansion

The source proves Theorem 6.4 "Similar to the previous proof", adding "in R5, $M$ is simply required to move to the extreme left before signaling" (p. 236). The proof of its Theorem 6.3 (pp. 234–236) has steps that no page states:

- The $\Sigma^1_1$-completeness of problem C1, whether a nondeterministic Turing machine started on a blank tape admits an infinite computation that reenters its start state $q_0$ infinitely often, stated after Corollary 6.2 (p. 233) and obtained from Lemma 6.1, whose proof rests on Section 5 of the source.
- Membership in $\Sigma^1_1$: a nondeterministic machine that tiles the positions one by one in a spiral, rejects when colours fail to match and signals each use of $d$ by reentering $q_0$, which reduces the tiling problem to C1 (first paragraph of the proof of Theorem 6.3, p. 234).
- Hardness: the $\Sigma^1_1$-hardness of the machine problem C2, whether a machine started in some state at some location on some tape admits an infinite computation that reenters $q_0$ infinitely often from the right onto a blank cell, which the source obtains by making the machines of Lemma 6.1 oblivious of their initial configuration (p. 235); and the domino construction of Claim 2, which reduces C2 to tilings of $G^+$ with $d$ infinitely often (pp. 235–236), modified for R5 as above. Claim 1, with problem C1′ and its own domino construction (pp. 234–235), gives the version with a boundary condition.

Leads: the page on [recurring computations of two-counter machines](../../../equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md) names the same statement on Turing machines as C1, crediting it to D. Harel, A. Pnueli and J. Stavi, *Journal of Computer and System Sciences* 26 (1983); and the source's survey of these problems (D. Harel, "Recurring dominoes: making the highly undecidable highly understandable", *Annals of Discrete Mathematics* 24, 1985, pp. 51–72) states R5 as its problem R2 (p. 54) and its $\Sigma^1_1$-completeness as Fact (v) (p. 55), citing its reference [H2].

## Sources

- D. Harel, "Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness", *Journal of the ACM* 33(1):224–248, 1986, doi:[10.1145/4904.4993](https://doi.org/10.1145/4904.4993); read in the scan of the journal pages posted on the author's institutional publication list, with the journal's page numbers: Section 2, pp. 225–227 (dominoes); Section 3, p. 227 (the $\Sigma^1_1$ level); Section 6, pp. 233–236 (Lemma 6.1, Corollary 6.2, problem C1, Theorem 6.3 and its proof, problems R4–R6 and Theorem 6.4).
- D. Harel, "Recurring dominoes: making the highly undecidable highly understandable", *Annals of Discrete Mathematics* 24, 1985, pp. 51–72 (also cited as *Topics in the Theory of Computation*, North-Holland Mathematics Studies 102); read in the scan of the published pages on the author's institutional publication list: Section 2.1, pp. 54–55 (the domino problems, the classes $\Sigma^1_1$ and $\Pi^1_1$, and the Fact).
