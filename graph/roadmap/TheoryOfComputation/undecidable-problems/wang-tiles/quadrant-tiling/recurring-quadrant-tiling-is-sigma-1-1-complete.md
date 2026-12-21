# The recurring tiling problem for the quadrant is Σ¹₁-complete

An instance of the *recurring tiling problem* is a finite set $T$ of [Wang tiles](../wang-tiles-and-valid-tilings.md) with a designated tile $d \in T$. A *tiling of the quadrant* by $T$ is a function $f : \mathbb N \times \mathbb N \to T$ whose adjacent edges match: $f(i, j)_N = f(i, j + 1)_S$ and $f(i, j)_E = f(i + 1, j)_W$ for all $(i, j) \in \mathbb N \times \mathbb N$, where $t_N, t_E, t_S, t_W$ are the north, east, south and west colours of a tile $t$. The instance $(T, d)$ is a yes-instance when some tiling $f$ of the quadrant by $T$ has $f(0, j) = d$ for infinitely many $j \in \mathbb N$, that is, $d$ occurs infinitely often in the first column. The set of codes of yes-instances is [$\Sigma^1_1$-complete under many-one reductions](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md): it is in $\Sigma^1_1$, and every problem in $\Sigma^1_1$ many-one reduces to it.

The page assumes that colours are natural numbers and that instances $(T, d)$ are coded by natural numbers through a coding computable in both directions: from a number one can compute whether it codes an instance and, if so, the colours of its tiles and which tile is designated, and the code of an instance is computable from these data.

## Remarks

In Section 2 the source credits domino, or tiling, problems to Wang, with related independent work by Büchi, and sets them on the integer grid $G = Z \times Z$, all or part of which is to be tiled with coloured dominoes. A domino is a unit square of fixed orientation, aligned with the axes of $G$, with one colour on each edge; its *type* lists its four colours in the order *left, right, up, down*, and a finite set $T$ of types tiles a portion $P$ of $G$ when $P$ can be covered by dominoes of types in $T$ alone so that adjacent edges have the same colour (p. 225). The source's survey of the same problems writes $G^+ = \mathbb N \times \mathbb N$ (D. Harel, *Recurring dominoes: making the highly undecidable highly understandable*, Section 2.1, p. 54). The page reads the first column of $G^+$ as $\{0\} \times \mathbb N$, and the colours *left, right, up, down* of a domino type as the west, east, north and south colours of a Wang tile.

The statement is Theorem 6.4 of the source for its problem R5, whether $T$ can tile $G^+$ with a given $d \in T$ infinitely often in the first column (Section 6, p. 236). The source describes the $\Sigma_1^1/\Pi_1^1$ level, also known as the coinductive/inductive level, as the analytical hierarchy's first level, given by arithmetic formulas with a single function or predicate quantifier ahead of an arithmetical matrix (Section 3, p. 227). The survey places $\Sigma_1^1$ and its complement $\Pi_1^1$ near the bottom of the analytical hierarchy, as the classes of sets definable over $\mathbb N$ by formulas $\exists fR$ and $\forall fR$, respectively, with $R$ arithmetical (p. 54); it states the problem as its R2, a tiling of $G^+$ with $d_0$ infinitely often in the first column (p. 54), and gives the $\Sigma_1^1$-completeness of R1, R2 and R3, citing its reference [H2], as Fact (v) (p. 55). The page reads this class as the linked class $\Sigma^1_1$. Neither text names the reductions for this completeness; the page adds many-one reductions and the coding of instances.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [The pairing function is computable](../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md) — indices for the bits of a tiling.
- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md) — recurrence of instruction $1$ from configuration $(1,0,0)$.

## Expansion

**Membership.** A uniform arithmetical predicate of an input code and a binary oracle that holds exactly for valid codes and oracles describing a matching tiling with $d$ in the first column at unbounded heights. The bit at $\langle\langle i,j\rangle,a\rangle$ indicates whether tile number $a$ occupies $(i,j)$, for $0\le a<|T|$ in a fixed computable ordering of $T$.

**Hardness from two-counter recurrence.** The missing results for this formulation are:

- $\Sigma^1_1$-hardness under many-one reductions for the linked machine problem with computable encoding and decoding of instruction tables, decidable code validity and invalid codes counted as no-instances.
- A computable translation of a machine to a finite Wang tile set $U$ and subsets $F\subseteq L\subseteq U$ such that the machine has a recurring computation if and only if some quadrant tiling by $U$ has its first column entirely in $L$ and infinitely many entries of that column in $F$. There is no additional condition on the bottom row.
- A computable translation of $(U,L,F)$ to an instance $(T,d)$ with no boundary condition. For every infinite $S\subseteq\mathbb N$, some quadrant tiling by $U$ has first column in $L$ with entries in $F$ exactly at heights in $S$ if and only if some quadrant tiling by $T$ has $d$ in its first column exactly at heights in $S$.

**Turing-machine problems in the source.** These are distinct from the two-counter problem:

- The $\Sigma^1_1$-completeness of C1: an infinite computation of a nondeterministic Turing machine from a blank tape with infinitely many returns to the start state $q_0$ (after Corollary 6.2, p. 233). The two-counter page credits this Turing-machine result to D. Harel, A. Pnueli and J. Stavi, *Journal of Computer and System Sciences* 26 (1983).
- The $\Sigma^1_1$-hardness of C2: an infinite computation from some tape, state and head position with infinitely many entries into $q_0$, each by a leftward step onto a blank cell (p. 235).
- The first-column versions of the two reductions: R5 to C1 (Theorem 6.3, p. 234, and Theorem 6.4, p. 236) and C2 to R5 (Claim 2, pp. 235–236, and Theorem 6.4, p. 236). Neither may impose the boundary condition of Claim 1 for C1′ (pp. 234–235).

## Sources

- D. Harel, "Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness", *Journal of the ACM* 33(1):224–248, 1986, doi:[10.1145/4904.4993](https://doi.org/10.1145/4904.4993); read in the scan of the journal pages posted on the author's institutional publication list, with the journal's page numbers: Section 2, pp. 225–227 (dominoes); Section 3, p. 227 (the $\Sigma^1_1$ level); Section 6, pp. 233–236 (Lemma 6.1, Corollary 6.2, problem C1, Theorem 6.3 and its proof, problems R4–R6 and Theorem 6.4).
- D. Harel, "Recurring dominoes: making the highly undecidable highly understandable", *Annals of Discrete Mathematics* 24, 1985, pp. 51–72 (also cited as *Topics in the Theory of Computation*, North-Holland Mathematics Studies 102); read in the scan of the published pages on the author's institutional publication list: Section 2.1, pp. 54–55 (the domino problems, the classes $\Sigma^1_1$ and $\Pi^1_1$, and the Fact).
