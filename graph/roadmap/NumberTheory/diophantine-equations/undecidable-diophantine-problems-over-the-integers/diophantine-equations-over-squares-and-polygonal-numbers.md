# Diophantine equations with unknowns restricted to squares or polygonal numbers are undecidable with seventeen or eighteen unknowns

No algorithm decides whether an integer polynomial in $17$ variables has a zero all of whose coordinates are perfect squares, nor, with $18$ variables, a zero whose coordinates are triangular, generalized pentagonal or generalized octagonal numbers.

Let $\square = \{x^2 : x \in \mathbb{Z}\}$ be the set of integer squares, and let

$$
\mathrm{Tri} = \{ T_x : x \in \mathbb{Z} \}, \qquad \mathrm{Pen} = \{ p_5(x) : x \in \mathbb{Z} \}, \qquad \mathrm{Octa} = \{ p_8(x) : x \in \mathbb{Z} \},
$$

where $T_x = x(x+1)/2$ are the triangular numbers, $p_5(x) = x(3x - 1)/2$ the generalized pentagonal numbers and $p_8(x) = x(3x - 2)$ the generalized octagonal numbers. For a set $S \subseteq \mathbb{Z}$ and $n \ge 1$, say that *$\exists^n$ over $S$ is undecidable* when there is no algorithm that decides, for an arbitrary polynomial $P(z_1, \dots, z_n) \in \mathbb{Z}[z_1, \dots, z_n]$, whether $P(z_1, \dots, z_n) = 0$ for some $z_1, \dots, z_n \in S$.

**Theorem (Sun).** $\exists^{17}$ over $\square$, $\exists^{18}$ over $\mathrm{Tri}$, $\exists^{18}$ over $\mathrm{Pen}$ and $\exists^{18}$ over $\mathrm{Octa}$ are all undecidable.

Conventions: equivalently, for squares, there is no algorithm deciding whether $P(x_1^2, \dots, x_{17}^2) = 0$ has an integer solution. The source conjectures that $\exists^3$ over $\square$ is already undecidable; that is not part of the theorem.

## Depends on

- [Polygonal numbers](../../quadratic-forms-sums-of-squares/waring-figurate/polygonal-numbers/polygonal-number.md) (defined there for natural $n$; here the generalized values $p_s(x)$ at all integers $x$, as defined above)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The halting problem is recognizable by multi-stack machines](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Recursively enumerable sets represented with unknowns ranging over squares and polygonal numbers](r-e-sets-represented-over-squares-and-polygonal-numbers.md)

## Expansion

Prove that there is a recursively enumerable subset of $\mathbb{N}$ that is not recursive (Corollary 1.7).

Prove that if any of $\exists^{17}$ over $\square$, $\exists^{18}$ over $\mathrm{Tri}$, $\exists^{18}$ over $\mathrm{Pen}$ and $\exists^{18}$ over $\mathrm{Octa}$ is decidable, then every recursively enumerable subset of $\mathbb{N}$ is recursive (Corollary 1.7).

## Sources

- Zhi-Wei Sun, *Further results on Hilbert's tenth problem*, Sci. China Math. 64 (2021), no. 2, 281–306, https://doi.org/10.1007/s11425-020-1813-5, read in the copy arXiv:1704.03504v7: the statement is Corollary 1.7 there and the representation theorem is Theorem 1.6; the fact that every integer has the form $2^{\delta}(x^2 - y^2)$ with $\delta \in \{0, 1\}$ is Lemma 6.1 (i) of that version, and the proof of Theorem 1.6 is in Section 6.
