# A finitely presented group with undecidable word problem and almost quadratic Dehn function

There is a finitely presented group with undecidable word problem whose Dehn function is bounded by a quadratic function on an infinite set of lengths, although it is not bounded by any recursive function.

For a finite presentation $G = \langle A \mid R \rangle$, the Dehn function $f\colon \mathbb{N} \to \mathbb{N}$ is the least non-decreasing function such that every word $w$ of length at most $n$ that equals $1$ in $G$ is freely equal to a product of at most $f(n)$ conjugates of relators from $R$ and their inverses; equivalently $f(n)$ is the maximal area of minimal van Kampen diagrams with perimeter at most $n$. A function $f\colon \mathbb{N} \to \mathbb{N}$ is almost quadratic if there are a constant $C > 0$ and an infinite set $B \subseteq \mathbb{N}$ with $f(b) < Cb^2$ for all $b \in B$.

By Theorem 1.1 of the source, there exists a finitely presented group $G$ with undecidable word problem whose Dehn function is almost quadratic.

## Depends on

- [Solvable word problem](word-problem-solvable.md)
- [Group](../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Dehn function of a group presentation](../../free-groups/automorphisms-of-free-groups/dehn-functions-of-automorphism-groups-of-free-gr/dehn-function.md)
- [Almost quadratic function](almost-quadratic-function.md)

## Proof depends on

- [Halting is undecidable](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [A non-recursive language with infinitely many good numbers](sparse-recognizer-good-numbers.md)

## Expansion

- Prove that a finitely presented group has decidable word problem if and only if its Dehn function is bounded above by a recursive function (used without proof in Olshanskii, arXiv:1104.1476v1, §1, citing Gersten and Birget–Rips–Sapir).

## Sources

- A. Yu. Olshanskii, with an appendix by M. V. Sapir, "Groups with undecidable word problem and almost quadratic Dehn function", Journal of Topology 5 (2012), no. 4, 785–886, https://doi.org/10.1112/jtopol/jts020; arXiv:1104.1476v1 (Theorem 1.1, Corollary 1.2, Theorem 1.3 and Theorem 14.1 of the appendix, of arXiv:1104.1476v1).
