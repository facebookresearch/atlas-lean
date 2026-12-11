# The word problem of Tseitin's semigroup is undecidable

No algorithm decides, for two nonempty words over $a, b, c, d, e$, whether they are equal in Tseitin's semigroup, that is, whether finitely many replacements of one side of a defining relation by the other turn one word into the other.

**Theorem (Tseitin).** Let $\Sigma = \{a, b, c, d, e\}$ and let $C$ be [Tseitin's semigroup](tseitin-s-semigroup.md). For nonempty words $v, w$ over $\Sigma$, $v = w$ in $C$ means that $v$ and $w$ represent the same element of $C$, which, as on [Semigroup presentations and the word problem](../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md), holds if and only if finitely many replacements of a factor equal to one side of a defining relation of $C$ by its other side transform $v$ into $w$. Then the set of pairs $(v, w)$ of nonempty words over $\Sigma$ such that $v = w$ in $C$ is not decidable (Corollary to Theorem 1 in §6 of the source).

The page assumes that the words $v$ and $w$ are nonempty, and that pairs of nonempty words over $\Sigma$ are coded by natural numbers through a coding computable in both directions: the code of a pair is computable from the pair, and from a number one can compute whether it codes a pair and, if it does, the pair. A set of pairs is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

Tseitin states: "**Theorem 1.** *The equivalence problem in $\mathfrak{C}$ is unsolvable.*" and "**Corollary.** *The equivalence problem is unsolvable in the calculus $\mathfrak{C}_1$ [§1(1)].*" (§6, p. 34 of the translation), where $\mathfrak{C}_1$ is the calculus on $\{a, b, c, d, e\}$ with the seven relations of $C$ (§1, p. 22), and "In this work we will consider associative calculi, as defined in [2, VI. §1.1–4]. The equivalence problem for associative calculi will be understood in the sense of [2, VI. §1.9]" (§1, p. 22), his reference [2] being "A. A. Markov. Theory of algorithms. Izdat. Akad. Nauk SSSR, Moscow, 1954. Trudy Mat. Inst. Steklov. no. XLII." (p. 37). He adds: "The proof of Theorem 1 relies on the theorem by P. S. Novikov on the existence of groups with unsolvable identity problem" (§6, p. 34).

The page adds that $v$ and $w$ are nonempty, since $C$ gives the empty word no element, while Tseitin's associative calculi also have the empty word, as the defining relations "$\xi\xi^{-1} \longleftrightarrow$ $(\xi \in A)$" of his calculus $\mathfrak{A}$ show (§6, p. 34); it adds the coding of pairs, which the source does not fix.

Zdanowski states: "**Theorem 7** (Ceitin) *The word problem for $C$ is undecidable.*" (p. 8), after "Ceitin proved that the word problem the semigroup $C$ is undecidable, see [2] or chapter A.4 of [10]." (p. 7), and defines the word problem in the proof of his Theorem 6: "The word problem for $E$ is the set of equations $v = w$ of words from $\Sigma^*$ such that any semigroup satisfying $E$ satisfies also $v = w$. We denote this by $E \models v = w$." (p. 5).

## Depends on

- [Tseitin's semigroup](tseitin-s-semigroup.md)
- [Semigroup presentations and the word problem](../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Novikov–Boone theorem (unsolvability of the word problem)](../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- G. S. Tseitin, "An associative calculus with an insoluble problem of equivalence", *Trudy Matematicheskogo Instituta imeni V. A. Steklova* 52 (1958), pp. 172–189; read in the English translation by C.-F. Nyberg-Brodda, "An associative calculus with unsolvable equivalence problem", appended to C.-F. Nyberg-Brodda, "G. S. Tseytin's seven-relation semigroup with undecidable word problem", [arXiv:2401.11757v1](https://arxiv.org/abs/2401.11757v1), pp. 22–37, whose page numbers are used here (the translation does not mark the pages of the original): §1, p. 22 (associative calculi, the equivalence problem, and the calculus $\mathfrak{C}_1$), and §6, pp. 33–34 (Lemmas 5 and 6, Theorem 1, its Corollary, and the use of Novikov's theorem).
- K. Zdanowski, "One Henkin quantifier in the empty vocabulary suffices for undecidability", *Fundamenta Informaticae* 164(4), 2019, pp. 375–386, doi:10.3233/FI-2019-1774; read as [arXiv:1612.07154v1](https://arxiv.org/abs/1612.07154v1), the only version on arXiv, whose page numbers are used here (the published version could not be read): Section 3, proof of Theorem 6, p. 5 (the word problem for a semigroup), and Section 4, pp. 7–8 (the semigroup $C$ and Theorem 7).
