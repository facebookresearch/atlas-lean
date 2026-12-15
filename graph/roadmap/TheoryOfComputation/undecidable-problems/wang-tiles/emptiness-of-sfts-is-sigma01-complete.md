# Emptiness of subshifts of finite type is $\Sigma^0_1$-complete in dimension at least 2

For every $d \ge 2$, deciding whether a subshift of finite type on $\mathbb{Z}^d$, given by finitely many forbidden patterns,
is empty is $\Sigma^0_1$-complete: the presentations of empty subshifts can be recursively enumerated, and every
recursively enumerable problem many-one reduces to emptiness.

**Theorem.** Let $d \ge 2$, and code SFT presentations $(\mathcal{A}, \mathcal{F})$ on $\mathbb{Z}^d$, a finite alphabet with a finite
set of finite forbidden patterns, by natural numbers in a standard computable way. The
[domino problem](../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/domino-problem-of-a-group.md)
of $\mathbb{Z}^d$ with its standard generators,

$$
\mathrm{DP}(\mathbb{Z}^d) = \{ (\mathcal{A}, \mathcal{F}) : X_{\mathcal{F}} = \emptyset \},
$$

is $\Sigma^0_1$-complete under many-one reductions, where $\Sigma^0_1$ is the class
[$\Sigma_1$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md) of the linked page: it is in $\Sigma_1$, and every predicate $P$ on $\mathbb{N}$ in
$\Sigma_1$ [many-one reduces](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
to it, by a computable $f$ with $P(x)$ if and only if $f(x) \in \mathrm{DP}(\mathbb{Z}^d)$.

Sources that call the domino problem the question whether $X_{\mathcal{F}} \ne \emptyset$ state the same result as the
[$\Pi^0_1$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)-completeness of that complement.

## Depends on

- [Domino problem of a finitely generated group](../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/domino-problem-of-a-group.md)
- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Mapping reductions are computed by multi-stack machines](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Tychonoff's theorem](../../../Topology/compactness/tychonoff-theorem.md)
- [Finite topological spaces are compact](../../../Topology/compactness/finite-topological-space-compact.md)
- [Σ₁ is the class of recursively enumerable predicates](../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Every recognizable predicate many-one reduces to the halting set](../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)

## Expansion

Membership: by compactness of $\mathcal{A}^{\mathbb{Z}^d}$, $X_{\mathcal{F}} = \emptyset$ exactly when, for some $n$, every pattern on
$\{-n, \dots, n\}^d$ contains a pattern of $\mathcal{F}$, a condition that is decidable for each $n$. Hardness: from a Turing
machine $M$ one computes Robinson's subshift of finite type $R_M$ on $\mathbb{Z}^2$, which encodes the computations of $M$
and is empty exactly when $M$ halts; for $d > 2$ the rules that the symbols at $x \pm e_i$ equal the symbol at $x$ for
$i > 2$ lift it to $\mathbb{Z}^d$ (proof of Theorem 7 and footnote 1 of the first source). Composed with the reduction of
every recursively enumerable predicate to halting, this gives hardness. This page becomes ready once a page states
that construction (Berger; Robinson): an SFT on $\mathbb{Z}^2$, computable from a Turing machine, that is empty exactly when
the machine halts. [The tiling problem is undecidable](the-tiling-problem-is-undecidable.md) needs the same construction.

## Sources

- E. Jeandel and P. Vanier, "Hardness of conjugacy, embedding and factorization of multidimensional subshifts of finite type", *30th International Symposium on Theoretical Aspects of Computer Science (STACS 2013)*, Leibniz International Proceedings in Informatics 20, pp. 490–501, 2013, doi:[10.4230/LIPIcs.STACS.2013.490](https://doi.org/10.4230/LIPIcs.STACS.2013.490): the introduction, p. 490 (the emptiness problem for subshifts of finite type in dimension $d > 1$ is $\Sigma^0_1$-complete, credited to R. Berger, *The Undecidability of the Domino Problem*, PhD thesis, Harvard University, 1964); Section 1.3, p. 493 (the classes $\Sigma^0_n$ and $\Pi^0_n$, many-one reductions and completeness); the proof of Theorem 7 and its footnote 1, p. 494 (Robinson's subshift $R_M$, empty exactly when $M$ halts, and its lift to higher dimensions); and Theorems 9 and 10 with their proofs, p. 495.
- B. Hellouin de Menibus and R. Pallen, "Two-player domino games", in *Twenty Years of Theoretical and Practical Synergies (CiE 2024)*, Lecture Notes in Computer Science 14773, pp. 139–152, Springer, 2024, doi:[10.1007/978-3-031-64309-5_12](https://doi.org/10.1007/978-3-031-64309-5_12); read in arXiv:2310.19759v2: Section 2.2, which recalls that the domino problem on $\mathbb{Z}^d$, $d > 1$, is $\Pi^0_1$-complete.
