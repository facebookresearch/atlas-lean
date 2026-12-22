# A finitely presented amenable group with unsolvable word problem has unsolvable word problem on every exponentially generic set

If $G$ is a finitely presented amenable group with unsolvable word problem, then for every finite generating set no partial algorithm that never gives a wrong answer solves the word problem on an exponentially generic set of words.

Let $W$ be the set of words over a finite generating set of $G$ and $W_n$ the words of length at most $n$. A set $X \subseteq W$ is exponentially generic if $|X \cap W_n| / |W_n|$ tends to $1$ exponentially fast. A *partial algorithm* for the word problem takes a word $w \in W$ and never gives a wrong answer, on any input: when it halts, it either answers correctly whether $w = 1$ in $G$ or answers "don't know", and it may also fail to halt. The word problem of $G$ is *solvable on* $X \subseteq W$ if some partial algorithm halts with the correct answer on every $w \in X$. If $G$ is a finitely presented amenable group with unsolvable word problem, then for any choice of finite generating set the word problem of $G$ is not solvable on any exponentially generic subset of $W$ (Theorem 2.3 of the source).

The source poses as an open problem the construction of a finitely presented group whose word problem is undecidable on every generic set of inputs.

## Depends on

- [Word](word.md), for words in signed generators.
- [Solvable word problem](word-problem-solvable.md)
- [Group](../../group-basics/group.md)
- [Finitely presented group](../finite-generation-and-presentation/finitely-presented-group.md)
- [Amenable group (Følner condition)](../../../Geometry/geometric-group-theory/amenable-groups/is-amenable.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Exists computable word translation](exists-computable-word-translation.md), for value-preserving changes of generators.
- [Primitive recursiveness of free-group word reduction](primrec-free-group-reduce.md)
- [Existential projection preserves recursive enumerability](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/exists.md)
- [Recursively enumerable predicates are closed under conjunction](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/and-2.md)
- [Selection for r.e. relations](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/exists-partrec-choose.md)
- [A finitely generated group admits a left-invariant mean if and only if it satisfies the Følner condition](../../../Geometry/geometric-group-theory/amenable-groups/invariant-means/invariant-means-and-the-folner-condition.md)
- [Kesten's spectral radius criterion for amenability](../../../Geometry/geometric-group-theory/amenable-groups/analytic-tests/kesten-spectral-radius-criterion-for-amenability.md), for the root limsup of even-time return probabilities of the uniform walk on a finite symmetric generating set.

## Expansion

- **Recognition of identity words.** For a finitely presented group, the words representing $1$ form a recursively enumerable set over every finite generating set.
- **Solvability from trivial suffixes.** Suppose the words representing $1$ are recursively enumerable and $\mathcal{A}$ is a partial algorithm for the word problem. If for every $w \in W$ there is a word $v$ representing $1$ such that $\mathcal{A}$ answers yes or no on the concatenation $wv$, then the word problem is solvable.
- **Kesten–Grigorchuk cogrowth for signed words.** For an amenable group with a nonempty finite generating set, let $V_k$ be the words of length exactly $k$ representing $1$. Then $(|V_k|/|W_k|)^{1/k} \to 1$ along even $k$, counting distinct signed letters separately even when they represent the same group element.

## Background

- [A finitely presented group with a non-trivial law and unsolvable word problem](exists-finitely-presented-law-unsolvable-2.md), for Kharlampovich's solvable example.
- [Virtually solvable groups admit left-invariant means](../../../Geometry/geometric-group-theory/amenable-groups/invariant-means/virtually-solvable-groups-admit-invariant-means.md)

## Sources

- R. Gilman, A. Miasnikov and D. Osin, "Exponentially generic subsets of groups", Illinois Journal of Mathematics 54 (2010), no. 1, 371–388, https://doi.org/10.1215/ijm/1299679753; read in arXiv:1007.0552v1, whose numbering is used here (Theorem 2.3 and the closing problem of arXiv:1007.0552v1).
