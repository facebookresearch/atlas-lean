# The finite iteration dynamic topological logics of all spaces, ℝⁿ, Aleksandrov spaces and unit n-balls (n ≥ 2) with homeomorphisms coincide and are not recursively enumerable

Consider the following classes of [dynamic topological structures with a homeomorphism](dynamic-topological-structures.md) $(\mathfrak{T}, f)$:

1. the class of all of them;
2. for each $n \geq 1$, the class of those in which $\mathfrak{T}$ is $\mathbb{R}^n$ with its Euclidean topology;
3. the class of those in which $\mathfrak{T}$ is an Aleksandrov space, that is, a [topological space](../../../../../Topology/topological-spaces/topological-space.md) in which the intersection of any family of open sets is open;
4. for each $n \geq 2$, the class of the *unit $n$-ball structures* $(B^n, f)$, in which $B^n = \{x \in \mathbb{R}^n : \lVert x - c \rVert \leq 1\}$ is a closed ball of radius $1$ about a point $c \in \mathbb{R}^n$, with the subspace topology of the Euclidean topology, and $f$ is a homeomorphism of $B^n$ that preserves the Lebesgue measure $\mu$ on $B^n$, that is, $\mu(f^{-1}(S)) = \mu(S)$ for every Lebesgue measurable set $S \subseteq B^n$.

The [finite iteration dynamic topological logics](dynamic-topological-logics.md) $\mathsf{Log}_{\mathsf{fin}}\mathcal{K}$ of all these classes $\mathcal{K}$, for every $n$ in items 2 and 4, are one and the same set of formulas, and this set is not recursively enumerable.

The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that formulas are coded by natural numbers through a Gödel numbering that is computable in both directions: the code of $p_i$ is computable from $i$; the code of a formula is computable from the codes of its immediate subformulas; and from a number one can compute whether it codes a formula, which variable, connective or operator forms the formula, and the codes of its immediate subformulas; a set of formulas is *recursively enumerable* when the set of codes of its members is [recognizable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md).

## Remarks

The source, Theorem 5 (p. 8). The source fixes no supply of variables and no coding of formulas; the page adds the variables $p_0, p_1, \dots$ and the numbering above.

On the classes, the source (p. 4; p. 5).

The source's proof (p. 8; p. 11).

The source's claims beyond the statement above. Gabelaia, Kurucz, Wolter and Zakharyaschev note that, by [21], satisfiability of $\mathcal{ML}^{\circ}_2$-formulas over dynamic topological structures is undecidable when the DTSs carry homeomorphisms, already when the models have finitely many iterations (p. 25); their reference [21] is the first source.

## Depends on

- [Dynamic topological structures](dynamic-topological-structures.md)
- [Dynamic topological logics of a class of structures](dynamic-topological-logics.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Homeomorphism](../../../../../Topology/topological-spaces/homeomorphism.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [The complement of PCP is not recognizable](../../../../../TheoryOfComputation/undecidable-problems/undecidable-problems-for-context-free-grammars/exists-not-tm2-recognizable-not-pcp.md)
- [Recognizability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)

## Sources

- B. Konev, R. Kontchakov, F. Wolter and M. Zakharyaschev, "On dynamic topological and metric logics", *Studia Logica* 84(1):129–160, 2006, [doi:10.1007/s11225-006-9005-x](https://doi.org/10.1007/s11225-006-9005-x); read in the [authors' copy](http://titan.dcs.bbk.ac.uk/~roman/papers/dynamo-app.ps) of the version submitted on 10 February 2005, whose page and theorem numbers are used here: Section 2, pp. 4–5 (the classes of structures, Aleksandrov spaces and unit balls), and Section 4, Theorem 5 and its proof, pp. 8–11.
- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, "Non-primitive recursive decidability of products of modal logics with expanding domains", *Annals of Pure and Applied Logic* 142(1–3):245–268, 2006, [doi:10.1016/j.apal.2006.01.001](https://doi.org/10.1016/j.apal.2006.01.001); read in the second author's copy of the revised version, "Preprint submitted to Elsevier Science 19 November 2005", in the [Internet Archive](http://web.archive.org/web/20080419011516/http://www.dcs.kcl.ac.uk/staff/kuag/publi/expand.ps), whose page and theorem numbers are used here: Section 4, p. 25.
