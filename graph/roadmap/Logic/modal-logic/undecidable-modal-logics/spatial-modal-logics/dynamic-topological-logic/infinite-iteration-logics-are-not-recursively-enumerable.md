# The dynamic topological logics with infinitely many iterations of all spaces, ℝⁿ, Aleksandrov spaces and unit n-balls (n ≥ 2) with homeomorphisms are not recursively enumerable

Consider the following classes of [dynamic topological structures with a homeomorphism](dynamic-topological-structures.md) $(\mathfrak{T}, f)$:

1. the class of all of them;
2. for each $n \geq 1$, the class of those in which $\mathfrak{T}$ is $\mathbb{R}^n$ with its Euclidean topology;
3. the class of those in which $\mathfrak{T}$ is an Aleksandrov space, that is, a [topological space](../../../../../Topology/topological-spaces/topological-space.md) in which the intersection of any family of open sets is open;
4. for each $n \geq 2$, the class of the *unit $n$-ball structures* $(B^n, f)$, in which $B^n = \{x \in \mathbb{R}^n : \lVert x - c \rVert \leq 1\}$ is a closed ball of radius $1$ about a point $c \in \mathbb{R}^n$, with the subspace topology of the Euclidean topology, and $f$ is a homeomorphism of $B^n$ that preserves the Lebesgue measure $\mu$ on $B^n$, that is, $\mu(f^{-1}(S)) = \mu(S)$ for every Lebesgue measurable set $S \subseteq B^n$.

For each of these classes $\mathcal{K}$, and for every $n$ in items 2 and 4, the [dynamic topological logic](dynamic-topological-logics.md) $\mathsf{Log}_\omega\mathcal{K}$, the set of formulas true at every point of every dynamic topological model with $\omega$ iterations based on a structure in $\mathcal{K}$, is not recursively enumerable.

The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that formulas are coded by natural numbers through a Gödel numbering that is computable in both directions: the code of $p_i$ is computable from $i$; the code of a formula is computable from the codes of its immediate subformulas; and from a number one can compute whether it codes a formula, which variable, connective or operator forms the formula, and the codes of its immediate subformulas; a set of formulas is *recursively enumerable* when the set of codes of its members is [recognizable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md).

## Remarks

The source states: "**Theorem 9.** *No logic from the list below is recursively enumerable:* 1. $\mathsf{Log}_\omega\{\langle \mathfrak{T}, f \rangle \mid \langle \mathfrak{T}, f \rangle \text{ a DTS}\}$, 2. $\mathsf{Log}_\omega\{\langle \mathbb{R}^n, f \rangle \mid \langle \mathbb{R}^n, f \rangle \text{ a DTS}\}$, *for* $n \geq 1$, 3. $\mathsf{Log}_\omega\{\langle \mathfrak{T}, f \rangle \mid \langle \mathfrak{T}, f \rangle \text{ a DTS}, \mathfrak{T} \text{ an Aleksandrov space}\}$, 4. $\mathsf{Log}_\omega\{\mathfrak{B}^n \mid \mathfrak{B}^n \text{ a unit ball DTS}\}$, *for* $n \geq 2$." (p. 12). The source fixes no supply of variables and no coding of formulas; the page adds the variables $p_0, p_1, \dots$ and the numbering above.

The source's proof maps a formula $\psi = \psi_1 \wedge \Box_F^+\psi_2 \wedge \Diamond_F(\neg\bigcirc\top \wedge \psi_3)$ in temporal normal form, with a fresh variable $r$, to "$\psi^r = \psi_1 \wedge \Box_F(r \to \Box_F\neg r) \wedge \Box_F^+(\Diamond_F r \to \psi_2) \wedge \Box_F^+(r \to \psi_2[\bigcirc/\bot]) \wedge \Diamond_F(r \wedge \psi_3)$, where $\psi_2[\bigcirc/\bot]$ is the result of replacing every subformula $\bigcirc\chi$ of $\psi_2$ with $\bot$." (p. 12).

## Depends on

- [Dynamic topological structures](dynamic-topological-structures.md)
- [Dynamic topological logics of a class of structures](dynamic-topological-logics.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Homeomorphism](../../../../../Topology/topological-spaces/homeomorphism.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Finite iteration unsatisfiability of temporal normal forms over all structures with a homeomorphism is not recursively enumerable](temporal-normal-forms-unsatisfiable-not-re.md)
- [The finite iteration dynamic topological logics of all spaces, ℝⁿ, Aleksandrov spaces and unit n-balls (n ≥ 2) with homeomorphisms coincide and are not recursively enumerable](finite-iteration-logics-are-not-recursively-enumerable.md)
- [Recognizability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)

## Sources

- B. Konev, R. Kontchakov, F. Wolter and M. Zakharyaschev, "On dynamic topological and metric logics", *Studia Logica* 84(1):129–160, 2006, [doi:10.1007/s11225-006-9005-x](https://doi.org/10.1007/s11225-006-9005-x); read in the [authors' copy](http://titan.dcs.bbk.ac.uk/~roman/papers/dynamo-app.ps) of the version submitted on 10 February 2005, whose page and theorem numbers are used here: Section 2, pp. 4–5 (the classes of structures), and Section 5, Theorem 9 and its proof with Lemmas 11 and 12, pp. 12–13.
