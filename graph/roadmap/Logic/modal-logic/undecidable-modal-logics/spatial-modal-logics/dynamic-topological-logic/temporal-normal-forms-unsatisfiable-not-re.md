# Finite iteration unsatisfiability of temporal normal forms over all structures with a homeomorphism is not recursively enumerable

A [$\mathcal{DTL}$-formula](dynamic-topological-formulas.md) $\psi$ is in *temporal normal form* if $\psi = \psi_1 \wedge \Box_F^+\psi_2 \wedge \Diamond_F(\neg\bigcirc\top \wedge \psi_3)$, where $\psi_3$ contains none of the temporal operators $\bigcirc$, $\Box_F$ and $\Diamond_F$, and $\psi_1$ and $\psi_2$ contain neither $\Box_F$ nor $\Diamond_F$ and no occurrence of $\bigcirc$ within the scope of another $\bigcirc$. Let $\mathcal{K}$ be the class of all [dynamic topological structures with a homeomorphism](dynamic-topological-structures.md). Then the set of formulas $\neg\psi$ such that $\psi$ is in temporal normal form and $\neg\psi$ belongs to the [finite iteration dynamic topological logic](dynamic-topological-logics.md) $\mathsf{Log}_{\mathsf{fin}}\mathcal{K}$ is not recursively enumerable.

The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that formulas are coded by natural numbers through a Gödel numbering that is computable in both directions: the code of $p_i$ is computable from $i$; the code of a formula is computable from the codes of its immediate subformulas; and from a number one can compute whether it codes a formula, which variable, connective or operator forms the formula, and the codes of its immediate subformulas; a set of formulas is *recursively enumerable* when the set of codes of its members is [recognizable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md).

## Remarks

The source states: "Say that a $\mathcal{DTL}$-formula $\psi$ is in *temporal normal form* if $\psi = \psi_1 \wedge \Box_F^+\psi_2 \wedge \Diamond_F(\neg\bigcirc\top \wedge \psi_3)$, where $\psi_3$ does not contain occurrences of temporal operators and both $\psi_1$ and $\psi_2$ are $\mathcal{DTL}_\bigcirc$-formulas without nested $\bigcirc$. The formula $\varphi_{A,P}$ defined above is clearly equivalent to a formula in temporal normal form." (p. 11), where $\mathcal{DTL}_\bigcirc$ is "the fragment of $\mathcal{DTL}$ which does not use $\Box_F$ and $\Diamond_F$" (p. 4), and: "**Corollary 8.** *The set of formula of the form* $\neg\psi \in \mathsf{Log}_{\mathsf{fin}}\{\langle \mathfrak{T}, f \rangle \mid \langle \mathfrak{T}, f \rangle \text{ a DTS}\}$, *where* $\psi$ *is in temporal normal form, is not recursively enumerable.*" (p. 12). The source fixes no supply of variables and no coding of formulas; the page adds the variables $p_0, p_1, \dots$ and the numbering above.

## Depends on

- [Dynamic topological formulas](dynamic-topological-formulas.md)
- [Dynamic topological structures](dynamic-topological-structures.md)
- [Dynamic topological logics of a class of structures](dynamic-topological-logics.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [The finite iteration dynamic topological logics of all spaces, ℝⁿ, Aleksandrov spaces and unit n-balls (n ≥ 2) with homeomorphisms coincide and are not recursively enumerable](finite-iteration-logics-are-not-recursively-enumerable.md)
- [The complement of PCP is not recognizable](../../../../../TheoryOfComputation/undecidable-problems/undecidable-problems-for-context-free-grammars/exists-not-tm2-recognizable-not-pcp.md)
- [Recognizability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)

## Sources

- B. Konev, R. Kontchakov, F. Wolter and M. Zakharyaschev, "On dynamic topological and metric logics", *Studia Logica* 84(1):129–160, 2006, [doi:10.1007/s11225-006-9005-x](https://doi.org/10.1007/s11225-006-9005-x); read in the [authors' copy](http://titan.dcs.bbk.ac.uk/~roman/papers/dynamo-app.ps) of the version submitted on 10 February 2005, whose page and theorem numbers are used here: Section 2, p. 4 (the fragment $\mathcal{DTL}_\bigcirc$), and Section 4, pp. 8–12 (the proof of Theorem 5, temporal normal form and Corollary 8).
