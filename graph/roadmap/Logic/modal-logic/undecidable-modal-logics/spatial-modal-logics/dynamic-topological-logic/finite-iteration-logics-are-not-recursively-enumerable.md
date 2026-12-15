# The finite iteration dynamic topological logics of all spaces, ℝⁿ, Aleksandrov spaces and unit n-balls (n ≥ 2) with homeomorphisms coincide and are not recursively enumerable

Consider the following classes of [dynamic topological structures with a homeomorphism](dynamic-topological-structures.md) $(\mathfrak{T}, f)$:

1. the class of all of them;
2. for each $n \geq 1$, the class of those in which $\mathfrak{T}$ is $\mathbb{R}^n$ with its Euclidean topology;
3. the class of those in which $\mathfrak{T}$ is an Aleksandrov space, that is, a [topological space](../../../../../Topology/topological-spaces/topological-space.md) in which the intersection of any family of open sets is open;
4. for each $n \geq 2$, the class of the *unit $n$-ball structures* $(B^n, f)$, in which $B^n = \{x \in \mathbb{R}^n : \lVert x - c \rVert \leq 1\}$ is a closed ball of radius $1$ about a point $c \in \mathbb{R}^n$, with the subspace topology of the Euclidean topology, and $f$ is a homeomorphism of $B^n$ that preserves the Lebesgue measure $\mu$ on $B^n$, that is, $\mu(f^{-1}(S)) = \mu(S)$ for every Lebesgue measurable set $S \subseteq B^n$.

The [finite iteration dynamic topological logics](dynamic-topological-logics.md) $\mathsf{Log}_{\mathsf{fin}}\mathcal{K}$ of all these classes $\mathcal{K}$, for every $n$ in items 2 and 4, are one and the same set of formulas, and this set is not recursively enumerable.

The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that formulas are coded by natural numbers through a Gödel numbering that is computable in both directions: the code of $p_i$ is computable from $i$; the code of a formula is computable from the codes of its immediate subformulas; and from a number one can compute whether it codes a formula, which variable, connective or operator forms the formula, and the codes of its immediate subformulas; a set of formulas is *recursively enumerable* when the set of codes of its members is [recognizable by a multi-stack machine](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md).

## Remarks

The source states: "**Theorem 5.** *The topo-logics listed below coincide and are not recursively enumerable:* 1. $\mathsf{Log}_{\mathsf{fin}}\{\langle \mathfrak{T}, f \rangle \mid \langle \mathfrak{T}, f \rangle \text{ a DTS}\}$, 2. $\mathsf{Log}_{\mathsf{fin}}\{\langle \mathbb{R}^n, f \rangle \mid \langle \mathbb{R}^n, f \rangle \text{ a DTS}\}$, *for* $n \geq 1$, 3. $\mathsf{Log}_{\mathsf{fin}}\{\langle \mathfrak{T}, f \rangle \mid \langle \mathfrak{T}, f \rangle \text{ a DTS}, \mathfrak{T} \text{ an Aleksandrov space}\}$, 4. $\mathsf{Log}_{\mathsf{fin}}\{\mathfrak{B}^n \mid \mathfrak{B}^n \text{ a unit ball DTS}\}$, *for* $n \geq 2$." (p. 8). The source fixes no supply of variables and no coding of formulas; the page adds the variables $p_0, p_1, \dots$ and the numbering above.

On the classes, the source states: "We will be dealing with the following classes of dynamic topological structures: the class of all DTSs, the class of DTSs that are based on the standard $n$-dimensional Euclidean space $\mathbb{R}^n$, for $n \geq 1$ (in particular, the real line $\mathbb{R}$), those based on *Aleksandrov spaces*, and the *$n$-dimensional unit balls*, for $n \geq 2$." (p. 4); "Such spaces are known as *Aleksandrov spaces*. Alternatively they can be defined as topological spaces where arbitrary (not only finite) intersections of open sets are open" (p. 5); "Often, we will not specify the centre of closed $n$-balls and write, slightly abusing notation, $B^n$ to denote a *closed unit $n$-ball* (i.e., a closed $n$-ball of radius 1)." and "Let $\mu$ be the Lebesgue measure on $B^n$. A function $f : B^n \to B^n$ is said to be *measure preserving* if, for every measurable set $S \subseteq B^n$, we have $\mu(f^{-1}(S)) = \mu(S)$. By a *unit $n$-ball DTS* $\mathfrak{B}^n$ we will mean the pair $\langle B^n, f \rangle$, where $B^n$ is the closed unit $n$-ball and $f$ a measure preserving homeomorphism on $B^n$." (p. 5).

The source's proof states: "The fact that the logics in question are not recursively enumerable can be proved by reduction of *Post's correspondence problem* or PCP, for short [19]." and "Let $A$ be a finite alphabet and $P$ a finite set of pairs $\langle \mathbf{v}_1, \mathbf{u}_1 \rangle, \dots, \langle \mathbf{v}_k, \mathbf{u}_k \rangle$ of nonempty finite words" (p. 8), "Later, we will use a consequence of this result, namely, that the set of PCP instances without solutions *is not recursively enumerable*." (p. 8), and "Thus, we have proved that $\varphi_{A,P}$ is finitely satisfiable iff $P$ has a solution." (p. 11).

The source's claims beyond the statement above. Gabelaia, Kurucz, Wolter and Zakharyaschev, writing of "the satisfiability problem for $\mathcal{ML}^{\circ}_2$-formulas in dynamic topological structures", state: "In [21] it is proved that the problem is *undecidable*, even for models with finite iterations, if we consider DTSs with *homeomorphisms*." (p. 25); their reference [21] is the first source.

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
