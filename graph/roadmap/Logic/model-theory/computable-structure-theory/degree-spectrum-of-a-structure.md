# Degree spectrum of a countable structure

The degree spectrum measures how hard it is to write down a copy of a countable structure, independently of the copy chosen: it is the set of oracles that can build one.

Throughout, structures are countable and the vocabulary $\tau$ is computable: its relation, function and constant symbols are indexed by initial segments of $\mathbb N$, and the arity functions are computable.

**Presentations.** An *$\omega$-presentation* is a $\tau$-structure whose domain is $\mathbb N$. An $\omega$-presentation $\mathcal M$ is a *copy* of a structure $\mathcal A$ when $\mathcal M \cong \mathcal A$. Fix an effective enumeration $(\varphi^{\mathrm{at}}_i)_{i \in \mathbb N}$ of the atomic $\tau$-formulas in the variables $x_0, x_1, \dots$. The *atomic diagram* of $\mathcal M$ is the sequence $D(\mathcal M) \in 2^{\mathbb N}$ given by

$$
D(\mathcal M)(i) = \begin{cases} 1 & \text{if } \mathcal M \models \varphi^{\mathrm{at}}_i[x_j \mapsto j : j \in \mathbb N],\\ 0 & \text{otherwise.}\end{cases}
$$

The presentation $\mathcal M$ is *computable* when $D(\mathcal M)$ is computable, and the Turing degree of $\mathcal M$ is the Turing degree of $D(\mathcal M)$. A set $X \subseteq \mathbb N$ *computes* $\mathcal M$ when $D(\mathcal M)$ is Turing reducible to $X$.

**Definition.** The *degree spectrum* of a structure $\mathcal A$ is

$$
\operatorname{DgSp}(\mathcal A) = \{\, X \in 2^{\mathbb N} : X \text{ computes some copy of } \mathcal A \,\}.
$$

Since Turing reducibility is transitive, $\operatorname{DgSp}(\mathcal A)$ is closed upward under $\le_T$, so it is a union of Turing degrees and can be read as a set of degrees. A structure has a computable copy exactly when its spectrum contains a computable set, and then the spectrum is all of $2^{\mathbb N}$.

The spectrum is also the set of degrees of the copies themselves, for every structure that is not trivial. Call $\mathcal A$ *trivial* when there is a finite tuple $\bar a$ such that every permutation of the domain fixing $\bar a$ pointwise is an automorphism. Knight's theorem says that if $X$ computes an $\omega$-presentation of a non-trivial structure $\mathcal M$, then $\mathcal M$ has an $\omega$-presentation of Turing degree exactly that of $X$.

Which sets of degrees occur as degree spectra is a central question of computable structure theory. Upper cones occur, and the Slaman–Wehner theorem gives a spectrum with no least element: the set of all non-computable degrees.

## Depends on

- [Turing reducibility of predicates](../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-reducible-pred.md)
- [Turing degree of a predicate](../../../TheoryOfComputation/models-of-computation-and-computability/degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-degree-of.md)

## Proof depends on

None.

## Sources

- [A. Montalbán, *Computable Structure Theory: Within the Arithmetic*, draft of Part 1 compiled June 25, 2019, posted by the author](https://math.berkeley.edu/~antonio/CSTpart1.pdf): Notation and Conventions, “Vocabularies and languages”; Definition I.1 and Definition I.2 (pp. 1–2); the definition of trivial structures and Theorem I.16 (Knight), p. 9; Definition V.1 and the remarks after it (p. 67). Published edition: Perspectives in Logic, Cambridge University Press, 2021, [doi:10.1017/9781108525749](https://doi.org/10.1017/9781108525749); numbering and pages were checked in the posted draft only.
