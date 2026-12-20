# First-order interpretation with components

A first-order interpretation transforms structures by first-order formulas: each output element is a tuple of input elements, and finitely many components allow tuples of different lengths in one output.

A *vocabulary* is a finite set of relation names, each with an arity in $\{0, 1, 2, \dots\}$. A *structure* over it consists of a nonempty set, its universe, and for each relation name a relation of the same arity on the universe. A *class of structures* is a class of structures over one vocabulary that is closed under isomorphism.

Let $\Sigma$ and $\Gamma$ be classes of structures. A function $f \colon \Sigma \to \Gamma$ is a *first-order interpretation* if there are a finite set $I$ of *components*, each component $i \in I$ with a *dimension* $k_i \in \{0, 1, \dots\}$, and first-order formulas over the vocabulary of $\Sigma$ as follows, such that for every input structure $A \in \Sigma$ the output structure $f(A)$ is given by:

- **Universe.** For each component $i$ there is a formula $\varphi_i$ with $k_i$ free variables, and the universe of $f(A)$ is the disjoint union

    $$\coprod_{i \in I} \{\bar a \in A^{k_i} : A \models \varphi_i(\bar a)\},$$

    whose elements are written as pairs $(i, \bar a)$. A component of dimension $0$ contributes the empty tuple exactly when its formula, a sentence, holds in $A$.
- **Relations.** For each relation name $R$ of the vocabulary of $\Gamma$, of arity $n$, and each tuple of components $i_1, \dots, i_n \in I$, there is a formula $\varphi$ with $k_{i_1} + \dots + k_{i_n}$ free variables such that

    $$f(A) \models R\big((i_1, \bar a_1), \dots, (i_n, \bar a_n)\big) \iff A \models \varphi(\bar a_1 \cdots \bar a_n)$$

    for all elements $(i_1, \bar a_1), \dots, (i_n, \bar a_n)$ of the universe of $f(A)$, where $\bar a_1 \cdots \bar a_n$ is the concatenated tuple.

No quotient is taken: this is what is sometimes called an *injective* first-order interpretation, as opposed to the non-injective interpretations of model theory, whose output universe is a quotient of such a disjoint union by equivalence relations defined by formulas with $2k_i$ free variables.

An interpretation is *quantifier-free* when all its formulas are quantifier-free. It is *non-copying* when it has exactly one component and that component has dimension one, so that the universe of $f(A)$ can be regarded as a subset of the universe of $A$. It is *surjective* when every structure of $\Gamma$ is isomorphic to $f(A)$ for some $A \in \Sigma$. Two interpretations $f, g \colon \Sigma \to \Gamma$ are *equivalent* when $f(A)$ and $g(A)$ are isomorphic for every input structure $A \in \Sigma$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Bojańczyk and B. Klin, "Polyregular functions on unordered trees of bounded height", *Proceedings of the ACM on Programming Languages* 8 (POPL), 2024, 1326–1351, [doi:10.1145/3632887](https://doi.org/10.1145/3632887); read in the authors' version [arXiv:2311.04180v1](https://arxiv.org/abs/2311.04180v1), whose numbering is cited here: Section 3, the paragraph before Definition 3.1 (vocabularies, structures with nonempty universes, classes of structures), Definition 3.1 (first-order interpretations with components), Remark 3.2 (injective and non-injective interpretations) and Remark 3.4 (equivalence as isomorphism of outputs); Section 4, Example 5 (a component of dimension zero); Section 5, the paragraph before Theorem 5.1 (quantifier-free interpretations); Section 6.1, second paragraph, and footnote 3 (non-copying and surjective interpretations).
