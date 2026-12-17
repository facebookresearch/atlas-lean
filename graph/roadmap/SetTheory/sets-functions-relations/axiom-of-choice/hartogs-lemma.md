# Hartogs' lemma in ZF: for every set, some ordinal does not inject into it

Use the first-order language of set theory with equality and membership, and Zermelo–Fraenkel set theory without the axiom of choice (ZF), including every instance of the separation and replacement schemata. ZF proves the sentence: for every set $X$ there is a von Neumann ordinal $\alpha$ such that no function from $\alpha$ to $X$ is injective. One such ordinal is the set of the von Neumann ordinals isomorphic to well-orderings of subsets of $X$: ZF proves, by the power set, separation and replacement axioms, that this set exists, that it is a transitive set of von Neumann ordinals and so a von Neumann ordinal, and that no function from it to $X$ is injective. The statement is about derivability in ZF. The corresponding fact about ambient sets in classical foundations with choice is immediate, since the initial ordinal of the successor cardinal of $|X|$ does not inject into $X$; that ambient fact is not this page.

The ordinal named in the statement is the [Hartogs number](hartogs-number.md) of $X$. Proof, in ZF: let $\alpha$ be the Hartogs number of $X$. If $\gamma \in \beta \in \alpha$, then $\beta$ is the order type of a well-ordering of a subset $B$ of $X$, and $\gamma$ is the order type of the restriction of that well-ordering to a proper initial segment of $B$, again a well-ordering of a subset of $X$; so $\gamma \in \alpha$, and $\alpha$ is a transitive set of von Neumann ordinals, hence a von Neumann ordinal. If $f \colon \alpha \to X$ were injective, transporting the membership order of $\alpha$ along $f$ would well-order the subset $f[\alpha]$ of $X$ with order type $\alpha$, so $\alpha \in \alpha$, which no von Neumann ordinal satisfies.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zf-axioms.md)
- [Hartogs number of a set in ZF](hartogs-number.md)

## Proof depends on

- [In ZF, every well-ordered set is order-isomorphic to a unique von Neumann ordinal](../../axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/zf-well-ordering-isomorphic-to-unique-ordinal.md), for the order types
- [In ZF, a proper initial segment of a well-ordering has a smaller order type](../../axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/zf-initial-segment-order-type.md), for the transitivity of the Hartogs number
- [In ZF, a set is a von Neumann ordinal exactly when it is a transitive set of von Neumann ordinals](../../axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/zf-transitive-set-of-ordinals-is-ordinal.md), for the Hartogs number being an ordinal
- [In ZF, no von Neumann ordinal is a member of itself](../../axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/zf-ordinal-not-member-of-itself.md), for the contradiction from an injection

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §12, Theorem 12.13 (Hartogs's Theorem), p. 35, proved from Comprehension over $\mathcal{P}(X \times X)$ and Replacement. <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §16.3, Lemma 16.3 (in ZF: for every set A some ordinal does not inject into A), p. 216, and its proof, which takes the set of the order types of well-orderings of subsets of A, shows with Corollary 10.19 and Lemma 10.10 that it is an ordinal, and derives a contradiction with Corollary 10.18 from an injection into A. <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- Friedrich Hartogs, Über das Problem der Wohlordnung, *Mathematische Annalen* 76 (1915), no. 4, 438–443. <https://doi.org/10.1007/BF01458215>
