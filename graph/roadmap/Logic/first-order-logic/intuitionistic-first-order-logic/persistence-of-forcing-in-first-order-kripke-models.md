# Persistence of forcing in first-order Kripke models

Fix a first-order signature and a [Kripke model for intuitionistic first-order logic](kripke-models-for-iqc.md). Its worlds form a nonempty partial order. Each world $c$ has a nonempty domain $D_c$; for $c\le c'$, the inclusion $D_c\subseteq D_{c'}$ preserves interpretations of constants and functions and preserves truth of atomic relations on tuples from $D_c$.

For every first-order formula $\varphi$ with free variables among the distinct variables $x_1,\ldots,x_n$, all $c\le c'$, and every tuple $\vec a\in D_c^n$, if $c,\vec a\Vdash\varphi$ then $c',\vec a\Vdash\varphi$. Each free $x_i$ denotes the same $a_i$ at both worlds under the inclusion. The formula may use $\bot,\wedge,\vee,\to,\exists,\forall$; a bound variable uses its quantifier's chosen element rather than a free-variable coordinate. This asserts persistence of forcing a formula, not validity or derivability from a theory.

**Proof.** Induct on $\varphi$. The value of a term in the old tuple is preserved by inclusion, by induction on the term; atomic truth is therefore preserved. Falsity is never forced, and conjunction and disjunction use their induction hypotheses. For implication and universal quantification, every future world of $c'$ is already a future world of $c$, and the domains used at those worlds are the same in the two tests. For $\exists y\,\psi$, keep the witness $b\in D_c\subseteq D_{c'}$ and apply the induction hypothesis to $\psi$ with $y$ assigned $b$.

## Depends on

- [Kripke models for intuitionistic first-order logic](kripke-models-for-iqc.md)

## Proof depends on

- Structural induction on terms: extension of the assignment along a world inclusion preserves term values. This feeds the atomic-relation case of structural induction on formulas.
- Transitivity of the world order for implication and universal quantification; preservation of the same domain witness under inclusion for existential quantification.

## Sources

- N. Bezhanishvili and D. de Jongh, *Intuitionistic logic*, lecture notes, Institute for Logic, Language and Computation, Universiteit van Amsterdam, ILLC Prepublication Series PP-2006-25, 2006, <https://eprints.illc.uva.nl/id/eprint/200/1/PP-2006-25.text.pdf>, Section 3.3, p. 16: Kripke models for the predicate calculus, with expanding domains each a submodel of the next, and the persistence assertion immediately before Exercise 4. The exercise asks for a proof; the argument above spells it out.
- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), Section 9.4: Definition 9.4.7, the Kripke models and forcing used here.
