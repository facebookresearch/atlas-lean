# Markov's rule for closed formulas in Heyting arithmetic

Let $\exists x\, \varphi(x)$ be a formula of the language of [Heyting arithmetic](../heyting-arithmetic.md). The page assumes that $\exists x\, \varphi(x)$ is closed. If

$$\mathrm{HA} \vdash \forall x\, (\varphi(x) \vee \neg \varphi(x)) \quad \text{and} \quad \mathrm{HA} \vdash \neg\neg \exists x\, \varphi(x),$$

then $\mathrm{HA} \vdash \exists x\, \varphi(x)$. Here $\neg \chi$ abbreviates $\chi \to \bot$.

## Remarks

The source states this part as "If $\mathrm{HA} \vdash \forall x\, (\varphi(x) \vee \neg\varphi(x))$ and $\mathrm{HA} \vdash \neg\neg\exists x\, \varphi(x)$ then $\mathrm{HA} \vdash \exists x\, \varphi(x)$. (Markov’s Principle)" (Sørensen–Urzyczyn, Theorem 11.4.1(5), p. 174), without the assumption that $\exists x\, \varphi(x)$ is closed; the page adds this assumption.

## Depends on

- [Heyting arithmetic](../heyting-arithmetic.md)

## Proof depends on

- [Disjunction property of Heyting arithmetic](disjunction-property-of-heyting-arithmetic.md)
- [Soundness for theories](../../../first-order-logic/first-order-natural-deduction/models.md)
- [The natural numbers are a model of Peano arithmetic](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/nat-models-pa.md)

## Expansion

This page becomes ready once this proof prerequisite is stated: the standard model $\mathbb{N}$, with each primitive recursive function symbol of the language of HA read as the function that its defining equations define, satisfies the axioms of HA, so that by soundness every closed formula derivable from them in classical logic is true in $\mathbb{N}$. The source's proof uses this in its first step, "From $\mathrm{HA} \vdash \neg\neg\exists x\, \varphi(x)$ it follows that $\mathrm{PA} \vdash \exists x\, \varphi(x)$, and thus $\mathcal{N} \models \varphi(\underline{k})$, for some $k$." (p. 175); the linked page on the natural numbers covers the language of arithmetic without these function symbols. Leads: that page's proof, and the remark of the lecture notes that every primitive recursive function can be uniquely defined by equational axioms (Section 11.3, p. 173).

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998: Theorem 11.4.1(5), p. 174, and its proof, p. 175, which applies part 4 of the theorem (the disjunction property) to $\varphi(\underline{k}) \vee \neg \varphi(\underline{k})$ for a $k$ with $\mathcal{N} \models \varphi(\underline{k})$; Convention 2.2.1, p. 25, for $\neg$ as an abbreviation.
- J. Moschovakis, *Intuitionistic logic*, Stanford Encyclopedia of Philosophy, substantive revision 16 December 2022, Section 4.2, <https://plato.stanford.edu/entries/logic-intuitionistic/>: Markov's Rule for decidable predicates, stated there with $\neg \forall x \neg A(x)$ as the second premise and said to be admissible for HA.
