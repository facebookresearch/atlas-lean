# Uniform interpolation for the modal μ-calculus

The modal μ-calculus has uniform interpolation, a strong form of Craig interpolation that most common temporal logics lack.

A logic has the *Craig interpolation property* if whenever $\varphi \to \psi$ is valid there is a formula $\chi$ using only the atomic symbols common to $\varphi$ and $\psi$ with $\varphi \to \chi$ and $\chi \to \psi$ valid. It has *uniform interpolation* if $\chi$ can be found from one of $\varphi$, $\psi$ and the common language alone: for each formula $\varphi$ and each symbol to be omitted there is a strongest implicate of $\varphi$ in the smaller language, and dually a weakest implicant.

**Theorem (D'Agostino and Hollenberg).** The modal μ-calculus has uniform interpolation, and hence Craig interpolation. For a sentence $\varphi$ and a propositional letter $P$, the strongest implicate $\tilde\exists P.\varphi$ of $\varphi$ in the language without $P$ is a μ-calculus formula, and a rooted structure satisfies $\tilde\exists P.\varphi$ if and only if some bisimilar rooted structure over the vocabulary without $P$ satisfies $\varphi$ for some interpretation of $P$. Strongest implicates likewise exist in the language omitting an action label.

The construction translates $\varphi$ into MSO, quantifies $P$ existentially in MSO, and translates back into the μ-calculus using the construction behind the [Janin–Walukiewicz theorem](janin-walukiewicz-theorem-bisimulation-invariant-mso.md), which is true in a rooted structure exactly when its ω-expansion satisfies the quantified sentence. The same techniques yield a Lyndon theorem: a sentence monotone in a letter $P$ is equivalent to one in which $P$ occurs only positively. Bisimulation quantifiers $\tilde\exists$ added to basic modal logic do not reach the μ-calculus, but added to propositional dynamic logic they give exactly the μ-calculus.

## Depends on

- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Bisimulation](../../bisimulation/bisimulation.md)
- [Craig interpolation property](craig-interpolation-property.md)
- [Uniform interpolation property](uniform-interpolation-property.md)
- [Existential bisimulation quantification over a propositional letter](existential-bisimulation-quantification-over-a-propositional-letter.md)

## Proof depends on

- [Janin–Walukiewicz theorem: the μ-calculus is the bisimulation-invariant fragment of MSO](janin-walukiewicz-theorem-bisimulation-invariant-mso.md)
- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Bisimulation](../../bisimulation/bisimulation.md)

## Expansion


The [Craig interpolation property](craig-interpolation-property.md) specifies the shared vocabulary, the [uniform interpolation property](uniform-interpolation-property.md) specifies the two extremal choices of interpolant, and [existential bisimulation quantification over a propositional letter](existential-bisimulation-quantification-over-a-propositional-letter.md) gives the model condition for forgetting a letter. Develop the ω-expansion argument that the MSO construction yields a strongest implicate, and treat omission of an action label separately. State the Lyndon positivity theorem and distinguish what bisimulation quantification expresses over basic modal logic from what it expresses over propositional dynamic logic (Bradfield and Stirling, §8.3, p. 25 of the authors’ copy).

## Sources

- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007, 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the authors' copy ([open copy](https://www.pure.ed.ac.uk/ws/files/16483207/Modal_Mu_Calculi.pdf)), whose numbering is cited here: Section 8.3 (Craig and uniform interpolation, the result of D'Agostino and Hollenberg, the construction of $\tilde\exists P.\varphi$ via MSO and the Janin–Walukiewicz construction, bisimulation quantifiers, strongest implicates omitting an action label, the Lyndon theorem, and expressiveness of bisimulation quantifiers over modal logic and PDL).
