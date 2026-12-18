# Terms and weak reduction of the deterministic λ-fragment

In the deterministic fragment of the named λ-calculus the terms and values have grammar $t ::= v \mid t\,v$ and $v ::= x \mid \lambda x.\,t$. Write $\to_{\mathrm{det}}$ for one weak step. It contracts $(\lambda x.\,t)\,v$ by capture-avoiding substitution, in a context $E ::= [\,] \mid E\,v$; it does not descend beneath a λ.

## Depends on

- [Named, de Bruijn and locally nameless lambda terms](../../../ComputerScience/type-systems-and-lambda-calculi/syntax-with-binders/named-de-bruijn-and-locally-nameless-lambda-terms.md)
- [β-reduction](../../../ComputerScience/type-systems-and-lambda-calculi/untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)

## Proof depends on

Definition only; no proof prerequisites.

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, [“The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space”](https://doi.org/10.1145/3371095), POPL 2020, §5, p. 27:14, opening paragraphs (the deterministic fragment used for the simulation).
- Beniamino Accattoli, [*Reasonable Time, λ-Calculus, and Linear Logic*](https://vanoni.me/teaching/accattoli-cost-models.pdf), MPRI lecture 2, March 8, 2025, §2, “The Deterministic λ-Calculus” (terms, values and evaluation contexts).
- Ugo Dal Lago and Beniamino Accattoli, [“Encoding Turing Machines into the Deterministic λ-Calculus”](https://arxiv.org/abs/1711.10078v1), 2017 technical report, §2 (the deterministic λ-calculus).
