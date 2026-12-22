# Computable well-order types have Kleene notations

Let $D\subseteq\mathbb N$ be a computable set and let $\preceq$ be a
computable well-ordering of $D$. There is an $a\in O$ whose ordinal
denotation $|a|_O$ is the order type of $(D,\preceq)$. The empty and finite
orders are included; the claim is existence of a notation, not a uniform
procedure producing an exact notation from an index of the order.
Conversely, every $a\in O$ denotes the order type of some computable
well-ordering of a computable subset of $\mathbb N$.

## Depends on

- [Kleene's system of ordinal notations](kleene-ordinal-notations.md)

## Proof depends on

- [Rogers's fixed-point theorem for acceptable numberings](../undecidable-properties-of-programs/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md)
- [Parametrized s-m-n theorem](../exists-computable-code.md)

## Sources

- R. Weisshaar, *Some Results in Computability Theory*, University of Notre Dame doctoral dissertation (2019), [version 1](https://doi.org/10.7274/pr76f19199j), §1.2.2, pp. 4–5. The notation system covers the computable ordinals, including zero and successors; the stated codomain $|\cdot|_O:O\to\omega_1^{\mathrm{CK}}$ on p. 4 gives the converse, since $\omega_1^{\mathrm{CK}}$ is the least noncomputable ordinal.
