# Symbols of the sublanguage as symbols occurring in a finite set of formulas

Let $L$ be
a first-order language. For a finite set $F$ of formulas of $L$ with free variables in
$\mathbb{N}$, this map sends each symbol of the sublanguage of $L$ on the symbols occurring in
$F$ to the same symbol of $L$, regarded as an element of the finite set of symbols occurring in
$F$.

## Sources

- [`Cslib.Logic.FOL.symEmbed`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L679-L681), the exact formal definition.
- Background: H.-D. Ebbinghaus, J. Flum and W. Thomas, *Mathematical Logic*, 2nd ed., Chapter V, on consistency and model existence. The exact finite-sublanguage construction here is given by the formal declaration above; this citation does not attribute the implementation lemma to the textbook.
