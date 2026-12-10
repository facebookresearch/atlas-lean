# Symbols of the sublanguage of a finite set of formulas as symbols of the language

Let
$L$ be a first-order language. For a finite set $F$ of formulas of $L$ with free variables in
$\mathbb{N}$, this map sends each function symbol (respectively relation symbol) of the
sublanguage of $L$ on the symbols occurring in $F$ to the same function symbol (respectively
relation symbol) of $L$, with the same arity.

## Sources

- [`Cslib.Logic.FOL.subLanguageSymbolsTo`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L618-L620), the exact formal definition.
- Background: H.-D. Ebbinghaus, J. Flum and W. Thomas, *Mathematical Logic*, 2nd ed., Chapter V, on consistency and model existence. The exact finite-sublanguage construction here is given by the formal declaration above; this citation does not attribute the implementation lemma to the textbook.
