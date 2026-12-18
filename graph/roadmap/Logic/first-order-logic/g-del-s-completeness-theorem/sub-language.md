# Sublanguage of a finite set of formulas

For a finite set $F$ of formulas of a
first-order language $L$ with free variables in $\mathbb{N}$, the sublanguage of $L$ on the
symbols occurring in $F$ has as its $n$-ary function symbols the $n$-ary function symbols of
$L$ that occur in some formula of $F$, and as its $n$-ary relation symbols the $n$-ary
relation symbols of $L$ that occur in some formula of $F$.

## Sources

- [`Cslib.Logic.FOL.subLanguage`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L263-L265), the exact formal definition.
- Background: H.-D. Ebbinghaus, J. Flum and W. Thomas, *Mathematical Logic*, 2nd ed., Chapter V, on consistency and model existence. The exact finite-sublanguage construction here is given by the formal declaration above; this citation does not attribute the implementation lemma to the textbook.
