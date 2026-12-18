# Consistency passes to the finite-symbol sublanguage

Let $F$ be a finite set of formulas
of a first-order language $L$ with free variables in $\mathbb{N}$, and let $L_F$ be the
sublanguage of $L$ on the symbols occurring in $F$, with inclusion $\iota : L_F \to L$. If $F$ is
consistent, then so is the preimage of $F$ in $L_F$: the set of formulas $\psi_0$ of $L_F$ with
free variables in $\mathbb{N}$ whose image $\iota(\psi_0)$ under the inclusion belongs to $F$.

A refutation of the preimage maps along the inclusion to a refutation of $F$.

## Sources

- [`Cslib.Logic.FOL.consistent_subLanguagePreimage`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L598-L608), the exact formal statement and proof. Consistency is [non-provability of falsity](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/Consistency.lean#L114-L115); [provability from a set](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/NaturalDeduction.lean#L312-L313) uses a finite list of its members.
- Background: H.-D. Ebbinghaus, J. Flum and W. Thomas, *Mathematical Logic*, 2nd ed., Chapter V, on consistency and model existence. The exact finite-sublanguage construction here is given by the formal declaration above; this citation does not attribute the implementation lemma to the textbook.
