# Finite satisfiability

Let $L$ be a first-order language, with no countability hypothesis
on its symbols. Every finite consistent set $F$ of formulas of $L$ with free variables in
$\mathbb{N}$ is satisfiable: there are a nonempty $L$-structure $M$, in the universe of the
function symbols of $L$, and an assignment $v : \mathbb{N} \to M$ under which every formula of $F$
holds.

The proof passes to the sublanguage on the finitely many symbols occurring in $F$, applies the
countable Henkin theorem there, and expands the resulting structure along the inclusion.

## Sources

- [`Cslib.Logic.FOL.exists_model_of_consistent_finset`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L704-L726), the exact formal statement and proof.
- H.-D. Ebbinghaus, J. Flum, and W. Thomas, *Mathematical Logic*, 2nd ed., Springer 1994, Chapter V, introduction, p. 75: every consistent set of formulas is satisfiable, for an arbitrary symbol set. The statement above is the case of a finite set of formulas.
