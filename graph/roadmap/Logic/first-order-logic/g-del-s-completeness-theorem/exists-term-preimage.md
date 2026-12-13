# Terms lift to the finite-symbol sublanguage

Let $F$ be a finite set of formulas of a
first-order language $L$ with free variables in $\mathbb{N}$, and let $L_F$ be the sublanguage of
$L$ on the symbols occurring in $F$, with inclusion $\iota : L_F \to L$. Every term $t$ of $L$
whose variables are drawn from $\mathbb{N}$ and from $n$ bound variables, each of whose symbols
occurs in some formula of $F$, is the image under $\iota$ of a term of $L_F$ with variables drawn
from the same set.

## Sources

- [`Cslib.Logic.FOL.exists_term_preimage`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L299-L314), the exact formal statement and proof.
- Background: H.-D. Ebbinghaus, J. Flum and W. Thomas, *Mathematical Logic*, 2nd ed., Chapter V, on consistency and model existence. The exact finite-sublanguage construction here is given by the formal declaration above; this citation does not attribute the implementation lemma to the textbook.
