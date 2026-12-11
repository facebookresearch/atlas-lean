# Symbols of an argument of a function application

Let $f$ be an $l$-ary function symbol
of a first-order language $L$ and let $t_0, \dots, t_{l-1}$ be terms of $L$ in variables from
$\alpha$. For every $i < l$, every symbol occurring in $t_i$ occurs in the term
$f(t_0, \dots, t_{l-1})$: the finite set of symbols of $t_i$ is contained in that of
$f(t_0, \dots, t_{l-1})$.

## Sources

- [`Cslib.Logic.FOL.termSymbolFinset_func_subset`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L114-L119), the exact formal statement and proof.
