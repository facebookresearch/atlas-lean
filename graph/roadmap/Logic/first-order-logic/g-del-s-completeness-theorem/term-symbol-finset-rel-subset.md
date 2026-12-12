# Symbols of an argument of a relational atomic formula

Let $R$ be an $l$-ary relation
symbol of a first-order language $L$ and let $t_0, \dots, t_{l-1}$ be terms of $L$ in free
variables from $\alpha$ and $n$ bound variables. For every $i < l$, every symbol occurring in
$t_i$ occurs in the atomic formula $R(t_0, \dots, t_{l-1})$, viewed as a formula with $n$ bound
variables: the finite set of symbols of $t_i$ is contained in that of $R(t_0, \dots, t_{l-1})$.

## Sources

- [`Cslib.Logic.FOL.termSymbolFinset_rel_subset`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L192-L198), the exact formal statement and proof.
