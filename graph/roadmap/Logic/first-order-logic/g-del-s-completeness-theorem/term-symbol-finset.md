# Finite set of symbols of a term

The finite set of symbols occurring in a term $t$ of a
first-order language $L$, a finite subset of the function and relation symbols of $L$, is
defined by recursion on $t$: it is empty when $t$ is a variable, and when
$t = f(t_0, \dots, t_{l-1})$ for an $l$-ary function symbol $f$ it consists of $f$ together with
the symbols occurring in each of $t_0, \dots, t_{l-1}$.

## Sources

- [`Cslib.Logic.FOL.termSymbolFinset`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L88-L91), the exact formal definition.
