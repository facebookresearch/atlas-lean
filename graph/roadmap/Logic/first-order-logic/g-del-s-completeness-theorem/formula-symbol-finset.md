# Finite set of symbols of a formula

The finite set of function and relation symbols
occurring in a bounded formula of a first-order language $L$, defined by recursion on the
formula: $\bot$ has no symbols; an equation $t_1 = t_2$ has the function symbols of $t_1$ and
$t_2$; an atomic formula $R(t_1, \dots, t_l)$ has $R$ together with the function symbols of
$t_1, \dots, t_l$; an implication $\varphi \to \psi$ has the symbols of $\varphi$ and of $\psi$;
and $\forall \varphi$ has the symbols of $\varphi$.

## Sources

- [`Cslib.Logic.FOL.formulaSymbolFinset`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L132-L137), the exact formal definition.
