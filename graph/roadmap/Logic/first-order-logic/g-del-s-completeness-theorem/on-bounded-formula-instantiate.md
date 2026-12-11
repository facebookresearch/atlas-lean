# Language homomorphisms commute with instantiation in formulas

Let $h \colon L \to L'$ be
a homomorphism of first-order languages. For an $L$-term or bounded $L$-formula $x$, write $h(x)$
for the term or bounded formula of $L'$ obtained by replacing every symbol by its image under
$h$. Let $t$ be an $L$-term with free variables in $\alpha$ and $\varphi$ a bounded $L$-formula
with free variables in $\alpha$ and $m + 1$ bound variables. Then $h$ applied to the
instantiation of $t$ for the outermost bound variable (the one with index $0$) of $\varphi$
equals the instantiation of $h(t)$ for the outermost bound variable of $h(\varphi)$.

The formal statement takes the function symbols of $L'$ in the same universe as those of $L$, and likewise for the relation symbols.

## Sources

- [`Cslib.Logic.FOL.onBoundedFormula_instantiate`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L456-L474), the exact formal statement and proof. The operation on bound index zero is defined in [the first-order syntax module](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/Syntax.lean#L70-L91).
