# Language homomorphisms preserve equations

Let $h \colon L \to L'$ be a homomorphism of
first-order languages. For an $L$-term or $L$-formula $x$, write $h(x)$ for the term or formula
of $L'$ obtained by replacing every symbol by its image under $h$. If $s$ and $t$ are $L$-terms
with free variables in $\alpha$, then $h$ applied to the formula $s = t$ is the formula
$h(s) = h(t)$.

The formal statement takes the function symbols of $L'$ in the same universe as those of $L$, and likewise for the relation symbols.

## Sources

- [`Cslib.Logic.FOL.onFormula_equal`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L525-L530), the exact formal statement and proof.
