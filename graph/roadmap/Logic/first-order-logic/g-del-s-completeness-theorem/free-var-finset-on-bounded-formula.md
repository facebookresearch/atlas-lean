# Language homomorphisms preserve free variables

Let $h : L \to L'$ be a homomorphism of
first-order languages, and let $\varphi$ be a bounded formula of $L$ with free variables in
$\alpha$ and $n$ bound variables. The formula of $L'$ obtained from $\varphi$ by replacing each
symbol by its image under $h$ has the same free variables as $\varphi$.

The formal statement takes the function symbols of $L'$ in the same universe as those of $L$, and likewise for the relation symbols.

## Sources

- [`Cslib.Logic.FOL.freeVarFinset_onBoundedFormula`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L500-L514), the exact formal statement and proof.
