# Derivations survive language homomorphisms

Let $h : L \to L'$ be a homomorphism of
first-order languages, and write $h(\varphi)$ for the formula of $L'$ obtained from a formula
$\varphi$ of $L$ by replacing each symbol by its image under $h$. Let $\Gamma$ be a finite list of
formulas of $L$ with free variables in $\alpha$, and let $\varphi$ be a formula of $L$ with free
variables in $\alpha$. If $\Gamma \vdash \varphi$ in natural deduction, then
$h(\Gamma) \vdash h(\varphi)$, where $h(\Gamma)$ is the list of the images of the members of
$\Gamma$.

The calculus never inspects a symbol.

The formal statement takes the function symbols of $L'$ in the same universe as those of $L$, and likewise for the relation symbols.

## Sources

- [`Cslib.Logic.FOL.Derivable.mapLHom`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L544-L573), the exact formal statement and proof. The input is a finite list derivation in [natural deduction with equality](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/NaturalDeduction.lean#L87-L110), not a theory-level semantic consequence.
