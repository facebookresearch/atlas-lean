# Language homomorphisms commute with renaming variables

Let $h \colon L \to L'$ be a
homomorphism of first-order languages, and for an $L$-term $u$ write $h(u)$ for the $L'$-term
obtained by replacing every function symbol by its image under $h$. Let $t$ be an $L$-term with
variables in $\alpha$ and $g \colon \alpha \to \beta$ a map. Then $h$ applied to the term
obtained from $t$ by renaming each variable $a$ to $g(a)$ equals the term obtained from $h(t)$
by the same renaming.

The formal statement takes the function symbols of $L'$ in the same universe as those of $L$, and likewise for the relation symbols, and it takes $\beta$ in the same universe as $\alpha$.

## Sources

- [`Cslib.Logic.FOL.onTerm_relabel`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L369-L377), the exact formal statement and proof.
