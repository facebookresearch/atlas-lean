# Language homomorphisms commute with substitution in terms

Let $h \colon L \to L'$ be a
homomorphism of first-order languages, and for an $L$-term $u$ write $h(u)$ for the $L'$-term
obtained by replacing every function symbol by its image under $h$. Let $s$ be an $L$-term with
variables in $\beta$ and $g$ a map assigning to each $b \in \beta$ an $L$-term $g(b)$ with
variables in $\gamma$. Then $h$ applied to the term obtained from $s$ by substituting $g(b)$ for
each variable $b$ equals the term obtained from $h(s)$ by substituting $h(g(b))$ for each
variable $b$.

The formal statement takes the function symbols of $L'$ in the same universe as those of $L$, and likewise for the relation symbols, and it takes $\beta$ and $\gamma$ in one common universe.

## Sources

- [`Cslib.Logic.FOL.onTerm_subst`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L389-L398), the exact formal statement and proof.
