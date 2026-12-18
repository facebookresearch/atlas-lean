# Completeness for arbitrary languages

Let $L$ be a first-order language whose function
symbols live in universe $u$ and relation symbols in universe $v$, with no restriction on the
number of symbols. Let $T$ be a theory of $L$ and $\varphi$ a formula of $L$ with free
variables in $\mathbb{N}$. If $\varphi$ holds under every assignment of the variables in every
nonempty model of $T$ whose carrier lies in universe $\max(u, v)$, then $\varphi$ is provable
from the sentences of $T$, viewed as formulas over $\mathbb{N}$.

## Sources

- [`Cslib.Logic.FOL.provable_of_models_general`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L815-L825), the exact formal statement and proof.
- H.-D. Ebbinghaus, J. Flum, and W. Thomas, *Mathematical Logic*, 2nd ed., Springer 1994, Chapter V, introduction, p. 75: if $\Phi \models \varphi$ then $\Phi \vdash \varphi$ in their sequent calculus; take for $\Phi$ the sentences of $T$.
- L. Henkin, *The completeness of the first-order functional calculus*, J. Symbolic Logic 14, 1949, 159-166: Corollary 1, that every valid formula is provable, which is the case of the empty theory.
