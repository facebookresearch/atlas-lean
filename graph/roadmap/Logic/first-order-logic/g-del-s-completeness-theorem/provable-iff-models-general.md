# Soundness and completeness for arbitrary languages

Let $L$ be a first-order language,
with no countability hypothesis, $T$ a theory of $L$ (a set of sentences), and $\varphi$ an
$L$-formula with free variables in $\mathbb{N}$. Then $\varphi$ is provable from the sentences of
$T$, each regarded as a formula with free variables in $\mathbb{N}$, if and only if $\varphi$
holds in every nonempty model of $T$ under every assignment of elements of the model to the
variables in $\mathbb{N}$.

The models range over types in the universe $\max(u, v)$, where $u$ and $v$ are the universe
levels of the function and relation symbols of $L$.

The forward direction is the soundness of natural deduction for theories and needs no assumption on $L$. The reverse direction is completeness for arbitrary languages.

## Sources

- [`Cslib.Logic.FOL.provable_iff_models_general`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L840-L842), the exact formal statement and proof. The two inputs are [soundness for theories](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/NaturalDeduction.lean#L320-L329) and [completeness for theories](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L815-L825).
- Soundness: D. van Dalen, *Logic and Structure*, 4th ed., Springer 2004 (corrected 2nd printing 2008), Lemma 2.8.2, p. 94, for the natural deduction rules without identity; the identity rules are added in Section 2.10.
- Completeness: L. Henkin, *The completeness of the first-order functional calculus*, J. Symbolic Logic 14, 1949, 159-166, Corollary 1, on validity without premises in the source calculus, not the soundness direction for arbitrary theories; H.-D. Ebbinghaus, J. Flum, and W. Thomas, *Mathematical Logic*, 2nd ed., Springer 1994, Chapter V, introduction, p. 75: if $\Phi \models \varphi$ then $\Phi \vdash \varphi$, for an arbitrary symbol set.
