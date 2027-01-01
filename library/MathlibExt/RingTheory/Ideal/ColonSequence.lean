/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.Ideal.Colon

/-!
# The short exact sequence from multiplication by a ring element

Multiplication by $a$ has range $(a)$ and takes precisely the elements of $(I:a)$ into $I$.
-/

namespace ColonSequence

/-- For an ideal $I$ in a commutative ring $R$ with identity and an element $a\in R$, put
$J=(I:a)=\{r\in R:ra\in I\}$ and $K=I+(a)$. There is a short exact sequence of $R$-modules
$$0\longrightarrow R/J\xrightarrow{f} R/I\xrightarrow{g} R/K\longrightarrow 0,$$
where $f$ sends the class of $r$ to the class of $ar$, and $g$ sends the class of $r$ modulo
$I$ to its class modulo $K$. The first map is linear, not necessarily a ring homomorphism.

Source: [The Stacks Project authors, *The Stacks Project*
(revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Tag 0G1N, Example 10.28.7,
first sentence and its specified multiplication map)][stacks-project] (not read; unverified). -/
public theorem exactSequence {R : Type*} [CommRing R] (I : Ideal R) (a : R) :
    let J := I.colon ({a} : Set R)
    let K := I ⊔ Ideal.span {a}
    ∃ (f : R ⧸ J →ₗ[R] R ⧸ I) (g : R ⧸ I →ₗ[R] R ⧸ K),
      (∀ r, f (J.mkQ r) = I.mkQ (a * r)) ∧ (∀ r, g (I.mkQ r) = K.mkQ r) ∧
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  intro J K
  have hJ : J = Submodule.comap (LinearMap.toSpanSingleton R R a) I := by
    ext r
    exact Submodule.mem_colon_singleton
  have hIK : I ≤ K := le_sup_left
  refine ⟨J.mapQ I (LinearMap.toSpanSingleton R R a) hJ.le, Submodule.factor hIK,
    ?_, Submodule.factor_mk hIK, ?_, ?_, Submodule.factor_surjective hIK⟩
  · intro r
    rw [mul_comm a r]
    rfl
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, ← hJ, Submodule.mkQ_map_self]
  · rw [LinearMap.exact_iff, Submodule.factor, Submodule.ker_mapQ, Submodule.comap_id,
      Submodule.range_mapQ, LinearMap.range_toSpanSingleton]
    unfold K
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]

end ColonSequence
