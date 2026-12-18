/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomCoimageTransport
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Actual module objects of end-Hom coimages and finite power support

The native coimage of a postcomposition operator has an actual integer-module
object. It is zero exactly when the original Hom operator is zero. On diagonal
Hom groups, the identity detects the endomorphism itself, so these actual
coimage objects are zero exactly at zero native endomorphisms.

Nilpotent powers and eventually periodic deviations consequently have genuinely
finite object support. Faithful target functors reflect diagonal power-object
vanishing through their actual native End maps. No expected IsZero factory or
fullness on unrelated target Hom groups is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE uD vD

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **The native Hom coimage is an actual integer-module object.**
The object is \(O_{X,e}=\operatorname{Hom}(X,Y)/\ker P_e\) in
\(\mathbb Z\)-modules, retaining the original Hom carrier universe.

Source: derived here. -/
def coimageObject (X : E) (e : End Y) : ModuleCat.{vE} ℤ := ModuleCat.of ℤ (Coimage X e)

/-- **Actual coimage-object zero is exactly actual Hom-operator zero.**
One has \(\operatorname{IsZero}(O_{X,e})\iff P_e=0\).

**Context.** The module object is the native kernel quotient. Its actual
identity morphism detects zero of every representative class; quotient zero
then means the original Hom map belongs to the actual operator kernel.

Source: derived here. -/
theorem coimageObject_isZero_iff (e : End Y) :
    IsZero (coimageObject X e) ↔ postOperator X e = 0 := by
  constructor
  · intro h
    have hid : 𝟙 (coimageObject X e) = (0 : coimageObject X e ⟶ coimageObject X e) :=
      h.eq_of_src _ _
    ext f
    have hq := congrArg (fun a : coimageObject X e ⟶ coimageObject X e =>
      a (Submodule.Quotient.mk f)) hid
    change (Submodule.Quotient.mk f : Coimage X e) = 0 at hq
    exact Submodule.Quotient.mk_eq_zero.mp hq
  · intro h
    apply (IsZero.iff_id_eq_zero (coimageObject X e)).mpr
    ext q
    obtain ⟨f, rfl⟩ := (postOperator X e).ker.mkQ_surjective q
    change (Submodule.Quotient.mk f : Coimage X e) = 0
    apply Submodule.Quotient.mk_eq_zero.mpr
    change postOperator X e f = 0
    rw [h, LinearMap.zero_apply]

/-- **The diagonal identity Hom probe detects the native endomorphism.**
On \(\operatorname{End}(Y)\)'s underlying Hom group, one has \(P_e=0\iff e=0\).

**Context.** The original identity \(1_Y\) is the actual witness;
no chosen detecting family or expected operator comparison is supplied.

Source: derived here. -/
theorem diagonal_postOperator_zero_iff (e : End Y) : postOperator Y e = 0 ↔ e = 0 := by
  constructor
  · intro h
    apply End.ext
    have hi := congrArg (fun P : (Y ⟶ Y) →ₗ[ℤ] (Y ⟶ Y) => P (𝟙 Y)) h
    simpa only [postOperator_apply, Category.id_comp, LinearMap.zero_apply] using hi
  · intro h
    rw [h, postOperator_zero]

/-- **Actual diagonal coimage-object vanishing detects the endomorphism itself.**
The criterion is \(\operatorname{IsZero}(O_{Y,e})\iff e=0\).

**Context.** Both directions use the original native quotient and the
actual identity Hom probe; no module-flatness assumption is required.

Source: derived here. -/
theorem diagonal_coimageObject_isZero_iff (e : End Y) :
    IsZero (coimageObject Y e) ↔ e = 0 := by
  rw [coimageObject_isZero_iff, diagonal_postOperator_zero_iff]

/-- **Nilpotency gives genuinely finite actual coimage-power object support.**
If \(e^k=0\), then \(O_{Y,e^n}\) is zero for every \(n\ge k\).

**Context.** The native object family is built from the original powers;
it is not a piecewise replacement or an assumed finite-support outcome.

Source: derived here. -/
theorem coimage_power_object_zero_of_nilpotent_bound (e : End Y) (k n : ℕ)
    (hk : e ^ k = 0) (hn : k ≤ n) : IsZero (coimageObject Y (e ^ n)) := by
  rw [diagonal_coimageObject_isZero_iff]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, hk, zero_mul]

/-- **Periodic deviations give actual zero coimage objects above their start.**
From \(e^{p+q}=e^p\), one obtains
\(\operatorname{IsZero}(O_{Y,e^{n+q}-e^n})\) for every \(n\ge p\).

**Context.** The difference is taken in the original native End ring.
Its coimage is the actual Hom-operator kernel quotient, not an expected zero object.

Source: derived here. -/
theorem coimage_deviation_object_zero_above (e : End Y) (p q n : ℕ)
    (hpq : e ^ (p + q) = e ^ p) (hn : p ≤ n) :
    IsZero (coimageObject Y (e ^ (n + q) - e ^ n)) := by
  rw [diagonal_coimageObject_isZero_iff, power_periodic_above e p q n hpq hn, sub_self]

section Target

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  (H : E ⥤ D) [H.Additive] [H.Faithful]

/-- **A faithful actual target functor reflects diagonal coimage-power object zero.**
One has \(\operatorname{IsZero}(O_{H(Y),H(e)^n})\iff
\operatorname{IsZero}(O_{Y,e^n})\).

**Context.** The diagonal identity probes detect the native End powers.
Faithfulness reflects their actual zero equations, so fullness on unrelated
Hom groups is not required.

Source: derived here. -/
theorem mapped_diagonal_coimage_power_zero_iff (e : End Y) (n : ℕ) :
    IsZero (coimageObject (H.obj Y) ((H.mapEndRingHom Y e) ^ n)) ↔
      IsZero (coimageObject Y (e ^ n)) := by
  rw [diagonal_coimageObject_isZero_iff, diagonal_coimageObject_isZero_iff]
  constructor
  · intro h
    apply End.ext
    apply H.map_injective
    rw [mapEnd_pow_asHom, h]
    exact (H.map_zero).symm
  · intro h
    apply End.ext
    rw [← mapEnd_pow_asHom, h]
    exact H.map_zero

end Target

end MathlibExt.EndHom
