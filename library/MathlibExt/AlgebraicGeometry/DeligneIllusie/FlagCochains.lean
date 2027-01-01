/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.AffineCartierCohomology

/-!
# Cochains on chains of affine opens

A flag of length q has q + 1 entries and carries a form on the last open.
We allow repetitions. Keeping the first entry separate makes both restriction
and the contraction by a new first entry explicit. The scalar action on the
product is restriction followed by Frobenius.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie

open _root_.AlgebraicGeometry CategoryTheory Opposite PrimeFieldDeRham
open FrobeniusGeometry KaehlerDifferential ExteriorAlgebra

attribute [local instance] sectionAlgebra

variable {p : ℕ} [Fact p.Prime] {X : PrimeFieldScheme p}
    {U V T W : X.left.Opens} {q n : ℕ}

abbrev Omega (X : PrimeFieldScheme p) (U : X.left.Opens) := Forms p (sections X U)

abbrev part (X : PrimeFieldScheme p) (U : X.left.Opens) (n : ℕ) :=
  ⋀[sections X U]^n (OneForms X U)

abbrev rest (X : PrimeFieldScheme p) {U V : X.left.Opens} (i : V ≤ U) :=
  mapₛₗ (res X i) (pull X i)

omit [Fact p.Prime] in
/-- `CategoryTheory.Functor.map_id` for the structure presheaf on an open. -/
theorem res_self (a : sections X U) : res X (le_refl U) a = a := by
  change X.left.presheaf.map (𝟙 (op U)) a = a
  rw [X.left.presheaf.map_id]
  rfl

omit [Fact p.Prime] in
/-- `CategoryTheory.Functor.map_comp` for nested restrictions of functions. -/
theorem res_res (i : V ≤ U) (j : T ≤ V) (a : sections X U) :
    res X j (res X i a) = res X (j.trans i) a := by
  change (X.left.presheaf.map _ ≫ X.left.presheaf.map _) a = _
  rw [← Functor.map_comp]
  rfl

/-- Apply `PresheafOfModules.map_id` to a section of the one-forms. -/
theorem pull_self (ω : OneForms X U) : pull X (le_refl U) ω = ω := by
  exact congr($((differentials p X).map_id (op U)) ω)

/-- Restrict one-forms twice by `PresheafOfModules.map_comp_apply`. -/
theorem pull_pull (i : V ≤ U) (j : T ≤ V) (ω : OneForms X U) :
    pull X j (pull X i ω) = pull X (j.trans i) ω :=
  ((differentials p X).map_comp_apply (homOfLE i).op (homOfLE j).op ω).symm

/-- `ExteriorAlgebra.mapₛₗ_eq_self` for restriction along an identity inclusion. -/
theorem rest_self (a : Omega X U) : rest X (le_refl U) a = a :=
  mapₛₗ_eq_self (pull X (le_refl U)) res_self pull_self a

/-- `ExteriorAlgebra.mapₛₗ_eq_comp` for two successive restrictions of forms. -/
theorem rest_rest (i : V ≤ U) (j : T ≤ V) (a : Omega X U) :
    rest X j (rest X i a) = rest X (j.trans i) a :=
  (mapₛₗ_eq_comp (pull X i) (pull X j) (pull X (j.trans i))
    (fun r => (res_res i j r).symm) (fun w => (pull_pull i j w).symm) a).symm

/-- `KaehlerDifferential.mapₛₗ_deRham` for the sectionwise differential over the prime field. -/
theorem rest_d (i : V ≤ U) (a : Omega X U) :
    rest X i (deRham (ZMod p) _ a) = deRham (ZMod p) _ (rest X i a) :=
  mapₛₗ_deRham (res X i) (pull X i) (pull_D i) a

variable (S : LiftedBasis p X)

inductive Flag : X.left.Opens → X.left.Opens → ℕ → Type
  | single {U V : X.left.Opens} (hV : V ∈ S.opens) (i : V ≤ U) : Flag U V 0
  | cons {U V T : X.left.Opens} {q : ℕ} (hV : V ∈ S.opens) (i : V ≤ U)
      (f : Flag V T q) : Flag U T (q + 1)

abbrev Raw (U : X.left.Opens) := ∀ T q, Flag S U T q → Omega X T

variable {S}

theorem Flag.le {U T : X.left.Opens} {q : ℕ} : Flag S U T q → T ≤ U
  | .single _ i => i
  | .cons _ i f => f.le.trans i

def Flag.weaken (i : V ≤ U) : Flag S V T q → Flag S U T q
  | .single h j => .single h (j.trans i)
  | .cons h j f => .cons h (j.trans i) f

namespace Raw

def head (hV : V ∈ S.opens) (i : V ≤ U) : Raw S U →+ Omega X V :=
  AddMonoidHom.mk' (fun z => z V 0 (.single hV i)) (fun _ _ => rfl)

def tail (hV : V ∈ S.opens) (i : V ≤ U) : Raw S U →+ Raw S V :=
  AddMonoidHom.mk' (fun z _ _ f => z _ _ (.cons hV i f)) (fun _ _ => rfl)

def restrict (i : V ≤ U) : Raw S U →+ Raw S V :=
  AddMonoidHom.mk' (fun z _ _ f => z _ _ (f.weaken i)) (fun _ _ => rfl)

theorem ext {z y : Raw S U}
    (h : ∀ {V} (hV : V ∈ S.opens) (i : V ≤ U), head hV i z = head hV i y)
    (t : ∀ {V} (hV : V ∈ S.opens) (i : V ≤ U), tail hV i z = tail hV i y) : z = y := by
  funext T q f
  cases f with
  | single hV i => exact h hV i
  | cons hV i f => exact congrFun (congrFun (congrFun (t hV i) _) _) f

instance : SMul (sections X U) (Raw S U) where
  smul a z T _ f := res X f.le a ^ p • z T _ f

theorem smul_apply (a : sections X U) (z : Raw S U) (f : Flag S U T q) :
    (a • z) T q f = res X f.le a ^ p • z T q f := rfl

instance : Module (sections X U) (Raw S U) where
  one_smul z := by funext T q f; simp [smul_apply]
  mul_smul a b z := by funext T q f; simp [smul_apply, mul_pow, mul_smul]
  smul_zero a := by funext T q f; simp [smul_apply]
  smul_add a z y := by funext T q f; simp [smul_apply, smul_add]
  add_smul a b z := by
    funext T q f
    have h : (p : sections X T) = 0 :=
      cast_eq_zero_of_isInCharacteristic (isInCharacteristic_of_over X) T
    simp only [smul_apply, map_add, Pi.add_apply]
    rw [← primePowerEndomorphism_apply _ p h, map_add, add_smul,
      primePowerEndomorphism_apply, primePowerEndomorphism_apply]
  zero_smul z := by funext T q f; simp [smul_apply, (Fact.out (p := Nat.Prime p)).ne_zero]

variable (hV : V ∈ S.opens) (i : V ≤ U) (j : T ≤ V)

@[simp] theorem head_smul (a : sections X U) (z : Raw S U) :
    head hV i (a • z) = res X i a ^ p • head hV i z := rfl

@[simp] theorem tail_smul (a : sections X U) (z : Raw S U) :
    tail hV i (a • z) = res X i a • tail hV i z := by
  funext T q f
  rw [smul_apply, res_res]
  rfl

@[simp] theorem restrict_smul (a : sections X U) (z : Raw S U) :
    restrict i (a • z) = res X i a • restrict i z := by
  funext T q f
  rw [smul_apply, res_res]
  rfl

@[simp] theorem head_restrict (hT : T ∈ S.opens) (z : Raw S U) :
    head hT j (restrict i z) = head hT (j.trans i) z := rfl

@[simp] theorem tail_restrict (hT : T ∈ S.opens) (z : Raw S U) :
    tail hT j (restrict i z) = tail hT (j.trans i) z := rfl

@[simp] theorem restrict_self (z : Raw S U) : restrict (le_refl U) z = z := by
  apply ext <;> intros <;> rfl

@[simp] theorem restrict_restrict (z : Raw S U) :
    restrict j (restrict i z) = restrict (j.trans i) z := by
  apply ext <;> intros <;> rfl

def space (S : LiftedBasis p X) (U : X.left.Opens) (n : ℕ) :
    Submodule (sections X U) (Raw S U) where
  carrier := {z | ∀ T q (f : Flag S U T q), z T q f ∈
    if q ≤ n then part X T (n - q) else (⊥ : Submodule (sections X T) (Omega X T))}
  zero_mem' _ _ _ := Submodule.zero_mem _
  add_mem' hx hy T q f := Submodule.add_mem _ (hx T q f) (hy T q f)
  smul_mem' a _ hz T q f := Submodule.smul_mem _ (res X f.le a ^ p) (hz T q f)

variable {z : Raw S U}

theorem restrict_mem (hz : z ∈ space S U n) : restrict i z ∈ space S V n :=
  fun _ _ f => hz _ _ (f.weaken i)

theorem head_mem (hz : z ∈ space S U n) : head hV i z ∈ part X V n := by
  simpa only [Nat.zero_le, ite_true, Nat.sub_zero] using! hz _ _ (.single hV i)

theorem tail_mem (hz : z ∈ space S U (n + 1)) : tail hV i z ∈ space S V n := by
  intro T q f
  simpa only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub] using! hz _ _ (.cons hV i f)

theorem tail_vanish (hz : z ∈ space S U 0) : tail hV i z = 0 := by
  funext T q f
  have h := hz _ _ (.cons hV i f)
  rw [ite_eq_right (Nat.not_succ_le_zero _), Submodule.mem_bot] at h
  exact h

theorem mem_zero (h : ∀ {V} (hV : V ∈ S.opens) (i : V ≤ U), head hV i z ∈ part X V 0)
    (t : ∀ {V} (hV : V ∈ S.opens) (i : V ≤ U), tail hV i z = 0) : z ∈ space S U 0 := by
  intro T q f
  cases f with
  | single hV i => exact h hV i
  | cons hV i f =>
    rw [ite_eq_right (Nat.not_succ_le_zero _), Submodule.mem_bot]
    exact congrFun (congrFun (congrFun (t hV i) _) _) f

theorem mem_succ
    (h : ∀ {V} (hV : V ∈ S.opens) (i : V ≤ U), head hV i z ∈ part X V (n + 1))
    (t : ∀ {V} (hV : V ∈ S.opens) (i : V ≤ U), tail hV i z ∈ space S V n) :
    z ∈ space S U (n + 1) := by
  intro T q f
  cases f with
  | single hV i => exact h hV i
  | cons hV i f =>
    simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
    exact t hV i _ _ f

end Raw

end MathlibExt.AlgebraicGeometry.DeligneIllusie
