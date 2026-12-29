/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.Tower
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Certificates for the independence of commuting units

A finite certificate, made of rational matrices, nilpotent commuting logarithms and trace
inequalities, shows that no nontrivial product of integer powers of commuting units of a
commutative ring is mapped to the identity matrix (`sound`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianConjugacy.Internal.UnitIndependence

open Matrix Module

section Scalars

variable {A : Type*} [Ring A] [Algebra ℂ A]

private theorem nil_mul {a b : A} {c d : ℂ} (hab : Commute a b)
    (ha : IsNilpotent (a - algebraMap ℂ A c)) (hb : IsNilpotent (b - algebraMap ℂ A d)) :
    IsNilpotent (a * b - algebraMap ℂ A (c * d)) := by
  have e : a * b - algebraMap ℂ A (c * d) =
      (a - algebraMap ℂ A c) * b + algebraMap ℂ A c * (b - algebraMap ℂ A d) := by
    rw [map_mul]; noncomm_ring
  have h1 : Commute (a - algebraMap ℂ A c) b := hab.sub_left (Algebra.commute_algebraMap_left c b)
  have h3 : Commute (a - algebraMap ℂ A c) (algebraMap ℂ A c * (b - algebraMap ℂ A d)) :=
    ((Algebra.commute_algebraMap_right c a).sub_left (Commute.refl _)).mul_right
      (h1.sub_right ((Algebra.commute_algebraMap_right d a).sub_left
        (Algebra.commute_algebraMap_left _ _)))
  have h4 : Commute b (algebraMap ℂ A c * (b - algebraMap ℂ A d)) :=
    (Algebra.commute_algebraMap_right c b).mul_right
      ((Commute.refl b).sub_right (Algebra.commute_algebraMap_right d b))
  have h2 : Commute (algebraMap ℂ A c) (b - algebraMap ℂ A d) :=
    Algebra.commute_algebraMap_left _ _
  rw [e]
  exact Commute.isNilpotent_add (h3.mul_left h4) (h1.isNilpotent_mul_right ha)
    (h2.isNilpotent_mul_left hb)

private theorem nil_inv [Nontrivial A] {a a' : A} {c : ℂ} (h : a * a' = 1) (h' : a' * a = 1)
    (ha : IsNilpotent (a - algebraMap ℂ A c)) :
    c ≠ 0 ∧ IsNilpotent (a' - algebraMap ℂ A c⁻¹) := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero] at ha
    have hc : Commute a a' := by rw [Commute, SemiconjBy, h, h']
    have := hc.isNilpotent_mul_right ha
    rw [h] at this
    exact not_isNilpotent_one this
  refine ⟨hc, ?_⟩
  have e : a' - algebraMap ℂ A c⁻¹ = -(algebraMap ℂ A c⁻¹ * a') * (a - algebraMap ℂ A c) := by
    have h5 : algebraMap ℂ A c⁻¹ * algebraMap ℂ A c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    have h6 : a' * algebraMap ℂ A c = algebraMap ℂ A c * a' := (Algebra.commutes c a').symm
    calc a' - algebraMap ℂ A c⁻¹
        = -(algebraMap ℂ A c⁻¹ * (a' * a)) + algebraMap ℂ A c⁻¹ * algebraMap ℂ A c * a' := by
          rw [h', h5]; noncomm_ring
      _ = _ := by rw [mul_assoc (algebraMap ℂ A c⁻¹) (algebraMap ℂ A c), ← h6]; noncomm_ring
  rw [e]
  have hc : Commute a' (a - algebraMap ℂ A c) := by
    refine Commute.sub_right ?_ (Algebra.commute_algebraMap_right c a')
    rw [Commute, SemiconjBy, h, h']
  exact Commute.isNilpotent_mul_left
    ((((Algebra.commute_algebraMap_left c⁻¹ a).sub_right
      (Algebra.commute_algebraMap_left c⁻¹ (algebraMap ℂ A c))).mul_left hc).neg_left) ha

end Scalars

variable {B : Type*} [CommRing B] {s D : ℕ}

/-- The product of integer powers of a family of units. -/
def wp (u : Fin s → Bˣ) (e : Fin s → ℤ) : Bˣ := ∏ i, u i ^ e i

/-- The sum of the absolute values of the entries of a rational matrix. -/
def entrySum (M : Matrix (Fin D) (Fin D) ℚ) : ℚ := ∑ i, ∑ j, |M i j|

/-- Logarithms, additional spanning vectors, entry-sum bounds and a trace net for a map
`W` from integer exponent vectors to rational matrices. -/
structure Cert (W : (Fin s → ℤ) → Matrix (Fin D) (Fin D) ℚ) where
  /-- The number of logarithms. -/
  r : ℕ
  /-- The number of additional exponent vectors. -/
  q : ℕ
  /-- The exponent vectors with logarithms. -/
  z : Fin r → Fin s → ℤ
  /-- The logarithms: nilpotent matrices. -/
  L : Fin r → Matrix (Fin D) (Fin D) ℚ
  /-- The additional exponent vectors, spanning with `z` over `ℚ`. -/
  y : Fin q → Fin s → ℤ
  /-- Bounds on entry sums for the images of the `y` vectors and their negatives. -/
  R : Fin q → ℚ
  /-- The scale of the net of integer points. -/
  T : ℕ
  /-- Each logarithm is nilpotent. -/
  nil : ∀ j, IsNilpotent (L j)
  /-- The logarithms commute. -/
  comm : ∀ j k, Commute (L j) (L k)
  /-- Each logarithm exponentiates to the matrix of its exponent vector. -/
  exp : ∀ j, IsNilpotent.exp (L j) = W (z j)
  /-- The logarithms are linearly independent. -/
  indep : LinearIndependent ℚ L
  /-- The two families of exponent vectors span all rational vectors. -/
  span : Submodule.span ℚ (Set.range (fun j => fun i => (z j i : ℚ)) ∪
    Set.range (fun k => fun i => (y k i : ℚ))) = ⊤
  /-- The bounds hold for each `y k` and its negative. -/
  bound : ∀ k, entrySum (W (y k)) ≤ R k ∧ entrySum (W (-y k)) ≤ R k
  /-- The scale is positive. -/
  Tpos : 0 < T
  /-- At every boundary point, for one sign and some power `n`, the squared trace exceeds
  `(∏ k, R k) ^ n * D ^ 2`. -/
  net : ∀ c : Fin q → ℤ, (∀ k, |c k| ≤ T) → (∃ k, |c k| = T) →
    ∃ n : ℕ, (∏ k, R k) ^ n * (D : ℚ) ^ 2 < (trace (W (∑ k, c k • y k) ^ n)) ^ 2 ∨
      (∏ k, R k) ^ n * (D : ℚ) ^ 2 < (trace (W (-∑ k, c k • y k) ^ n)) ^ 2

section Weights

variable (φ : B →+* Module.End ℂ (Fin D → ℂ)) (u : Fin s → Bˣ)

/-- The joint generalized eigenspace of the images of the units for the eigenvalues `χ`. -/
noncomputable def V (χ : Fin s → ℂ) : Submodule ℂ (Fin D → ℂ) :=
  ⨅ i, (φ (u i)).maxGenEigenspace (χ i)

private theorem mapsTo_V (x : B) (χ : Fin s → ℂ) : Set.MapsTo (φ x) (V φ u χ) (V φ u χ) := by
  intro v hv
  simp only [V, SetLike.mem_coe, Submodule.mem_iInf] at hv ⊢
  intro i
  exact Module.End.mapsTo_maxGenEigenspace_of_comm ((Commute.all (u i : B) x).map φ) (χ i) (hv i)

/-- Restriction to a joint generalized eigenspace. -/
private noncomputable def res (χ : Fin s → ℂ) : B →+* Module.End ℂ (V φ u χ) where
  toFun x := (φ x).restrict (mapsTo_V φ u x χ)
  map_one' := LinearMap.ext fun v => Subtype.ext (by simp [LinearMap.coe_restrict_apply])
  map_mul' x y := LinearMap.ext fun v => Subtype.ext (by
    change φ (x * y) v.1 = φ x (φ y v.1); rw [map_mul]; rfl)
  map_zero' := LinearMap.ext fun v => Subtype.ext (by simp [LinearMap.coe_restrict_apply])
  map_add' x y := LinearMap.ext fun v => Subtype.ext (by
    change φ (x + y) v.1 = φ x v.1 + φ y v.1; rw [map_add]; rfl)

/-- `x` acts on the joint generalized eigenspace for `χ` as `c` plus a nilpotent map. -/
private def IsScal (χ : Fin s → ℂ) (x : B) (c : ℂ) : Prop :=
  IsNilpotent (res φ u χ x - algebraMap ℂ _ c)

private theorem isScal_gen (χ : Fin s → ℂ) (i : Fin s) : IsScal φ u χ (u i) (χ i) := by
  have hle : V φ u χ ≤ (φ (u i)).maxGenEigenspace (χ i) := iInf_le _ i
  have hmaps : Set.MapsTo (φ (u i) - algebraMap ℂ (Module.End ℂ (Fin D → ℂ)) (χ i))
      (V φ u χ : Set (Fin D → ℂ)) (V φ u χ) := by
    intro v hv
    simp only [LinearMap.sub_apply, Module.algebraMap_end_apply]
    exact Submodule.sub_mem _ (mapsTo_V φ u _ χ hv) (Submodule.smul_mem _ _ hv)
  have h2 := Module.End.isNilpotent_restrict_of_le (hp := hmaps) hle
    (Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (φ (u i)) (χ i))
  unfold IsScal
  convert h2 using 2
  ext v j
  simp only [res, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.sub_apply,
    Module.algebraMap_end_apply, Submodule.coe_sub,
    Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rfl


private theorem isScal_mul {χ : Fin s → ℂ} {x y : B} {c d : ℂ} (hx : IsScal φ u χ x c)
    (hy : IsScal φ u χ y d) : IsScal φ u χ (x * y) (c * d) := by
  unfold IsScal at *
  rw [map_mul]
  exact nil_mul (A := Module.End ℂ (V φ u χ)) ((Commute.all x y).map (res φ u χ)) hx hy

private theorem isScal_one (χ : Fin s → ℂ) : IsScal φ u χ 1 1 := by
  unfold IsScal
  rw [map_one, map_one]
  exact ⟨1, by rw [pow_one]; exact sub_self (1 : Module.End ℂ (V φ u χ))⟩

private theorem isScal_inv {χ : Fin s → ℂ} (hV : V φ u χ ≠ ⊥) {x : Bˣ} {c : ℂ}
    (hx : IsScal φ u χ x c) : c ≠ 0 ∧ IsScal φ u χ (x⁻¹ : Bˣ) c⁻¹ := by
  have : Nontrivial (V φ u χ) := Submodule.nontrivial_iff_ne_bot.mpr hV
  unfold IsScal at hx ⊢
  exact nil_inv (A := Module.End ℂ (V φ u χ)) (by rw [← map_mul, Units.mul_inv, map_one])
    (by rw [← map_mul, Units.inv_mul, map_one]) hx

private theorem isScal_pow {χ : Fin s → ℂ} {x : B} {c : ℂ} (hx : IsScal φ u χ x c) (n : ℕ) :
    IsScal φ u χ (x ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using isScal_one φ u χ
  | succ n ih => rw [pow_succ, pow_succ]; exact isScal_mul φ u ih hx

private theorem isScal_zpow {χ : Fin s → ℂ} (hV : V φ u χ ≠ ⊥) {x : Bˣ} {c : ℂ}
    (hx : IsScal φ u χ x c) (n : ℤ) : IsScal φ u χ ((x ^ n : Bˣ) : B) (c ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using isScal_pow φ u hx k
  · have h := (isScal_inv φ u hV hx).2
    have := isScal_pow φ u h k
    simpa [_root_.zpow_neg, inv_pow] using this

/-- The product of the powers `χ i ^ e i` over the coordinates. -/
noncomputable def cpow (χ : Fin s → ℂ) (e : Fin s → ℤ) : ℂ := ∏ i, χ i ^ e i

private theorem isScal_wp {χ : Fin s → ℂ} (hV : V φ u χ ≠ ⊥) (e : Fin s → ℤ) :
    IsScal φ u χ (wp u e : B) (cpow χ e) := by
  classical
  have key : ∀ S : Finset (Fin s), IsScal φ u χ ((∏ i ∈ S, u i ^ e i : Bˣ) : B)
      (∏ i ∈ S, χ i ^ e i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using isScal_one φ u χ
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul]
      exact isScal_mul φ u (isScal_zpow φ u hV (isScal_gen φ u χ a) (e a)) ih
  exact key Finset.univ

private theorem exists_eig {χ : Fin s → ℂ} (hV : V φ u χ ≠ ⊥) {x : B} {c : ℂ}
    (hx : IsScal φ u χ x c) : ∃ v : Fin D → ℂ, v ≠ 0 ∧ φ x v = c • v := by
  have : Nontrivial (V φ u χ) := Submodule.nontrivial_iff_ne_bot.mpr hV
  set N := res φ u χ x - algebraMap ℂ _ c with hN
  have h1 := pow_pred_nilpotencyClass hx
  have h0 : 0 < nilpotencyClass N := (pos_nilpotencyClass_iff).mpr hx
  obtain ⟨w, hw⟩ : ∃ w, (N ^ (nilpotencyClass N - 1)) w ≠ 0 := by
    by_contra! h
    exact h1 (LinearMap.ext h)
  refine ⟨((N ^ (nilpotencyClass N - 1)) w : V φ u χ), fun h => hw (Subtype.ext h), ?_⟩
  have h2 : N ((N ^ (nilpotencyClass N - 1)) w) = 0 := by
    rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel h0, pow_nilpotencyClass hx,
      LinearMap.zero_apply]
  have h3 := congrArg Subtype.val h2
  rw [hN, LinearMap.sub_apply, Module.algebraMap_end_apply, Submodule.coe_sub,
    Submodule.coe_smul, ZeroMemClass.coe_zero, sub_eq_zero] at h3
  exact h3

private theorem iSupIndep_V : iSupIndep (V φ u) :=
  Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo _
    (fun i j μ => Module.End.mapsTo_maxGenEigenspace_of_comm
      ((Commute.all (u j : B) (u i : B)).map φ) μ)

private theorem iSup_V : ⨆ χ, V φ u χ = ⊤ :=
  Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute _
    (fun i j _ => (Commute.all (u i : B) (u j : B)).map φ)
    (fun i => Module.End.iSup_maxGenEigenspace_eq_top _)

private theorem isInternal_V : DirectSum.IsInternal (V φ u) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_V φ u) (iSup_V φ u)

/-- Only finitely many weights have a nonzero joint generalized eigenspace. -/
theorem finite_V : Set.Finite {χ | V φ u χ ≠ ⊥} :=
  Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_V φ u)

/-- The weights: the eigenvalue tuples with a nonzero joint generalized eigenspace. -/
noncomputable def wts : Finset (Fin s → ℂ) := (finite_V φ u).toFinset

/-- Membership in the set of weights means a nonzero joint generalized eigenspace. -/
theorem mem_wts {χ : Fin s → ℂ} : χ ∈ wts φ u ↔ V φ u χ ≠ ⊥ := by
  simp [wts]

private theorem trace_eq (x : B) (c : (Fin s → ℂ) → ℂ) (hc : ∀ χ ∈ wts φ u, IsScal φ u χ x (c χ)) :
    LinearMap.trace ℂ _ (φ x) = ∑ χ ∈ wts φ u, (finrank ℂ (V φ u χ) : ℂ) * c χ := by
  rw [LinearMap.trace_eq_sum_trace_restrict' (isInternal_V φ u) (finite_V φ u)
    (fun χ => mapsTo_V φ u x χ)]
  refine Finset.sum_congr rfl fun χ hχ => ?_
  have hN := hc χ hχ
  unfold IsScal at hN
  have ht := (LinearMap.isNilpotent_trace_of_isNilpotent hN).eq_zero
  have hs : LinearMap.trace ℂ _ (res φ u χ x - algebraMap ℂ _ (c χ)) =
      LinearMap.trace ℂ _ (res φ u χ x) - LinearMap.trace ℂ _ (algebraMap ℂ _ (c χ)) :=
    map_sub (LinearMap.trace ℂ (V φ u χ)) _ _
  rw [hs, sub_eq_zero] at ht
  change LinearMap.trace ℂ _ (res φ u χ x) = _
  rw [ht, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one, smul_eq_mul, mul_comm]


private theorem pow_finrank_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M]
    {N : Module.End ℂ M} (h : IsNilpotent N) : N ^ finrank ℂ M = 0 := by
  have := LinearMap.aeval_self_charpoly N
  rwa [h.charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] at this

private theorem aeval_prod_eq_zero (x : B) (c : (Fin s → ℂ) → ℂ)
    (hc : ∀ χ ∈ wts φ u, IsScal φ u χ x (c χ)) :
    Polynomial.aeval (φ x) (∏ χ ∈ wts φ u, (Polynomial.X - Polynomial.C (c χ)) ^ D) = 0 := by
  classical
  have hV : ∀ χ, ∀ v ∈ V φ u χ,
      Polynomial.aeval (φ x) (∏ χ ∈ wts φ u, (Polynomial.X - Polynomial.C (c χ)) ^ D) v = 0 := by
    intro χ v hv
    by_cases hχ : χ ∈ wts φ u
    · rw [← Finset.prod_erase_mul _ _ hχ, map_mul, mul_apply_eq_comp]
      have hN := hc χ hχ
      unfold IsScal at hN
      have h0 := pow_finrank_eq_zero hN
      have hle : finrank ℂ (V φ u χ) ≤ D := by
        simpa using Submodule.finrank_le (V φ u χ)
      have h1 : ((res φ u χ x - algebraMap ℂ _ (c χ)) ^ D) = 0 := pow_eq_zero_of_le hle h0
      have h2 := congrArg (fun F => ((F ⟨v, hv⟩ : V φ u χ) : Fin D → ℂ)) h1
      simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero] at h2
      have h3 : Polynomial.aeval (φ x) ((Polynomial.X - Polynomial.C (c χ)) ^ D) v =
          ((((res φ u χ x - algebraMap ℂ _ (c χ)) ^ D) ⟨v, hv⟩ : V φ u χ) : Fin D → ℂ) := by
        rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        have key : ∀ n : ℕ, ∀ w : V φ u χ,
            (((φ x - algebraMap ℂ _ (c χ)) ^ n) (w : Fin D → ℂ)) =
              ((((res φ u χ x - algebraMap ℂ _ (c χ)) ^ n) w : V φ u χ) : Fin D → ℂ) := by
          intro n
          induction n with
          | zero => intro w; rfl
          | succ n ih =>
            intro w
            rw [pow_succ, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp, ← ih]
            congr 1
        exact key D ⟨v, hv⟩
      rw [h3, h2, map_zero]
    · have : V φ u χ = ⊥ := by
        by_contra h; exact hχ ((mem_wts φ u).mpr h)
      rw [this, Submodule.mem_bot] at hv
      rw [hv, map_zero]
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ χ, V φ u χ := (iSup_V φ u).symm ▸ Submodule.mem_top
  rw [LinearMap.zero_apply]
  exact Submodule.iSup_induction (V φ u) (motive := fun w =>
      Polynomial.aeval (φ x) (∏ χ ∈ wts φ u, (Polynomial.X - Polynomial.C (c χ)) ^ D) w = 0) hv
    (fun χ w hw => hV χ w hw) (by simp) (fun a b ha hb => by rw [map_add, ha, hb, add_zero])

end Weights

private theorem norm_eig_le {M : Matrix (Fin D) (Fin D) ℂ} {v : Fin D → ℂ} {c : ℂ} (hv : v ≠ 0)
    (h : M *ᵥ v = c • v) : ‖c‖ ≤ ∑ i, ∑ j, ‖M i j‖ := by
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h'
    exact hv (funext h')
  haveI : Nonempty (Fin D) := ⟨i0⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) Finset.univ_nonempty
  have hpos : 0 < ‖v i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hi0) (hi i0 (Finset.mem_univ _))
  have hci : c * v i = ∑ j, M i j * v j := by
    have := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at this
    exact this.symm
  have h1 : ‖c‖ * ‖v i‖ ≤ (∑ j, ‖M i j‖) * ‖v i‖ := by
    rw [← norm_mul, hci, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (norm_nonneg _)
  have h2 : ‖c‖ ≤ ∑ j, ‖M i j‖ := le_of_mul_le_mul_right h1 hpos
  refine h2.trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
    (fun k _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)

section Matrices

variable (ρ : B →+* Matrix (Fin D) (Fin D) ℚ) (u : Fin s → Bˣ)

/-- The action on complex column vectors. -/
noncomputable def cφ : B →+* Module.End ℂ (Fin D → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin D) (Fin D) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin D → ℂ)).toRingEquiv
    |>.toRingHom.comp ((algebraMap ℚ ℂ).mapMatrix.comp ρ)

private theorem cφ_apply (x : B) (v : Fin D → ℂ) :
    cφ ρ x v = ((ρ x).map (algebraMap ℚ ℂ)) *ᵥ v := rfl

private theorem trace_cφ (x : B) :
    LinearMap.trace ℂ _ (cφ ρ x) = ((Matrix.trace (ρ x) : ℚ) : ℂ) := by
  change LinearMap.trace ℂ _ (Matrix.toLin' ((ρ x).map (algebraMap ℚ ℂ))) = _
  rw [← Matrix.toLin_eq_toLin', Matrix.trace_toLin_eq]
  simp [Matrix.trace, Matrix.map_apply]

/-- The matrix of a product of integer powers. -/
def mat (e : Fin s → ℤ) : Matrix (Fin D) (Fin D) ℚ := ρ (wp u e : B)

private theorem wp_add (e f : Fin s → ℤ) : wp u (e + f) = wp u e * wp u f := by
  simp [wp, _root_.zpow_add, Finset.prod_mul_distrib]

private theorem wp_zero : wp u 0 = 1 := by simp [wp]

/-- Products of powers turn natural multiples of exponents into powers. -/
theorem wp_nsmul (n : ℕ) (e : Fin s → ℤ) : wp u (n • e) = wp u e ^ n := by
  induction n with
  | zero => simp [wp_zero]
  | succ n ih => rw [succ_nsmul, wp_add, ih, pow_succ]

private theorem wp_neg (e : Fin s → ℤ) : wp u (-e) = (wp u e)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← wp_add, neg_add_cancel, wp_zero]

private theorem mat_add (e f : Fin s → ℤ) : mat ρ u (e + f) = mat ρ u e * mat ρ u f := by
  simp [mat, wp_add]

private theorem mat_zero : mat ρ u 0 = 1 := by simp [mat, wp_zero]

private theorem mat_nsmul (n : ℕ) (e : Fin s → ℤ) : mat ρ u (n • e) = mat ρ u e ^ n := by
  rw [mat, mat, wp_nsmul, Units.val_pow_eq_pow_val, map_pow]

private theorem eig_bound {χ : Fin s → ℂ} (hχ : χ ∈ wts (cφ ρ) u) (e : Fin s → ℤ) :
    ‖cpow χ e‖ ≤ (entrySum (mat ρ u e) : ℝ) := by
  have hV := (mem_wts (cφ ρ) u).mp hχ
  obtain ⟨v, hv, hev⟩ := exists_eig (cφ ρ) u hV (isScal_wp (cφ ρ) u hV e)
  rw [cφ_apply] at hev
  refine (norm_eig_le hv hev).trans (le_of_eq ?_)
  simp [entrySum, mat, Matrix.map_apply, Rat.cast_sum, Rat.cast_abs]

/-- The trace of a power of a product of powers is a weighted sum over the weights. -/
theorem trace_mat_pow (e : Fin s → ℤ) (n : ℕ) :
    ((Matrix.trace (mat ρ u e ^ n) : ℚ) : ℂ) =
      ∑ χ ∈ wts (cφ ρ) u, (finrank ℂ (V (cφ ρ) u χ) : ℂ) * cpow χ e ^ n := by
  rw [← mat_nsmul, mat, ← trace_cφ]
  refine trace_eq (cφ ρ) u _ (fun χ => cpow χ e ^ n) fun χ hχ => ?_
  rw [wp_nsmul, Units.val_pow_eq_pow_val]
  exact isScal_pow (cφ ρ) u (isScal_wp (cφ ρ) u ((mem_wts (cφ ρ) u).mp hχ) e) n

private theorem sum_finrank : ∑ χ ∈ wts (cφ ρ) u, (finrank ℂ (V (cφ ρ) u χ) : ℂ) = D := by
  have h := trace_mat_pow ρ u 0 0
  simp only [pow_zero, Matrix.trace_one, Fintype.card_fin, mul_one] at h
  exact_mod_cast h.symm

/-- The coordinates of a weight are nonzero. -/
theorem cpow_ne_zero_of_mem {χ : Fin s → ℂ} (hχ : χ ∈ wts (cφ ρ) u) (i : Fin s) : χ i ≠ 0 :=
  (isScal_inv (cφ ρ) u ((mem_wts (cφ ρ) u).mp hχ) (isScal_gen (cφ ρ) u χ i)).1

/-- For `χ` with nonzero coordinates, weight values turn sums of exponents into products. -/
theorem cpow_add {χ : Fin s → ℂ} (hχ : ∀ i, χ i ≠ 0) (e f : Fin s → ℤ) :
    cpow χ (e + f) = cpow χ e * cpow χ f := by
  simp [cpow, zpow_add₀ (hχ _), Finset.prod_mul_distrib]

/-- For `χ` with nonzero coordinates, `cpow χ` takes integer multiples to powers. -/
theorem cpow_zsmul {χ : Fin s → ℂ} (hχ : ∀ i, χ i ≠ 0) (n : ℤ) (e : Fin s → ℤ) :
    cpow χ (n • e) = cpow χ e ^ n := by
  simp only [cpow, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm, _root_.zpow_mul]

/-- For `χ` with nonzero coordinates, weight values turn negated exponents into inverses. -/
theorem cpow_neg {χ : Fin s → ℂ} (hχ : ∀ i, χ i ≠ 0) (e : Fin s → ℤ) :
    cpow χ (-e) = (cpow χ e)⁻¹ := by
  simpa using cpow_zsmul hχ (-1) e

private theorem mat_neg_mul (e : Fin s → ℤ) : mat ρ u (-e) * mat ρ u e = 1 := by
  rw [← mat_add, neg_add_cancel, mat_zero]

private theorem mat_zsmul_exp {L : Matrix (Fin D) (Fin D) ℚ} (hL : IsNilpotent L) {z : Fin s → ℤ}
    (hz : IsNilpotent.exp L = mat ρ u z) (a : ℤ) :
    mat ρ u (a • z) = IsNilpotent.exp ((a : ℚ) • L) := by
  have hn (n : ℕ) : mat ρ u ((n : ℤ) • z) = IsNilpotent.exp ((n : ℚ) • L) := by
    induction n with
    | zero => simp [mat_zero, IsNilpotent.exp_zero]
    | succ n ih =>
      have h1 : ((n + 1 : ℕ) : ℤ) • z = (n : ℤ) • z + z := by push_cast; rw [add_smul, one_smul]
      have h2 : ((n + 1 : ℕ) : ℚ) • L = (n : ℚ) • L + L := by push_cast; rw [add_smul, one_smul]
      rw [h1, h2, mat_add, ih, ← hz, IsNilpotent.exp_add_of_commute ((Commute.refl L).smul_left _)
        (hL.smul _) hL]
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
  · exact hn n
  · have hN : IsNilpotent ((n : ℚ) • L) := hL.smul _
    have e1 := mat_neg_mul ρ u ((n : ℤ) • z)
    rw [hn n] at e1
    have e2 := IsNilpotent.exp_mul_exp_neg_self hN
    calc mat ρ u (-(n : ℤ) • z) = mat ρ u (-((n : ℤ) • z)) := by rw [neg_smul]
      _ = mat ρ u (-((n : ℤ) • z)) * (IsNilpotent.exp ((n : ℚ) • L) *
            IsNilpotent.exp (-((n : ℚ) • L))) := by rw [e2, mul_one]
      _ = IsNilpotent.exp (-((n : ℚ) • L)) := by rw [← mul_assoc, e1, one_mul]
      _ = IsNilpotent.exp (((-(n : ℤ) : ℤ) : ℚ) • L) := by push_cast; rw [neg_smul]

/-- If the `L j` are commuting nilpotent logarithms of `mat ρ u (z j)`, each integer
combination of them exponentiates to the matrix for the same combination of the `z j`. -/
theorem mat_sum_exp {r : ℕ} (z : Fin r → Fin s → ℤ) (L : Fin r → Matrix (Fin D) (Fin D) ℚ)
    (hnil : ∀ j, IsNilpotent (L j)) (hcomm : ∀ j k, Commute (L j) (L k))
    (hexp : ∀ j, IsNilpotent.exp (L j) = mat ρ u (z j)) (a : Fin r → ℤ) :
    mat ρ u (∑ j, a j • z j) = IsNilpotent.exp (∑ j, (a j : ℚ) • L j) := by
  classical
  have key : ∀ S : Finset (Fin r), mat ρ u (∑ j ∈ S, a j • z j) =
      IsNilpotent.exp (∑ j ∈ S, (a j : ℚ) • L j) ∧ IsNilpotent (∑ j ∈ S, (a j : ℚ) • L j) ∧
      ∀ k, Commute (L k) (∑ j ∈ S, (a j : ℚ) • L j) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [mat_zero, IsNilpotent.exp_zero]
    | insert b S hb ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [Finset.sum_insert hb, Finset.sum_insert hb, mat_add, h1,
        mat_zsmul_exp ρ u (hnil b) (hexp b) (a b)]
      have hc : Commute ((a b : ℚ) • L b) (∑ j ∈ S, (a j : ℚ) • L j) := (h3 b).smul_left _
      refine ⟨(IsNilpotent.exp_add_of_commute hc ((hnil b).smul _) h2).symm,
        hc.isNilpotent_add ((hnil b).smul _) h2, fun k => ?_⟩
      exact ((hcomm k b).smul_right _).add_right (h3 k)
  exact (key Finset.univ).1

private theorem exp_eq_one {A : Type*} [Ring A] [Algebra ℚ A] {X : A} (hX : IsNilpotent X)
    (h : IsNilpotent.exp X = 1) : X = 0 := by
  by_cases hA : Subsingleton A
  · exact Subsingleton.elim _ _
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
  set n := nilpotencyClass X with hn
  have hpos : 0 < n := pos_nilpotencyClass_iff.mpr hX
  by_cases h1 : n = 1
  · exact eq_zero_of_nilpotencyClass_eq_one h1
  exfalso
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hpred := pow_pred_nilpotencyClass hX
  have hzero := pow_nilpotencyClass hX
  rw [← hn, hm] at hpred hzero
  apply hpred
  have hsum := IsNilpotent.exp_eq_sum hzero
  rw [h] at hsum
  have := congrArg (fun Y => X ^ m * Y) hsum
  simp only [mul_one, Finset.mul_sum] at this
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at this
  have hz : ∀ i ∈ Finset.range m, X ^ m * ((((i + 1 + 1).factorial : ℚ)⁻¹) • X ^
      (i + 1 + 1)) = 0 := by
    intro i _
    rw [mul_smul_comm, ← pow_add, show m + (i + 1 + 1) = (m + 2) + i by ring, pow_add, hzero,
      zero_mul, smul_zero]
  rw [Finset.sum_eq_zero hz, zero_add] at this
  simp only [Nat.factorial, Nat.cast_one, inv_one, one_smul, pow_zero, mul_one, zero_add,
    pow_one] at this
  have h2 : X ^ (m + 2 - 1) = X ^ m * X := by rw [show m + 2 - 1 = m + 1 by omega, pow_succ]
  rw [h2]
  have := congrArg (fun Y => Y - X ^ m) this
  simp only [add_sub_cancel_right, sub_self] at this
  rw [this]

private theorem eig_pow_sub_one {M : Type*} [AddCommGroup M] [Module ℂ M] {f : Module.End ℂ M}
    {v : M} {c : ℂ} (h : f v = c • v) (k : ℕ) : ((f - 1) ^ k) v = (c - 1) ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply, h,
      one_apply_eq_self, show c • v - v = (c - 1) • v by rw [sub_smul, one_smul], smul_smul,
      pow_succ]

private theorem cpow_eq_one_of_unipotent {χ : Fin s → ℂ} (hχ : χ ∈ wts (cφ ρ) u) {f : Fin s → ℤ}
    (hf : IsNilpotent (mat ρ u f - 1)) : cpow χ f = 1 := by
  have hV := (mem_wts (cφ ρ) u).mp hχ
  obtain ⟨v, hv, hev⟩ := exists_eig (cφ ρ) u hV (isScal_wp (cφ ρ) u hV f)
  obtain ⟨k, hk⟩ := hf
  have hk' : (cφ ρ (wp u f : B) - 1) ^ k = 0 := by
    have : cφ ρ (wp u f : B) - 1 = cφ ρ ((wp u f : B) - 1) := by rw [map_sub, map_one]
    rw [this, ← map_pow]
    have h0 : ρ (((wp u f : B) - 1) ^ k) = 0 := by
      rw [map_pow, map_sub, map_one]
      exact hk
    change Matrix.toLinAlgEquiv' ((algebraMap ℚ ℂ).mapMatrix (ρ _)) = 0
    rw [h0, map_zero, map_zero]
  have := eig_pow_sub_one hev k
  rw [hk', LinearMap.zero_apply] at this
  have h2 : (cpow χ f - 1) ^ k = 0 := by
    by_contra h3
    exact hv (smul_eq_zero.mp this.symm |>.resolve_left h3)
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)

private theorem cpow_sum {χ : Fin s → ℂ} (hχ : ∀ i, χ i ≠ 0) {ι : Type*} (S : Finset ι)
    (g : ι → Fin s → ℤ) : cpow χ (∑ k ∈ S, g k) = ∏ k ∈ S, cpow χ (g k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cpow]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, cpow_add hχ, ih]

private theorem zpow_le_of_bounds {a R : ℝ} (ha : 0 < a) (h1 : a ≤ R) (h2 : a⁻¹ ≤ R) (δ : ℤ) :
    a ^ δ ≤ R ^ δ.natAbs := by
  rcases Int.eq_nat_or_neg δ with ⟨n, rfl | rfl⟩
  · simp only [zpow_natCast, Int.natAbs_natCast]
    exact pow_le_pow_left₀ ha.le h1 n
  · simp only [_root_.zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr ha.le) h2 n

private theorem int_decomp {r q : ℕ} (z : Fin r → Fin s → ℤ) (y : Fin q → Fin s → ℤ)
    (hspan : Submodule.span ℚ (Set.range (fun j => fun i => (z j i : ℚ)) ∪
      Set.range (fun k => fun i => (y k i : ℚ))) = ⊤) (e : Fin s → ℤ) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Fin r → ℤ, ∃ b : Fin q → ℤ,
      (m : ℤ) • e = ∑ j, a j • z j + ∑ k, b k • y k := by
  have he : (fun i => (e i : ℚ)) ∈ Submodule.span ℚ (Set.range (fun j => fun i => (z j i : ℚ)) ∪
      Set.range (fun k => fun i => (y k i : ℚ))) := hspan ▸ Submodule.mem_top
  rw [Submodule.span_union, Submodule.mem_sup] at he
  obtain ⟨x, hx, w, hw, hxw⟩ := he
  obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
  obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hw
  set m : ℕ := (∏ j, (α j).den) * ∏ k, (β k).den with hm
  have hm0 : 0 < m := Nat.mul_pos (Finset.prod_pos fun j _ => (α j).den_pos)
    (Finset.prod_pos fun k _ => (β k).den_pos)
  have intg (t : ℚ) (ht : t.den ∣ m) : ∃ n : ℤ, (n : ℚ) = t * m := by
    obtain ⟨c, hc⟩ := ht
    refine ⟨t.num * c, ?_⟩
    rw [hc]; push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  choose a ha using fun j => intg (α j) ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).mul_right _)
  choose b hb using fun k => intg (β k) ((Finset.dvd_prod_of_mem _ (Finset.mem_univ k)).mul_left _)
  refine ⟨m, hm0, a, b, ?_⟩
  funext i
  have hi := congrFun hxw i
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
  apply Int.cast_injective (α := ℚ)
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.add_apply, Int.cast_mul,
    Int.cast_add, Int.cast_sum, Int.cast_natCast, ha, hb]
  rw [← hi, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring


private theorem round_facts {T Bm : ℤ} (hT : 0 ≤ T) (hB : 0 < Bm) {b : ℤ} (hb : |b| ≤ Bm) :
    |(2 * T * b + Bm) / (2 * Bm)| ≤ T ∧
      2 * |Bm * ((2 * T * b + Bm) / (2 * Bm)) - T * b| ≤ Bm ∧
      (|b| = Bm → |(2 * T * b + Bm) / (2 * Bm)| = T) := by
  set c := (2 * T * b + Bm) / (2 * Bm) with hc
  have hd : 0 < 2 * Bm := by omega
  have h1 : 2 * Bm * c ≤ 2 * T * b + Bm := by
    rw [hc, mul_comm]; exact Int.ediv_mul_le _ hd.ne'
  have h2 : 2 * T * b + Bm < 2 * Bm * c + 2 * Bm := by
    rw [hc]
    have := Int.lt_ediv_add_one_mul_self (2 * T * b + Bm) hd
    nlinarith
  have hb' := abs_le.mp hb
  have hTb1 : T * b ≤ T * Bm := mul_le_mul_of_nonneg_left hb'.2 hT
  have hTb2 : -(T * Bm) ≤ T * b := by nlinarith
  have up (t : ℤ) (h : t + 1 ≤ c) : 2 * Bm * t + 2 * Bm ≤ 2 * Bm * c := by
    have := mul_le_mul_of_nonneg_left h hd.le; linarith
  have dn (t : ℤ) (h : c + 1 ≤ t) : 2 * Bm * c + 2 * Bm ≤ 2 * Bm * t := by
    have := mul_le_mul_of_nonneg_left h hd.le; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · by_contra h
      have := dn (-T) (by omega)
      linarith
    · by_contra h
      have := up T (by omega)
      linarith
  · rcases abs_cases (Bm * c - T * b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  · intro hbB
    rcases abs_eq hB.le |>.mp hbB with h | h
    · have hTb : T * b = T * Bm := by rw [h]
      have e3 : c ≤ T := by
        by_contra h'
        have := up T (by omega)
        linarith
      have e4 : T ≤ c := by
        by_contra h'
        have := dn T (by omega)
        linarith
      rw [show c = T by omega, abs_of_nonneg hT]
    · have hTb : T * b = -(T * Bm) := by rw [h]; ring
      have e3 : c ≤ -T := by
        by_contra h'
        have := up (-T) (by omega)
        linarith
      have e4 : -T ≤ c := by
        by_contra h'
        have := dn (-T) (by omega)
        linarith
      rw [show c = -T by omega, abs_neg, abs_of_nonneg hT]

private theorem weight_of_trace {P : ℚ} (hP : 0 ≤ P) (g : Fin s → ℤ) (n : ℕ)
    (hn : P ^ n * (D : ℚ) ^ 2 < (Matrix.trace (mat ρ u g ^ n)) ^ 2) :
    ∃ χ ∈ wts (cφ ρ) u, (P : ℝ) < ‖cpow χ g‖ ^ 2 := by
  classical
  have htr := trace_mat_pow ρ u g n
  by_cases hne : (wts (cφ ρ) u).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at htr
    have h0 : Matrix.trace (mat ρ u g ^ n) = 0 := by exact_mod_cast htr
    rw [h0] at hn
    have : 0 ≤ P ^ n * (D : ℚ) ^ 2 := by positivity
    exact absurd hn (by simpa using this)
  obtain ⟨χ0, hχ0, hmax⟩ := Finset.exists_max_image (wts (cφ ρ) u) (fun χ => ‖cpow χ g‖) hne
  refine ⟨χ0, hχ0, ?_⟩
  set M := ‖cpow χ0 g‖ with hM
  have hsumr : ∑ χ ∈ wts (cφ ρ) u, (finrank ℂ (V (cφ ρ) u χ) : ℝ) = D := by
    have h := sum_finrank ρ u
    exact_mod_cast h
  have htb : ‖((Matrix.trace (mat ρ u g ^ n) : ℚ) : ℂ)‖ ≤ D * M ^ n := by
    rw [htr]
    calc ‖∑ χ ∈ wts (cφ ρ) u, (finrank ℂ (V (cφ ρ) u χ) : ℂ) * cpow χ g ^ n‖
        ≤ ∑ χ ∈ wts (cφ ρ) u, ‖(finrank ℂ (V (cφ ρ) u χ) : ℂ) * cpow χ g ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ χ ∈ wts (cφ ρ) u, (finrank ℂ (V (cφ ρ) u χ) : ℝ) * M ^ n := by
        refine Finset.sum_le_sum fun χ hχ => ?_
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmax χ hχ) n)
          (Nat.cast_nonneg _)
      _ = D * M ^ n := by rw [← Finset.sum_mul, hsumr]
  have hnR : (P : ℝ) ^ n * (D : ℝ) ^ 2 <
      (((Matrix.trace (mat ρ u g ^ n) : ℚ) : ℝ)) ^ 2 := by exact_mod_cast hn
  have hsq : (((Matrix.trace (mat ρ u g ^ n) : ℚ) : ℝ)) ^ 2 ≤ (D * M ^ n) ^ 2 := by
    have h1 : |((Matrix.trace (mat ρ u g ^ n) : ℚ) : ℝ)| ≤ D * M ^ n := by
      have : ‖((Matrix.trace (mat ρ u g ^ n) : ℚ) : ℂ)‖ =
          |((Matrix.trace (mat ρ u g ^ n) : ℚ) : ℝ)| := by
        simp [Complex.norm_ratCast]
      rw [← this]; exact htb
    exact sq_le_sq' (by linarith [abs_le.mp h1]) (abs_le.mp h1).2
  have hD : (D : ℝ) ≠ 0 := by
    intro hD0
    have h1 := lt_of_lt_of_le hnR hsq
    rw [hD0] at h1
    simp at h1
  have hlt : (P : ℝ) ^ n < (M ^ 2) ^ n := by
    have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
    have : (P : ℝ) ^ n * (D : ℝ) ^ 2 < (M ^ 2) ^ n * (D : ℝ) ^ 2 := by
      calc _ < _ := hnR
        _ ≤ (D * M ^ n) ^ 2 := hsq
        _ = (M ^ 2) ^ n * (D : ℝ) ^ 2 := by ring
    exact lt_of_mul_lt_mul_right this hD2.le
  exact lt_of_pow_lt_pow_left₀ n (sq_nonneg M) hlt

private theorem net_false (C : Cert (mat ρ u)) (b : Fin C.q → ℤ) (hb : b ≠ 0)
    (hf : ∀ χ ∈ wts (cφ ρ) u, cpow χ (∑ k, b k • C.y k) = 1) : False := by
  classical
  set Bm : ℕ := Finset.univ.sup (fun k => (b k).natAbs) with hBm
  obtain ⟨k1, hk1⟩ : ∃ k, b k ≠ 0 := by
    by_contra! h; exact hb (funext h)
  have : Nonempty (Fin C.q) := ⟨k1⟩
  have hBpos : 0 < Bm := lt_of_lt_of_le (Int.natAbs_pos.mpr hk1)
    (Finset.le_sup (f := fun k => (b k).natAbs) (Finset.mem_univ k1))
  obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => (b k).natAbs)
  have hbB : ∀ k, |b k| ≤ (Bm : ℤ) := fun k => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := fun k => (b k).natAbs) (Finset.mem_univ k)
  have hT0 : (0 : ℤ) ≤ C.T := by positivity
  have hBz : (0 : ℤ) < Bm := by exact_mod_cast hBpos
  set c : Fin C.q → ℤ := fun k => (2 * C.T * b k + Bm) / (2 * Bm) with hcdef
  have hc := fun k => round_facts hT0 hBz (hbB k)
  have hc0 : |c k0| = C.T := (hc k0).2.2 (by rw [Int.abs_eq_natAbs, ← hk0])
  obtain ⟨n, hn⟩ := C.net c (fun k => (hc k).1) ⟨k0, hc0⟩
  set fc : Fin s → ℤ := ∑ k, c k • C.y k with hfc
  have hRnn : ∀ k, (0 : ℚ) ≤ C.R k := fun k => le_trans
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (C.bound k).1
  have hPnn : (0 : ℚ) ≤ ∏ k, C.R k := Finset.prod_nonneg fun k _ => hRnn k
  -- a weight and a sign with a large value
  obtain ⟨σ, hσ, χ0, hχ0, hPM⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∃ χ ∈ wts (cφ ρ) u,
      ((∏ k, C.R k : ℚ) : ℝ) < ‖cpow χ (σ • fc)‖ ^ 2 := by
    rcases hn with hn | hn
    · obtain ⟨χ, hχ, h⟩ := weight_of_trace ρ u hPnn fc n hn
      exact ⟨1, Or.inl rfl, χ, hχ, by simpa using h⟩
    · obtain ⟨χ, hχ, h⟩ := weight_of_trace ρ u hPnn (-fc) n hn
      exact ⟨-1, Or.inr rfl, χ, hχ, by simpa using h⟩
  have hχne : ∀ i, χ0 i ≠ 0 := cpow_ne_zero_of_mem ρ u hχ0
  set M := ‖cpow χ0 (σ • fc)‖ with hM
  have hfc1 : (Bm : ℤ) • (σ • fc) = (σ * C.T : ℤ) • (∑ k, b k • C.y k) +
      ∑ k, (σ * ((Bm : ℤ) * c k - C.T * b k)) • C.y k := by
    rw [hfc, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1; ring
  have hcp : cpow χ0 ((Bm : ℤ) • (σ • fc)) =
      ∏ k, cpow χ0 (C.y k) ^ (σ * ((Bm : ℤ) * c k - C.T * b k)) := by
    rw [hfc1, cpow_add hχne, cpow_zsmul hχne, hf χ0 hχ0, _root_.one_zpow, one_mul,
      cpow_sum hχne]
    exact Finset.prod_congr rfl fun k _ => cpow_zsmul hχne _ _
  have hyne : ∀ k, cpow χ0 (C.y k) ≠ 0 := fun k =>
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hχne i)
  have hR1 : ∀ k, ‖cpow χ0 (C.y k)‖ ≤ (C.R k : ℝ) := fun k =>
    (eig_bound ρ u hχ0 (C.y k)).trans (by exact_mod_cast (C.bound k).1)
  have hR2 : ∀ k, ‖cpow χ0 (C.y k)‖⁻¹ ≤ (C.R k : ℝ) := fun k => by
    rw [← norm_inv, ← cpow_neg hχne]
    exact (eig_bound ρ u hχ0 (-C.y k)).trans (by exact_mod_cast (C.bound k).2)
  have hapos : ∀ k, 0 < ‖cpow χ0 (C.y k)‖ := fun k => norm_pos_iff.mpr (hyne k)
  have hR1' : ∀ k, (1 : ℝ) ≤ C.R k := fun k => by
    by_cases h : 1 ≤ ‖cpow χ0 (C.y k)‖
    · exact h.trans (hR1 k)
    · push_neg at h
      exact (one_le_inv₀ (hapos k)).mpr h.le |>.trans (hR2 k)
  have hσabs : ∀ x : ℤ, (σ * x).natAbs = x.natAbs := fun x => by
    rcases hσ with rfl | rfl <;> simp
  have hMB : M ^ Bm ≤ ∏ k, (C.R k : ℝ) ^ ((Bm : ℤ) * c k - C.T * b k).natAbs := by
    have : M ^ Bm = ‖cpow χ0 ((Bm : ℤ) • (σ • fc))‖ := by
      rw [cpow_zsmul hχne, norm_zpow, hM]; simp
    rw [this, hcp, norm_prod]
    exact Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => by
      rw [norm_zpow, ← hσabs]; exact zpow_le_of_bounds (hapos k) (hR1 k) (hR2 k) _
  have hsq2 : (M ^ 2) ^ Bm ≤ ((∏ k, C.R k : ℚ) : ℝ) ^ Bm := by
    calc (M ^ 2) ^ Bm = (M ^ Bm) ^ 2 := by ring
      _ ≤ (∏ k, (C.R k : ℝ) ^ ((Bm : ℤ) * c k - C.T * b k).natAbs) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hMB 2
      _ = ∏ k, (C.R k : ℝ) ^ (2 * ((Bm : ℤ) * c k - C.T * b k).natAbs) := by
        rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun k _ => by ring
      _ ≤ ∏ k, (C.R k : ℝ) ^ Bm := by
        refine Finset.prod_le_prod₀ (fun k _ => pow_nonneg (by exact_mod_cast hRnn k) _)
          fun k _ => pow_le_pow_right₀ (hR1' k) ?_
        have h2 := (hc k).2.1
        have : ((2 * ((Bm : ℤ) * c k - C.T * b k).natAbs : ℕ) : ℤ) ≤ (Bm : ℤ) := by
          push_cast; exact h2
        exact_mod_cast this
      _ = ((∏ k, C.R k : ℚ) : ℝ) ^ Bm := by push_cast; rw [Finset.prod_pow]
  have hle : M ^ 2 ≤ ((∏ k, C.R k : ℚ) : ℝ) :=
    le_of_pow_le_pow_left₀ hBpos.ne' (by exact_mod_cast hPnn) hsq2
  linarith

/-- For a finite family `u` of units of a commutative ring and a ring map `ρ` to square
rational matrices, a `Cert (mat ρ u)` ensures that only the zero exponent vector maps to
the identity matrix. -/
theorem sound (C : Cert (mat ρ u)) (e : Fin s → ℤ) (he : mat ρ u e = 1) : e = 0 := by
  obtain ⟨m, hm, a, b, hab⟩ := int_decomp C.z C.y C.span e
  have hme : mat ρ u ((m : ℤ) • e) = 1 := by
    rw [show (m : ℤ) • e = m • e by simp, mat_nsmul, he, one_pow]
  have hXnil : IsNilpotent (∑ j, (a j : ℚ) • C.L j) :=
    Commute.isNilpotent_sum (fun j _ => (C.nil j).smul _)
      (fun j k _ _ => ((C.comm j k).smul_left _).smul_right _)
  have hX := mat_sum_exp ρ u C.z C.L C.nil C.comm C.exp a
  have hf_eq : mat ρ u (∑ k, b k • C.y k) = IsNilpotent.exp (-∑ j, (a j : ℚ) • C.L j) := by
    have h1 : mat ρ u (∑ j, a j • C.z j) * mat ρ u (∑ k, b k • C.y k) = 1 := by
      rw [← mat_add, ← hab, hme]
    rw [hX] at h1
    calc mat ρ u (∑ k, b k • C.y k)
        = (IsNilpotent.exp (-∑ j, (a j : ℚ) • C.L j) * IsNilpotent.exp (∑ j, (a j : ℚ) • C.L j))
          * mat ρ u (∑ k, b k • C.y k) := by
          rw [IsNilpotent.exp_neg_mul_exp_self hXnil, one_mul]
      _ = IsNilpotent.exp (-∑ j, (a j : ℚ) • C.L j) := by rw [mul_assoc, h1, mul_one]
  have hfu : IsNilpotent (mat ρ u (∑ k, b k • C.y k) - 1) := by
    rw [hf_eq]; exact IsNilpotent.isNilpotent_exp_sub_one hXnil.neg
  have hb0 : b = 0 := by
    by_contra hb
    exact net_false ρ u C b hb (fun χ hχ => cpow_eq_one_of_unipotent ρ u hχ hfu)
  subst hb0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hab
  have hg1 : IsNilpotent.exp (∑ j, (a j : ℚ) • C.L j) = 1 := by rw [← hX, ← hab, hme]
  have hX0 := exp_eq_one hXnil hg1
  have ha0 : a = 0 := by
    have h := Fintype.linearIndependent_iff.mp C.indep (fun j => (a j : ℚ)) hX0
    funext j; exact_mod_cast h j
  subst ha0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hab
  funext i
  have := congrFun hab i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at this
  rcases this with h | h
  · omega
  · exact h

private theorem eigen_is_weight (x : B) (c : (Fin s → ℂ) → ℂ)
    (hc : ∀ χ ∈ wts (cφ ρ) u, IsScal (cφ ρ) u χ x (c χ)) {μ : ℂ} {v : Fin D → ℂ} (hv : v ≠ 0)
    (h : cφ ρ x v = μ • v) : ∃ χ ∈ wts (cφ ρ) u, μ = c χ := by
  classical
  have hP := aeval_prod_eq_zero (cφ ρ) u x c hc
  have hev : (cφ ρ x).HasEigenvector μ v :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr h, hv⟩
  have h1 := Module.End.aeval_apply_of_hasEigenvector
    (p := ∏ χ ∈ wts (cφ ρ) u, (Polynomial.X - Polynomial.C (c χ)) ^ D) hev
  rw [hP, LinearMap.zero_apply] at h1
  have h0 : (∏ χ ∈ wts (cφ ρ) u, (Polynomial.X - Polynomial.C (c χ)) ^ D).eval μ = 0 := by
    by_contra h'
    exact hv ((smul_eq_zero.mp h1.symm).resolve_left h')
  rw [Polynomial.eval_prod] at h0
  obtain ⟨χ, hχ, h2⟩ := Finset.prod_eq_zero_iff.mp h0
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h2
  exact ⟨χ, hχ, sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)⟩

private theorem eigen_cpow (e : Fin s → ℤ) {μ : ℂ} {v : Fin D → ℂ} (hv : v ≠ 0)
    (h : cφ ρ (wp u e : B) v = μ • v) : ∃ χ ∈ wts (cφ ρ) u, μ = cpow χ e :=
  eigen_is_weight ρ u _ (fun χ => cpow χ e)
    (fun χ hχ => isScal_wp (cφ ρ) u ((mem_wts (cφ ρ) u).mp hχ) e) hv h

private theorem root_charpoly_cpow (e : Fin s → ℤ) {μ : ℂ}
    (hμ : ((mat ρ u e).charpoly.map (algebraMap ℚ ℂ)).IsRoot μ) :
    ∃ χ ∈ wts (cφ ρ) u, μ = cpow χ e := by
  have h1 : μ ∈ spectrum ℂ ((mat ρ u e).map (algebraMap ℚ ℂ)) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]; exact hμ
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h1
  obtain ⟨v, hv⟩ := h1.exists_hasEigenvector
  exact eigen_cpow ρ u e hv.2 (hv.apply_eq_smul)

/-- An exponent with all weight values equal to one gives a unipotent matrix. -/
theorem unipotent_of_weights (e : Fin s → ℤ) (he : ∀ χ ∈ wts (cφ ρ) u, cpow χ e = 1) :
    IsNilpotent (mat ρ u e - 1) := by
  classical
  have hP := aeval_prod_eq_zero (cφ ρ) u (wp u e : B) (fun _ => 1)
    (fun χ hχ => he χ hχ ▸ isScal_wp (cφ ρ) u ((mem_wts (cφ ρ) u).mp hχ) e)
  rw [Finset.prod_const, ← pow_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    map_one] at hP
  refine ⟨D * (wts (cφ ρ) u).card, ?_⟩
  have h2 : (cφ ρ (wp u e : B) - 1) = cφ ρ ((wp u e : B) - 1) := by rw [map_sub, map_one]
  rw [h2, ← map_pow] at hP
  have h3 : ((((wp u e : B) - 1) ^ (D * (wts (cφ ρ) u).card) |> ρ).map (algebraMap ℚ ℂ)) = 0 := by
    have := congrArg (fun F => LinearMap.toMatrix' F) hP
    simpa [cφ] using this
  have h4 : ρ (((wp u e : B) - 1) ^ (D * (wts (cφ ρ) u).card)) = 0 := by
    have hinj : Function.Injective (fun M : Matrix (Fin D) (Fin D) ℚ => M.map (algebraMap ℚ ℂ)) :=
      Matrix.map_injective (algebraMap ℚ ℂ).injective
    exact hinj (by simpa using h3)
  rw [map_pow, map_sub, map_one] at h4
  exact h4

/-- The map from rational matrices to complex endomorphisms. -/
private noncomputable def toEnd : Matrix (Fin D) (Fin D) ℚ →+* Module.End ℂ (Fin D → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin D) (Fin D) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin D → ℂ)).toRingEquiv
    |>.toRingHom.comp (algebraMap ℚ ℂ).mapMatrix

private theorem cφ_eq (x : B) : cφ ρ x = toEnd (ρ x) := rfl

private theorem eig_root_charpoly (e : Fin s → ℤ) {μ : ℂ} {v : Fin D → ℂ} (hv : v ≠ 0)
    (h : cφ ρ (wp u e : B) v = μ • v) :
    Polynomial.aeval μ (mat ρ u e).charpoly = 0 := by
  have hev : (cφ ρ (wp u e : B)).HasEigenvector μ v :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr h, hv⟩
  have h1 : μ ∈ spectrum ℂ (Matrix.toLin' ((mat ρ u e).map (algebraMap ℚ ℂ))) :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mp (Module.End.hasEigenvalue_of_hasEigenvector hev)
  rw [Matrix.spectrum_toLin', Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map] at h1
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  exact h1

private theorem cpow_integral (hint' : ∀ e, IsIntegral ℤ (mat ρ u e)) {χ : Fin s → ℂ}
    (hχ : χ ∈ wts (cφ ρ) u) (e : Fin s → ℤ) : IsIntegral ℤ (cpow χ e) := by
  have hV := (mem_wts (cφ ρ) u).mp hχ
  obtain ⟨v, hv, hev⟩ := exists_eig (cφ ρ) u hV (isScal_wp (cφ ρ) u hV e)
  obtain ⟨p, hpm, hp⟩ := hint' e
  have hev' : (cφ ρ (wp u e : B)).HasEigenvector (cpow χ e) v :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hev, hv⟩
  have h1 : Polynomial.aeval (cφ ρ (wp u e : B)) p = 0 := by
    rw [cφ_eq]
    have := Polynomial.aeval_algHom_apply (toEnd (D := D)).toIntAlgHom (mat ρ u e) p
    simp only [RingHom.toIntAlgHom_apply] at this
    rw [mat] at this
    rw [this, ← mat, Polynomial.aeval_def, hp, map_zero]
  have h2 := Module.End.aeval_apply_of_hasEigenvector (p := p.map (algebraMap ℤ ℂ)) hev'
  rw [Polynomial.aeval_map_algebraMap, h1, LinearMap.zero_apply] at h2
  refine ⟨p, hpm, ?_⟩
  have h3 : (p.map (algebraMap ℤ ℂ)).eval (cpow χ e) = 0 := by
    by_contra h'
    exact hv ((smul_eq_zero.mp h2.symm).resolve_left h')
  rwa [Polynomial.eval_map] at h3

/-- Suppose every `mat ρ u e` is integral over `ℤ`. For fixed `R ≥ 0`, the weight values
for exponents at which all their norms are at most `R` lie in a single finite set. -/
theorem eig_in_finite (hint' : ∀ e, IsIntegral ℤ (mat ρ u e)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ X : Set ℂ, X.Finite ∧ ∀ e, (∀ χ ∈ wts (cφ ρ) u, ‖cpow χ e‖ ≤ R) →
      ∀ χ ∈ wts (cφ ρ) u, cpow χ e ∈ X := by
  classical
  set Bd : ℕ := ⌈(max 1 R) ^ D * 2 ^ D⌉₊ with hBd
  set U : Set ℤ := Set.Icc (-(Bd : ℤ)) Bd with hU
  refine ⟨⋃ (f : Polynomial ℤ) (_ : f.natDegree ≤ D ∧ ∀ i, f.coeff i ∈ U),
      ((f.map (algebraMap ℤ ℂ)).roots.toFinset : Set ℂ),
    Polynomial.bUnion_roots_finite _ D (Set.finite_Icc _ _), ?_⟩
  intro e he χ hχ
  set μ := cpow χ e with hμ
  have hint := cpow_integral ρ u hint' hχ e
  set q := minpoly ℤ μ with hq
  have hqm : q.Monic := minpoly.monic hint
  have hgauss : minpoly ℚ μ = q.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hV := (mem_wts (cφ ρ) u).mp hχ
  obtain ⟨v, hv, hev⟩ := exists_eig (cφ ρ) u hV (isScal_wp (cφ ρ) u hV e)
  have hroot := eig_root_charpoly ρ u e hv hev
  have hdvd : minpoly ℚ μ ∣ (mat ρ u e).charpoly := minpoly.dvd ℚ μ hroot
  have hcne : (mat ρ u e).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hdeg : q.natDegree ≤ D := by
    have h1 := Polynomial.natDegree_le_of_dvd hdvd hcne
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hgauss,
      hqm.natDegree_map] at h1
    exact h1
  -- every root of `q` is an eigenvalue, hence bounded
  have hroots : ∀ z ∈ (q.map (algebraMap ℤ ℂ)).roots, ‖z‖ ≤ R := by
    intro z hz
    have hz' : Polynomial.aeval z (mat ρ u e).charpoly = 0 := by
      obtain ⟨g, hg⟩ := hdvd
      have hq0 : (q.map (algebraMap ℤ ℂ)).IsRoot z :=
        (Polynomial.mem_roots (hqm.map _).ne_zero).mp hz
      rw [hg, map_mul]
      have : Polynomial.aeval z (minpoly ℚ μ) = 0 := by
        rw [hgauss, Polynomial.aeval_map_algebraMap, Polynomial.aeval_def,
          Polynomial.eval₂_eq_eval_map]
        exact hq0
      rw [this, zero_mul]
    have hz'' : ((mat ρ u e).charpoly.map (algebraMap ℚ ℂ)).IsRoot z := by
      rw [Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
      exact hz'
    obtain ⟨χ', hχ', rfl⟩ := root_charpoly_cpow ρ u e hz''
    exact he χ' hχ'
  have hsplit : (q.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have hcoeff : ∀ i, q.coeff i ∈ U := by
    intro i
    have h1 := Polynomial.coeff_le_of_roots_le i hqm hsplit hroots
    rw [Polynomial.coeff_map] at h1
    have h2 : ((q.coeff i : ℤ) : ℂ) = (algebraMap ℤ ℂ) (q.coeff i) := rfl
    have hR1 : R ^ (q.natDegree - i) * (q.natDegree.choose i) ≤ (max 1 R) ^ D * 2 ^ D := by
      have hm : (1 : ℝ) ≤ max 1 R := le_max_left _ _
      have e1 : R ^ (q.natDegree - i) ≤ (max 1 R) ^ D :=
        (pow_le_pow_left₀ hR (le_max_right _ _) _).trans
          (pow_le_pow_right₀ hm (by omega))
      have e2 : ((q.natDegree.choose i : ℕ) : ℝ) ≤ 2 ^ D := by
        have := Nat.choose_le_two_pow q.natDegree i
        have h' : 2 ^ q.natDegree ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hdeg
        exact_mod_cast this.trans h'
      exact mul_le_mul e1 e2 (Nat.cast_nonneg _) (by positivity)
    have h3 : |(q.coeff i : ℝ)| ≤ Bd := by
      have : ‖(algebraMap ℤ ℂ) (q.coeff i)‖ = |(q.coeff i : ℝ)| := by
        simp
      rw [← this]
      exact h1.trans (hR1.trans (Nat.le_ceil _))
    rw [hU, Set.mem_Icc]
    have h4 : |q.coeff i| ≤ (Bd : ℤ) := by exact_mod_cast h3
    exact abs_le.mp h4
  simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
  refine ⟨q, ⟨hdeg, hcoeff⟩, ?_⟩
  rw [Polynomial.mem_roots (hqm.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map,
    ← Polynomial.aeval_def]
  exact minpoly.aeval ℤ μ

/-- Weight values with nonzero coordinates are nonzero. -/
theorem cpow_ne_zero' {χ : Fin s → ℂ} (hχ : ∀ i, χ i ≠ 0) (e : Fin s → ℤ) : cpow χ e ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hχ i)

/-- If every `mat ρ u e` is integral over `ℤ`, an exponent with all weight values of norm
one has a positive integer multiple with all weight values equal to one. -/
theorem periodic_of_norm_one (hint' : ∀ e, IsIntegral ℤ (mat ρ u e)) {e : Fin s → ℤ}
    (he : ∀ χ ∈ wts (cφ ρ) u, ‖cpow χ e‖ = 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ χ ∈ wts (cφ ρ) u, cpow χ ((N : ℤ) • e) = 1 := by
  classical
  obtain ⟨X, hX, hmem⟩ := eig_in_finite ρ u hint' (R := 1) zero_le_one
  let F : ℕ → (wts (cφ ρ) u → ℂ) := fun k χ => cpow χ.1 ((k : ℤ) • e)
  have hF : Set.MapsTo F Set.univ (Set.pi Set.univ fun _ => X) := by
    intro k _ χ _
    refine hmem _ (fun χ' hχ' => ?_) χ.1 χ.2
    rw [cpow_zsmul (cpow_ne_zero_of_mem ρ u hχ'), norm_zpow, he χ' hχ', _root_.one_zpow]
  obtain ⟨k1, -, k2, -, hne, heq⟩ :=
    Set.infinite_univ.exists_ne_map_eq_of_mapsTo hF (Set.Finite.pi fun _ => hX)
  have key : ∀ a b : ℕ, a < b → F a = F b →
      ∃ N : ℕ, 0 < N ∧ ∀ χ ∈ wts (cφ ρ) u, cpow χ ((N : ℤ) • e) = 1 := by
    intro a b hab hF'
    refine ⟨b - a, by omega, fun χ hχ => ?_⟩
    have hχne := cpow_ne_zero_of_mem ρ u hχ
    have h1 := congrFun hF' ⟨χ, hχ⟩
    simp only [F] at h1
    have h2 : ((b - a : ℕ) : ℤ) • e = (b : ℤ) • e + -((a : ℤ) • e) := by
      rw [Nat.cast_sub hab.le, sub_smul, sub_eq_add_neg]
    rw [h2, cpow_add hχne, cpow_neg hχne, ← h1, mul_inv_cancel₀ (cpow_ne_zero' hχne _)]
  rcases lt_or_gt_of_ne hne with h | h
  · exact key k1 k2 h heq
  · exact key k2 k1 h heq.symm

end Matrices

end MathlibExt.GroupTheory.MetabelianConjugacy.Internal.UnitIndependence
