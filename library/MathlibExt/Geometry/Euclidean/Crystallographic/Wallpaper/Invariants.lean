/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Classes

/-!
# Affine invariants separating the seventeen integral wallpaper groups

This file attaches to a group `Γ` of affine maps of the plane a few properties that are
invariant under conjugation by an affine automorphism, and evaluates them on the integral models
`MathlibExt.Geometry.Wallpaper.WallpaperType.intModel`. Together they separate the 17 models:

* `HasLinear Q`: some element has a linear part satisfying `Q`. Taking for `Q` the point
  reflection `IsNegId`, a map of order `4`, a map of order `3`, or a linear reflection `IsRefl`
  separates the point groups up to the arithmetic class (`d1p`/`d1c`, `d2p`/`d2c` and `d3a`/`d3b`
  remain).
* `HasTrueRefl`: some element with reflection linear part is an involution (a true reflection).
* `HasGlideOnlyRefl`: some reflection linear part is realized by no involution of `Γ`.
* `HasPrimitiveRefl`: for some reflection linear part `A`, every translation `v` has
  `v + A v ∈ 2 Λ`, where `Λ` is the translation lattice.
* `HasProperCoinvariantSubgroup`: all `A v - v` lie in a subgroup that misses some translation.

Each property is shown to be invariant (`IsConjInvariant`), and is evaluated on the models by
explicit computations with their matrices. The properties, their invariance and their values are
private to this file.

The main result is `MathlibExt.Geometry.Wallpaper.WallpaperType.eq_of_affConj_intModel`: two
integral models that are conjugate by an affine automorphism have the same wallpaper type.
-/

@[expose] public section

noncomputable section

open MathlibExt.Geometry.CrystallographicShared

namespace MathlibExt.Geometry.Wallpaper

/-! ### Conjugation -/

/-- The linear part of a conjugate. -/
private theorem linear_conj (φ g : AffineGroup 2) :
    (φ * g * φ⁻¹).linear = φ.linear * g.linear * φ.linear⁻¹ := by
  change AffineEquiv.linearHom (φ * g * φ⁻¹) = _
  rw [map_mul, map_mul, map_inv]
  rfl

/-- The linear part of a conjugate, with the inverse on the left. -/
private theorem linear_conj' (φ g : AffineGroup 2) :
    (φ⁻¹ * g * φ).linear = φ.linear⁻¹ * g.linear * φ.linear := by
  change AffineEquiv.linearHom (φ⁻¹ * g * φ) = _
  rw [map_mul, map_mul, map_inv]
  rfl

/-- A translation lies in a conjugate group when the translation by the preimage of its vector
lies in the group. -/
private theorem constVAdd_mem_conjBy {φ : AffineGroup 2} {Γ : Subgroup (AffineGroup 2)} {v : E 2} :
    AffineEquiv.constVAdd ℝ (E 2) v ∈ conjBy φ Γ ↔
      AffineEquiv.constVAdd ℝ (E 2) (φ.linear.symm v) ∈ Γ := by
  rw [mem_conjBy, AffineEquiv.inv_mul_constVAdd_mul]

/-- A conjugate of an element lies in the conjugate group. -/
private theorem conj_mem_conjBy {φ g : AffineGroup 2} {Γ : Subgroup (AffineGroup 2)} (hg : g ∈ Γ) :
    φ * g * φ⁻¹ ∈ conjBy φ Γ := by
  rw [mem_conjBy]
  convert hg using 1
  group

/-! ### Linear predicates -/

/-- `L` is the point reflection `x ↦ -x`. -/
private def IsNegId (L : E 2 ≃ₗ[ℝ] E 2) : Prop :=
  ∀ x, L x = -x

/-- `L` is a linear reflection: an involution other than `1` and `-1`. -/
private def IsRefl (L : E 2 ≃ₗ[ℝ] E 2) : Prop :=
  L ^ 2 = 1 ∧ L ≠ 1 ∧ ¬IsNegId L

/-- A conjugate of `-1` is `-1`. -/
private theorem IsNegId.conj {L : E 2 ≃ₗ[ℝ] E 2} (h : IsNegId L) (M : E 2 ≃ₗ[ℝ] E 2) :
    IsNegId (M * L * M⁻¹) := by
  intro x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h, map_neg, LinearEquiv.coe_inv,
    LinearEquiv.apply_symm_apply]

/-- Being `-1` is invariant under conjugation. -/
private theorem isNegId_conj_iff (M L : E 2 ≃ₗ[ℝ] E 2) : IsNegId (M * L * M⁻¹) ↔ IsNegId L := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj M⟩
  have := h.conj M⁻¹
  rwa [show M⁻¹ * (M * L * M⁻¹) * M⁻¹⁻¹ = L by group] at this

/-- Being a linear reflection is invariant under conjugation. -/
private theorem isRefl_conj_iff (M L : E 2 ≃ₗ[ℝ] E 2) : IsRefl (M * L * M⁻¹) ↔ IsRefl L := by
  rw [IsRefl, IsRefl, conj_pow, conj_eq_one_iff, Ne, Ne, conj_eq_one_iff, isNegId_conj_iff]

/-- `intLinear A = 1` exactly when `A = 1`. -/
private theorem intLinear_eq_one_iff (A : GL (Fin 2) ℤ) :
    intLinear A = 1 ↔ (A : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  rw [← intLinearHom_apply, map_eq_one_iff _ intLinearHom_injective, Units.val_eq_one]

/-- `intLinear A ^ k = 1` exactly when `A ^ k = 1`. -/
private theorem intLinear_pow_eq_one_iff (A : GL (Fin 2) ℤ) (k : ℕ) :
    intLinear A ^ k = 1 ↔ (A : Matrix (Fin 2) (Fin 2) ℤ) ^ k = 1 := by
  rw [← intLinearHom_apply, ← map_pow, map_eq_one_iff _ intLinearHom_injective,
    ← Units.val_pow_eq_pow_val, Units.val_eq_one]

/-- `intLinear A` is `-1` exactly when `A = -1`. -/
private theorem isNegId_intLinear_iff (A : GL (Fin 2) ℤ) :
    IsNegId (intLinear A) ↔ (A : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
  constructor
  · intro h
    ext i j
    have := congrArg (· i) (h (EuclideanSpace.single j 1))
    simp only [intLinear_single, PiLp.neg_apply, PiLp.single_apply] at this
    rw [Matrix.neg_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte] at this ⊢ <;> exact_mod_cast this
  · intro hA x
    ext i
    rw [intLinear_apply, hA]
    fin_cases i <;> simp [Matrix.one_apply]

/-- `intLinear A` is a linear reflection exactly when `A` is an involution other than `±1`. -/
private theorem isRefl_intLinear_iff (A : GL (Fin 2) ℤ) :
    IsRefl (intLinear A) ↔ (A : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = 1 ∧
      (A : Matrix (Fin 2) (Fin 2) ℤ) ≠ 1 ∧ (A : Matrix (Fin 2) (Fin 2) ℤ) ≠ -1 := by
  rw [IsRefl, intLinear_pow_eq_one_iff, Ne, intLinear_eq_one_iff, isNegId_intLinear_iff]

/-! ### The invariants -/

/-- A property of groups of affine maps preserved by conjugation by affine automorphisms. -/
private def IsConjInvariant (I : Subgroup (AffineGroup 2) → Prop) : Prop :=
  ∀ φ Γ, I Γ → I (conjBy φ Γ)

/-- A conjugation-invariant property holds for one of two affinely conjugate groups exactly when
it holds for the other. -/
private theorem IsConjInvariant.iff {I : Subgroup (AffineGroup 2) → Prop} (hI : IsConjInvariant I)
    {Γ₁ Γ₂ : Subgroup (AffineGroup 2)} (h : AffConj Γ₁ Γ₂) : I Γ₁ ↔ I Γ₂ := by
  obtain ⟨φ, rfl⟩ := h
  refine ⟨hI φ Γ₁, fun h₂ ↦ ?_⟩
  have := hI φ⁻¹ _ h₂
  rwa [← conjBy_mul, inv_mul_cancel, conjBy_one] at this

/-- Some element has a linear part satisfying `Q`. -/
private def HasLinear (Q : (E 2 ≃ₗ[ℝ] E 2) → Prop) (Γ : Subgroup (AffineGroup 2)) : Prop :=
  ∃ g ∈ Γ, Q g.linear

/-- `HasLinear Q` is invariant under conjugation when `Q` is invariant under conjugation of
linear maps. -/
private theorem isConjInvariant_hasLinear {Q : (E 2 ≃ₗ[ℝ] E 2) → Prop}
    (hQ : ∀ M L, Q L → Q (M * L * M⁻¹)) : IsConjInvariant (HasLinear Q) := by
  rintro φ Γ ⟨g, hg, hQg⟩
  exact ⟨φ * g * φ⁻¹, conj_mem_conjBy hg, by rw [linear_conj]; exact hQ _ _ hQg⟩

/-- The linear predicates used to separate the point groups. -/
private def linPred : Fin 4 → (E 2 ≃ₗ[ℝ] E 2) → Prop
  | 0 => IsNegId
  | 1 => fun L ↦ L ^ 4 = 1 ∧ L ^ 2 ≠ 1
  | 2 => fun L ↦ L ^ 3 = 1 ∧ L ≠ 1
  | 3 => IsRefl

/-- The matrix counterparts of `linPred`. -/
private def matPred : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ → Prop
  | 0 => fun M ↦ M = -1
  | 1 => fun M ↦ M ^ 4 = 1 ∧ M ^ 2 ≠ 1
  | 2 => fun M ↦ M ^ 3 = 1 ∧ M ≠ 1
  | 3 => fun M ↦ M ^ 2 = 1 ∧ M ≠ 1 ∧ M ≠ -1

/-- The matrix predicates are decidable. -/
private instance : ∀ k, DecidablePred (matPred k)
  | 0 => fun M ↦ inferInstanceAs (Decidable (M = -1))
  | 1 => fun M ↦ inferInstanceAs (Decidable (M ^ 4 = 1 ∧ M ^ 2 ≠ 1))
  | 2 => fun M ↦ inferInstanceAs (Decidable (M ^ 3 = 1 ∧ M ≠ 1))
  | 3 => fun M ↦ inferInstanceAs (Decidable (M ^ 2 = 1 ∧ M ≠ 1 ∧ M ≠ -1))

/-- The predicates `linPred k` are invariant under conjugation. -/
private theorem linPred_conj :
    ∀ (k : Fin 4) (M L : E 2 ≃ₗ[ℝ] E 2), linPred k L → linPred k (M * L * M⁻¹)
  | 0, M, _, h => IsNegId.conj h M
  | 1, M, L, h => ⟨(by rw [conj_pow, h.1, mul_one, mul_inv_cancel]),
      (by rw [Ne, conj_pow, conj_eq_one_iff]; exact h.2)⟩
  | 2, M, L, h => ⟨(by rw [conj_pow, h.1, mul_one, mul_inv_cancel]),
      (by rw [Ne, conj_eq_one_iff]; exact h.2)⟩
  | 3, M, L, h => (isRefl_conj_iff M L).2 h

/-- `linPred k` holds for `intLinear A` exactly when `matPred k` holds for `A`. -/
private theorem linPred_intLinear : ∀ (k : Fin 4) (A : GL (Fin 2) ℤ),
    linPred k (intLinear A) ↔ matPred k A
  | 0, A => isNegId_intLinear_iff A
  | 1, A => and_congr (intLinear_pow_eq_one_iff A 4) (not_congr (intLinear_pow_eq_one_iff A 2))
  | 2, A => and_congr (intLinear_pow_eq_one_iff A 3) (not_congr (intLinear_eq_one_iff A))
  | 3, A => isRefl_intLinear_iff A

/-- Some element with reflection linear part is an involution. -/
private def HasTrueRefl (Γ : Subgroup (AffineGroup 2)) : Prop :=
  ∃ g ∈ Γ, IsRefl g.linear ∧ g * g = 1

/-- Some reflection linear part is realized by no involution of `Γ`. -/
private def HasGlideOnlyRefl (Γ : Subgroup (AffineGroup 2)) : Prop :=
  ∃ g ∈ Γ, IsRefl g.linear ∧ ∀ h ∈ Γ, h.linear = g.linear → h * h ≠ 1

/-- For some reflection linear part `A`, `v + A v ∈ 2 Λ` for every translation `v ∈ Λ`. -/
private def HasPrimitiveRefl (Γ : Subgroup (AffineGroup 2)) : Prop :=
  ∃ g ∈ Γ, IsRefl g.linear ∧ ∀ v, AffineEquiv.constVAdd ℝ (E 2) v ∈ Γ →
    ∃ u, AffineEquiv.constVAdd ℝ (E 2) u ∈ Γ ∧ v + g.linear v = u + u

/-- All vectors `A v - v` (`A` a linear part, `v` a translation) lie in a subgroup that misses
some translation. -/
private def HasProperCoinvariantSubgroup (Γ : Subgroup (AffineGroup 2)) : Prop :=
  ∃ K : AddSubgroup (E 2), (∀ g ∈ Γ, ∀ v, AffineEquiv.constVAdd ℝ (E 2) v ∈ Γ →
    g.linear v - v ∈ K) ∧ ∃ v, AffineEquiv.constVAdd ℝ (E 2) v ∈ Γ ∧ v ∉ K

/-- `HasTrueRefl` is invariant under affine conjugation. -/
private theorem isConjInvariant_hasTrueRefl : IsConjInvariant HasTrueRefl := by
  rintro φ Γ ⟨g, hg, hr, hgg⟩
  refine ⟨φ * g * φ⁻¹, conj_mem_conjBy hg, by rw [linear_conj, isRefl_conj_iff]; exact hr, ?_⟩
  rw [show φ * g * φ⁻¹ * (φ * g * φ⁻¹) = φ * (g * g) * φ⁻¹ by group, hgg, mul_one,
    mul_inv_cancel]

/-- `HasGlideOnlyRefl` is invariant under affine conjugation. -/
private theorem isConjInvariant_hasGlideOnlyRefl : IsConjInvariant HasGlideOnlyRefl := by
  rintro φ Γ ⟨g, hg, hr, hall⟩
  refine ⟨φ * g * φ⁻¹, conj_mem_conjBy hg, by rw [linear_conj, isRefl_conj_iff]; exact hr,
    fun h hh hlin hsq ↦ ?_⟩
  rw [mem_conjBy] at hh
  refine hall _ hh ?_ ?_
  · rw [linear_conj', hlin, linear_conj]
    group
  · rw [show φ⁻¹ * h * φ * (φ⁻¹ * h * φ) = φ⁻¹ * (h * h) * φ by group, hsq, mul_one,
      inv_mul_cancel]

/-- `HasPrimitiveRefl` is invariant under affine conjugation. -/
private theorem isConjInvariant_hasPrimitiveRefl : IsConjInvariant HasPrimitiveRefl := by
  rintro φ Γ ⟨g, hg, hr, hall⟩
  refine ⟨φ * g * φ⁻¹, conj_mem_conjBy hg, by rw [linear_conj, isRefl_conj_iff]; exact hr,
    fun v hv ↦ ?_⟩
  rw [constVAdd_mem_conjBy] at hv
  obtain ⟨u, hu, huv⟩ := hall _ hv
  refine ⟨φ.linear u, by rwa [constVAdd_mem_conjBy, LinearEquiv.symm_apply_apply], ?_⟩
  rw [linear_conj, mul_apply_eq_comp, mul_apply_eq_comp, LinearEquiv.coe_inv, ← map_add,
    ← huv, map_add, LinearEquiv.apply_symm_apply]

/-- `HasProperCoinvariantSubgroup` is invariant under affine conjugation. -/
private theorem isConjInvariant_hasProperCoinvariantSubgroup :
    IsConjInvariant HasProperCoinvariantSubgroup := by
  rintro φ Γ ⟨K, hK, v, hv, hvK⟩
  refine ⟨K.comap (φ.linear.symm : E 2 →ₗ[ℝ] E 2).toAddMonoidHom, fun g hg u hu ↦ ?_,
    φ.linear v, ?_, ?_⟩
  · rw [mem_conjBy] at hg
    rw [constVAdd_mem_conjBy] at hu
    have := hK _ hg _ hu
    rw [linear_conj', mul_apply_eq_comp, mul_apply_eq_comp, LinearEquiv.apply_symm_apply,
      LinearEquiv.coe_inv, ← map_sub] at this
    exact AddSubgroup.mem_comap.2 this
  · rwa [constVAdd_mem_conjBy, LinearEquiv.symm_apply_apply]
  · rw [AddSubgroup.mem_comap]
    simpa using hvK

/-! ### Elements of the integral models -/

namespace WallpaperType

/-- The doubled translation part of the cocycle of `w` at a matrix: `w.glide` in determinant
`-1` and `(0, 0)` otherwise. -/
private def glideAt (w : WallpaperType) (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ × ℤ :=
  if M 0 0 * M 1 1 - M 0 1 * M 1 0 = -1 then w.glide else (0, 0)

/-- The cocycle of `w` in terms of `glideAt`. -/
private theorem cocycle_eq (w : WallpaperType) (A : GL (Fin 2) ℤ) :
    w.cocycle A = halfVec (w.glideAt A).1 (w.glideAt A).2 := by
  rw [cocycle, glideCocycle, glideAt, Matrix.det_fin_two]
  split_ifs
  · rfl
  · exact halfVec_zero.symm

/-- An integer involution is invertible. -/
private theorem exists_gl_of_sq_eq_one {M : Matrix (Fin 2) (Fin 2) ℤ} (h : M ^ 2 = 1) :
    ∃ A : GL (Fin 2) ℤ, (A : Matrix (Fin 2) (Fin 2) ℤ) = M := by
  rw [sq] at h
  exact ⟨⟨M, M, h, h⟩, rfl⟩

/-- The elements of an integral model with a given matrix of its point group. -/
private theorem affOfInt_halfVec_mem (w : WallpaperType) {A : GL (Fin 2) ℤ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) ∈ w.pointGroupClass.elements) (i j : ℤ) :
    affOfInt A (halfVec ((w.glideAt A).1 + 2 * i) ((w.glideAt A).2 + 2 * j)) ∈ w.intModel :=
  affOfInt_mem_cocycleGroup.2 ⟨hA, by
    rw [cocycle_eq, halfVec_sub]
    exact halfVec_mem_intLattice ⟨i, by ring⟩ ⟨j, by ring⟩⟩

/-- Every element of an integral model has the form of `affOfInt_halfVec_mem`. -/
private theorem exists_of_mem_intModel {w : WallpaperType} {g : AffineGroup 2}
    (hg : g ∈ w.intModel) :
    ∃ A : GL (Fin 2) ℤ, (A : Matrix (Fin 2) (Fin 2) ℤ) ∈ w.pointGroupClass.elements ∧
      ∃ i j : ℤ,
        g = affOfInt A (halfVec ((w.glideAt A).1 + 2 * i) ((w.glideAt A).2 + 2 * j)) := by
  obtain ⟨A, hA, n, hn, rfl⟩ := mem_cocycleGroup.1 hg
  obtain ⟨i, j, rfl⟩ := eq_halfVec_of_mem hn
  refine ⟨A, hA, i, j, ?_⟩
  rw [cocycle_eq, halfVec_add]

/-- When an integral affine map with half-integer translation part is an involution. -/
private theorem affOfInt_mul_self_eq_one {A : GL (Fin 2) ℤ} {p q : ℤ} :
    affOfInt A (halfVec p q) * affOfInt A (halfVec p q) = 1 ↔ A * A = 1 ∧
      (p + ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p +
          (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q) = 0 ∧
        q + ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p +
          (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q) = 0) := by
  rw [affOfInt_mul, intLinear_halfVec, halfVec_add, ← affOfInt_one_zero]
  constructor
  · intro h
    obtain ⟨hA, hv⟩ := affOfInt_injective h
    exact ⟨hA, halfVec_eq_zero_iff.1 hv⟩
  · rintro ⟨hA, hv⟩
    rw [hA, halfVec_eq_zero_iff.2 hv]

/-- The translations of an integral model are exactly `ℤ²`. -/
private theorem constVAdd_mem_intModel_iff (w : WallpaperType) (v : E 2) :
    AffineEquiv.constVAdd ℝ (E 2) v ∈ w.intModel ↔ v ∈ intLattice :=
  w.isIntegralGroup_intModel.constVAdd_mem_iff v

/-! ### Values of the invariants -/

/-- `HasLinear (linPred k)` on an integral model, read off its matrices. -/
private theorem hasLinear_intModel_iff (w : WallpaperType) (k : Fin 4) :
    HasLinear (linPred k) w.intModel ↔ ∃ M ∈ w.pointGroupClass.elements, matPred k M := by
  constructor
  · rintro ⟨g, hg, hQ⟩
    obtain ⟨A, hA, n, -, rfl⟩ := mem_cocycleGroup.1 hg
    rw [linear_affOfInt, linPred_intLinear] at hQ
    exact ⟨A, hA, hQ⟩
  · rintro ⟨M, hM, hQ⟩
    obtain ⟨N, hN, hMN⟩ := w.pointGroupClass.exists_mul_eq_one M hM
    obtain ⟨N', -, hNN'⟩ := w.pointGroupClass.exists_mul_eq_one N hN
    have hN' : N' = M := by
      calc N' = M * N * N' := by rw [hMN, one_mul]
        _ = M := by rw [mul_assoc, hNN', mul_one]
    subst hN'
    let A : GL (Fin 2) ℤ := ⟨N', N, hMN, hNN'⟩
    refine ⟨affOfInt A (halfVec ((w.glideAt A).1 + 2 * 0) ((w.glideAt A).2 + 2 * 0)),
      affOfInt_halfVec_mem w hM 0 0, ?_⟩
    rw [linear_affOfInt, linPred_intLinear]
    exact hQ

/-- The point-group signature of a class: which of the four linear predicates it realizes. -/
private def _root_.MathlibExt.Geometry.Wallpaper.PointGroupClass.sig (c : PointGroupClass) :
    Bool × Bool × Bool × Bool :=
  (decide (∃ M ∈ c.elements, matPred 0 M), decide (∃ M ∈ c.elements, matPred 1 M),
    decide (∃ M ∈ c.elements, matPred 2 M), decide (∃ M ∈ c.elements, matPred 3 M))

/-- Affinely conjugate integral models have the same point-group signature. -/
private theorem sig_eq_of_affConj {w w' : WallpaperType} (h : AffConj w.intModel w'.intModel) :
    w.pointGroupClass.sig = w'.pointGroupClass.sig := by
  have H : ∀ k, (∃ M ∈ w.pointGroupClass.elements, matPred k M) ↔
      ∃ M ∈ w'.pointGroupClass.elements, matPred k M := fun k ↦ by
    rw [← hasLinear_intModel_iff, ← hasLinear_intModel_iff]
    exact (isConjInvariant_hasLinear (linPred_conj k)).iff h
  simp only [PointGroupClass.sig, Prod.mk.injEq, decide_eq_decide]
  exact ⟨H 0, H 1, H 2, H 3⟩

/-- A criterion for `HasTrueRefl` on an integral model. -/
private theorem hasTrueRefl_of (w : WallpaperType) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : M ∈ w.pointGroupClass.elements) (h2 : M ^ 2 = 1) (h1 : M ≠ 1) (hn : M ≠ -1) (i j : ℤ)
    (h : ((w.glideAt M).1 + 2 * i) + (M 0 0 * ((w.glideAt M).1 + 2 * i) +
        M 0 1 * ((w.glideAt M).2 + 2 * j)) = 0 ∧
      ((w.glideAt M).2 + 2 * j) + (M 1 0 * ((w.glideAt M).1 + 2 * i) +
        M 1 1 * ((w.glideAt M).2 + 2 * j)) = 0) :
    HasTrueRefl w.intModel := by
  obtain ⟨A, rfl⟩ := exists_gl_of_sq_eq_one h2
  refine ⟨_, affOfInt_halfVec_mem w hM i j, ?_, ?_⟩
  · rw [linear_affOfInt, isRefl_intLinear_iff]
    exact ⟨h2, h1, hn⟩
  · rw [affOfInt_mul_self_eq_one]
    exact ⟨Units.ext (by rw [Units.val_mul, Units.val_one, ← sq]; exact h2), h⟩

/-- A criterion for the failure of `HasTrueRefl` on an integral model. -/
private theorem not_hasTrueRefl_of (w : WallpaperType) (L : List (Matrix (Fin 2) (Fin 2) ℤ))
    (hL : ∀ M ∈ w.pointGroupClass.elements, M ^ 2 = 1 → M ≠ 1 → M ≠ -1 → M ∈ L)
    (h : ∀ M ∈ L, ∀ i j : ℤ, ¬(((w.glideAt M).1 + 2 * i) + (M 0 0 * ((w.glideAt M).1 + 2 * i) +
        M 0 1 * ((w.glideAt M).2 + 2 * j)) = 0 ∧
      ((w.glideAt M).2 + 2 * j) + (M 1 0 * ((w.glideAt M).1 + 2 * i) +
        M 1 1 * ((w.glideAt M).2 + 2 * j)) = 0)) :
    ¬HasTrueRefl w.intModel := by
  rintro ⟨g, hg, hr, hsq⟩
  obtain ⟨A, hA, i, j, rfl⟩ := exists_of_mem_intModel hg
  rw [linear_affOfInt, isRefl_intLinear_iff] at hr
  rw [affOfInt_mul_self_eq_one] at hsq
  exact h _ (hL _ hA hr.1 hr.2.1 hr.2.2) i j hsq.2

/-- A criterion for `HasGlideOnlyRefl` on an integral model. -/
private theorem hasGlideOnlyRefl_of (w : WallpaperType) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : M ∈ w.pointGroupClass.elements) (h2 : M ^ 2 = 1) (h1 : M ≠ 1) (hn : M ≠ -1)
    (h : ∀ i j : ℤ, ¬(((w.glideAt M).1 + 2 * i) + (M 0 0 * ((w.glideAt M).1 + 2 * i) +
        M 0 1 * ((w.glideAt M).2 + 2 * j)) = 0 ∧
      ((w.glideAt M).2 + 2 * j) + (M 1 0 * ((w.glideAt M).1 + 2 * i) +
        M 1 1 * ((w.glideAt M).2 + 2 * j)) = 0)) :
    HasGlideOnlyRefl w.intModel := by
  obtain ⟨A, rfl⟩ := exists_gl_of_sq_eq_one h2
  refine ⟨_, affOfInt_halfVec_mem w hM 0 0, ?_, fun g hg hlin hsq ↦ ?_⟩
  · rw [linear_affOfInt, isRefl_intLinear_iff]
    exact ⟨h2, h1, hn⟩
  · obtain ⟨B, -, i, j, rfl⟩ := exists_of_mem_intModel hg
    rw [linear_affOfInt, linear_affOfInt] at hlin
    obtain rfl : B = A := intLinearHom_injective hlin
    rw [affOfInt_mul_self_eq_one] at hsq
    exact h i j hsq.2

/-- A split integral model has no glide-only reflection. -/
private theorem not_hasGlideOnlyRefl_of (w : WallpaperType) (hw : w.glide = (0, 0)) :
    ¬HasGlideOnlyRefl w.intModel := by
  rintro ⟨g, hg, hr, hall⟩
  obtain ⟨A, hA, n, -, rfl⟩ := mem_cocycleGroup.1 hg
  rw [linear_affOfInt, isRefl_intLinear_iff] at hr
  have hAA : A * A = 1 := Units.ext (by rw [Units.val_mul, Units.val_one, ← sq]; exact hr.1)
  refine hall (affOfInt A 0) (affOfInt_mem_cocycleGroup.2 ⟨hA, ?_⟩)
    (by rw [linear_affOfInt, linear_affOfInt]) ?_
  · have : w.glideAt A = (0, 0) := by
      unfold glideAt
      split_ifs <;> simp [hw]
    rw [cocycle_eq, this, halfVec_zero, sub_zero]
    exact zero_mem _
  · rw [affOfInt_mul, hAA, map_zero, add_zero, affOfInt_one_zero]

/-- A criterion for `HasPrimitiveRefl` on an integral model. -/
private theorem hasPrimitiveRefl_of (w : WallpaperType) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : M ∈ w.pointGroupClass.elements) (h2 : M ^ 2 = 1) (h1 : M ≠ 1) (hn : M ≠ -1)
    (he : Even (1 + M 0 0) ∧ Even (M 0 1) ∧ Even (M 1 0) ∧ Even (1 + M 1 1)) :
    HasPrimitiveRefl w.intModel := by
  obtain ⟨A, rfl⟩ := exists_gl_of_sq_eq_one h2
  refine ⟨_, affOfInt_halfVec_mem w hM 0 0, ?_, fun v hv ↦ ?_⟩
  · rw [linear_affOfInt, isRefl_intLinear_iff]
    exact ⟨h2, h1, hn⟩
  · rw [constVAdd_mem_intModel_iff] at hv
    obtain ⟨a, b, rfl⟩ := eq_halfVec_of_mem hv
    obtain ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, ⟨r₃, hr₃⟩, ⟨r₄, hr₄⟩⟩ := he
    refine ⟨halfVec (2 * (r₁ * a + r₂ * b)) (2 * (r₃ * a + r₄ * b)), ?_, ?_⟩
    · rw [constVAdd_mem_intModel_iff]
      exact halfVec_mem_intLattice (even_two_mul _) (even_two_mul _)
    · rw [linear_affOfInt, intLinear_halfVec, halfVec_add, halfVec_add, halfVec_inj]
      constructor
      · linear_combination (2 * a) * hr₁ + (2 * b) * hr₂
      · linear_combination (2 * a) * hr₃ + (2 * b) * hr₄

/-- A criterion for the failure of `HasPrimitiveRefl` on an integral model. -/
private theorem not_hasPrimitiveRefl_of (w : WallpaperType)
    (h : ∀ M ∈ w.pointGroupClass.elements, M ^ 2 = 1 → M ≠ 1 → M ≠ -1 →
      ¬(Even (1 + M 0 0) ∧ Even (M 1 0))) :
    ¬HasPrimitiveRefl w.intModel := by
  rintro ⟨g, hg, hr, hall⟩
  obtain ⟨A, hA, n, -, rfl⟩ := mem_cocycleGroup.1 hg
  rw [linear_affOfInt, isRefl_intLinear_iff] at hr
  obtain ⟨u, hu, huv⟩ := hall (halfVec 2 0) (by
    rw [constVAdd_mem_intModel_iff]
    exact halfVec_mem_intLattice even_two ⟨0, rfl⟩)
  rw [constVAdd_mem_intModel_iff] at hu
  obtain ⟨a, b, rfl⟩ := eq_halfVec_of_mem hu
  rw [linear_affOfInt, intLinear_halfVec, halfVec_add, halfVec_add, halfVec_inj] at huv
  exact h _ hA hr.1 hr.2.1 hr.2.2 ⟨⟨a, by omega⟩, ⟨b, by omega⟩⟩

/-- The integer vectors `(a, b)` with `3 ∣ a + b`. -/
private def triLattice : AddSubgroup (E 2) where
  carrier := {v | v ∈ intLattice ∧ ∃ k : ℤ, v 0 + v 1 = 3 * k}
  add_mem' := by
    rintro v w ⟨hv, k, hk⟩ ⟨hw, l, hl⟩
    refine ⟨add_mem hv hw, k + l, ?_⟩
    simp only [PiLp.add_apply]
    push_cast
    linarith
  zero_mem' := ⟨zero_mem _, 0, by simp⟩
  neg_mem' := by
    rintro v ⟨hv, k, hk⟩
    refine ⟨neg_mem hv, -k, ?_⟩
    simp only [PiLp.neg_apply]
    push_cast
    linarith

/-- `(x, y)` lies in `triLattice` when `3 ∣ x + y`. -/
private theorem halfVec_two_mul_mem_triLattice {x y : ℤ} (h : 3 ∣ x + y) :
    halfVec (2 * x) (2 * y) ∈ triLattice := by
  obtain ⟨k, hk⟩ := h
  refine ⟨halfVec_mem_intLattice (even_two_mul _) (even_two_mul _), k, ?_⟩
  rw [halfVec_apply_zero, halfVec_apply_one]
  have : ((x + y : ℤ) : ℝ) = ((3 * k : ℤ) : ℝ) := by rw [hk]
  push_cast at this ⊢
  linarith

/-- A criterion for `HasProperCoinvariantSubgroup` on an integral model. -/
private theorem hasProperCoinvariantSubgroup_of (w : WallpaperType)
    (h : ∀ M ∈ w.pointGroupClass.elements, 3 ∣ M 0 0 + M 1 0 - 1 ∧ 3 ∣ M 0 1 + M 1 1 - 1) :
    HasProperCoinvariantSubgroup w.intModel := by
  refine ⟨triLattice, fun g hg v hv ↦ ?_, halfVec 2 0, ?_, ?_⟩
  · obtain ⟨A, hA, n, -, rfl⟩ := mem_cocycleGroup.1 hg
    rw [constVAdd_mem_intModel_iff] at hv
    obtain ⟨a, b, rfl⟩ := eq_halfVec_of_mem hv
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := h _ hA
    rw [linear_affOfInt, intLinear_halfVec, halfVec_sub]
    have e : halfVec ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (2 * a) +
        (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (2 * b) - 2 * a)
        ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * (2 * a) +
        (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * (2 * b) - 2 * b) =
        halfVec (2 * ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * a +
          (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * b - a))
        (2 * ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * a +
          (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * b - b)) := by
      rw [halfVec_inj]
      constructor <;> ring
    rw [e]
    exact halfVec_two_mul_mem_triLattice ⟨k * a + l * b, by linear_combination a * hk + b * hl⟩
  · rw [constVAdd_mem_intModel_iff]
    exact halfVec_mem_intLattice even_two ⟨0, rfl⟩
  · rintro ⟨-, k, hk⟩
    rw [halfVec_apply_zero, halfVec_apply_one] at hk
    have : ((1 : ℤ) : ℝ) = ((3 * k : ℤ) : ℝ) := by push_cast at hk ⊢; linarith
    have h1 : (1 : ℤ) = 3 * k := by exact_mod_cast this
    omega

/-- An integral model containing `[[0, -1], [-1, 0]]` and `[[0, -1], [1, -1]]` has no proper
coinvariant subgroup. -/
private theorem not_hasProperCoinvariantSubgroup_of (w : WallpaperType) {A B : GL (Fin 2) ℤ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; -1, 0])
    (hB : (B : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, -1])
    (hAm : (A : Matrix (Fin 2) (Fin 2) ℤ) ∈ w.pointGroupClass.elements)
    (hBm : (B : Matrix (Fin 2) (Fin 2) ℤ) ∈ w.pointGroupClass.elements) :
    ¬HasProperCoinvariantSubgroup w.intModel := by
  rintro ⟨K, hK, v, hv, hvK⟩
  have mem : ∀ C : GL (Fin 2) ℤ, (C : Matrix (Fin 2) (Fin 2) ℤ) ∈ w.pointGroupClass.elements →
      ∀ a b : ℤ, intLinear C (halfVec (2 * a) (2 * b)) - halfVec (2 * a) (2 * b) ∈ K := by
    intro C hC a b
    have := hK _ (affOfInt_halfVec_mem w hC 0 0) (halfVec (2 * a) (2 * b)) (by
      rw [constVAdd_mem_intModel_iff]
      exact halfVec_mem_intLattice (even_two_mul _) (even_two_mul _))
    rwa [linear_affOfInt] at this
  have e2 : halfVec 0 2 ∈ K := by
    have := sub_mem (mem A hAm 1 0) (mem B hBm 0 1)
    convert this using 1
    rw [intLinear_halfVec, intLinear_halfVec, hA, hB, halfVec_sub, halfVec_sub, halfVec_sub,
      halfVec_inj]
    norm_num
  have e1' : halfVec (-2) 0 ∈ K := by
    have := add_mem (mem A hAm 1 0) e2
    convert this using 1
    rw [intLinear_halfVec, hA, halfVec_sub, halfVec_add, halfVec_inj]
    norm_num
  have e1 : halfVec 2 0 ∈ K := by
    have := neg_mem e1'
    rwa [show -halfVec (-2) 0 = halfVec 2 0 by
      rw [neg_eq_iff_add_eq_zero, halfVec_add, halfVec_eq_zero_iff]
      norm_num] at this
  rw [constVAdd_mem_intModel_iff] at hv
  obtain ⟨a, b, rfl⟩ := eq_halfVec_of_mem hv
  refine hvK ?_
  have : halfVec (2 * a) (2 * b) = a • halfVec 2 0 + b • halfVec 0 2 := by
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul, halfVec_apply_zero,
        halfVec_apply_one] <;> push_cast <;> ring
  rw [this]
  exact add_mem (zsmul_mem e1 a) (zsmul_mem e2 b)

end WallpaperType

/-! ### Separating the seventeen models -/

open WallpaperType in
/-- **Distinct wallpaper types have integral models that are not affinely conjugate.** Let
$R_3 = \begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$,
$R_4 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$,
$R_6 = \begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix}$,
$D = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ and
$S = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, and write $\langle X, Y \rangle$ for the
subgroup of $\mathrm{GL}_2(\mathbb{Z})$ generated by $X$ and $Y$. Each of the 17 wallpaper types $w$
has a point group $P_w \subseteq \mathrm{GL}_2(\mathbb{Z})$: $\{1\}$ for p1, $\{\pm 1\}$ for p2,
$\{1, D\}$ for pm and pg, $\{1, S\}$ for cm, $\{\pm 1, \pm D\}$ for pmm, pmg and pgg,
$\{\pm 1, \pm S\}$ for cmm, $\langle R_4 \rangle$ for p4, $\langle R_4, D \rangle$ for p4m and p4g,
$\langle R_3 \rangle$ for p3, $\langle R_3, -S \rangle$ for p3m1, $\langle R_3, S \rangle$ for p31m,
$\langle R_6 \rangle$ for p6 and $\langle R_6, S \rangle$ for p6m. It also has a glide pair
$(a, b)$: $(1, 0)$ for pg and pmg, $(1, 1)$ for pgg and p4g, and $(0, 0)$ otherwise. The integral
model of $w$ is the group of the affine maps $x \mapsto A x + t_w(A) + n$ of $\mathbb{R}^2$ with
$A \in P_w$ and $n \in \mathbb{Z}^2$, where $t_w(A) = (a/2, b/2)$ if $\det A = -1$ and $t_w(A) = 0$
otherwise. Call two groups $\Gamma_1$ and $\Gamma_2$ of invertible affine maps of $\mathbb{R}^2$
affinely conjugate if $\varphi \Gamma_1 \varphi^{-1} = \Gamma_2$ for some invertible affine map
$\varphi$ of $\mathbb{R}^2$. If the integral models of two wallpaper types $w$ and $w'$ are affinely
conjugate, then $w = w'$. -/
theorem WallpaperType.eq_of_affConj_intModel {w w' : WallpaperType}
    (h : AffConj w.intModel w'.intModel) : w = w' := by
  have hs := sig_eq_of_affConj h
  have h5 := isConjInvariant_hasTrueRefl.iff h
  have h6 := isConjInvariant_hasGlideOnlyRefl.iff h
  have h7 := isConjInvariant_hasPrimitiveRefl.iff h
  have h8 := isConjInvariant_hasProperCoinvariantSubgroup.iff h
  have t5pm := hasTrueRefl_of pm !![1, 0; 0, -1] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) 0 0 (by decide +kernel)
  have t5cm := hasTrueRefl_of cm !![0, 1; 1, 0] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) 0 0 (by decide +kernel)
  have t5pmm := hasTrueRefl_of pmm !![1, 0; 0, -1] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) 0 0 (by decide +kernel)
  have t5cmm := hasTrueRefl_of cmm !![0, 1; 1, 0] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) 0 0 (by decide +kernel)
  have t5pmg := hasTrueRefl_of pmg !![-1, 0; 0, 1] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) 0 0 (by decide +kernel)
  have f5pg := not_hasTrueRefl_of pg [!![1, 0; 0, -1]] (by decide +kernel) (by
    intro M hM i j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    subst hM
    norm_num [glideAt, glide]
    omega)
  have f5pgg := not_hasTrueRefl_of pgg [!![1, 0; 0, -1], !![-1, 0; 0, 1]] (by decide +kernel) (by
    intro M hM i j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl <;> norm_num [glideAt, glide] <;> omega)
  have t6pmg := hasGlideOnlyRefl_of pmg !![1, 0; 0, -1] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by intro i j; norm_num [glideAt, glide]; omega)
  have t6p4g := hasGlideOnlyRefl_of p4g !![1, 0; 0, -1] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by intro i j; norm_num [glideAt, glide]; omega)
  have f6pmm := not_hasGlideOnlyRefl_of pmm rfl
  have f6cmm := not_hasGlideOnlyRefl_of cmm rfl
  have f6p4m := not_hasGlideOnlyRefl_of p4m rfl
  have t7pm := hasPrimitiveRefl_of pm !![1, 0; 0, -1] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t7pmm := hasPrimitiveRefl_of pmm !![1, 0; 0, -1] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have f7cm := not_hasPrimitiveRefl_of cm (by decide +kernel)
  have f7cmm := not_hasPrimitiveRefl_of cmm (by decide +kernel)
  have t8 := hasProperCoinvariantSubgroup_of p31m (by decide +kernel)
  obtain ⟨A, hA⟩ := exists_gl_of_sq_eq_one (M := !![0, -1; -1, 0]) (by decide +kernel)
  have hB : ∃ B : GL (Fin 2) ℤ, (B : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, -1] :=
    ⟨⟨!![0, -1; 1, -1], !![-1, 1; -1, 0], by decide +kernel, by decide +kernel⟩, rfl⟩
  obtain ⟨B, hB⟩ := hB
  have f8 := not_hasProperCoinvariantSubgroup_of p3m1 hA hB (by rw [hA]; decide +kernel)
    (by rw [hB]; decide +kernel)
  cases w <;> cases w' <;>
    first
    | rfl
    | exact absurd hs (by decide +kernel)
    | exact absurd (h5.1 ‹_›) ‹_›
    | exact absurd (h5.2 ‹_›) ‹_›
    | exact absurd (h6.1 ‹_›) ‹_›
    | exact absurd (h6.2 ‹_›) ‹_›
    | exact absurd (h7.1 ‹_›) ‹_›
    | exact absurd (h7.2 ‹_›) ‹_›
    | exact absurd (h8.1 ‹_›) ‹_›
    | exact absurd (h8.2 ‹_›) ‹_›

end MathlibExt.Geometry.Wallpaper
