/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import MathlibExt.Analysis.Convex.MixedLagrangeDuality

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Affine.Isometry
import MathlibExt.Analysis.Convex.LinearProgrammingDuality

public section

/-!
# Slater's condition for convex programs with affine equalities

`MathlibExt.Analysis.Convex.LagrangeDuality.mixedDualValue_eq_and_attained_of_slater`
establishes equality of the mixed dual and primal values and dual attainment for a finite
optimal value. The refined Slater point lies in the relative interior of the common convex
domain, satisfies the affine constraints, and strictly satisfies the other inequalities.
The proof obtains multipliers for the strict constraints by inequality-only Slater duality,
then uses epigraph separation and the Farkas alternative for the affine constraints.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
§5.2.3, equations (5.25)–(5.27), <https://web.stanford.edu/~boyd/cvxbook/>.
-/

namespace MathlibExt.Analysis.Convex.LagrangeDuality

open Set
open scoped BigOperators

/-- The Farkas alternative for a finite family of linear forms. -/
private theorem exists_nonneg_sum_of_linear_forms {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (g : ι → E →ₗ[ℝ] ℝ) (q : E →ₗ[ℝ] ℝ)
    (h : ∀ v, (∀ i, 0 ≤ g i v) → 0 ≤ q v) :
    ∃ μ : ι → ℝ, 0 ≤ μ ∧ ∀ v, q v = ∑ i, μ i * g i v := by
  classical
  let e := Fintype.equivFin ι
  let B := Module.finBasis ℝ E
  let M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Fintype.card ι)) ℝ :=
    fun j i ↦ g (e.symm i) (B j)
  obtain ⟨w, hw, hwM⟩ := (M.exists_nonneg_mulVec_eq_iff (fun j ↦ q (B j))).2 (by
    intro z hz
    let v := ∑ j, z j • B j
    have hv : ∀ i, 0 ≤ g i v := by
      intro i
      have hi := hz (e i)
      change 0 ≤ ∑ j, g (e.symm (e i)) (B j) * z j at hi
      simpa only [v, Equiv.symm_apply_apply, map_sum, map_smul, smul_eq_mul, mul_comm] using hi
    simpa [v, dotProduct, map_sum, smul_eq_mul, mul_comm] using h v hv)
  refine ⟨fun i ↦ w (e i), fun i ↦ hw (e i), fun v ↦ ?_⟩
  have hb (j : Fin (Module.finrank ℝ E)) : q (B j) = ∑ i, w (e i) * g i (B j) := by
    calc
      q (B j) = ∑ k, w k * g (e.symm k) (B j) := by
        simpa [Matrix.mulVec, dotProduct, M, mul_comm] using (congrFun hwM j).symm
      _ = ∑ i, w (e i) * g i (B j) :=
        (Fintype.sum_equiv e _ _ fun i ↦ by simp).symm
  calc
    q v = ∑ j, B.repr v j * q (B j) := by
      simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg q (B.sum_repr v)).symm
    _ = ∑ j, ∑ i, w (e i) * (B.repr v j * g i (B j)) := by
      simp only [hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i, w (e i) * g i v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (g i) (B.sum_repr v)

/-- A bound on a feasible polyhedron is certified by nonnegative multipliers. -/
private theorem affine_bound_certificate {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (g : ι → E →ᵃ[ℝ] ℝ) (ℓ : E →ₗ[ℝ] ℝ) (B : ℝ)
    (hzero : ∀ i, g i 0 ≤ 0) (hB : ∀ x, (∀ i, g i x ≤ 0) → ℓ x ≤ B) :
    ∃ μ : ι → ℝ, 0 ≤ μ ∧ ∀ x, ℓ x ≤ B + ∑ i, μ i * g i x := by
  classical
  let T := LinearMap.fst ℝ ℝ E
  let X := LinearMap.snd ℝ ℝ E
  let G : Option ι → (ℝ × E) →ₗ[ℝ] ℝ
    | none => T
    | some i => (-g i 0) • T - (g i).linear.comp X
  have hg (i : ι) (x : E) : g i x = (g i).linear x + g i 0 := by
    simpa using (g i).map_vadd (0 : E) x
  have hG (i : ι) (t : ℝ) (x : E) :
      G (some i) (t, x) = -(g i 0) * t - (g i).linear x := rfl
  let Q : (ℝ × E) →ₗ[ℝ] ℝ := B • T - ℓ.comp X
  have hpositive (t : ℝ) (x : E) (ht : 0 < t)
      (hx : ∀ i, 0 ≤ G (some i) (t, x)) : 0 ≤ B * t - ℓ x := by
    have hfeas (i : ι) : g i (t⁻¹ • x) ≤ 0 := by
      rw [hg i (t⁻¹ • x), map_smul, smul_eq_mul, inv_mul_eq_div]
      have hi := hx i
      rw [hG] at hi
      have hd := (div_le_iff₀ ht).2 (sub_nonneg.mp hi)
      linarith only [hd]
    have h := hB (t⁻¹ • x) hfeas
    rw [map_smul, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ ht] at h
    linarith
  obtain ⟨w, hw, hrep⟩ := exists_nonneg_sum_of_linear_forms G Q (by
    rintro ⟨t, x⟩ h
    change 0 ≤ B * t - ℓ x
    have ht : 0 ≤ t := h none
    rcases ht.eq_or_lt with h0 | ht
    · subst t
      by_contra! hn
      have hl : 0 < ℓ x := by linarith
      let s := ℓ x / (|B| + 1)
      have hs : 0 < s := div_pos hl (by positivity)
      have hsl : s * (|B| + 1) = ℓ x := div_mul_cancel₀ _ (by positivity)
      have hz := hpositive s x hs fun i ↦ by
        have hi := h (some i)
        rw [hG, mul_zero, zero_sub] at hi
        rw [hG]
        exact sub_nonneg.mpr
          ((neg_nonneg.mp hi).trans (mul_nonneg (neg_nonneg.mpr (hzero i)) hs.le))
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) hs.le]
    · exact hpositive t x ht (fun i ↦ h (some i)))
  refine ⟨fun i ↦ w (some i), fun i ↦ hw (some i), fun x ↦ ?_⟩
  have h := hrep (1, x)
  change B * 1 - ℓ x = _ at h
  rw [Fintype.sum_option] at h
  have hs (i : ι) : G (some i) (1, x) = -g i x := by rw [hG, hg i x]; ring
  have hn : G none (1, x) = 1 := rfl
  simp only [hn, mul_one, hs, mul_neg, Finset.sum_neg_distrib] at h
  change B - ℓ x = w none + _ at h
  change ℓ x ≤ B + ∑ i, w (some i) * g i x
  have hw₀ : 0 ≤ w none := hw none
  linarith only [h, hw₀]

/-- Separating the epigraph from points below the feasible bound yields a linear correction. -/
private theorem exists_linear_epigraph_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D P : Set E} {H : E → ℝ} {r : ℝ}
    (hH : ConvexOn ℝ D H) (hP : Convex ℝ P) (hD : (0 : E) ∈ interior D) (h0 : (0 : E) ∈ P)
    (hr : ∀ x ∈ D, x ∈ P → r ≤ H x) :
    ∃ (ℓ : E →ₗ[ℝ] ℝ) (B : ℝ), (∀ y ∈ P, ℓ y ≤ B) ∧
      ∀ x ∈ D, r + B ≤ H x + ℓ x := by
  let S : Set (E × ℝ) := {z | z.1 ∈ D ∧ H z.1 ≤ z.2}
  let U : Set (E × ℝ) := P ×ˢ Iio r
  have hS : Convex ℝ S := hH.convex_epigraph
  have ht : (0, H 0 + 1) ∈ interior S := by
    let V : Set (E × ℝ) := {z | z.1 ∈ interior D ∧ H z.1 < z.2}
    have hc : ContinuousOn (fun z : E × ℝ ↦ H z.1) (Prod.fst ⁻¹' interior D) :=
      hH.continuousOn_interior.comp continuous_fst.continuousOn (fun _ hz ↦ hz)
    have hV : IsOpen V :=
      (hc.prodMk continuous_snd.continuousOn).isOpen_inter_preimage
        (isOpen_interior.preimage continuous_fst) isOpen_lt_prod
    have hsub : V ⊆ S := fun _ hz ↦ ⟨interior_subset hz.1, hz.2.le⟩
    exact interior_maximal hsub hV ⟨hD, lt_add_one _⟩
  have hd : Disjoint S U := disjoint_left.2 (by
    rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨hp, htr⟩
    exact (not_lt_of_ge ((hr x hx hp).trans ht)) htr)
  obtain ⟨φ, u, hu, hv⟩ :=
    geometric_hahn_banach_open hS.interior isOpen_interior (hP.prod (convex_Iio r))
      (hd.mono_left interior_subset)
  have hu' : ∀ z ∈ S, φ z ≤ u := by
    intro z hz
    apply closure_minimal (fun w hw ↦ (hu w hw).le) (isClosed_Iic.preimage φ.continuous)
    rw [hS.closure_interior_eq_closure_of_nonempty_interior ⟨_, ht⟩]
    exact subset_closure hz
  let c : ℝ := -φ (0, 1)
  have hφ (x : E) (t : ℝ) : φ (x, t) = φ (x, 0) - t * c := by
    have he : ((x, t) : E × ℝ) = (x, 0) + t • (0, 1) := by simp
    rw [he, map_add, map_smul]
    simp [c]
  have hc : 0 < c := by
    have h₁ := hu _ ht
    have h₂ := hv (0, r - 1) (by exact ⟨h0, sub_lt_self _ zero_lt_one⟩)
    rw [hφ] at h₁ h₂
    have h := hr 0 (interior_subset hD) h0
    by_contra! hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) hc]
  let ℓ : E →ₗ[ℝ] ℝ := (-c⁻¹) • (φ.toLinearMap.comp (LinearMap.inl ℝ E ℝ))
  have hℓ (x : E) : ℓ x * c = -φ (x, 0) := by
    change (-c⁻¹ * φ (x, 0)) * c = _
    field_simp
  refine ⟨ℓ, -u / c - r, ?_, ?_⟩
  · intro y hy
    have hy' : u ≤ φ (y, r) := by
      have hclosed : IsClosed {t : ℝ | u ≤ φ (y, t)} :=
        isClosed_Ici.preimage (φ.continuous.comp (continuous_const.prodMk continuous_id))
      have hsub : Iio r ⊆ {t : ℝ | u ≤ φ (y, t)} := fun t ht ↦ hv (y, t) ⟨hy, ht⟩
      exact closure_minimal hsub hclosed (by simp [closure_Iio])
    rw [hφ] at hy'
    refine le_of_mul_le_mul_right ?_ hc
    rw [hℓ, sub_mul, div_mul_cancel₀ _ hc.ne']
    linarith
  · intro x hx
    have hx' := hu' (x, H x) ⟨hx, le_rfl⟩
    rw [hφ] at hx'
    refine le_of_mul_le_mul_right ?_ hc
    rw [add_mul, add_mul, sub_mul, div_mul_cancel₀ _ hc.ne', hℓ]
    linarith

/-- **Strong duality under the refined Slater condition.** Let `D` be a convex subset of `ℝⁿ`,
and let the objective `f₀` and every inequality function `f i` be convex on `D`. Suppose a point
in the relative interior of `D` satisfies `Ax = b`, satisfies the designated affine inequalities
weakly, and satisfies every other inequality strictly. The mixed dual and primal optimal values
are equal. Unless the dual value is `-∞`, the dual optimum is attained by a nonnegative inequality
multiplier and a free equality multiplier. Taking `affine = ∅` gives the usual strict Slater
condition. -/
public theorem mixedDualValue_eq_and_attained_of_slater {n m p : ℕ}
    {D : Set (Fin n → ℝ)} {f₀ : (Fin n → ℝ) → ℝ} {f : Fin m → (Fin n → ℝ) → ℝ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ)) (b : Fin p → ℝ) (affine : Set (Fin m))
    (hf₀ : ConvexOn ℝ D f₀) (hf : ∀ i, ConvexOn ℝ D (f i))
    (haff : ∀ i ∈ affine, ∃ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ, Set.EqOn (f i) g D)
    (hslater : ∃ x ∈ intrinsicInterior ℝ D, A x = b ∧
      (∀ i ∈ affine, f i x ≤ 0) ∧ (∀ i ∉ affine, f i x < 0)) :
    let a := fun x ↦ A x - b
    let d := mixedDualValue D f₀ f a
    d = primalValue {x ∈ D | a x = 0} f₀ f ∧
      (⊥ < d → ∃ (μ : Fin m → ℝ) (ν : Fin p → ℝ), 0 ≤ μ ∧ mixedDualFunction D f₀ f a μ ν = d)
    := by
  classical
  dsimp only
  let a := fun x ↦ A x - b
  let d := mixedDualValue D f₀ f a
  let v := primalValue {x ∈ D | a x = 0} f₀ f
  change d = v ∧ (⊥ < d → ∃ μ ν, 0 ≤ μ ∧ mixedDualFunction D f₀ f a μ ν = d)
  have hweak : d ≤ v := mixedDualValue_le_primalValue D f₀ f a
  by_cases hvbot : v = ⊥
  · have hd : d = ⊥ := le_bot_iff.mp (hvbot ▸ hweak)
    exact ⟨hd.trans hvbot.symm, fun h ↦ (h.ne (hd.symm)).elim⟩
  obtain ⟨x₀, hx₀, heq, hle, hlt⟩ := hslater
  have hx₀D : x₀ ∈ D := intrinsicInterior_subset hx₀
  have hx₀f (i : Fin m) : f i x₀ ≤ 0 := by
    by_cases hi : i ∈ affine
    · exact hle i hi
    · exact (hlt i hi).le
  have hvtop : v ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) <|
    iInf₂_le x₀ ⟨⟨hx₀D, sub_eq_zero.mpr heq⟩, hx₀f⟩
  let r := v.toReal
  have hr : (r : EReal) = v := EReal.coe_toReal hvtop hvbot
  have hlower (x : Fin n → ℝ) (hx : x ∈ D) (hax : a x = 0) (hfx : ∀ i, f i x ≤ 0) :
      r ≤ f₀ x := EReal.coe_le_coe_iff.mp (hr ▸ (iInf₂_le x ⟨⟨hx, hax⟩, hfx⟩))
  -- Translate the affine span so the Slater point becomes the origin.
  let S := affineSpan ℝ D
  obtain ⟨xS, hxS, rfl⟩ := mem_intrinsicInterior.mp hx₀
  let : Nonempty S := ⟨xS⟩
  let e : S.direction ≃ᵃⁱ[ℝ] S := AffineIsometryEquiv.vaddConst ℝ xS
  let F : S.direction →ᵃ[ℝ] (Fin n → ℝ) := S.subtype.comp e.toAffineEquiv.toAffineMap
  have he₀ : e 0 = xS := by simp [e]
  have hF₀ : F 0 = xS := congrArg Subtype.val he₀
  let D' : Set S.direction := F ⁻¹' D
  have hD' : (0 : S.direction) ∈ interior D' := by
    change (0 : S.direction) ∈ interior (e.toHomeomorph ⁻¹' (Subtype.val ⁻¹' D))
    rw [← e.toHomeomorph.preimage_interior]
    change e 0 ∈ interior (Subtype.val ⁻¹' D)
    rwa [he₀]
  have hsurj (x : Fin n → ℝ) (hx : x ∈ D) : ∃ y ∈ D', F y = x := by
    let z : S := ⟨x, subset_affineSpan ℝ D hx⟩
    have hy : F (e.symm z) = x := congrArg Subtype.val (e.apply_symm_apply z)
    exact ⟨e.symm z, by rwa [mem_preimage, hy], hy⟩
  let I := {i : Fin m // i ∈ affine}
  let J := {i : Fin m // i ∉ affine}
  let g (i : I) := (haff i i.2).choose
  have hg (i : I) (x : Fin n → ℝ) (hx : x ∈ D) : f i x = g i x :=
    (haff i i.2).choose_spec hx
  let a' : (Fin n → ℝ) →ᵃ[ℝ] (Fin p → ℝ) := A.toAffineMap - AffineMap.const ℝ _ b
  let G : I ⊕ (Fin p ⊕ Fin p) → S.direction →ᵃ[ℝ] ℝ :=
    Sum.elim (fun i ↦ (g i).comp F)
      (Sum.elim (fun j ↦ ((AffineMap.proj j).comp a').comp F)
        (fun j ↦ -((AffineMap.proj j).comp a').comp F))
  let P : Set S.direction := {y | ∀ i, G i y ≤ 0}
  have hP (y : S.direction) : y ∈ P ↔ (∀ i : I, g i (F y) ≤ 0) ∧ a (F y) = 0 := by
    constructor
    · intro hy
      refine ⟨fun i ↦ hy (.inl i), funext fun j ↦ ?_⟩
      exact le_antisymm (hy (.inr (.inl j))) (neg_nonpos.mp (hy (.inr (.inr j))))
    · rintro ⟨hg, ha⟩ (i | (j | j))
      · exact hg i
      · change a (F y) j ≤ 0
        simp [ha]
      · change -a (F y) j ≤ 0
        simp [ha]
  have hPconv : Convex ℝ P := by
    have h : P = ⋂ i, G i ⁻¹' Iic (0 : ℝ) := by ext y; simp [P]
    rw [h]
    exact convex_iInter fun i ↦ (convex_Iic _).affine_preimage (G i)
  have hzero : (0 : S.direction) ∈ P :=
    (hP 0).2 ⟨fun i ↦ by rw [hF₀, ← hg i _ hx₀D]; exact hle i i.2,
      by rw [hF₀]; exact sub_eq_zero.mpr heq⟩
  let f' : J → S.direction → ℝ := fun i y ↦ f i (F y)
  have hf₀' := hf₀.comp_affineMap F
  have hf' (i : J) : ConvexOn ℝ D' (f' i) := (hf i).comp_affineMap F
  have hconv : Convex ℝ (D' ∩ P) := hf₀'.1.inter hPconv
  obtain ⟨η, hη, hL⟩ := exists_multiplier_of_slater
    (hf₀'.subset inter_subset_left hconv) (fun i ↦ (hf' i).subset inter_subset_left hconv)
    ⟨0, ⟨interior_subset hD', hzero⟩, fun i ↦ by simpa [f', hF₀] using hlt i i.2⟩ r (by
      intro y hy hfy
      have ⟨hyA, hyE⟩ := (hP y).mp hy.2
      refine hlower (F y) hy.1 hyE fun i ↦ ?_
      by_cases hi : i ∈ affine
      · rw [hg ⟨i, hi⟩ _ hy.1]
        exact hyA ⟨i, hi⟩
      · exact hfy ⟨i, hi⟩)
  let H := fun y ↦ lagrangian (f₀ ∘ F) f' y η
  have hH : ConvexOn ℝ D' H := convexOn_lagrangian hf₀' hf' hη
  obtain ⟨ℓ, B, hB, hHB⟩ :=
    exists_linear_epigraph_bound hH hPconv hD' hzero (fun y hy hpy ↦ hL y ⟨hy, hpy⟩)
  obtain ⟨w, hw, hcert⟩ := affine_bound_certificate G ℓ B hzero
    (fun y hy ↦ hB y hy)
  let μ : Fin m → ℝ := fun i ↦ if hi : i ∈ affine then w (.inl ⟨i, hi⟩) else η ⟨i, hi⟩
  let ν : Fin p → ℝ := fun j ↦ w (.inr (.inl j)) - w (.inr (.inr j))
  have hμ : 0 ≤ μ := fun i ↦ by
    by_cases hi : i ∈ affine
    · simpa [μ, hi] using hw (.inl ⟨i, hi⟩)
    · simpa [μ, hi] using hη ⟨i, hi⟩
  have hdual : v ≤ mixedDualFunction D f₀ f a μ ν := by
    rw [← hr]
    refine le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_
    obtain ⟨y, hy, rfl⟩ := hsurj x hx
    have hsum : H y + ∑ i, w i * G i y =
        lagrangian (fun x ↦ f₀ x + ∑ j, ν j * a x j) f (F y) μ := by
      have ha (i : I) : G (.inl i) y = f i (F y) := (hg i _ hy).symm
      have hp (j : Fin p) : G (.inr (.inl j)) y = a (F y) j := rfl
      have hn (j : Fin p) : G (.inr (.inr j)) y = -a (F y) j := rfl
      unfold H lagrangian
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ affine)
        (fun i ↦ μ i * f i (F y))]
      have hμI (i : I) : μ i = w (.inl i) := dite_eq_left i.2
      have hμJ (i : J) : μ i = η i := dite_eq_right i.2
      simp only [Fintype.sum_sum_type, ha, hp, hn, hμI, hμJ, f', Function.comp_apply,
        ν, sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
      abel
    have h := hHB y hy
    have hc := hcert y
    rw [← hsum]
    linarith
  have hdle : mixedDualFunction D f₀ f a μ ν ≤ d :=
    le_iSup₂_of_le μ hμ (le_iSup (fun ν ↦ mixedDualFunction D f₀ f a μ ν) ν)
  exact ⟨le_antisymm hweak (hdual.trans hdle),
    fun _ ↦ ⟨μ, ν, hμ, le_antisymm hdle (hweak.trans hdual)⟩⟩

end MathlibExt.Analysis.Convex.LagrangeDuality
