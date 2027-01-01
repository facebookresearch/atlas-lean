/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Data.Pi.Interval
public import MathlibExt.CategoryTheory.DerivedQuiverStability

/-!
# Slicing bounded complexes of quiver representations

Take a quotient of the top cohomology of least phase, breaking ties by largest imaginary
charge. Its fibre has strictly larger remaining phases. Repeating this step constructs
the triangle tower backwards. The proof treats arbitrary positive imaginary vertex charges:
the support constant comes from their minimum imaginary part, and the uniform phase window
from the positive lower bound on heart phases given by the least vertex phase. For the
empty quiver both bounds hold without choosing a vertex.

Background reference from the statement: Bridgeland, *Stability conditions on triangulated
categories*, arXiv:math/0212237, Propositions 2.4 and 5.3 and Example 5.5 (not read; unverified).
-/

noncomputable section

namespace MathlibExt.CategoryTheory.DerivedQuiverStability

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
open DerivedCategory.HomologySequence
open scoped ZeroObject

attribute [local instance] HasDerivedCategory.standard

variable {k V : Type} [Field k] [Quiver V]

-- The determinant is additive in both variables, unlike the phase.
private def det (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

private lemma arg_bounds {z : ℂ} (hz : 0 < z.im) : 0 < z.arg ∧ z.arg < Real.pi :=
  ⟨(Complex.arg_nonneg_iff.mpr hz.le).lt_of_ne (fun h ↦
    hz.ne' (Complex.arg_eq_zero_iff.mp h.symm).2), Complex.arg_lt_pi_iff.mpr (.inr hz.ne')⟩

private lemma phase_le {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    z.arg / Real.pi ≤ w.arg / Real.pi ↔ 0 ≤ det z w := by
  have zn : z ≠ 0 := fun h ↦ hz.ne' (congrArg Complex.im h)
  have wn : w ≠ 0 := fun h ↦ hw.ne' (congrArg Complex.im h)
  have e : (w / z).arg = w.arg - z.arg := by
    rw [← Complex.arg_coe_angle_toReal_eq_arg, Complex.arg_div_coe_angle wn zn,
      ← Real.Angle.coe_sub, Real.Angle.toReal_coe_eq_self_iff]
    constructor <;> linarith [(arg_bounds hz).1, (arg_bounds hz).2,
      (arg_bounds hw).1, (arg_bounds hw).2]
  rw [div_le_div_iff_of_pos_right Real.pi_pos, ← sub_nonneg, ← e, Complex.arg_nonneg_iff,
    Complex.div_im, ← sub_div, le_div_iff₀ (Complex.normSq_pos.mpr zn), zero_mul]
  simp only [det, mul_comm w.im, mul_comm w.re]

private lemma dim_nonneg (M : Representations k V) : 0 ≤ dimensionVector k V M :=
  fun _ ↦ Int.natCast_nonneg _

private lemma dim_zero {M : Representations k V} (h : IsZero M) : dimensionVector k V M = 0 := by
  funext v
  let X := M.obj ((Paths.of V).obj v)
  have hz : IsZero ((forget₂ (FGModuleCat k) (ModuleCat k)).obj X) :=
    Functor.map_isZero _ (h.obj _)
  have : Subsingleton X := ModuleCat.subsingleton_of_isZero hz
  exact congrArg Int.ofNat (Module.finrank_zero_of_subsingleton (R := k) (M := X))

private lemma dim_pos {M : Representations k V} (h : ¬ IsZero M) :
    ∃ v, 0 < dimensionVector k V M v := by
  by_contra! hn
  apply h
  rw [Functor.isZero_iff]
  intro v
  let X := M.obj v
  have hs : Subsingleton X := not_nontrivial_iff_subsingleton.mp fun ht ↦ by
    have hp : 0 < Module.finrank k X := Module.finrank_pos_iff.mpr ht
    exact (hn v).not_gt (Int.natCast_pos.mpr hp)
  let F := forget₂ (FGModuleCat k) (ModuleCat k)
  have hX : IsZero (F.obj X) := ModuleCat.isZero_iff_subsingleton.mpr hs
  apply (IsZero.iff_id_eq_zero X).mpr
  apply F.map_injective
  rw [F.map_id, F.map_zero, (IsZero.iff_id_eq_zero _).mp hX]

private lemma dim_add {S : ShortComplex (Representations k V)} (hS : S.ShortExact) :
    dimensionVector k V S.X₂ = dimensionVector k V S.X₁ + dimensionVector k V S.X₃ := by
  funext v
  let F := (evaluation (Paths V) (FGModuleCat k)).obj ((Paths.of V).obj v) ⋙
    forget₂ (FGModuleCat k) (ModuleCat k)
  have h := hS.map_of_exact F
  have : Module.Finite k (S.map F).X₁ := inferInstanceAs
    (Module.Finite k (S.X₁.obj ((Paths.of V).obj v)))
  have : Module.Finite k (S.map F).X₃ := inferInstanceAs
    (Module.Finite k (S.X₃.obj ((Paths.of V).obj v)))
  rw [Pi.add_apply, dimensionVector, dimensionVector, dimensionVector, ← Nat.cast_add]
  exact congrArg Nat.cast (ModuleCat.free_shortExact_finrank_add h rfl rfl)

variable [Fintype V] (Z : VertexCharges V) {A B M Q : Representations k V}

private lemma charge_add {S : ShortComplex (Representations k V)} (hS : S.ShortExact) :
    heartCharge k Z S.X₂ = heartCharge k Z S.X₁ + heartCharge k Z S.X₃ := by
  unfold heartCharge
  rw [dim_add hS, map_add]

private lemma charge_zero (h : IsZero M) : heartCharge k Z M = 0 := by
  unfold heartCharge
  rw [dim_zero h, map_zero]

private lemma charge_im (M : Representations k V) :
    (heartCharge k Z M).im = ∑ v, (dimensionVector k V M v : ℝ) * (Z.charge v).im := by
  simp [heartCharge, centralCharge, Complex.im_sum]

private lemma im_pos (h : ¬ IsZero M) : 0 < (heartCharge k Z M).im := by
  rw [charge_im]
  obtain ⟨v, hv⟩ := dim_pos h
  exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (by simp [dimensionVector])
    (Z.im_pos w).le) ⟨v, Finset.mem_univ _, mul_pos (Int.cast_pos.mpr hv) (Z.im_pos v)⟩

private lemma bounds (h : ¬ IsZero M) : 0 < heartPhase k Z M ∧ heartPhase k Z M < 1 := by
  have h' := arg_bounds (im_pos Z h)
  exact ⟨div_pos h'.1 Real.pi_pos, (div_lt_one Real.pi_pos).mpr h'.2⟩

private lemma kernel_add (p : M ⟶ Q) [Epi p] :
    heartCharge k Z M = heartCharge k Z (kernel p) + heartCharge k Z Q :=
  charge_add Z (S := ShortComplex.kernelSequence p)
    { exact := ShortComplex.kernelSequence_exact p, epi_g := ‹Epi p› }

private lemma cokernel_add (i : A ⟶ M) [Mono i] :
    heartCharge k Z M = heartCharge k Z A + heartCharge k Z (cokernel i) :=
  charge_add Z (S := ShortComplex.cokernelSequence i)
    { exact := ShortComplex.cokernelSequence_exact i, mono_f := ‹Mono i› }

private lemma sub_det (h : HeartSemistable k Z M) (i : A ⟶ M) [Mono i] :
    0 ≤ det (heartCharge k Z A) (heartCharge k Z M) := by
  by_cases ha : IsZero A
  · simp [charge_zero Z ha, det]
  exact (phase_le (im_pos Z ha) (im_pos Z h.1)).mp (h.2 A i inferInstance ha)

private lemma quotient_le (h : HeartSemistable k Z M) (p : M ⟶ Q) [Epi p] (hq : ¬ IsZero Q) :
    heartPhase k Z M ≤ heartPhase k Z Q := by
  apply (phase_le (im_pos Z h.1) (im_pos Z hq)).mpr
  have hd := sub_det Z h (kernel.ι p)
  rw [kernel_add Z p] at hd ⊢
  simp only [det, Complex.add_re, Complex.add_im] at hd ⊢
  linarith

private lemma hom_zero (ha : HeartSemistable k Z A) (hb : HeartSemistable k Z B)
    (hlt : heartPhase k Z B < heartPhase k Z A) (f : A ⟶ B) : f = 0 := by
  by_cases hi : IsZero (image f)
  · rw [← image.fac f, hi.eq_zero_of_src (image.ι f), comp_zero]
  exact (hlt.not_ge ((quotient_le Z ha (factorThruImage f) hi).trans
    (hb.2 _ (image.ι f) inferInstance hi))).elim

private def AtPhase (a : ℝ) (M : Representations k V) : Prop :=
  ¬ IsZero M → HeartSemistable k Z M ∧ heartPhase k Z M = a

private lemma at_iso {a : ℝ} (e : A ≅ B) (ha : AtPhase Z a A) : AtPhase Z a B := by
  intro hb
  obtain ⟨hs, he⟩ := ha (mt e.isZero_iff.mp hb)
  have hd : dimensionVector k V A = dimensionVector k V B := by
    funext v
    exact congrArg Nat.cast (((forget₂ (FGModuleCat k) (ModuleCat k)).mapIso
      (e.app ((Paths.of V).obj v))).toLinearEquiv.finrank_eq)
  have hp : heartPhase k Z A = heartPhase k Z B := by
    unfold heartPhase heartCharge
    rw [hd]
  refine ⟨⟨hb, fun X i _ hx ↦ ?_⟩, hp.symm.trans he⟩
  exact (hs.2 X (i ≫ e.inv) inferInstance hx).trans_eq hp

private lemma det_add_left (x y z : ℂ) : det (x + y) z = det x z + det y z := by
  simp only [det, Complex.add_re, Complex.add_im]
  ring

private lemma det_eq {a : ℝ} (ha : AtPhase Z a A) {z : ℂ} (hz : 0 < z.im)
    (he : z.arg / Real.pi = a) : det (heartCharge k Z A) z = 0 := by
  by_cases h : IsZero A
  · simp [charge_zero Z h, det]
  have e := (ha h).2.trans he.symm
  have h₁ := (phase_le (im_pos Z h) hz).mp e.le
  have h₂ := (phase_le hz (im_pos Z h)).mp e.ge
  unfold det at *
  linarith

private lemma at_extension {S : ShortComplex (Representations k V)} (hS : S.ShortExact)
    {a : ℝ} (ha : AtPhase Z a S.X₁) (hb : AtPhase Z a S.X₃) : AtPhase Z a S.X₂ := by
  intro hm
  have hex : ∃ z : ℂ, 0 < z.im ∧ z.arg / Real.pi = a := by
    by_cases h : IsZero S.X₁
    · have hn : ¬ IsZero S.X₃ := fun h' ↦ hm (hS.exact.isZero_of_both_isZero h h')
      exact ⟨_, im_pos Z hn, (hb hn).2⟩
    exact ⟨_, im_pos Z h, (ha h).2⟩
  obtain ⟨z, hz, he⟩ := hex
  have hd : det (heartCharge k Z S.X₂) z = 0 := by
    rw [charge_add Z hS, det_add_left, det_eq Z ha hz he, det_eq Z hb hz he, add_zero]
  have hp : heartPhase k Z S.X₂ = a := by
    rw [← he]
    apply le_antisymm ((phase_le (im_pos Z hm) hz).mpr hd.ge)
    apply (phase_le hz (im_pos Z hm)).mpr
    unfold det at hd ⊢
    linarith
  refine ⟨⟨hm, fun X i _ hx ↦ ?_⟩, hp⟩
  rw [hp, ← he]
  apply (phase_le (im_pos Z hx) hz).mpr
  have aux : ∀ {Y W : Representations k V}, AtPhase Z a W → ∀ j : Y ⟶ W, Mono j →
      0 ≤ det (heartCharge k Z Y) z := by
    intro Y W hw j hj
    by_cases hy : IsZero Y
    · simp [charge_zero Z hy, det]
    obtain ⟨hs, hw'⟩ := hw fun h ↦ hy (h.of_mono j)
    exact (phase_le (im_pos Z hy) hz).mp ((hs.2 Y j hj hy).trans_eq (hw'.trans he.symm))
  let p := factorThruImage (i ≫ S.g)
  have hzero : (kernel.ι p ≫ i) ≫ S.g = 0 := by
    rw [Category.assoc]
    exact (congrArg (kernel.ι p ≫ ·) (image.fac (i ≫ S.g)).symm).trans
      (by rw [← Category.assoc, kernel.condition, zero_comp])
  have := hS.mono_f
  rw [kernel_add Z p, det_add_left]
  exact add_nonneg (aux ha (hS.exact.lift _ hzero) (mono_of_mono_fac (hS.exact.lift_f _ hzero)))
    (aux hb (image.ι _) inferInstance)

-- Quotients have only finitely many possible charges, even over an infinite field.
private def Least (M : Representations k V) (z : ℂ) : Prop :=
  ∀ ⦃Y : Representations k V⦄ (p : M ⟶ Y), Epi p →
    0 ≤ det z (heartCharge k Z Y) ∧ (det z (heartCharge k Z Y) = 0 →
      (heartCharge k Z Y).im ≤ z.im)

private lemma least_quotient (hm : ¬ IsZero M) :
    ∃ (Q : Representations k V) (p : M ⟶ Q),
      Epi p ∧ ¬ IsZero Q ∧ Least Z M (heartCharge k Z Q) := by
  classical
  let s : Set ℂ := {z | ∃ (Y : Representations k V) (p : M ⟶ Y), Epi p ∧ ¬ IsZero Y ∧
    heartCharge k Z Y = z}
  have hs : s.Finite := by
    apply ((Set.finite_Icc (0 : V → ℤ) (dimensionVector k V M)).image
      (centralCharge V Z.charge)).subset
    rintro _ ⟨Y, p, hp, _, rfl⟩
    refine ⟨dimensionVector k V Y, ⟨dim_nonneg Y, ?_⟩, rfl⟩
    have he : (ShortComplex.kernelSequence p).ShortExact :=
      { exact := ShortComplex.kernelSequence_exact p, epi_g := hp }
    exact (le_add_of_nonneg_left (dim_nonneg (kernel p))).trans_eq (dim_add he).symm
  have hne : hs.toFinset.Nonempty := ⟨heartCharge k Z M, hs.mem_toFinset.mpr
    ⟨M, 𝟙 M, inferInstance, hm, rfl⟩⟩
  let φ := fun z : ℂ ↦ z.arg / Real.pi
  obtain ⟨w, hw, hmin⟩ := hs.toFinset.exists_min_image φ hne
  obtain ⟨z, hz, hmax⟩ := (hs.toFinset.filter fun z ↦ φ z = φ w).exists_max_image Complex.im
    ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
  obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
  obtain ⟨Y, p, hp, hy, rfl⟩ := hs.mem_toFinset.mp hz
  refine ⟨Y, p, hp, hy, ?_⟩
  intro W q hq
  by_cases h : IsZero W
  · simp [charge_zero Z h, det, (im_pos Z hy).le]
  have hw' := hs.mem_toFinset.mpr (show heartCharge k Z W ∈ s from ⟨W, q, hq, h, rfl⟩)
  have hle := hmin _ hw'
  refine ⟨(phase_le (im_pos Z hy) (im_pos Z h)).mp (he.le.trans hle), fun hd ↦ ?_⟩
  apply hmax _ (Finset.mem_filter.mpr ⟨hw', le_antisymm (le_trans _ he.le) hle⟩)
  apply (phase_le (im_pos Z h) (im_pos Z hy)).mpr
  unfold det at hd ⊢
  linarith

private lemma least_semistable (p : M ⟶ Q) [Epi p] (hq : ¬ IsZero Q)
    (hl : Least Z M (heartCharge k Z Q)) : HeartSemistable k Z Q := by
  refine ⟨hq, fun X i _ hx ↦ ?_⟩
  have h := (hl (p ≫ cokernel.π i) inferInstance).1
  apply (phase_le (im_pos Z hx) (im_pos Z hq)).mpr
  rw [cokernel_add Z i] at h ⊢
  simp only [det, Complex.add_re, Complex.add_im] at h ⊢
  linarith

-- For a quotient Y of the kernel, dividing the middle term by the kernel of that
-- quotient gives a quotient of charge Z(Y) + Z(Q). The tie-break rules out equality.
private lemma remaining_gt {S : ShortComplex (Representations k V)} (hS : S.ShortExact)
    (hq : ¬ IsZero S.X₃) (hl : Least Z S.X₂ (heartCharge k Z S.X₃))
    (p : S.X₁ ⟶ A) [Epi p] (ha : ¬ IsZero A) : heartPhase k Z S.X₃ < heartPhase k Z A := by
  have := hS.mono_f
  let i := kernel.ι p ≫ S.f
  have he : heartCharge k Z (cokernel i) = heartCharge k Z A + heartCharge k Z S.X₃ := by
    have e := charge_add Z hS
    rw [kernel_add Z p, add_assoc, cokernel_add Z i] at e
    exact add_left_cancel e
  obtain ⟨h, hh⟩ := hl (cokernel.π i) inferInstance
  rw [he, Complex.add_im] at hh
  rw [he] at h
  have ht : 0 < det (heartCharge k Z S.X₃) (heartCharge k Z A + heartCharge k Z S.X₃) :=
    h.lt_of_ne fun he' ↦ (not_le.mpr (lt_add_of_pos_left _ (im_pos Z ha))) (hh he'.symm)
  by_contra! hn
  have hd := (phase_le (im_pos Z ha) (im_pos Z hq)).mp hn
  simp only [det, Complex.add_re, Complex.add_im] at hd ht
  linarith

variable {K L P : D k V} {a b : ℝ} {n : ℤ}

private lemma slice_at (h : slicing k Z a K) (j : ℤ) :
    AtPhase Z (a + j) (cohomology k V K j) := fun hn ↦
  ⟨(h.2 j hn).1, sub_eq_iff_eq_add.mp (h.2 j hn).2⟩

private lemma slice_of_at (h : ∀ j : ℤ, AtPhase Z (a + j) (cohomology k V K j)) :
    slicing k Z a K := by
  refine ⟨?_, fun j hn ↦ ⟨(h j hn).1, sub_eq_iff_eq_add.mpr (h j hn).2⟩⟩
  apply (Set.finite_Icc (⌊-a⌋ : ℤ) ⌈1 - a⌉).subset
  intro j hj
  have e := (h j hj).2
  have hh := bounds Z hj
  constructor
  · exact_mod_cast (show (⌊-a⌋ : ℝ) ≤ j by linarith [Int.floor_le (-a)])
  · exact_mod_cast (show (j : ℝ) ≤ ⌈1 - a⌉ by linarith [Int.le_ceil (1 - a)])

private lemma slice_iso (e : K ≅ L) (h : slicing k Z a K) : slicing k Z a L :=
  slice_of_at Z fun j ↦ at_iso Z ((DerivedCategory.homologyFunctor _ j).mapIso e) (slice_at Z h j)

private lemma slice_shift : slicing k Z a K ↔ slicing k Z (a + 1) (K⟦(1 : ℤ)⟧) := by
  have e (i j : ℤ) (h : 1 + i = j) : cohomology k V (K⟦(1 : ℤ)⟧) i ≅ cohomology k V K j :=
    ((DerivedCategory.homologyFunctor (Representations k V) 0).shiftIso 1 i j h).app K
  constructor
  · intro h
    apply slice_of_at Z
    intro i
    rw [show a + 1 + (i : ℝ) = a + ((1 + i : ℤ) : ℝ) by push_cast; ring]
    exact at_iso Z (e i (1 + i) rfl).symm (slice_at Z h _)
  · intro h
    apply slice_of_at Z
    intro i
    rw [show a + (i : ℝ) = a + 1 + ((i - 1 : ℤ) : ℝ) by push_cast; ring]
    exact at_iso Z (e (i - 1) i (by omega)) (slice_at Z h _)

private lemma degree_interval (h : slicing k Z a K) (hn : ¬ IsZero (cohomology k V K n)) :
    0 < a + n ∧ a + n < 1 := (slice_at Z h n hn).2 ▸ bounds Z hn

private lemma degree_unique {i j : ℤ} (hi : 0 < a + i ∧ a + i < 1)
    (hj : 0 < a + j ∧ a + j < 1) : i = j := by
  have h₁ : (i : ℝ) < j + 1 := by linarith
  have h₂ : (j : ℝ) < i + 1 := by linarith
  norm_cast at h₁ h₂
  omega

private lemma slice_extension (T : Triangle (D k V)) (ht : T ∈ distTriang _)
    (h₁ : slicing k Z a T.obj₁) (h₃ : slicing k Z a T.obj₃) : slicing k Z a T.obj₂ := by
  apply slice_of_at Z
  intro j hj
  have hi : 0 < a + j ∧ a + j < 1 := by
    by_cases h : IsZero (cohomology k V T.obj₁ j)
    · exact degree_interval Z h₃ fun h' ↦ hj ((exact₂ T ht j).isZero_of_both_isZero h h')
    exact degree_interval Z h₁ h
  have hleft : IsZero (cohomology k V T.obj₃ (j - 1)) := by
    by_contra hn
    have := degree_unique hi (degree_interval Z h₃ hn)
    omega
  have hright : IsZero (cohomology k V T.obj₁ (j + 1)) := by
    by_contra hn
    have := degree_unique hi (degree_interval Z h₁ hn)
    omega
  exact at_extension Z { exact := exact₂ T ht j
                         mono_f := (mono_homologyMap_mor₁_iff T ht (j - 1) j).mpr
                           (hleft.eq_zero_of_src _)
                         epi_g := (epi_homologyMap_mor₂_iff T ht j (j + 1)).mpr
                           (hright.eq_zero_of_tgt _) }
    (slice_at Z h₁ j) (slice_at Z h₃ j) hj

private def Pure (K : D k V) (n : ℤ) : Prop := ∀ j, j ≠ n → IsZero (cohomology k V K j)

omit [Fintype V] in
private lemma all_zero (h : ∀ j, IsZero (cohomology k V K j)) : IsZero K := by
  have : K.IsLE 0 := (DerivedCategory.isLE_iff K 0).mpr fun j _ ↦ h j
  have : K.IsGE 1 := (DerivedCategory.isGE_iff K 1).mpr fun j _ ↦ h j
  exact (IsZero.iff_id_eq_zero K).mpr (DerivedCategory.TStructure.t.zero (𝟙 K) 0 1)

private lemma slice_pure (h : slicing k Z a K) (hk : ¬ IsZero K) :
    ∃ n, ¬ IsZero (cohomology k V K n) ∧ Pure K n := by
  obtain ⟨i, hi⟩ := not_forall.mp (mt all_zero hk)
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hn
  exact hj (degree_unique (degree_interval Z h hn) (degree_interval Z h hi))

omit [Fintype V] in
private lemma pure_iso (h : Pure K n) :
    ∃ Y, Nonempty (K ≅ (DerivedCategory.singleFunctor (Representations k V) n).obj Y) := by
  have : K.IsLE n := (DerivedCategory.isLE_iff K n).mpr fun j hj ↦ h j hj.ne'
  have : K.IsGE n := (DerivedCategory.isGE_iff K n).mpr fun j hj ↦ h j hj.ne
  exact K.exists_iso_singleFunctor_obj_of_isGE_of_isLE n

private lemma slice_hom (hlt : b < a) (hk : slicing k Z a K) (hl : slicing k Z b L) :
    Subsingleton (K ⟶ L) := by
  by_cases h : IsZero K
  · exact ⟨fun f g ↦ h.eq_of_src f g⟩
  by_cases h' : IsZero L
  · exact ⟨fun f g ↦ h'.eq_of_tgt f g⟩
  obtain ⟨i, hi, hp⟩ := slice_pure Z hk h
  obtain ⟨j, hj, hq⟩ := slice_pure Z hl h'
  suffices ∀ f : K ⟶ L, f = 0 from ⟨fun f g ↦ (this f).trans (this g).symm⟩
  intro f
  have hij : i ≤ j := by
    have : (i : ℝ) < j + 1 := by linarith [(degree_interval Z hk hi).2, (degree_interval Z hl hj).1]
    norm_cast at this
    omega
  rcases hij.eq_or_lt with rfl | hlt'
  · obtain ⟨X, ⟨e⟩⟩ := pure_iso hp
    obtain ⟨Y, ⟨d⟩⟩ := pure_iso hq
    let F := DerivedCategory.singleFunctor (Representations k V) i
    let u := DerivedCategory.singleFunctorCompHomologyFunctorIso (Representations k V) i
    obtain ⟨hx, ex⟩ := at_iso Z (u.app X) (slice_at Z (slice_iso Z e hk) i)
      (fun hz ↦ h ((Functor.map_isZero F hz).of_iso e))
    obtain ⟨hy, ey⟩ := at_iso Z (u.app Y) (slice_at Z (slice_iso Z d hl) i)
      (fun hz ↦ h' ((Functor.map_isZero F hz).of_iso d))
    rw [← cancel_epi e.inv, ← cancel_mono d.hom, comp_zero, zero_comp]
    rw [← F.map_preimage ((e.inv ≫ f) ≫ d.hom)]
    exact (congrArg F.map (hom_zero Z hx hy (by linarith) _)).trans (F.map_zero _ _)
  · have : K.IsLE i := (DerivedCategory.isLE_iff K i).mpr fun j hj ↦ hp j hj.ne'
    have : L.IsGE j := (DerivedCategory.isGE_iff L j).mpr fun i hi ↦ hq i hi.ne
    exact DerivedCategory.TStructure.t.zero f i j hlt'

-- Project onto the highest cohomology and then onto the chosen heart quotient.
private lemma top_piece (h : ∀ j, n < j → IsZero (cohomology k V K j))
    (hn : ¬ IsZero (cohomology k V K n)) :
    ∃ (P : D k V) (g : K ⟶ P), Pure P n ∧ Epi ((DerivedCategory.homologyFunctor _ n).map g) ∧
      ¬ IsZero (cohomology k V P n) ∧ Least Z (cohomology k V K n) (heartCharge k Z
        (cohomology k V P n)) := by
  let H := DerivedCategory.homologyFunctor (Representations k V) n
  let F := DerivedCategory.singleFunctor (Representations k V) n
  let u := DerivedCategory.singleFunctorCompHomologyFunctorIso (Representations k V) n
  obtain ⟨U, W, hu, hw, f, g, δ, ht⟩ := DerivedCategory.TStructure.t.exists_triangle
    K (n - 1) n (by omega)
  have : U.IsLE (n - 1) := ⟨hu⟩
  have : W.IsGE n := ⟨hw⟩
  have zu (j : ℤ) (hj : n ≤ j) : IsZero (cohomology k V U j) :=
    U.isZero_of_isLE (n - 1) j (by omega)
  have hp : Pure W n := by
    intro j hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · exact W.isZero_of_isGE n j hj
    exact (exact₃ _ ht j (j + 1)).isZero_of_both_isZero (h j hj) (zu _ (by omega))
  have : Mono (H.map g) := (mono_homologyMap_mor₂_iff _ ht n).mpr ((zu n le_rfl).eq_zero_of_src _)
  have : Epi (H.map g) := (epi_homologyMap_mor₂_iff _ ht n (n + 1)).mpr
    ((zu _ (by omega)).eq_zero_of_tgt _)
  have : IsIso (H.map g) := isIso_of_mono_of_epi _
  obtain ⟨X, ⟨e⟩⟩ := pure_iso hp
  let d : H.obj K ≅ X := asIso (H.map g) ≪≫ H.mapIso e ≪≫ u.app X
  obtain ⟨Y, p, hep, hy, hl⟩ := least_quotient Z hn
  let q := d.inv ≫ p
  have : Epi (H.map (F.map q)) := by
    have he : H.map (F.map q) = (u.app X).hom ≫ q ≫ (u.app Y).inv := by
      rw [← cancel_mono (u.app Y).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
      exact u.hom.naturality q
    rw [he]
    infer_instance
  refine ⟨F.obj Y, g ≫ e.hom ≫ F.map q, ?_, ?_, mt (u.app Y).isZero_iff.mp hy, ?_⟩
  · intro j hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · exact DerivedCategory.isZero_of_isGE _ n j hj
    exact DerivedCategory.isZero_of_isLE _ n j hj
  · change Epi (H.map _)
    rw [H.map_comp, H.map_comp]
    infer_instance
  · have hd : dimensionVector k V (H.obj (F.obj Y)) = dimensionVector k V Y := by
      funext v
      exact congrArg Nat.cast (((forget₂ (FGModuleCat k) (ModuleCat k)).mapIso
        ((u.app Y).app ((Paths.of V).obj v))).toLinearEquiv.finrank_eq)
    unfold heartCharge
    rw [show dimensionVector k V (cohomology k V (F.obj Y) n) = _ from hd]
    exact hl

private def Above (K : D k V) (a : ℝ) : Prop :=
  ∃ F : HNFiltration k Z K, ∀ i, a < F.phases i

private lemma empty_tower (hk : IsZero K) (a : ℝ) : Above Z K a := by
  refine ⟨{ length := 0
            stages := fun _ ↦ K
            pieces := Fin.elim0
            phases := Fin.elim0
            start := hk
            finish := Iso.refl _
            arrow := fun i ↦ i.elim0
            toPiece := fun i ↦ i.elim0
            boundary := fun i ↦ i.elim0
            distinguished := fun i ↦ i.elim0
            semistable := fun i ↦ i.elim0
            nonzero := fun i ↦ i.elim0
            decreasing := fun {i} ↦ i.elim0 }, fun i ↦ i.elim0⟩

private lemma append_piece (f : L ⟶ K) (g : K ⟶ P) (δ : P ⟶ L⟦(1 : ℤ)⟧)
    (ht : Triangle.mk f g δ ∈ distTriang _) (hs : slicing k Z a P) (hp : ¬ IsZero P)
    (h : Above Z L a) (hlt : b < a) : Above Z K b := by
  classical
  obtain ⟨F, hf⟩ := h
  let S : Fin (F.length + 1 + 1) → D k V := Fin.snoc F.stages K
  let Q : Fin (F.length + 1) → D k V := Fin.snoc F.pieces P
  let φ : Fin (F.length + 1) → ℝ := Fin.snoc F.phases a
  let step (X Y W : D k V) := ∃ (x : X ⟶ Y) (y : Y ⟶ W) (z : W ⟶ X⟦(1 : ℤ)⟧),
    Triangle.mk x y z ∈ distTriang _
  have sc (i : Fin (F.length + 1)) : S i.castSucc = F.stages i := Fin.snoc_castSucc ..
  have qc (i : Fin F.length) : Q i.castSucc = F.pieces i := Fin.snoc_castSucc ..
  have sl : S (Fin.last _) = K := Fin.snoc_last ..
  have ql : Q (Fin.last _) = P := Fin.snoc_last ..
  have ex (i : Fin (F.length + 1)) : step (S i.castSucc) (S i.succ) (Q i) := by
    induction i using Fin.lastCases with
    | last =>
      rw [sc, Fin.succ_last, sl, ql]
      refine ⟨F.finish.hom ≫ f, g, δ ≫ F.finish.inv⟦(1 : ℤ)⟧',
        isomorphic_distinguished _ ht _ ?_⟩
      exact Triangle.isoMk _ _ F.finish (Iso.refl _) (Iso.refl _) (by simp) (by simp)
        (by simp [← Functor.map_comp])
    | cast i =>
      rw [sc, ← Fin.castSucc_succ, sc, qc]
      exact ⟨_, _, _, F.distinguished i⟩
  unfold step at ex
  choose x y z hd using ex
  refine ⟨{ length := F.length + 1
            stages := S
            pieces := Q
            phases := φ
            start := ?_
            finish := ?_
            arrow := x
            toPiece := y
            boundary := z
            distinguished := hd
            semistable := ?_
            nonzero := ?_
            decreasing := ?_ }, ?_⟩
  · change IsZero (S (0 : Fin (F.length + 1)).castSucc)
    simpa only [S, Fin.snoc_castSucc] using F.start
  · simp only [S, Fin.snoc_last]
    exact Iso.refl _
  · intro i
    cases i using Fin.lastCases with
    | last => simpa only [φ, Q, Fin.snoc_last] using hs
    | cast i => simpa only [φ, Q, Fin.snoc_castSucc] using F.semistable i
  · intro i
    cases i using Fin.lastCases with
    | last => simpa only [Q, Fin.snoc_last] using hp
    | cast i => simpa only [Q, Fin.snoc_castSucc] using F.nonzero i
  · intro i j hij
    cases j using Fin.lastCases with
    | last =>
      cases i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i => simpa only [φ, Fin.snoc_last, Fin.snoc_castSucc] using hf i
    | cast j =>
      cases i using Fin.lastCases with
      | last => exact (not_lt.mpr (Fin.le_last _) hij).elim
      | cast i => simpa only [φ, Fin.snoc_castSucc] using F.decreasing (show i < j from hij)
  · intro i
    change b < φ i
    cases i using Fin.lastCases with
    | last => simpa only [φ, Fin.snoc_last] using hlt
    | cast i => simpa only [φ, Fin.snoc_castSucc] using hlt.trans (hf i)

-- A quotient of the highest cohomology gives a triangle which is short exact in
-- every degree: the only possibly nonzero connecting map follows an epimorphism.
omit [Fintype V] in
private lemma fibre_exact (f : L ⟶ K) (g : K ⟶ P) (δ : P ⟶ L⟦(1 : ℤ)⟧)
    (ht : Triangle.mk f g δ ∈ distTriang _) (hp : Pure P n)
    (he : Epi ((DerivedCategory.homologyFunctor _ n).map g)) (j : ℤ) :
    (ShortComplex.mk ((DerivedCategory.homologyFunctor _ j).map f)
      ((DerivedCategory.homologyFunctor _ j).map g)
      (by rw [← Functor.map_comp, show f ≫ g = 0 from comp_distTriang_mor_zero₁₂ _ ht,
        Functor.map_zero])).ShortExact := by
  have epi (i : ℤ) : Epi ((DerivedCategory.homologyFunctor _ i).map g) := by
    by_cases hi : i = n
    · subst i; exact he
    exact (hp i hi).epi _
  exact { exact := exact₂ _ ht j
          mono_f := (mono_homologyMap_mor₁_iff _ ht (j - 1) j).mpr
            ((epi_homologyMap_mor₂_iff _ ht (j - 1) j).mp (epi _))
          epi_g := epi j }

private def sizeOn (s : Finset ℤ) (K : D k V) : ℕ :=
  ∑ j ∈ s, ∑ v : V, (dimensionVector k V (cohomology k V K j) v).toNat

private lemma hn_aux (s : Finset ℤ) (N : ℕ) (K : D k V) (b : ℝ)
    (hsize : sizeOn s K = N) (hs : ∀ j, ¬ IsZero (cohomology k V K j) → j ∈ s)
    (hb : ∀ (j : ℤ) (Y : Representations k V) (p : cohomology k V K j ⟶ Y),
      Epi p → ¬ IsZero Y → b < heartPhase k Z Y - j) : Above Z K b := by
  classical
  induction N using Nat.strong_induction_on generalizing K b with
  | ind N ih =>
    by_cases hk : IsZero K
    · exact empty_tower Z hk b
    obtain ⟨i, hi⟩ := not_forall.mp (mt all_zero hk)
    let t := s.filter fun j ↦ ¬ IsZero (cohomology k V K j)
    have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hs i hi, hi⟩⟩
    let n := t.max' ht
    obtain ⟨hn, hn'⟩ := Finset.mem_filter.mp (t.max'_mem ht)
    have htop (j : ℤ) (hj : ¬ IsZero (cohomology k V K j)) : j ≤ n :=
      Finset.le_max' t j (Finset.mem_filter.mpr ⟨hs j hj, hj⟩)
    obtain ⟨P, g, hp, he, hq, hl⟩ := top_piece Z (n := n)
      (fun j hj ↦ by_contra fun h ↦ hj.not_ge (htop j h)) hn'
    obtain ⟨L, f, δ, hd⟩ := distinguished_cocone_triangle₁ g
    have hex := fibre_exact f g δ hd hp he
    have hsub (j : ℤ) (hj : ¬ IsZero (cohomology k V L j)) : ¬ IsZero (cohomology k V K j) := by
      have hm : Mono ((DerivedCategory.homologyFunctor _ j).map f) := (hex j).mono_f
      exact fun h ↦ hj (h.of_mono ((DerivedCategory.homologyFunctor _ j).map f))
    have hadd : sizeOn s K = sizeOn s L + sizeOn s P := by
      unfold sizeOn
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      have h : dimensionVector k V (cohomology k V K j) v =
          dimensionVector k V (cohomology k V L j) v + dimensionVector k V (cohomology k V P j) v :=
        congrFun (dim_add (hex j)) v
      rw [h, Int.toNat_add (dim_nonneg _ v) (dim_nonneg _ v)]
    have hpos : 0 < sizeOn s P := by
      obtain ⟨v, hv⟩ := dim_pos hq
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨n, hn,
        Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨v, Finset.mem_univ _, by omega⟩⟩
    let a := heartPhase k Z (cohomology k V P n) - n
    have hslice : slicing k Z a P := by
      apply slice_of_at Z
      intro j hj
      have hjn : j = n := by_contra fun h ↦ hj (hp j h)
      subst j
      exact ⟨least_semistable Z ((DerivedCategory.homologyFunctor _ n).map g) hq hl,
        (sub_add_cancel _ _).symm⟩
    refine append_piece Z f g δ hd hslice (fun h ↦ hq (Functor.map_isZero _ h))
      (ih (sizeOn s L) (by omega) L a rfl (fun j hj ↦ hs j (hsub j hj)) ?_)
      (hb n _ _ he hq)
    intro j Y p hep hy
    have hj := htop j (hsub j (fun h ↦ hy (h.of_epi p)))
    rcases hj.eq_or_lt with rfl | hj
    · exact sub_lt_sub_right (remaining_gt Z (hex _) hq hl p hy) _
    · have he' : (j : ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
      unfold a
      linarith [(bounds Z hy).1, (bounds Z hq).2]

private lemma hn (hk : Bounded k V K) : Nonempty (HNFiltration k Z K) := by
  classical
  obtain ⟨m, hm⟩ := Set.Finite.bddAbove hk
  obtain ⟨F, _⟩ := hn_aux Z hk.toFinset _ K (-(m : ℝ)) rfl
    (fun _ h ↦ hk.mem_toFinset.mpr h) (by
      intro j Y p hep hy
      have hj : j ≤ m := hm (show ¬ IsZero (cohomology k V K j) from fun h ↦ hy (h.of_epi p))
      linarith [(bounds Z hy).1, (show (j : ℝ) ≤ m by exact_mod_cast hj)])
  exact ⟨F⟩

-- A pure object's Euler sum has only one possible term. Its sign accounts for
-- the integral shift in the phase and disappears from the support inequality.
omit [Fintype V] in
private lemma pure_class (h : Pure K n) (hk : Bounded k V K) (v : V) :
    numericalClass k V K hk v = (n.negOnePow : ℤ) * dimensionVector k V (cohomology k V K n) v := by
  rw [numericalClass, GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ {n} ?_,
    Finset.sum_singleton]
  · rfl
  intro j hj
  by_contra hne
  have he := congrFun (dim_zero (h j (by simpa using hne))) v
  apply hj
  exact Int.ofNat_eq_zero.mp he

private lemma pure_charge (h : Pure K n) (hk : Bounded k V K) :
    derivedCharge k V Z.charge K hk = (-1 : ℂ) ^ n * heartCharge k Z (cohomology k V K n) := by
  simp only [derivedCharge, heartCharge, centralCharge, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    pure_class h, Int.cast_mul, Int.cast_negOnePow, Finset.mul_sum, mul_assoc]

private lemma polar (hs : slicing k Z a K) (hk : ¬ IsZero K) :
    ∃ m : ℝ, 0 < m ∧ derivedCharge k V Z.charge K hs.1 =
      (m : ℂ) * Complex.exp ((a * Real.pi : ℝ) * Complex.I) := by
  obtain ⟨n, hn, hp⟩ := slice_pure Z hs hk
  let z := heartCharge k Z (cohomology k V K n)
  have hz : z ≠ 0 := fun he ↦ (im_pos Z hn).ne' (congrArg Complex.im he)
  refine ⟨‖z‖, norm_pos_iff.mpr hz, ?_⟩
  have he : z.arg = (a + n) * Real.pi := (div_eq_iff Real.pi_ne_zero).mp (slice_at Z hs n hn).2
  rw [pure_charge Z hp]
  change (-1 : ℂ) ^ n * z = _
  have hex := Complex.norm_mul_exp_arg_mul_I z
  rw [he, add_mul, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul (n : ℝ),
    Complex.ofReal_intCast, mul_assoc (n : ℂ), Complex.exp_int_mul, Complex.exp_pi_mul_I] at hex
  conv_lhs => rw [← hex, ← mul_assoc (‖z‖ : ℂ), mul_comm ((-1 : ℂ) ^ n), mul_assoc]
  rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow, mul_one]

private lemma support_bound : ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (K : D k V) (hs : slicing k Z a K),
    C * numericalNorm k V K hs.1 ≤ ‖derivedCharge k V Z.charge K hs.1‖ := by
  have hmin : ∃ C : ℝ, 0 < C ∧ ∀ v, C ≤ (Z.charge v).im := by
    cases isEmpty_or_nonempty V with
    | inl hempty => exact ⟨1, zero_lt_one, isEmptyElim⟩
    | inr h =>
      obtain ⟨v, _, hv⟩ := Finset.univ.exists_min_image (fun v ↦ (Z.charge v).im)
        Finset.univ_nonempty
      exact ⟨_, Z.im_pos v, fun w ↦ hv w (Finset.mem_univ w)⟩
  obtain ⟨C, hc, hmin⟩ := hmin
  refine ⟨C, hc, fun a K hs ↦ ?_⟩
  obtain ⟨n, hp⟩ : ∃ n, Pure K n := by
    by_cases h : IsZero K
    · exact ⟨0, fun j _ ↦ Functor.map_isZero (DerivedCategory.homologyFunctor _ j) h⟩
    obtain ⟨n, _, hp⟩ := slice_pure Z hs h
    exact ⟨n, hp⟩
  rw [pure_charge Z hp, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  apply le_trans _ (Complex.im_le_norm _)
  rw [charge_im, numericalNorm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [pure_class hp, abs_mul, Int.abs_negOnePow, one_mul, abs_of_nonneg (dim_nonneg _ v), mul_comm]
  exact mul_le_mul_of_nonneg_left (hmin v) (by simp [dimensionVector])

-- The minimum vertex phase gives a common positive lower bound, since each
-- dimension vector is a nonnegative combination of vertex vectors.
private lemma phase_gap : ∃ ε : ℝ, 0 < ε ∧ ∀ M : Representations k V, ¬ IsZero M →
    2 * ε ≤ heartPhase k Z M := by
  cases isEmpty_or_nonempty V with
  | inl h =>
    refine ⟨1, zero_lt_one, fun M hm ↦ ?_⟩
    obtain ⟨v, _⟩ := dim_pos hm
    exact isEmptyElim v
  | inr h =>
    obtain ⟨v, _, hv⟩ := Finset.univ.exists_min_image (fun v ↦ (Z.charge v).arg / Real.pi)
      Finset.univ_nonempty
    refine ⟨(Z.charge v).arg / Real.pi / 2,
      div_pos (div_pos (arg_bounds (Z.im_pos v)).1 Real.pi_pos) zero_lt_two, fun M hm ↦ ?_⟩
    rw [mul_div_cancel₀ _ two_ne_zero]
    apply (phase_le (Z.im_pos v) (im_pos Z hm)).mpr
    have hre : (heartCharge k Z M).re = ∑ w, (dimensionVector k V M w : ℝ) * (Z.charge w).re := by
      simp [heartCharge, centralCharge, Complex.re_sum]
    rw [det, hre, charge_im, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro w hw
    have hdet := (phase_le (Z.im_pos v) (Z.im_pos w)).mp (hv w hw)
    have hd : 0 ≤ (dimensionVector k V M w : ℝ) := by simp [dimensionVector]
    unfold det at hdet
    linarith [mul_nonneg hd hdet]

private lemma tower_pure (F : HNFiltration k Z K) (h : ∀ i, Pure (F.pieces i) n) : Pure K n := by
  intro j hj
  let H := DerivedCategory.homologyFunctor (Representations k V) j
  have aux (i : Fin (F.length + 1)) : IsZero (H.obj (F.stages i)) := by
    induction i using Fin.induction with
    | zero => exact Functor.map_isZero H F.start
    | succ i ih => exact (exact₂ _ (F.distinguished i) j).isZero_of_both_isZero ih (h i j hj)
  exact (H.mapIso F.finish).isZero_iff.mp (aux _)

private lemma window : ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, ∃ n : ℤ,
    ∀ K : D k V, InPhaseWindow k Z (a - ε) (a + ε) K → Pure K n := by
  obtain ⟨ε, he, hg⟩ := phase_gap (k := k) Z
  refine ⟨ε, he, fun a ↦ ⟨⌊1 + ε - a⌋, ?_⟩⟩
  rintro K ⟨F, hf⟩
  apply tower_pure Z F
  intro i j hj
  by_contra hn
  apply hj
  have hp := (slice_at Z (F.semistable i) j hn).2
  exact (Int.floor_eq_iff.mpr ⟨by linarith [(hf i).1, (bounds Z hn).2],
    by linarith [(hf i).2, hg _ hn]⟩).symm

end MathlibExt.CategoryTheory.DerivedQuiverStability

namespace WantedExt.CategoryTheory.DerivedQuiverStabilityWanted

open MathlibExt.CategoryTheory.DerivedQuiverStability
open _root_.CategoryTheory _root_.CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

/-- Vertex charges in the upper half-plane give the stated candidate's HN, phase and support
laws. -/
public theorem finite_quiver_slicing (k V : Type) [Field k] [Quiver V] [Fintype V]
    (Z : VertexCharges V) : SlicingLaws k Z where
  zero _ := slice_of_at Z fun j h ↦ (h (Functor.map_isZero
    (DerivedCategory.homologyFunctor _ j) (isZero_zero _))).elim
  isomorphic _ _ _ e := slice_iso Z e.some
  extensions _ := slice_extension Z
  phase_charge _ _ := polar Z
  shift _ _ := slice_shift Z
  hom_vanishing _ _ h _ _ := slice_hom Z h
  harderNarasimhan _ := hn Z
  support := support_bound Z
  local_window := window Z

end WantedExt.CategoryTheory.DerivedQuiverStabilityWanted
