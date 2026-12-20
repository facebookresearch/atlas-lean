/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Spherical zone coverings

A finite covering of the unit sphere by positive-width zones has total width
at least `π`. Equality is characterized by cyclically ordered normal lines
in an orthonormal plane, with neighboring gaps prescribed by the widths.

This is Theorem 1 of Zilin Jiang and Alexandr Polyanskii, *Proof of László
Fejes Tóth's zone conjecture*, arXiv:1703.10550v2, with positive half-widths
explicit. The proof is adapted from
`FormalizedPapers/Geometry/JiangPolyanskii2017/ZoneConjecture/Basic.lean`.
-/

namespace InnerProductGeometry

open scoped RealInnerProductSpace BigOperators
open NormedSpace

/-- Unit vectors at angle at most `a` from some unit vector in the orthogonal
complement of the line spanned by `u`. For a unit normal `u`, this is the
spherical zone of half-width `a` about the great sphere perpendicular to `u`. -/
@[expose] public def sphericalZone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u : V) (a : ℝ) : Set V :=
  {x ∈ Metric.sphere (0 : V) 1 | ∃ y ∈ Metric.sphere (0 : V) 1,
    y ∈ (ℝ ∙ u)ᗮ ∧ angle x y ≤ a}

/-- A vector belongs to a spherical zone iff it is unit and lies at angle at
most the half-width from some perpendicular unit vector. -/
public theorem mem_sphericalZone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u x : V} {a : ℝ} :
    x ∈ sphericalZone u a ↔ ‖x‖ = 1 ∧ ∃ y : V, ‖y‖ = 1 ∧ ⟪y, u⟫ = 0 ∧ angle x y ≤ a := by
  simp only [sphericalZone, Set.mem_ofPred_eq, mem_sphere_zero_iff_norm,
    Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- The unoriented normal lines admit one cyclic turn in an orthonormal plane,
with each consecutive gap equal to the sum of the adjacent half-widths.
The endpoint at `pi` records the wrap-around, including a singleton's full turn.
Under positive half-widths the gap equations force strict cyclic ordering. -/
@[expose] public def CyclicZoneNormals {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (u : Fin n → V) (a : Fin n → ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (v w : V) (t : Fin (n + 1) → ℝ),
    ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫ = 0 ∧ t 0 = 0 ∧ t (Fin.last n) = Real.pi ∧
    ∀ i : Fin n,
      (u (σ i) = Real.cos (t i.castSucc) • v + Real.sin (t i.castSucc) • w ∨
        u (σ i) = -(Real.cos (t i.castSucc) • v + Real.sin (t i.castSucc) • w)) ∧
      t i.succ - t i.castSucc = a (σ i) + a (σ (finRotate n i))

/-- Changing the sign of a normal does not change its spherical zone. -/
@[simp] public theorem sphericalZone_neg_normal {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (u : V) (a : ℝ) :
    sphericalZone (-u) a = sphericalZone u a := by
  ext x
  simp [mem_sphericalZone, inner_neg_right]

namespace ZoneProof

noncomputable section

private lemma unit_ne_zero {V : Type*} [NormedAddCommGroup V] {u : V} (h : ‖u‖ = 1) : u ≠ 0 := by
  intro he
  rw [he, norm_zero] at h
  exact zero_ne_one h

private lemma zone_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x u : V) (a : ℝ) :
    |angle x (-u) - Real.pi / 2| ≤ a ↔ |angle x u - Real.pi / 2| ≤ a := by
  rw [angle_neg_right]
  have h : Real.pi - angle x u - Real.pi / 2 = -(angle x u - Real.pi / 2) := by ring
  rw [h, abs_neg]

private lemma zone_mono {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x u v : V} {a b : ℝ}
    (huv : angle v u + a ≤ b) (hx : |angle x u - Real.pi / 2| ≤ a) :
    |angle x v - Real.pi / 2| ≤ b := by
  rw [abs_le] at hx ⊢
  have h₁ := angle_le_angle_add_angle x v u
  have h₂ := angle_le_angle_add_angle x u v
  rw [angle_comm u v] at h₂
  constructor <;> linarith

private lemma sine_identity (a b : ℝ) :
    Real.sin (a + b) ^ 2 + Real.sin a ^ 2 - Real.sin b ^ 2 =
      2 * Real.sin (a + b) * Real.sin a * Real.cos b := by
  rw [Real.sin_add]
  linear_combination (Real.sin b)^2 * Real.sin_sq_add_cos_sq a -
    (Real.sin a)^2 * Real.sin_sq_add_cos_sq b

private lemma angle_le_of_cos_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V} {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ Real.pi)
    (h : Real.cos b ≤ Real.cos (angle x y)) : angle x y ≤ b := by
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨hb, hb'⟩
    ⟨angle_nonneg x y, angle_le_pi x y⟩).mp h

private lemma cap_estimate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u w : V} {a A : ℝ} (hu : ‖u‖ = 1)
    (ha : 0 < a) (haA : a ≤ A) (hA : A ≤ Real.pi / 2)
    (hw : Real.sin A ≤ ‖w‖)
    (hr : ‖w - Real.sin a • u‖ ≤ Real.sin (A - a)) :
    angle w u ≤ A - a ∧
      (angle w u = A - a → ‖w‖ = Real.sin A ∧
        ‖w - Real.sin a • u‖ = Real.sin (A - a)) := by
  have ha' : a ≤ Real.pi / 2 := haA.trans hA
  have hA0 : 0 < A := ha.trans_le haA
  have hb0 : 0 ≤ A - a := sub_nonneg.mpr haA
  have hb' : A - a ≤ Real.pi / 2 := by linarith
  have sa := Real.sin_pos_of_pos_of_lt_pi ha (lt_of_le_of_lt ha' (by linarith [Real.pi_pos]))
  have sA := Real.sin_pos_of_pos_of_lt_pi hA0 (lt_of_le_of_lt hA (by linarith [Real.pi_pos]))
  have sb := Real.sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith [Real.pi_pos])
  have ca := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ha'⟩
  have cb := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb'⟩
  have ht : 0 < ‖w‖ := sA.trans_le hw
  have hid := sine_identity a (A - a)
  have hadd : a + (A - a) = A := by ring
  rw [hadd] at hid
  have hsin : Real.sin A = Real.sin a * Real.cos (A - a) +
      Real.cos a * Real.sin (A - a) := by
    rw [← Real.sin_add, hadd]
  have hl : Real.sin a * Real.cos (A - a) ≤ Real.sin A := by
    nlinarith [mul_nonneg ca sb]
  have hnorm : ‖w - Real.sin a • u‖ ^ 2 =
      ‖w‖ ^ 2 + Real.sin a ^ 2 -
        2 * ‖w‖ * Real.sin a * Real.cos (angle w u) := by
    rw [norm_sub_pow_two_real, norm_smul, hu, Real.norm_eq_abs,
      abs_of_pos sa, mul_one, real_inner_smul_right,
      ← cos_angle_mul_norm_mul_norm, hu]
    ring
  have hrsq : ‖w - Real.sin a • u‖ ^ 2 ≤ Real.sin (A - a) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hp : 0 ≤ (‖w‖ - Real.sin A) *
      (‖w‖ + Real.sin A - 2 * Real.sin a * Real.cos (A - a)) :=
    mul_nonneg (sub_nonneg.mpr hw) (by linarith)
  have hcos : Real.cos (A - a) ≤ Real.cos (angle w u) := by
    have hmul : 0 < 2 * ‖w‖ * Real.sin a := by positivity
    nlinarith only [hid, hnorm, hrsq, hp, hmul]
  refine ⟨angle_le_of_cos_le hb0 (by linarith [Real.pi_pos]) hcos, ?_⟩
  intro he
  rw [he] at hnorm
  have hte : ‖w‖ = Real.sin A := by
    by_contra hne
    have hgt : Real.sin A < ‖w‖ := lt_of_le_of_ne hw (Ne.symm hne)
    have hp' : 0 < (‖w‖ - Real.sin A) *
        (‖w‖ + Real.sin A - 2 * Real.sin a * Real.cos (A - a)) :=
      mul_pos (sub_pos.mpr hgt) (by linarith)
    nlinarith only [hid, hnorm, hrsq, hp']
  refine ⟨hte, ?_⟩
  have : ‖w - Real.sin a • u‖ ^ 2 = Real.sin (A - a) ^ 2 := by
    rw [hte] at hnorm
    linarith only [hnorm, hid]
  exact (sq_eq_sq₀ (norm_nonneg _) sb).mp this

private lemma cap_estimate_strict
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u w : V} {a A : ℝ} (hu : ‖u‖ = 1)
    (ha : 0 < a) (haA : a ≤ A) (hA : A ≤ Real.pi / 2)
    (hw : Real.sin A < ‖w‖)
    (hr : ‖w - Real.sin a • u‖ ≤ Real.sin (A - a)) : angle w u < A - a := by
  obtain ⟨h, he⟩ := cap_estimate hu ha haA hA hw.le hr
  exact lt_of_le_of_ne h (fun h' => (ne_of_gt hw) (he h').1)

private lemma outside_of_inner
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u w : V} {a : ℝ} (hu : ‖u‖ = 1)
    (ha : 0 < a) (ha' : a ≤ Real.pi / 2) (hw0 : w ≠ 0) (hw : ‖w‖ < 1)
    (hi : Real.sin a ≤ ⟪w, u⟫) :
    ¬ |angle (normalize w) u - Real.pi / 2| ≤ a := by
  have sa := Real.sin_pos_of_pos_of_lt_pi ha (lt_of_le_of_lt ha' (by linarith [Real.pi_pos]))
  have ht := norm_pos_iff.mpr hw0
  have hc : Real.cos (Real.pi / 2 - a) < Real.cos (angle w u) := by
    rw [Real.cos_pi_div_two_sub, cos_angle, hu, mul_one]
    apply (lt_div_iff₀ ht).mpr
    nlinarith only [sa, hw, hi]
  have hab : angle w u < Real.pi / 2 - a :=
    (Real.strictAntiOn_cos.lt_iff_gt
      ⟨by linarith, by linarith [Real.pi_pos]⟩
      ⟨angle_nonneg w u, angle_le_pi w u⟩).mp hc
  rw [angle_normalize_left, abs_le]
  intro h
  linarith [h.1]

private def CoversOn
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (u : ι → V) : Prop :=
  ∀ x : V, ‖x‖ = 1 → ∃ i ∈ s, |angle x (u i) - Real.pi / 2| ≤ a i

private lemma covers_signs
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} {s : Finset ι} {a : ι → ℝ} {u v : ι → V}
    (h : ∀ i, v i = u i ∨ v i = -u i) (hc : CoversOn s a u) : CoversOn s a v := by
  intro x hx
  obtain ⟨i, hi, hz⟩ := hc x hx
  refine ⟨i, hi, ?_⟩
  rcases h i with he | he
  · simpa [he] using hz
  · simpa [he, zone_neg] using hz

private lemma signed_maximum
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Finite ι] (s : Finset ι) (a : ι → ℝ) (u : ι → V)
    (ha : ∀ i ∈ s, 0 < a i) (ha' : ∀ i ∈ s, a i ≤ Real.pi / 2)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) :
    ∃ v : ι → V, (∀ i, v i = u i ∨ v i = -u i) ∧
      ∀ i ∈ s, Real.sin (a i) ≤ ⟪∑ j ∈ s, Real.sin (a j) • v j, v i⟫ := by
  classical
  let _ := Fintype.ofFinite ι
  let f (e : ι → Bool) (i : ι) : V := if e i then u i else -u i
  let W (e : ι → Bool) : V := ∑ i ∈ s, Real.sin (a i) • f e i
  obtain ⟨e, _, he⟩ := Finset.exists_max_image Finset.univ (fun e => ‖W e‖)
    (Finset.univ_nonempty : (Finset.univ : Finset (ι → Bool)).Nonempty)
  refine ⟨f e, fun i => ?_, fun i hi => ?_⟩
  · dsimp [f]
    cases e i <;> simp
  · have hf : ‖f e i‖ = 1 := by
      dsimp [f]
      cases e i <;> simp [hu i hi]
    have hflip : W (Function.update e i (!(e i))) = W e - (2 : ℝ) • (Real.sin (a i) • f e i) := by
      have hh : (fun j => Real.sin (a j) • f (Function.update e i (!(e i))) j) =
          Function.update (fun j => Real.sin (a j) • f e j) i
            (-(Real.sin (a i) • f e i)) := by
        funext j
        by_cases hj : j = i
        · subst j
          dsimp [f]
          cases e i <;> simp
        · simp [f, hj]
      dsimp [W]
      rw [hh, Finset.sum_update_of_mem hi, Finset.sdiff_singleton_eq_erase]
      have hs := Finset.sum_erase_add s (fun j => Real.sin (a j) • f e j) hi
      rw [← hs]
      module
    have hb := he (Function.update e i (!(e i))) (Finset.mem_univ _)
    rw [hflip] at hb
    have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    have sa := Real.sin_pos_of_pos_of_lt_pi (ha i hi)
      (lt_of_le_of_lt (ha' i hi) (by linarith [Real.pi_pos]))
    simp only [norm_sub_pow_two_real, norm_smul, hf, Real.norm_eq_abs,
      abs_of_pos sa, real_inner_smul_right, mul_one] at hb2
    norm_num at hb2
    change Real.sin (a i) ≤ ⟪W e, f e i⟫
    nlinarith only [hb2, sa]

private lemma minimal_excess
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} {s : Finset ι} {a : ι → ℝ}
    {u : ι → V} (ha : ∀ i ∈ s, 0 < a i) (hA : ∑ i ∈ s, a i ≤ Real.pi / 2)
    (hu : ∀ i ∈ s, ‖u i‖ = 1)
    (hex : ∃ t ⊆ s, Real.sin (∑ i ∈ t, a i) < ‖∑ i ∈ t, Real.sin (a i) • u i‖) :
    ∃ t ⊆ s, 1 < t.card ∧
      Real.sin (∑ i ∈ t, a i) < ‖∑ i ∈ t, Real.sin (a i) • u i‖ ∧
      ∀ i ∈ t, ‖(∑ j ∈ t, Real.sin (a j) • u j) - Real.sin (a i) • u i‖ ≤
        Real.sin ((∑ j ∈ t, a j) - a i) := by
  classical
  let T := s.powerset.filter (fun t =>
    Real.sin (∑ i ∈ t, a i) < ‖∑ i ∈ t, Real.sin (a i) • u i‖)
  have hT : T.Nonempty := by
    obtain ⟨t, hts, ht⟩ := hex
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hts, ht⟩⟩
  obtain ⟨t, ht, hmin⟩ := T.exists_min_image Finset.card hT
  obtain ⟨hts, ht⟩ := Finset.mem_filter.mp ht
  have hts' : t ⊆ s := Finset.mem_powerset.mp hts
  have htcard : 1 < t.card := by
    by_contra hh
    have hh' : t.card ≤ 1 := le_of_not_gt hh
    rcases t.eq_empty_or_nonempty with he | ⟨i, hi⟩
    · simp [he] at ht
    · have he : t = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi, fun j hj => Finset.card_le_one.mp hh' j hj i hi⟩
      rw [he] at ht
      have hi : i ∈ s := hts' hi
      have sai : 0 < Real.sin (a i) := Real.sin_pos_of_pos_of_lt_pi (ha i hi)
        (lt_of_le_of_lt
          ((Finset.single_le_sum (fun i hi => (ha i hi).le) hi).trans hA)
          (by linarith [Real.pi_pos]))
      simp [norm_smul, hu i hi, Real.norm_eq_abs, abs_of_pos sai] at ht
  refine ⟨t, hts', htcard, ht, fun i hi => ?_⟩
  have hle : ‖∑ j ∈ t.erase i, Real.sin (a j) • u j‖ ≤
      Real.sin (∑ j ∈ t.erase i, a j) := by
    by_contra hn
    have hm : t.erase i ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hts'), lt_of_not_ge hn⟩
    have := hmin _ hm
    have := Finset.card_erase_lt_of_mem hi
    omega
  simpa only [Finset.sum_erase_eq_sub hi] using hle

private def mergedSet {ι : Type*} [DecidableEq ι] (s t : Finset ι) (j : ι) : Finset ι :=
  insert j (s \ t)

private lemma merge_sum {ι : Type*} [DecidableEq ι] {s t : Finset ι} {j : ι}
    (hts : t ⊆ s) (hj : j ∈ t) (a : ι → ℝ) (b : ℝ) :
    ∑ i ∈ mergedSet s t j, Function.update a j b i =
      b + ((∑ i ∈ s, a i) - ∑ i ∈ t, a i) := by
  have hj' : j ∉ s \ t := by simp [hj]
  rw [mergedSet, Finset.sum_insert hj']
  simp only [Function.update_self]
  congr 1
  calc
    ∑ i ∈ s \ t, Function.update a j b i = ∑ i ∈ s \ t, a i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Function.update_of_ne (by intro he; subst i; exact hj' hi) _ _
    _ = (∑ i ∈ s, a i) - ∑ i ∈ t, a i :=
      eq_sub_iff_add_eq.mpr (Finset.sum_sdiff hts)

private lemma merge_card {ι : Type*} [DecidableEq ι] {s t : Finset ι} {j : ι}
    (hts : t ⊆ s) (hj : j ∈ t) (ht : 1 < t.card) :
    (mergedSet s t j).card < s.card := by
  have hj' : j ∉ s \ t := by simp [hj]
  rw [mergedSet, Finset.card_insert_of_notMem hj', Finset.card_sdiff_of_subset hts]
  have := Finset.card_le_card hts
  omega

private lemma merge_valid
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [DecidableEq ι] {s t : Finset ι} {j : ι}
    {a : ι → ℝ} {u : ι → V} {z : V} {b : ℝ} (hj : j ∈ t)
    (ha : ∀ i ∈ s, 0 < a i) (hu : ∀ i ∈ s, ‖u i‖ = 1)
    (hb : 0 < b) (hz : ‖z‖ = 1)
    (hc : ∀ i ∈ t, angle z (u i) + a i ≤ b) (hcover : CoversOn s a u) :
    (∀ i ∈ mergedSet s t j, 0 < Function.update a j b i) ∧
    (∀ i ∈ mergedSet s t j, ‖Function.update u j z i‖ = 1) ∧
    CoversOn (mergedSet s t j) (Function.update a j b) (Function.update u j z) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa using hb
    · have hij : i ≠ j := by intro he; subst i; exact (Finset.mem_sdiff.mp hi).2 hj
      simpa [Function.update_of_ne hij] using ha i (Finset.mem_sdiff.mp hi).1
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa using hz
    · have hij : i ≠ j := by intro he; subst i; exact (Finset.mem_sdiff.mp hi).2 hj
      simpa [Function.update_of_ne hij] using hu i (Finset.mem_sdiff.mp hi).1
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := hcover x hx
    by_cases hit : i ∈ t
    · refine ⟨j, Finset.mem_insert_self _ _, ?_⟩
      simpa using zone_mono (hc i hit) hxi
    · have hij : i ≠ j := by intro he; subst i; exact hit hj
      refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hi, hit⟩), ?_⟩
      simpa [Function.update_of_ne hij] using hxi

private lemma width_bound
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Nontrivial V] {ι : Type*} [Finite ι] (s : Finset ι)
    (a : ι → ℝ) (u : ι → V) (ha : ∀ i ∈ s, 0 < a i)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) (hc : CoversOn s a u) :
    Real.pi / 2 ≤ ∑ i ∈ s, a i := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s a u with
  | ind n ih =>
    by_contra hbad
    have hA : ∑ i ∈ s, a i < Real.pi / 2 := lt_of_not_ge hbad
    obtain ⟨x, hx⟩ := exists_norm_eq (E := V) (show (0 : ℝ) ≤ 1 by norm_num)
    obtain ⟨j, hj, _⟩ := hc x hx
    have hne : s.Nonempty := ⟨j, hj⟩
    have hA0 : 0 < ∑ i ∈ s, a i := Finset.sum_pos ha hne
    have ha' : ∀ i ∈ s, a i ≤ Real.pi / 2 := fun i hi =>
      (Finset.single_le_sum (fun i hi => (ha i hi).le) hi).trans hA.le
    obtain ⟨v, hv, hvmax⟩ := signed_maximum s a u ha ha' hu
    have hvnorm : ∀ i ∈ s, ‖v i‖ = 1 := by
      intro i hi
      rcases hv i with h | h <;> simp [h, hu i hi]
    have hvc := covers_signs hv hc
    let w := ∑ i ∈ s, Real.sin (a i) • v i
    have hw0 : w ≠ 0 := by
      intro he
      have := hvmax j hj
      change Real.sin (a j) ≤ ⟪w, v j⟫ at this
      rw [he, inner_zero_left] at this
      exact (not_le_of_gt (Real.sin_pos_of_pos_of_lt_pi (ha j hj)
        (lt_of_le_of_lt (ha' j hj) (by linarith [Real.pi_pos])))) this
    have hw : 1 ≤ ‖w‖ := by
      by_contra hnw
      obtain ⟨i, hi, hzi⟩ := hvc (normalize w) (norm_normalize hw0)
      exact outside_of_inner (hvnorm i hi) (ha i hi) (ha' i hi) hw0
        (lt_of_not_ge hnw) (hvmax i hi) hzi
    have hsA : Real.sin (∑ i ∈ s, a i) < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) le_rfl hA
    obtain ⟨t, hts, htcard, ht, htr⟩ := minimal_excess ha hA.le hvnorm
      ⟨s, Finset.Subset.refl s, hsA.trans_le hw⟩
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
    have htA : (∑ i ∈ t, a i) ≤ Real.pi / 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hts (fun i hi _ => (ha i hi).le)).trans hA.le
    have ht0 : 0 < ∑ i ∈ t, a i := Finset.sum_pos (fun i hi => ha i (hts hi)) ⟨k, hk⟩
    let z := normalize (∑ i ∈ t, Real.sin (a i) • v i)
    have hz : ‖z‖ = 1 := norm_normalize (by
      intro he
      rw [he, norm_zero] at ht
      exact (not_lt_of_ge (Real.sin_pos_of_pos_of_lt_pi ht0
        (lt_of_le_of_lt htA (by linarith [Real.pi_pos]))).le) ht)
    have hcaps : ∀ i ∈ t, angle z (v i) + a i ≤ ∑ j ∈ t, a j := by
      intro i hi
      have h := (cap_estimate (hvnorm i (hts hi)) (ha i (hts hi))
        (Finset.single_le_sum (fun j hj => (ha j (hts hj)).le) hi) htA ht.le (htr i hi)).1
      simpa only [z, angle_normalize_left, le_sub_iff_add_le] using h
    obtain ⟨ha2, hu2, hc2⟩ := merge_valid hk ha hvnorm ht0 hz hcaps hvc
    have hh := ih (mergedSet s t k).card (by rw [← hn]; exact merge_card hts hk htcard)
      (mergedSet s t k) (Function.update a k (∑ i ∈ t, a i))
      (Function.update v k z) ha2 hu2 hc2 rfl
    rw [merge_sum hts hk] at hh
    linarith

private def Unshrinkable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (u : ι → V) : Prop :=
  ∀ t ⊆ s, t.Nonempty → ∀ z : V, ‖z‖ = 1 → ∀ b : ℝ,
    (∀ i ∈ t, angle z (u i) + a i ≤ b) → (∑ i ∈ t, a i) ≤ b

private lemma equality_unshrinkable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Nontrivial V] {ι : Type*} [Finite ι]
    {s : Finset ι} {a : ι → ℝ} {u : ι → V}
    (ha : ∀ i ∈ s, 0 < a i) (hu : ∀ i ∈ s, ‖u i‖ = 1)
    (hc : CoversOn s a u) (hA : ∑ i ∈ s, a i = Real.pi / 2) :
    Unshrinkable s a u := by
  classical
  intro t hts ht z hz b hb
  obtain ⟨j, hj⟩ := ht
  have hb0 : 0 < b := lt_of_lt_of_le
    (by linarith [angle_nonneg z (u j), ha j (hts hj)]) (hb j hj)
  obtain ⟨ha2, hu2, hc2⟩ := merge_valid hj ha hu hb0 hz hb hc
  have h := width_bound _ _ _ ha2 hu2 hc2
  rw [merge_sum hts hj, hA] at h
  linarith

private lemma unshrinkable_subset
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} {s t : Finset ι} {a : ι → ℝ} {u : ι → V}
    (h : Unshrinkable s a u) (hts : t ⊆ s) : Unshrinkable t a u := by
  intro q hqt hq z hz b hb
  exact h q (hqt.trans hts) hq z hz b hb

private lemma unshrinkable_strict
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} {s : Finset ι} {a : ι → ℝ} {u : ι → V}
    (h : Unshrinkable s a u) (hs : s.Nonempty) {z : V} (hz : ‖z‖ = 1)
    (hb : ∀ i ∈ s, angle z (u i) + a i < ∑ j ∈ s, a j) : False := by
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => angle z (u i) + a i) hs
  have hh := h s (Finset.Subset.refl _) hs z hz _ hmax
  exact (not_le_of_gt (hb i hi)) hh

private lemma subset_norm_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*} {s : Finset ι}
    {a : ι → ℝ} {u : ι → V} (ha : ∀ i ∈ s, 0 < a i)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) (hA : ∑ i ∈ s, a i ≤ Real.pi / 2)
    (hc : Unshrinkable s a u) :
    ∀ t ⊆ s, ‖∑ i ∈ t, Real.sin (a i) • u i‖ ≤ Real.sin (∑ i ∈ t, a i) := by
  classical
  intro t hts
  by_contra hh
  obtain ⟨q, hqs, hqcard, hq, hqr⟩ := minimal_excess ha hA hu ⟨t, hts, lt_of_not_ge hh⟩
  have hqne : q.Nonempty := Finset.card_pos.mp (by omega)
  have hq0 : 0 < ∑ i ∈ q, a i := Finset.sum_pos (fun i hi => ha i (hqs hi)) hqne
  have hqA : ∑ i ∈ q, a i ≤ Real.pi / 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hqs (fun i hi _ => (ha i hi).le)).trans hA
  have hw0 : (∑ i ∈ q, Real.sin (a i) • u i) ≠ 0 := by
    intro he
    rw [he, norm_zero] at hq
    exact (not_lt_of_ge (Real.sin_pos_of_pos_of_lt_pi hq0
      (lt_of_le_of_lt hqA (by linarith [Real.pi_pos]))).le) hq
  apply unshrinkable_strict (unshrinkable_subset hc hqs) hqne (norm_normalize hw0)
  intro i hi
  have h := cap_estimate_strict (hu i (hqs hi)) (ha i (hqs hi))
    (Finset.single_le_sum (fun i hi => (ha i (hqs hi)).le) hi) hqA hq (hqr i hi)
  simpa only [angle_normalize_left, lt_sub_iff_add_lt] using h

private lemma tight_erase
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {a : ι → ℝ} {u : ι → V} (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) (hA : ∑ i ∈ s, a i ≤ Real.pi / 2)
    (hc : Unshrinkable s a u)
    (hw : ‖∑ i ∈ s, Real.sin (a i) • u i‖ = Real.sin (∑ i ∈ s, a i)) :
    ∃ i ∈ s, ‖∑ j ∈ s.erase i, Real.sin (a j) • u j‖ =
      Real.sin (∑ j ∈ s.erase i, a j) := by
  classical
  have hA0 := Finset.sum_pos ha hs
  have hw0 : (∑ i ∈ s, Real.sin (a i) • u i) ≠ 0 := by
    intro he
    rw [he, norm_zero] at hw
    exact (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hA0
      (lt_of_le_of_lt hA (by linarith [Real.pi_pos])))) hw.symm
  have hb := subset_norm_bound ha hu hA hc
  by_contra hn
  push Not at hn
  apply unshrinkable_strict hc hs (norm_normalize hw0)
  intro i hi
  have hr := hb (s.erase i) (Finset.erase_subset _ _)
  rw [Finset.sum_erase_eq_sub hi, Finset.sum_erase_eq_sub hi] at hr
  obtain ⟨hle, heq⟩ := cap_estimate (hu i hi) (ha i hi)
    (Finset.single_le_sum (fun i hi => (ha i hi).le) hi) hA hw.ge hr
  have hlt : angle (∑ i ∈ s, Real.sin (a i) • u i) (u i) < (∑ i ∈ s, a i) - a i :=
    lt_of_le_of_ne hle (fun he => hn i hi (by
      simpa only [Finset.sum_erase_eq_sub hi] using (heq he).2))
  simpa only [angle_normalize_left, lt_sub_iff_add_lt] using hlt

private lemma two_tight_angles
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p q : V} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≤ Real.pi / 2) (hp : ‖p‖ = Real.sin a) (hq : ‖q‖ = Real.sin b)
    (hpq : ‖p + q‖ = Real.sin (a + b)) :
    angle (p + q) p = b ∧ angle (p + q) q = a ∧ angle p q = a + b := by
  have sa := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have sb := Real.sin_pos_of_pos_of_lt_pi hb (by linarith [Real.pi_pos])
  have sab := Real.sin_pos_of_pos_of_lt_pi (add_pos ha hb)
    (lt_of_le_of_lt hab (by linarith [Real.pi_pos]))
  have p0 : p ≠ 0 := norm_pos_iff.mp (by simpa [hp] using sa)
  have q0 : q ≠ 0 := norm_pos_iff.mp (by simpa [hq] using sb)
  have pq0 : p + q ≠ 0 := norm_pos_iff.mp (by simpa [hpq] using sab)
  have hcos : Real.cos (angle (p + q) p) = Real.cos b := by
    have h := norm_sub_pow_two_real (p + q) p
    have hid := sine_identity a b
    rw [add_sub_cancel_left, hq, hpq, hp, ← cos_angle_mul_norm_mul_norm, hpq, hp] at h
    have hpos : 0 < 2 * Real.sin (a + b) * Real.sin a := by positivity
    nlinarith only [h, hid, hpos]
  have hpang : angle (p + q) p = b := Real.injOn_cos
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨hb.le, by linarith [Real.pi_pos]⟩ hcos
  have hcos' : Real.cos (angle (p + q) q) = Real.cos a := by
    have h := norm_sub_pow_two_real (p + q) q
    have hid := sine_identity b a
    rw [add_comm b a] at hid
    rw [add_sub_cancel_right, hp, hpq, hq, ← cos_angle_mul_norm_mul_norm, hpq, hq] at h
    have hpos : 0 < 2 * Real.sin (a + b) * Real.sin b := by positivity
    nlinarith only [h, hid, hpos]
  have hqang : angle (p + q) q = a := Real.injOn_cos
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨ha.le, by linarith [Real.pi_pos]⟩ hcos'
  refine ⟨hpang, hqang, ?_⟩
  have h := angle_eq_angle_add_add_angle_add p q0
  rw [angle_comm p (p + q), angle_comm q (p + q), hpang, hqang] at h
  simpa [add_comm] using h

private lemma not_mem_line_of_angle
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (h0 : 0 < angle x y) (hpi : angle x y < Real.pi) :
    y ∉ Submodule.span ℝ {x} := by
  rw [Submodule.mem_span_singleton]
  rintro ⟨r, hr⟩
  rcases lt_trichotomy r 0 with hn | he | hp
  · rw [← hr, angle_smul_right_of_neg _ _ hn, angle_self_neg_of_ne_zero hx] at hpi
    exact lt_irrefl _ hpi
  · subst r
    simp only [zero_smul] at hr
    exact hy hr.symm
  · rw [← hr, angle_smul_right_of_pos _ _ hp, angle_self hx] at h0
    exact lt_irrefl _ h0

private lemma angle_equality_in_subspace
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Submodule ℝ V} {p q w : V}
    (hp : p ∈ S) (hq : q ∈ S) (hw : w ∉ S) (hq0 : q ≠ 0) (hp0 : p ≠ 0)
    (hpi : angle w p ≠ Real.pi)
    (he : angle w p = angle w q + angle q p) : angle q p = 0 := by
  have hm := (angle_eq_angle_add_angle_iff hq0).mp he
  obtain hm | hm := hm
  · exact (hpi hm).elim
  rw [Submodule.mem_span_pair] at hm
  obtain ⟨c, d, hcd⟩ := hm
  have hc : c = 0 := by
    by_contra hc
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    have hh : (c : ℝ) • w = q - (d : ℝ) • p := by
      change (c : ℝ) • w + (d : ℝ) • p = q at hcd
      rw [← hcd]
      module
    have hm : (c : ℝ) • w ∈ S := by
      rw [hh]
      exact S.sub_mem hq (S.smul_mem _ hp)
    exact hw ((Submodule.smul_mem_iff S hc').mp hm)
  subst c
  simp only [zero_smul, zero_add] at hcd
  have hd : d ≠ 0 := by intro he; subst d; simp at hcd; exact hq0 hcd.symm
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hd)
  rw [← hcd]
  change angle ((d : ℝ) • p) p = 0
  rw [angle_smul_left_of_pos _ _ hd', angle_self hp0]

private lemma move_towards
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w u : V} (hw : w ≠ 0) (hu : u ≠ 0)
    (hangle : 0 < angle w u) (hpi : angle w u < Real.pi)
    {e : ℝ} (he : 0 < e) :
    w + e • u ≠ 0 ∧ angle (w + e • u) u < angle w u := by
  have hun := not_mem_line_of_angle hw hu hangle hpi
  have hwn : w + e • u ≠ 0 := by
    intro hz
    have hm : e • u ∈ Submodule.span ℝ {w} := by
      have heq : e • u = -w := by rw [eq_neg_iff_add_eq_zero]; simpa [add_comm] using hz
      rw [heq]
      exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self w)
    exact hun ((Submodule.smul_mem_iff _ he.ne').mp hm)
  have hpos : 0 < angle w (w + e • u) := by
    apply lt_of_le_of_ne (angle_nonneg _ _)
    intro hz
    obtain ⟨_, r, hr, hrr⟩ := angle_eq_zero_iff.mp hz.symm
    have hm : e • u ∈ Submodule.span ℝ {w} := by
      have heq : e • u = r • w - w := by rw [← hrr]; module
      rw [heq]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
        (Submodule.mem_span_singleton_self w)
    exact hun ((Submodule.smul_mem_iff _ he.ne').mp hm)
  have hh := angle_eq_angle_add_add_angle_add w (smul_ne_zero he.ne' hu)
  rw [angle_smul_right_of_pos _ _ he, angle_smul_left_of_pos _ _ he,
    angle_comm u (w + e • u)] at hh
  exact ⟨hwn, by linarith⟩

private lemma perturb_cap
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}
    {a : ι → ℝ} {u : ι → V} {w : V}
    (hi : i ∈ s) (hu : ∀ j ∈ s, ‖u j‖ = 1) (hw : w ≠ 0)
    (hc : Unshrinkable s a u)
    (ht : ∀ j ∈ s.erase i, angle w (u j) + a j < ∑ k ∈ s, a k)
    (hwi : angle w (u i) + a i = ∑ k ∈ s, a k)
    (hangle : 0 < angle w (u i)) (hpi : angle w (u i) < Real.pi) : False := by
  have hev : ∀ᶠ e : ℝ in nhds 0,
      ∀ j ∈ s.erase i, angle (w + e • u i) (u j) + a j < ∑ k ∈ s, a k := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hf : ContinuousAt (fun e : ℝ => angle (w + e • u i) (u j) + a j) 0 := by
      have hpair : ContinuousAt (fun e : ℝ => (w + e • u i, u j)) 0 := by fun_prop
      have hh := (continuousAt_angle (by simpa using hw)
        (unit_ne_zero (hu j (Finset.mem_of_mem_erase hj)))).comp hpair
      have hh' : ContinuousAt (fun e : ℝ => angle (w + e • u i) (u j)) 0 := by
        exact hh
      exact ContinuousAt.add hh' continuousAt_const
    exact hf.eventually_lt_const (by simpa using ht j hj)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  have he : 0 < δ / 2 := by linarith
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he]
    linarith
  obtain ⟨hz0, hzang⟩ := move_towards hw (unit_ne_zero (hu i hi)) hangle hpi he
  apply unshrinkable_strict hc ⟨i, hi⟩ (norm_normalize hz0)
  intro j hj
  rw [angle_normalize_left]
  by_cases hji : j = i
  · subst j
    linarith
  · exact hball hmem j (Finset.mem_erase.mpr ⟨hji, hj⟩)

private lemma small_span {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*}
    (s : Finset ι) (u : ι → V) (hs : s.card ≤ 2) :
    ∃ S : Submodule ℝ V, Module.finrank ℝ S ≤ 2 ∧ ∀ i ∈ s, u i ∈ S := by
  classical
  refine ⟨Submodule.span ℝ (↑(s.image u) : Set V), ?_, ?_⟩
  · exact (finrank_span_finset_le_card (R := ℝ) (s.image u)).trans
      ((Finset.card_image_le).trans hs)
  · intro i hi
    exact Submodule.subset_span (Finset.mem_image_of_mem u hi)

private lemma tight_coplanar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) (u : ι → V)
    (ha : ∀ i ∈ s, 0 < a i) (hu : ∀ i ∈ s, ‖u i‖ = 1)
    (hA : ∑ i ∈ s, a i ≤ Real.pi / 2) (hc : Unshrinkable s a u)
    (hw : ‖∑ i ∈ s, Real.sin (a i) • u i‖ = Real.sin (∑ i ∈ s, a i)) :
    ∃ S : Submodule ℝ V, Module.finrank ℝ S ≤ 2 ∧ ∀ i ∈ s, u i ∈ S := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hsmall : s.card ≤ 2
    · exact small_span s u hsmall
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi, htight⟩ := tight_erase hs ha hu hA hc hw
    let t := s.erase i
    have hts : t ⊆ s := Finset.erase_subset _ _
    have htcard : 1 < t.card := by dsimp [t]; rw [Finset.card_erase_of_mem hi]; omega
    have htne : t.Nonempty := Finset.card_pos.mp (by omega)
    have hat : ∀ j ∈ t, 0 < a j := fun j hj => ha j (hts hj)
    have hut : ∀ j ∈ t, ‖u j‖ = 1 := fun j hj => hu j (hts hj)
    have htA : ∑ j ∈ t, a j ≤ Real.pi / 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hts (fun j hj _ => (ha j hj).le)).trans hA
    have htc := unshrinkable_subset hc hts
    obtain ⟨S, hSdim, hSmem⟩ := ih t.card (by rw [← hn]; exact Finset.card_erase_lt_of_mem hi)
      t hat hut htA htc htight rfl
    by_cases hui : u i ∈ S
    · refine ⟨S, hSdim, fun j hj => ?_⟩
      by_cases hji : j = i
      · simpa [hji] using hui
      · exact hSmem j (Finset.mem_erase.mpr ⟨hji, hj⟩)
    exfalso
    let p := ∑ j ∈ t, Real.sin (a j) • u j
    let q := Real.sin (a i) • u i
    let A := ∑ j ∈ t, a j
    have hA0 : 0 < A := Finset.sum_pos hat htne
    have hai := ha i hi
    have hsum : A + a i = ∑ j ∈ s, a j := Finset.sum_erase_add _ _ hi
    have hp : ‖p‖ = Real.sin A := htight
    have sai : 0 < Real.sin (a i) := Real.sin_pos_of_pos_of_lt_pi hai (by linarith [Real.pi_pos])
    have hq : ‖q‖ = Real.sin (a i) := by simp [q, norm_smul, hu i hi, Real.norm_eq_abs, abs_of_pos sai]
    have hpq : ‖p + q‖ = Real.sin (A + a i) := by
      rw [hsum]
      have he : p + q = ∑ j ∈ s, Real.sin (a j) • u j := Finset.sum_erase_add _ _ hi
      rw [he, hw]
    have hp0 : p ≠ 0 := norm_pos_iff.mp (by
      rw [hp]; exact Real.sin_pos_of_pos_of_lt_pi hA0
        (lt_of_le_of_lt htA (by linarith [Real.pi_pos])))
    have hpq0 : p + q ≠ 0 := norm_pos_iff.mp (by
      rw [hpq]; exact Real.sin_pos_of_pos_of_lt_pi (add_pos hA0 hai) (by linarith [Real.pi_pos]))
    obtain ⟨hangp, hangq, _⟩ := two_tight_angles hA0 hai (by linarith) hp hq hpq
    have hangui : angle (p + q) (u i) = A := by
      simpa only [q, angle_smul_right_of_pos _ _ sai] using hangq
    have hpS : p ∈ S := Submodule.sum_mem S (fun j hj => S.smul_mem _ (hSmem j hj))
    have hpqS : p + q ∉ S := by
      intro hh
      have hqS : q ∈ S := by simpa using S.sub_mem hh hpS
      exact hui ((Submodule.smul_mem_iff S sai.ne').mp hqS)
    have hpb := subset_norm_bound hat hut htA htc
    have hcaps : ∀ j ∈ t, angle p (u j) ≤ A - a j := by
      intro j hj
      have hr := hpb (t.erase j) (Finset.erase_subset _ _)
      rw [Finset.sum_erase_eq_sub hj, Finset.sum_erase_eq_sub hj] at hr
      exact (cap_estimate (hut j hj) (hat j hj)
        (Finset.single_le_sum (fun j hj => (hat j hj).le) hj) htA hp.ge hr).1
    have hstrict : ∀ j ∈ t, angle (p + q) (u j) + a j < ∑ k ∈ s, a k := by
      intro j hj
      have htri := angle_le_angle_add_angle (p + q) p (u j)
      have hjcap := hcaps j hj
      have hjA : a j < A := by
        have hrest : (t.erase j).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hj]; omega)
        have hh := Finset.sum_pos (fun k hk => hat k (Finset.mem_of_mem_erase hk)) hrest
        rw [Finset.sum_erase_eq_sub hj] at hh
        exact sub_pos.mp hh
      have hbound : angle (p + q) (u j) + a j ≤ ∑ k ∈ s, a k := by
        rw [hangp] at htri
        linarith
      apply lt_of_le_of_ne hbound
      intro he
      have htriEq : angle (p + q) (u j) = angle (p + q) p + angle p (u j) := by
        rw [hangp] at htri ⊢
        linarith
      have hzero := angle_equality_in_subspace (hSmem j hj) hpS hpqS hp0
        (unit_ne_zero (hut j hj)) (by linarith [Real.pi_pos, hat j hj]) htriEq
      rw [hzero, hangp] at htriEq
      linarith
    exact perturb_cap hi hu hpq0 hc hstrict (by rw [hangui, hsum])
      (by rw [hangui]; exact hA0) (by rw [hangui]; linarith [Real.pi_pos])

private lemma equality_coplanar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V]
    {ι : Type*} [Finite ι] (s : Finset ι) (a : ι → ℝ) (u : ι → V)
    (ha : ∀ i ∈ s, 0 < a i) (hu : ∀ i ∈ s, ‖u i‖ = 1)
    (hc : CoversOn s a u) (hA : ∑ i ∈ s, a i = Real.pi / 2) :
    ∃ S : Submodule ℝ V, Module.finrank ℝ S ≤ 2 ∧ ∀ i ∈ s, u i ∈ S := by
  classical
  have ha' : ∀ i ∈ s, a i ≤ Real.pi / 2 := fun i hi =>
    (Finset.single_le_sum (fun i hi => (ha i hi).le) hi).trans hA.le
  obtain ⟨v, hv, hmax⟩ := signed_maximum s a u ha ha' hu
  have hvnorm : ∀ i ∈ s, ‖v i‖ = 1 := by
    intro i hi
    rcases hv i with h | h <;> simp [h, hu i hi]
  have hvc := covers_signs hv hc
  have hnv := equality_unshrinkable ha hvnorm hvc hA
  have hb := subset_norm_bound ha hvnorm hA.le hnv s (Finset.Subset.refl _)
  have hs : s.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hA
    linarith [Real.pi_pos]
  obtain ⟨j, hj⟩ := hs
  let w := ∑ i ∈ s, Real.sin (a i) • v i
  have hw0 : w ≠ 0 := by
    intro he
    have hh := hmax j hj
    change Real.sin (a j) ≤ ⟪w, v j⟫ at hh
    rw [he, inner_zero_left] at hh
    exact (not_le_of_gt (Real.sin_pos_of_pos_of_lt_pi (ha j hj)
      (lt_of_le_of_lt (ha' j hj) (by linarith [Real.pi_pos])))) hh
  have hw : 1 ≤ ‖w‖ := by
    by_contra hh
    obtain ⟨i, hi, hzi⟩ := hvc (normalize w) (norm_normalize hw0)
    exact outside_of_inner (hvnorm i hi) (ha i hi) (ha' i hi) hw0
      (lt_of_not_ge hh) (hmax i hi) hzi
  have heq : ‖w‖ = Real.sin (∑ i ∈ s, a i) := by
    rw [hA, Real.sin_pi_div_two] at hb ⊢
    exact le_antisymm hb hw
  obtain ⟨S, hSd, hSm⟩ := tight_coplanar s a v ha hvnorm hA.le hnv heq
  refine ⟨S, hSd, fun i hi => ?_⟩
  rcases hv i with h | h
  · rw [← h]
    exact hSm i hi
  · have hh := S.neg_mem (hSm i hi)
    simpa [h] using hh

private def circle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v w : V) (t : ℝ) : V :=
  Real.cos t • v + Real.sin t • w

private lemma circle_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ = 0)
    (t : ℝ) : ‖circle v w t‖ = 1 := by
  have hwv : ⟪w, v⟫ = 0 := by rw [real_inner_comm, hvw]
  have h : ‖circle v w t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [circle, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, inner_self_eq_one_of_norm_eq_one hv,
      inner_self_eq_one_of_norm_eq_one hw, hvw, hwv, mul_zero,
      zero_add, add_zero, mul_one]
    nlinarith only [Real.sin_sq_add_cos_sq t]
  nlinarith only [h, norm_nonneg (circle v w t)]

private lemma circle_inner
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ = 0)
    (a b : ℝ) : ⟪circle v w a, circle v w b⟫ = Real.cos (a - b) := by
  have hwv : ⟪w, v⟫ = 0 := by rw [real_inner_comm, hvw]
  simp only [circle, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_self_eq_one_of_norm_eq_one hv,
    inner_self_eq_one_of_norm_eq_one hw, hvw, hwv, mul_zero,
    zero_add, add_zero, mul_one, Real.cos_sub]
  ring

private lemma circle_angle
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ = 0)
    {a b : ℝ} (hab : 0 ≤ b - a) (hab' : b - a ≤ Real.pi) :
    angle (circle v w a) (circle v w b) = b - a := by
  rw [angle, circle_norm hv hw hvw, circle_norm hv hw hvw, mul_one, div_one,
    circle_inner hv hw hvw]
  rw [show a - b = -(b - a) by ring, Real.cos_neg]
  exact Real.arccos_cos hab hab'

private lemma circle_rotation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v w : V) (a b : ℝ) :
    circle (circle v w a) (-Real.sin a • v + Real.cos a • w) b = circle v w (a + b) := by
  simp only [circle, Real.cos_add, Real.sin_add]
  module

private lemma circle_frame
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ = 0)
    (a : ℝ) : ‖circle v w a‖ = 1 ∧ ‖-Real.sin a • v + Real.cos a • w‖ = 1 ∧
      ⟪circle v w a, -Real.sin a • v + Real.cos a • w⟫ = 0 := by
  have he : -Real.sin a • v + Real.cos a • w = circle v w (a + Real.pi / 2) := by
    simp [circle, Real.cos_add, Real.sin_add]
  rw [he]
  refine ⟨circle_norm hv hw hvw _, circle_norm hv hw hvw _, ?_⟩
  rw [circle_inner hv hw hvw]
  have hh : a - (a + Real.pi / 2) = -(Real.pi / 2) := by ring
  rw [hh, Real.cos_neg, Real.cos_pi_div_two]

private lemma orthogonalize
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v y : V} (hv : ‖v‖ = 1) (hy : y ∉ Submodule.span ℝ {v}) :
    ∃ w : V, ‖w‖ = 1 ∧ ⟪v, w⟫ = 0 ∧
      w ∈ Submodule.span ℝ {v, y} ∧ y ∈ Submodule.span ℝ {v, w} := by
  let q := y - ⟪v, y⟫ • v
  have hq : q ≠ 0 := by
    intro he
    have he' : y = ⟪v, y⟫ • v := sub_eq_zero.mp he
    exact hy (he' ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  refine ⟨normalize q, norm_normalize hq, ?_, ?_, ?_⟩
  · simp [NormedSpace.normalize, q, inner_sub_right, real_inner_smul_right, hv]
  · apply Submodule.smul_mem
    exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.mem_span_pair]
    refine ⟨⟪v, y⟫, ‖q‖, ?_⟩
    rw [norm_smul_normalize]
    dsimp [q]
    module

private lemma orthogonal_unit
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {v : V} (hv : ‖v‖ = 1)
    (hd : 2 ≤ Module.finrank ℝ V) : ∃ w : V, ‖w‖ = 1 ∧ ⟪v, w⟫ = 0 := by
  let L := Submodule.span ℝ ({v} : Set V)
  have hL : Module.finrank ℝ L = 1 := finrank_span_singleton (unit_ne_zero hv)
  have hdL := L.finrank_add_finrank_orthogonal
  have : Nontrivial Lᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨y, hy⟩ := exists_ne (0 : Lᗮ)
  have hy0 : (y : V) ≠ 0 := by intro he; exact hy (Subtype.ext he)
  refine ⟨normalize (y : V), norm_normalize hy0, ?_⟩
  have hh : ⟪v, (y : V)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  simp [NormedSpace.normalize, real_inner_smul_right, hh]

private lemma orthonormal_span_finrank
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : ⟪v, w⟫ = 0) : Module.finrank ℝ (Submodule.span ℝ {v, w}) = 2 := by
  have horth : Orthonormal ℝ (![v, w] : Fin 2 → V) := by
    simp [orthonormal_vecCons_iff, hv, hw, hvw]
  have hli := horth.linearIndependent
  have hh : Module.finrank ℝ (Submodule.span ℝ (Set.range (![v, w] : Fin 2 → V))) = 2 :=
    finrank_span_eq_card hli
  have hr : Set.range (![v, w] : Fin 2 → V) = {v, w} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact or_congr eq_comm eq_comm
  rw [hr] at hh
  exact hh

private lemma frame_for_subspace
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Submodule ℝ V}
    (hS : Module.finrank ℝ S ≤ 2) (hd : 2 ≤ Module.finrank ℝ V)
    {v : V} (hv : ‖v‖ = 1) (hvS : v ∈ S) :
    ∃ w : V, ‖w‖ = 1 ∧ ⟪v, w⟫ = 0 ∧ S ≤ Submodule.span ℝ {v, w} := by
  classical
  by_cases hL : S ≤ Submodule.span ℝ {v}
  · obtain ⟨w, hw, hvw⟩ := orthogonal_unit hv hd
    refine ⟨w, hw, hvw, hL.trans (Submodule.span_mono (by simp))⟩
  · have hex : ∃ y ∈ S, y ∉ Submodule.span ℝ {v} := by
      by_contra hh
      apply hL
      intro y hy
      by_contra hy'
      exact hh ⟨y, hy, hy'⟩
    obtain ⟨y, hyS, hy⟩ := hex
    obtain ⟨w, hw, hvw, hwsp, _⟩ := orthogonalize hv hy
    have hsp : Submodule.span ℝ {v, y} ≤ S := by
      rw [Submodule.span_le]
      exact Set.pair_subset hvS hyS
    have hwp : Submodule.span ℝ {v, w} ≤ S := by
      rw [Submodule.span_le]
      exact Set.pair_subset hvS (hsp hwsp)
    have he : Submodule.span ℝ {v, w} = S := Submodule.eq_of_le_of_finrank_le hwp (by
      rw [orthonormal_span_finrank hv hw hvw]
      exact hS)
    exact ⟨w, hw, hvw, he.ge⟩

private lemma coordinates
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v w u : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ = 0)
    (hu : u ∈ Submodule.span ℝ {v, w}) :
    u = ⟪v, u⟫ • v + ⟪w, u⟫ • w := by
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hu
  have hwv : ⟪w, v⟫ = 0 := by rw [real_inner_comm, hvw]
  simp [inner_add_right, real_inner_smul_right,
    hv, hw, hvw, hwv]

private lemma half_circle_coordinates
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v w u : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : ⟪v, w⟫ = 0) (hu : ‖u‖ = 1) (huS : u ∈ Submodule.span ℝ {v, w})
    (hside : 0 ≤ ⟪w, u⟫) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.pi ∧ u = circle v w t := by
  have hcoord := coordinates hv hw hvw huS
  have hab : ⟪v, u⟫ ^ 2 + ⟪w, u⟫ ^ 2 = 1 := by
    have h : ⟪u, u⟫ = 1 := inner_self_eq_one_of_norm_eq_one hu
    nth_rw 1 [hcoord] at h
    simp only [inner_add_left, real_inner_smul_left] at h
    nlinarith only [h]
  have habs : |⟪v, u⟫| ≤ 1 := by
    have hh := abs_real_inner_le_norm v u
    simpa [hv, hu] using hh
  have hs : Real.sin (Real.arccos ⟪v, u⟫) = ⟪w, u⟫ := by
    rw [Real.sin_arccos]
    apply (Real.sqrt_eq_iff_eq_sq (by nlinarith only [hab, sq_nonneg ⟪w, u⟫]) hside).mpr
    linarith only [hab]
  refine ⟨Real.arccos ⟪v, u⟫, Real.arccos_nonneg _, Real.arccos_le_pi _, ?_⟩
  rw [circle, Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2, hs]
  exact hcoord

private lemma projective_coordinates
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v w u : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : ⟪v, w⟫ = 0) (hu : ‖u‖ = 1) (huS : u ∈ Submodule.span ℝ {v, w}) :
    ∃ t : ℝ, 0 ≤ t ∧ t < Real.pi ∧ (u = circle v w t ∨ u = -circle v w t) := by
  have hnonneg : ∀ z : V, ‖z‖ = 1 → z ∈ Submodule.span ℝ {v, w} →
      0 ≤ ⟪w, z⟫ → ∃ t : ℝ, 0 ≤ t ∧ t < Real.pi ∧ (z = circle v w t ∨ z = -circle v w t) := by
    intro z hz hzS hside
    obtain ⟨t, ht0, htpi, hzt⟩ := half_circle_coordinates hv hw hvw hz hzS hside
    by_cases he : t = Real.pi
    · refine ⟨0, le_rfl, Real.pi_pos, Or.inr ?_⟩
      simpa [he, circle] using hzt
    · exact ⟨t, ht0, lt_of_le_of_ne htpi he, Or.inl hzt⟩
  by_cases hside : 0 ≤ ⟪w, u⟫
  · exact hnonneg u hu huS hside
  · obtain ⟨t, ht0, htpi, ht⟩ := hnonneg (-u) (by simpa using hu)
      (Submodule.neg_mem _ huS) (by rw [inner_neg_right]; linarith)
    refine ⟨t, ht0, htpi, ?_⟩
    rcases ht with h | h
    · exact Or.inr (by simpa using congrArg Neg.neg h)
    · exact Or.inl (by simpa using congrArg Neg.neg h)

private lemma sine_pair_identity (a b : ℝ) :
    Real.sin (a + b) ^ 2 - Real.sin a ^ 2 - Real.sin b ^ 2 =
      2 * Real.sin a * Real.sin b * Real.cos (a + b) := by
  rw [Real.sin_add, Real.cos_add]
  linear_combination (Real.sin b)^2 * Real.sin_sq_add_cos_sq a +
    (Real.sin a)^2 * Real.sin_sq_add_cos_sq b

private lemma pair_angle_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*} {s : Finset ι}
    {a : ι → ℝ} {u : ι → V} (ha : ∀ i ∈ s, 0 < a i)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) (hA : ∑ i ∈ s, a i ≤ Real.pi / 2)
    (hc : Unshrinkable s a u) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    a i + a j ≤ angle (u i) (u j) := by
  classical
  have hp : ({i, j} : Finset ι) ⊆ s := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hi
    · obtain rfl := Finset.mem_singleton.mp hk
      exact hj
  have hsum : ∑ k ∈ ({i, j} : Finset ι), a k = a i + a j := by simp [hij]
  have hab : a i + a j ≤ Real.pi / 2 := by
    rw [← hsum]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hp (fun k hk _ => (ha k hk).le)).trans hA
  have h := subset_norm_bound ha hu hA hc {i, j} hp
  simp only [Finset.sum_pair hij] at h
  have sa := Real.sin_pos_of_pos_of_lt_pi (ha i hi) (by linarith [Real.pi_pos, ha j hj])
  have sb := Real.sin_pos_of_pos_of_lt_pi (ha j hj) (by linarith [Real.pi_pos, ha i hi])
  have hab0 : 0 < a i + a j := add_pos (ha i hi) (ha j hj)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  simp only [norm_add_pow_two_real, norm_smul, Real.norm_eq_abs, abs_of_pos sa,
    abs_of_pos sb, hu i hi, hu j hj, mul_one, real_inner_smul_left,
    real_inner_smul_right] at hsq
  have hid := sine_pair_identity (a i) (a j)
  have hcang := inner_eq_cos_angle_of_norm_eq_one (hu i hi) (hu j hj)
  rw [hcang] at hsq
  have hpos : 0 < 2 * Real.sin (a i) * Real.sin (a j) := by positivity
  have hcos : Real.cos (angle (u i) (u j)) ≤ Real.cos (a i + a j) := by
    nlinarith only [hsq, hid, hpos]
  exact (Real.strictAntiOn_cos.le_iff_ge
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    ⟨hab0.le, by linarith [Real.pi_pos]⟩).mp hcos

private lemma equality_pair_angles
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Nontrivial V] {ι : Type*} [Finite ι]
    {s : Finset ι} {a : ι → ℝ} {u : ι → V} (ha : ∀ i ∈ s, 0 < a i)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) (hc : CoversOn s a u)
    (hA : ∑ i ∈ s, a i = Real.pi / 2) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    a i + a j ≤ angle (u i) (u j) ∧ angle (u i) (u j) ≤ Real.pi - (a i + a j) := by
  classical
  refine ⟨pair_angle_bound ha hu hA.le (equality_unshrinkable ha hu hc hA) hi hj hij, ?_⟩
  let v := Function.update u j (-u j)
  have hv : ∀ k, v k = u k ∨ v k = -u k := by
    intro k
    by_cases hk : k = j
    · subst k
      exact Or.inr (Function.update_self _ _ _)
    · exact Or.inl (Function.update_of_ne hk _ _)
  have hvnorm : ∀ k ∈ s, ‖v k‖ = 1 := by
    intro k hk
    rcases hv k with hh | hh <;> simp [hh, hu k hk]
  have hvc := covers_signs hv hc
  have hh := pair_angle_bound ha hvnorm hA.le (equality_unshrinkable ha hvnorm hvc hA) hi hj hij
  simp only [v, Function.update_of_ne hij, Function.update_self, angle_neg_right] at hh
  linarith

private lemma finite_differences {n : ℕ} (t : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (t i.succ - t i.castSucc) = t (Fin.last n) - t 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Fin.sum_Iic_sub (Fin.last n) t
    rw [Fin.succ_last] at h
    simpa only [← Fin.top_eq_last, Finset.Iic_top] using h

private lemma cyclic_sum {n : ℕ} (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, (a (σ i) + a (σ (finRotate n i))) = 2 * ∑ i : Fin n, a i := by
  rw [Finset.sum_add_distrib]
  have h₁ := Equiv.sum_comp σ a
  have h₂ := Equiv.sum_comp (finRotate n) (fun i => a (σ i))
  rw [h₂, h₁]
  ring

private lemma equal_differences {n : ℕ} {t : Fin (n + 1) → ℝ} {a : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} (ht : t (Fin.last n) - t 0 = Real.pi)
    (hA : ∑ i : Fin n, a i = Real.pi / 2)
    (hle : ∀ i : Fin n, a (σ i) + a (σ (finRotate n i)) ≤ t i.succ - t i.castSucc) :
    ∀ i : Fin n, t i.succ - t i.castSucc = a (σ i) + a (σ (finRotate n i)) := by
  have htotal : ∑ i : Fin n,
      ((t i.succ - t i.castSucc) - (a (σ i) + a (σ (finRotate n i)))) = 0 := by
    rw [Finset.sum_sub_distrib, finite_differences, cyclic_sum, ht, hA]
    ring
  intro i
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => sub_nonneg.mpr (hle j))).mp htotal i (Finset.mem_univ _)
  linarith

private lemma cyclic_implies_total
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} {u : Fin n → V} {a : Fin n → ℝ}
    (h : CyclicZoneNormals u a) : ∑ i : Fin n, 2 * a i = Real.pi := by
  obtain ⟨σ, v, w, t, _, _, _, ht0, htlast, hi⟩ := h
  have hh : ∑ i : Fin n, (t i.succ - t i.castSucc) =
      ∑ i : Fin n, (a (σ i) + a (σ (finRotate n i))) :=
    Finset.sum_congr rfl (fun i _ => (hi i).2)
  rw [finite_differences, ht0, htlast, sub_zero, cyclic_sum] at hh
  rw [← Finset.mul_sum]
  exact hh.symm

private lemma cyclic_of_single
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {u : Fin 1 → V} {a : Fin 1 → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hd : 2 ≤ Module.finrank ℝ V)
    (hA : ∑ i : Fin 1, a i = Real.pi / 2) : CyclicZoneNormals u a := by
  obtain ⟨w, hw, hvw⟩ := orthogonal_unit (hu 0) hd
  have ha : a 0 = Real.pi / 2 := by simpa using hA
  refine ⟨Equiv.refl _, u 0, w, (fun k : Fin 2 => (k : ℕ) * Real.pi), hu 0, hw, hvw,
    by simp, by simp, ?_⟩
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [ha]

private lemma sorted_cyclic
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Nontrivial V] {m : ℕ} (hm : 0 < m)
    {u : Fin (m + 1) → V} {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (hu : ∀ i, ‖u i‖ = 1)
    (hc : CoversOn Finset.univ a u) (hA : ∑ i, a i = Real.pi / 2)
    {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ = 0)
    (hplane : ∀ i, u i ∈ Submodule.span ℝ {v, w}) : CyclicZoneNormals u a := by
  classical
  choose θ hθ0 hθpi hθ using (fun i => projective_coordinates hv hw hvw (hu i) (hplane i))
  let σ := Tuple.sort θ
  let r : Fin (m + 1) → ℝ := fun i => θ (σ i)
  have hrmono : Monotone r := Tuple.monotone_sort θ
  let f : Fin (m + 1) → V := fun i => circle v w (θ i)
  have hf : ∀ i, f i = u i ∨ f i = -u i := by
    intro i
    rcases hθ i with hh | hh
    · exact Or.inl hh.symm
    · exact Or.inr (by simpa using congrArg Neg.neg hh.symm)
  have hfc := covers_signs hf hc
  have hfu : ∀ i ∈ Finset.univ, ‖f i‖ = 1 := fun i _ => circle_norm hv hw hvw _
  have hsep : ∀ i j : Fin (m + 1), i < j →
      a (σ i) + a (σ j) ≤ r j - r i ∧
        r j - r i ≤ Real.pi - (a (σ i) + a (σ j)) := by
    intro i j hij
    have hh := equality_pair_angles (fun i _ => ha i) hfu hfc hA
      (Finset.mem_univ (σ i)) (Finset.mem_univ (σ j)) (σ.injective.ne hij.ne)
    change a (σ i) + a (σ j) ≤ angle (circle v w (r i)) (circle v w (r j)) ∧
      angle (circle v w (r i)) (circle v w (r j)) ≤ Real.pi - (a (σ i) + a (σ j)) at hh
    rw [circle_angle hv hw hvw (sub_nonneg.mpr (hrmono hij.le))
      (by have := hθ0 (σ i); have := hθpi (σ j); change _ ≤ Real.pi; dsimp [r]; linarith)] at hh
    exact hh
  let t : Fin (m + 1 + 1) → ℝ := Fin.snoc (fun i => r i - r 0) Real.pi
  have htcast : ∀ i : Fin (m + 1), t i.castSucc = r i - r 0 := fun i => Fin.snoc_castSucc _ _ i
  have htlast : t (Fin.last (m + 1)) = Real.pi := Fin.snoc_last _ _
  have ht0 : t 0 = 0 := by
    have hh := htcast 0
    simpa using hh
  have hgap : ∀ i : Fin (m + 1),
      a (σ i) + a (σ (finRotate (m + 1) i)) ≤ t i.succ - t i.castSucc := by
    intro i
    by_cases hi : i = Fin.last m
    · subst i
      rw [finRotate_last, Fin.succ_last, htlast, htcast]
      have hh := (hsep 0 (Fin.last m) (by simpa only [Fin.lt_def, Fin.val_zero, Fin.val_last] using hm)).2
      linarith
    · have hi' : i.val < m := Fin.val_lt_last hi
      have hrot : (finRotate (m + 1) i).castSucc = i.succ := by
        apply Fin.ext
        simpa using coe_finRotate_of_ne_last hi
      rw [← hrot, htcast, htcast]
      have hh := (hsep i (finRotate (m + 1) i) ((lt_finRotate_iff_ne_last i).mpr hi)).1
      linarith
  have hgapEq := equal_differences (σ := σ) (by rw [htlast, ht0, sub_zero]) hA hgap
  obtain ⟨hv', hw', hvw'⟩ := circle_frame hv hw hvw (r 0)
  refine ⟨σ, circle v w (r 0), -Real.sin (r 0) • v + Real.cos (r 0) • w,
    t, hv', hw', hvw', ht0, htlast, fun i => ⟨?_, hgapEq i⟩⟩
  have he : circle (circle v w (r 0)) (-Real.sin (r 0) • v + Real.cos (r 0) • w)
      (t i.castSucc) = circle v w (r i) := by
    rw [htcast, circle_rotation, add_sub_cancel]
  change u (σ i) = circle _ _ _ ∨ u (σ i) = -circle _ _ _
  rw [he]
  exact hθ (σ i)

private lemma equality_cyclic
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Nontrivial V] [FiniteDimensional ℝ V]
    {n : ℕ} {u : Fin n → V} {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hu : ∀ i, ‖u i‖ = 1)
    (hd : 2 ≤ Module.finrank ℝ V) (hc : CoversOn Finset.univ a u)
    (hA : ∑ i, a i = Real.pi / 2) : CyclicZoneNormals u a := by
  classical
  cases n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hA
    linarith [Real.pi_pos]
  | succ m =>
    cases m with
    | zero => exact cyclic_of_single hu hd hA
    | succ m =>
      obtain ⟨S, hSd, hSm⟩ := equality_coplanar Finset.univ a u
        (fun i _ => ha i) (fun i _ => hu i) hc hA
      obtain ⟨w, hw, hvw, hS⟩ := frame_for_subspace hSd hd (hu 0) (hSm 0 (Finset.mem_univ _))
      exact sorted_cyclic (Nat.succ_pos m) ha hu hc hA (hu 0) hw hvw
        (fun i => hS (hSm i (Finset.mem_univ _)))

private lemma zone_band
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x u : V} {a : ℝ} (h : x ∈ sphericalZone u a) :
    |angle x u - Real.pi / 2| ≤ a := by
  obtain ⟨_, y, _, hyu, hxy⟩ := mem_sphericalZone.mp h
  have hyu' := (inner_eq_zero_iff_angle_eq_pi_div_two y u).mp hyu
  have h₁ := angle_le_angle_add_angle x y u
  have h₂ := angle_le_angle_add_angle y x u
  rw [hyu'] at h₁ h₂
  rw [angle_comm y x] at h₂
  rw [abs_le]
  constructor <;> linarith

private lemma one_dimensional_no_zone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x u : V} {a : ℝ}
    (hd : Module.finrank ℝ V = 1) (hu : ‖u‖ = 1)
    (hz : x ∈ sphericalZone u a) : False := by
  obtain ⟨_, y, hy, hperp, _⟩ := mem_sphericalZone.mp hz
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hd (unit_ne_zero hu) y
  have hc0 : c = 0 := by
    rw [← hc, real_inner_smul_left, inner_self_eq_one_of_norm_eq_one hu, mul_one] at hperp
    exact hperp
  rw [hc0, zero_smul] at hc
  rw [← hc, norm_zero] at hy
  exact zero_ne_one hy

end

end ZoneProof

/-- Positive-width zones covering the Euclidean unit sphere have total width at least
`Real.pi`, with equality exactly in the coplanar cyclic configuration.
This is the positive-width form of Jiang and Polyanskii's Theorem 1. -/
public theorem sphericalZone_covering_width_and_equality (d n : ℕ)
    (u : Fin n → EuclideanSpace ℝ (Fin (d + 1))) (α : Fin n → ℝ)
    (hunit : ∀ i, ‖u i‖ = 1) (hwidth : ∀ i, 0 < α i)
    (hcover : ∀ x : EuclideanSpace ℝ (Fin (d + 1)), ‖x‖ = 1 →
      ∃ i : Fin n, x ∈ sphericalZone (u i) (α i)) :
    Real.pi ≤ ∑ i : Fin n, 2 * α i ∧
      ((∑ i : Fin n, 2 * α i) = Real.pi ↔ CyclicZoneNormals u α) := by
  classical
  have hd : 1 ≤ d := by
    by_contra hn
    have hd0 : d = 0 := by omega
    obtain ⟨x, hx⟩ := exists_norm_eq (E := EuclideanSpace ℝ (Fin (d + 1)))
      (show (0 : ℝ) ≤ 1 by norm_num)
    obtain ⟨i, hi⟩ := hcover x hx
    exact ZoneProof.one_dimensional_no_zone
      (by rw [finrank_euclideanSpace_fin, hd0]) (hunit i) hi
  have hc : ZoneProof.CoversOn Finset.univ α u := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    exact ⟨i, Finset.mem_univ _, ZoneProof.zone_band hi⟩
  have hbound := ZoneProof.width_bound Finset.univ α u
    (fun i _ => hwidth i) (fun i _ => hunit i) hc
  have hsum : (∑ i : Fin n, 2 * α i) = 2 * ∑ i : Fin n, α i :=
    (Finset.mul_sum _ _ _).symm
  refine ⟨by rw [hsum]; linarith, ?_⟩
  constructor
  · intro he
    have hA : ∑ i : Fin n, α i = Real.pi / 2 := by rw [hsum] at he; linarith
    exact ZoneProof.equality_cyclic hwidth hunit
      (by rw [finrank_euclideanSpace_fin]; omega) hc hA
  · exact ZoneProof.cyclic_implies_total

end InnerProductGeometry
