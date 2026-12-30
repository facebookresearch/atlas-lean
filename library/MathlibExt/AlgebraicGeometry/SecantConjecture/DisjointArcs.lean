/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Angles subtended by disjoint arcs of the real projective line

For `ζ : ℂ`, `arcAngle ζ` is a monotone function on `ℝ` with values in `[-π/2, π/2]`, strictly
monotone if `ζ` is not real. The angle `|arg (ε (l - ζ) / (r - ζ))|` subtended at `ζ ≠ l, r` by the
arc of the real projective line from `l` to `r` is the increment of `arcAngle ζ` from `l` to `r`,
plus `π` if the arc passes through infinity (`abs_arg_eq_arcAngle_sub`).

Finite families of points lying in pairwise disjoint subsets of the real line, each of which is
order-connected or has an order-connected complement, can be put in arcs whose endpoints avoid a
given finite set and which stay inside slightly larger arcs over which the total increment of
every monotone function with values in `[-π/2, π/2]`, corrected by `π` for the arc through
infinity, is at most `π` (`exists_disjoint_arcs`).
-/

noncomputable section

namespace SecantConjecture

open Real

/-! ### Angles subtended by arcs -/

/-- `arctan ((u - re ζ) / |im ζ|)`, or a step from `-π/2` to `π/2` at `ζ` if `ζ` is real. -/
@[expose] public def arcAngle (ζ : ℂ) (u : ℝ) : ℝ :=
  if ζ.im = 0 then (if u < ζ.re then -(π / 2) else π / 2) else arctan ((u - ζ.re) / |ζ.im|)

/-- The function `arcAngle ζ` is monotone. -/
public lemma arcAngle_mono (ζ : ℂ) : Monotone (arcAngle ζ) := by
  intro u v huv
  unfold arcAngle
  split_ifs with h h1 h2 h2
  · exact le_rfl
  · linarith [pi_pos]
  · linarith
  · exact le_rfl
  · apply arctan_strictMono.monotone
    have : 0 < |ζ.im| := abs_pos.mpr h
    gcongr

/-- The function `arcAngle ζ` is strictly monotone if `ζ` is not real. -/
public lemma arcAngle_strictMono {ζ : ℂ} (h : ζ.im ≠ 0) : StrictMono (arcAngle ζ) := by
  intro u v huv
  unfold arcAngle
  rw [ite_eq_right h, ite_eq_right h]
  apply arctan_strictMono
  have : 0 < |ζ.im| := abs_pos.mpr h
  gcongr

/-- The values of `arcAngle ζ` lie in `[-π/2, π/2]`. -/
public lemma arcAngle_bound (ζ : ℂ) (u : ℝ) : -(π / 2) ≤ arcAngle ζ u ∧ arcAngle ζ u ≤ π / 2 := by
  unfold arcAngle
  split_ifs
  · constructor <;> linarith [pi_pos]
  · constructor <;> linarith [pi_pos]
  · exact ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩

/-- The polar form of `u - t i` for `t > 0`. -/
lemma sub_mul_I_eq_polar (u t : ℝ) (ht : 0 < t) :
    (u : ℂ) - t * Complex.I = ((t * √(1 + (u / t) ^ 2) : ℝ) : ℂ) *
      ((sin (arctan (u / t)) : ℂ) - cos (arctan (u / t)) * Complex.I) := by
  have h1 : 0 < √(1 + (u / t) ^ 2) := sqrt_pos.mpr (by positivity)
  have h2 : t * √(1 + (u / t) ^ 2) * sin (arctan (u / t)) = u := by
    rw [sin_arctan]; field_simp
  have h3 : t * √(1 + (u / t) ^ 2) * cos (arctan (u / t)) = t := by
    rw [cos_arctan]; field_simp
  rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h2, h3]

lemma exists_div_eq_mul_cos_add_sin (l r s t : ℝ) (ht : 0 < t) :
    ∃ ρ : ℝ, 0 < ρ ∧ ((l : ℂ) - (s + t * Complex.I)) / ((r : ℂ) - (s + t * Complex.I)) =
      ρ * (Complex.cos ((arctan ((l - s) / t) - arctan ((r - s) / t) : ℝ) : ℂ) +
        Complex.sin ((arctan ((l - s) / t) - arctan ((r - s) / t) : ℝ) : ℂ) * Complex.I) := by
  have e1 := sub_mul_I_eq_polar (l - s) t ht
  have e2 := sub_mul_I_eq_polar (r - s) t ht
  set a := arctan ((l - s) / t)
  set b := arctan ((r - s) / t)
  have h1 : 0 < t * √(1 + ((l - s) / t) ^ 2) := by positivity
  have h2 : 0 < t * √(1 + ((r - s) / t) ^ 2) := by positivity
  refine ⟨_, div_pos h1 h2, ?_⟩
  have e3 : (l : ℂ) - (s + t * Complex.I) = ((l - s : ℝ) : ℂ) - t * Complex.I := by push_cast; ring
  have e4 : (r : ℂ) - (s + t * Complex.I) = ((r - s : ℝ) : ℂ) - t * Complex.I := by push_cast; ring
  rw [e3, e4, e1, e2]
  set A := t * √(1 + ((l - s) / t) ^ 2)
  set B := t * √(1 + ((r - s) / t) ^ 2)
  have hB : (B : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have hn : ((sin b : ℝ) : ℂ) - ((cos b : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have h3 := congrArg Complex.re h0
    have h4 := congrArg Complex.im h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_self, sub_zero, Complex.zero_re, Complex.sub_im,
      Complex.mul_im, mul_one, add_zero, zero_sub, Complex.zero_im, neg_eq_zero] at h3 h4
    have := sin_sq_add_cos_sq b
    rw [h3, h4] at this
    norm_num at this
  rw [div_eq_iff (mul_ne_zero hB hn), ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_sub, sin_sub]
  have h5 : ((sin b : ℝ) : ℂ) ^ 2 + ((cos b : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast sin_sq_add_cos_sq b
  have hI := Complex.I_sq
  rw [Complex.ofReal_div]
  push_cast at h5 ⊢
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hB]
  linear_combination ((A : ℂ) * B * (-(Complex.sin a - Complex.cos a * Complex.I))) * h5 +
    ((A : ℂ) * B * ((Complex.sin a * Complex.cos b - Complex.cos a * Complex.sin b) *
      Complex.cos b)) * hI

/-- The angle of an arc at `ζ ≠ l, r`: the increment of `arcAngle ζ`, plus `π` if `r < l`. -/
public lemma abs_arg_eq_arcAngle_sub (l r ε : ℝ) (h : ε = 1 ∧ l < r ∨ ε = -1 ∧ r < l) (ζ : ℂ)
    (hl : ζ ≠ l) (hr : ζ ≠ r) :
    |((ε : ℂ) * (l - ζ) / (r - ζ)).arg| =
      arcAngle ζ r - arcAngle ζ l + if ε = -1 then π else 0 := by
  -- reduction to nonnegative imaginary part
  wlog him : 0 ≤ ζ.im generalizing ζ with H
  · have h1 := H (starRingEnd ℂ ζ) (fun h0 => hl (by
      have := congrArg (starRingEnd ℂ) h0; simpa using this)) (fun h0 => hr (by
      have := congrArg (starRingEnd ℂ) h0; simpa using this)) (by simp; linarith)
    have h2 : (ε : ℂ) * (l - starRingEnd ℂ ζ) / (r - starRingEnd ℂ ζ) =
        starRingEnd ℂ ((ε : ℂ) * (l - ζ) / (r - ζ)) := by simp
    have h3 : ∀ u, arcAngle (starRingEnd ℂ ζ) u = arcAngle ζ u := by
      intro u; simp [arcAngle]
    rw [h2, h3, h3, Complex.arg_conj] at h1
    rw [← h1]
    split_ifs with h4
    · rw [h4]
    · rw [abs_neg]
  rcases him.eq_or_lt with him | him
  · -- real point
    have hζ : ζ = (ζ.re : ℂ) := by apply Complex.ext <;> simp [← him]
    set s := ζ.re with hs
    have hls : l ≠ s := fun h0 => hl (by rw [hζ, h0])
    have hrs : r ≠ s := fun h0 => hr (by rw [hζ, h0])
    have h1 : (ε : ℂ) * (l - ζ) / (r - ζ) = ((ε * (l - s) / (r - s) : ℝ) : ℂ) := by
      rw [hζ]; push_cast; rfl
    have h2 : ∀ u, arcAngle ζ u = if u < s then -(π / 2) else π / 2 := by
      intro u; simp [arcAngle, ← him, hs]
    rw [h1, h2, h2]
    have hpos : ∀ x : ℝ, 0 ≤ x → |((x : ℝ) : ℂ).arg| = 0 := fun x hx => by
      rw [Complex.arg_ofReal_of_nonneg hx, abs_zero]
    have hneg : ∀ x : ℝ, x < 0 → |((x : ℝ) : ℂ).arg| = π := fun x hx => by
      rw [Complex.arg_ofReal_of_neg hx, abs_of_pos pi_pos]
    rcases h with ⟨rfl, hlr⟩ | ⟨rfl, hrl⟩
    · rcases lt_or_gt_of_ne hls with h3 | h3 <;> rcases lt_or_gt_of_ne hrs with h4 | h4
      · rw [hpos _ (by apply div_nonneg_of_nonpos <;> linarith)]
        simp only [h3, h4, ite_true]; norm_num
      · rw [hneg _ (by apply div_neg_of_neg_of_pos <;> linarith)]
        simp only [h3, h4.not_gt, ite_true, ite_false]; norm_num
      · linarith
      · rw [hpos _ (by apply div_nonneg <;> linarith)]
        simp only [h3.not_gt, h4.not_gt, ite_false]; norm_num
    · rcases lt_or_gt_of_ne hls with h3 | h3 <;> rcases lt_or_gt_of_ne hrs with h4 | h4
      · rw [hneg _ (by apply div_neg_of_pos_of_neg <;> linarith)]
        simp only [h3, h4, ite_true]; norm_num
      · linarith
      · rw [hpos _ (by apply div_nonneg_of_nonpos <;> linarith)]
        simp only [h3.not_gt, h4, ite_true, ite_false]; ring
      · rw [hneg _ (by apply div_neg_of_neg_of_pos <;> linarith)]
        simp only [h3.not_gt, h4.not_gt, ite_true, ite_false]; norm_num
  · -- upper half plane
    obtain ⟨ρ, hρ, h1⟩ := exists_div_eq_mul_cos_add_sin l r ζ.re ζ.im him
    have hζ : (ζ.re : ℂ) + ζ.im * Complex.I = ζ := Complex.re_add_im ζ
    rw [hζ] at h1
    have h2 : ∀ u, arcAngle ζ u = arctan ((u - ζ.re) / ζ.im) := by
      intro u; rw [arcAngle, ite_eq_right him.ne', abs_of_pos him]
    rw [mul_div_assoc, h1, h2, h2]
    set a := arctan ((l - ζ.re) / ζ.im)
    set b := arctan ((r - ζ.re) / ζ.im)
    have ha1 := neg_pi_div_two_lt_arctan ((l - ζ.re) / ζ.im)
    have ha2 := arctan_lt_pi_div_two ((l - ζ.re) / ζ.im)
    have hb1 := neg_pi_div_two_lt_arctan ((r - ζ.re) / ζ.im)
    have hb2 := arctan_lt_pi_div_two ((r - ζ.re) / ζ.im)
    rcases h with ⟨rfl, hlr⟩ | ⟨rfl, hrl⟩
    · have hab : a < b := arctan_strictMono (by gcongr)
      rw [Complex.ofReal_one, one_mul,
        Complex.arg_mul_cos_add_sin_mul_I hρ ⟨by linarith, by linarith⟩, abs_of_neg (by linarith)]
      norm_num
    · have hba : b < a := arctan_strictMono (by gcongr)
      have h3 : ((-1 : ℝ) : ℂ) * ((ρ : ℂ) * (Complex.cos ((a - b : ℝ) : ℂ) +
          Complex.sin ((a - b : ℝ) : ℂ) * Complex.I)) = (ρ : ℂ) *
          (Complex.cos ((a - b - π : ℝ) : ℂ) + Complex.sin ((a - b - π : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.ofReal_sub (a - b) π, Complex.cos_sub_pi, Complex.sin_sub_pi]
        push_cast; ring
      rw [h3, Complex.arg_mul_cos_add_sin_mul_I hρ ⟨by linarith, by linarith⟩,
        abs_of_neg (by linarith)]
      simp only [ite_true]; ring

/-! ### Increments over disjoint intervals -/

lemma sum_intervals {ι : Type*} (F : ℝ → ℝ) (hF : Monotone F) (s : Finset ι)
    (l r : ι → ℝ) (A : ℝ) : ∀ B : ℝ, A ≤ B → (∀ i ∈ s, A ≤ l i ∧ l i < r i ∧ r i ≤ B) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i ≤ l j ∨ r j ≤ l i) →
        ∑ i ∈ s, (F (r i) - F (l i)) ≤ F B - F A := by
  classical
  induction s using Finset.induction_on_max_value r with
  | empty => intro B hAB _ _; simpa using hF hAB
  | insert a s ha hmax ih =>
    intro B hAB h hd
    rw [Finset.sum_insert ha]
    obtain ⟨h1, h2, h3⟩ := h a (Finset.mem_insert_self _ _)
    have h4 := ih (l a) h1 (fun i hi => by
      obtain ⟨h5, h6, h7⟩ := h i (Finset.mem_insert_of_mem hi)
      refine ⟨h5, h6, ?_⟩
      have hne : i ≠ a := fun h0 => ha (h0 ▸ hi)
      rcases hd i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self _ _) hne with h8 | h8
      · exact h8
      · have := hmax i hi
        linarith) (fun i hi j hj hij =>
      hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    have h5 := hF h3
    linarith

/-- Finitely many strict inequalities persist with a small margin `δ`, which can be chosen outside
finitely many finite sets. -/
lemma exists_margin {ι : Type*} [Finite ι] (P : ι → ι → Prop) (a b : ι → ℝ)
    (hP : ∀ i j, P i j → b i < a j) (T : ι → Set ℝ) (hT : ∀ i, (T i).Finite) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i j, P i j → b i + 2 * δ < a j - 2 * δ) ∧ ∀ i, δ ∉ T i := by
  have h1 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i j, P i j → b i + 2 * δ < a j - 2 * δ := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    by_cases h : P i j
    · have h2 := hP i j h
      have : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ < (a j - b i) / 4 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
      filter_upwards [this] with δ hδ _
      linarith
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  have h2 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, δ ∉ T i := by
    rw [Filter.eventually_all]; intro i
    have h3 : (T i \ {0}).Finite := (hT i).subset Set.sdiff_subset
    have h4 : (T i \ {0})ᶜ ∈ nhds (0 : ℝ) := h3.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with δ hδ hδ0 hmem
    exact hδ (by simp [hmem, (Set.mem_Ioi.mp hδ0).ne'])
  obtain ⟨δ, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact ⟨δ, h5, h3, h4⟩

/-- The choice of arcs of the module docstring, for finitely many finite nonempty families. -/
public theorem exists_disjoint_arcs {ι κ : Type*} [Fintype ι] [Finite κ] [Nonempty κ]
    (x : ι → κ → ℝ) (I : ι → Set ℝ) (hI : ∀ j, (I j).OrdConnected ∨ (I j)ᶜ.OrdConnected)
    (hd : Pairwise (Function.onFun Disjoint I)) (hx : ∀ j k, x j k ∈ I j) (S : Set ℝ)
    (hS : S.Finite) :
    ∃ l r l' r' ε : ι → ℝ, (∀ i, l' i < l i ∧ r i < r' i ∧ (ε i = 1 ∧ l i < r i ∨
        ε i = -1 ∧ r' i < l' i)) ∧ (∀ i, l i ∉ S ∧ r i ∉ S) ∧
      (∀ i k, 0 < ε i * (x i k - l i) / (r i - x i k)) ∧
      ∀ F : ℝ → ℝ, Monotone F → (∀ u, -(π / 2) ≤ F u ∧ F u ≤ π / 2) →
        ∑ i, (F (r' i) - F (l' i) + if ε i = -1 then π else 0) ≤ π := by
  classical
  have := Fintype.ofFinite κ
  have hdisj : ∀ i j, i ≠ j → ∀ t, t ∈ I i → t ∉ I j := fun i j hij t h1 h2 =>
    Set.disjoint_left.mp (hd hij) h1 h2
  -- extreme points of the blocks
  set a : ι → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (x i) with ha
  set b : ι → ℝ := fun i => Finset.univ.sup' Finset.univ_nonempty (x i) with hb
  have hax : ∀ i k, a i ≤ x i k := fun i k => Finset.inf'_le _ (Finset.mem_univ k)
  have hxb : ∀ i k, x i k ≤ b i := fun i k => Finset.le_sup' _ (Finset.mem_univ k)
  have hak : ∀ i, ∃ k, a i = x i k := fun i => by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (x i); exact ⟨k, hk⟩
  have hbk : ∀ i, ∃ k, b i = x i k := fun i => by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (x i); exact ⟨k, hk⟩
  have hab : ∀ i, a i ≤ b i := fun i => (hax i (Classical.arbitrary κ)).trans (hxb i _)
  -- hulls of blocks in order-connected sets are disjoint
  have hsep : ∀ i j, i ≠ j → (I i).OrdConnected → (I j).OrdConnected → b i < a j ∨ b j < a i := by
    intro i j hij hi hj
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    obtain ⟨k1, hk1⟩ := hak i
    obtain ⟨k2, hk2⟩ := hbk i
    obtain ⟨k3, hk3⟩ := hak j
    obtain ⟨k4, hk4⟩ := hbk j
    have h3 : max (a i) (a j) ∈ I i := hi.out (hk1 ▸ hx i k1) (hk2 ▸ hx i k2)
      ⟨le_max_left _ _, max_le (hab i) h1⟩
    have h4 : max (a i) (a j) ∈ I j := hj.out (hk3 ▸ hx j k3) (hk4 ▸ hx j k4)
      ⟨le_max_right _ _, max_le h2 (hab j)⟩
    exact hdisj i j hij _ h3 h4
  -- the case of pairwise disjoint hulls
  have case1 : (∀ i j, i ≠ j → b i < a j ∨ b j < a i) →
      ∃ l r l' r' ε : ι → ℝ, (∀ i, l' i < l i ∧ r i < r' i ∧ (ε i = 1 ∧ l i < r i ∨
          ε i = -1 ∧ r' i < l' i)) ∧ (∀ i, l i ∉ S ∧ r i ∉ S) ∧
        (∀ i k, 0 < ε i * (x i k - l i) / (r i - x i k)) ∧
        ∀ F : ℝ → ℝ, Monotone F → (∀ u, -(π / 2) ≤ F u ∧ F u ≤ π / 2) →
          ∑ i, (F (r' i) - F (l' i) + if ε i = -1 then π else 0) ≤ π := by
    intro hs
    obtain ⟨δ, hδ, h1, h2⟩ := exists_margin (fun i j => b i < a j) a b (fun _ _ h => h)
      (fun i => (fun δ => a i - δ) ⁻¹' S ∪ (fun δ => b i + δ) ⁻¹' S) (fun i =>
        (hS.preimage (sub_right_injective.injOn)).union (hS.preimage (add_right_injective _).injOn))
    refine ⟨fun i => a i - δ, fun i => b i + δ, fun i => a i - 2 * δ, fun i => b i + 2 * δ,
      fun _ => 1, fun i => ⟨by linarith, by linarith, Or.inl ⟨rfl, by have := hab i; linarith⟩⟩,
      fun i => ⟨fun h => h2 i (Or.inl h), fun h => h2 i (Or.inr h)⟩, fun i k => ?_, ?_⟩
    · have := hax i k; have := hxb i k
      rw [one_mul]; apply div_pos <;> linarith
    · intro F hF hFb
      have h3 : (if ((1 : ℝ) = -1) then π else 0) = 0 := by norm_num
      simp only [h3, add_zero]
      obtain ⟨A, hA⟩ := (Finset.univ.image fun i => a i - 2 * δ).exists_ge
      obtain ⟨B, hB⟩ := (Finset.univ.image fun i => b i + 2 * δ).exists_le
      have hA' : ∀ i, A ≤ a i - 2 * δ := fun i =>
          hA _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hB' : ∀ i, b i + 2 * δ ≤ B := fun i =>
          hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have h4 := sum_intervals F hF Finset.univ (fun i => a i - 2 * δ) (fun i => b i + 2 * δ) A
        (max A B) (le_max_left _ _)
        (fun i _ => ⟨hA' i, by have := hab i; linarith, (hB' i).trans (le_max_right _ _)⟩)
        (fun i _ j _ hij => by
          rcases hs i j hij with h | h
          · left; have := h1 i j h; linarith
          · right; have := h1 j i h; linarith)
      have h5 := (hFb (max A B)).2
      have h6 := (hFb A).1
      linarith
  by_cases hall : ∀ i, (I i).OrdConnected
  · exact case1 fun i j hij => hsep i j hij (hall i) (hall j)
  push Not at hall
  obtain ⟨i₀, hi₀⟩ := hall
  have hJ : (I i₀)ᶜ.OrdConnected := (hI i₀).resolve_left hi₀
  -- a gap inside `I i₀`
  obtain ⟨u, hu, w, hw, v, hv, hvI⟩ : ∃ u ∈ I i₀, ∃ w ∈ I i₀, ∃ v ∈ Set.Icc u w, v ∉ I i₀ := by
    by_contra hcon
    push Not at hcon
    exact hi₀ ⟨fun u hu w hw v hv => hcon u hu w hw v hv⟩
  have hvJ : v ∈ (I i₀)ᶜ := hvI
  -- points of the gap are separated from the block `i₀` on the same side as `v`
  have hlt : ∀ t ∈ (I i₀)ᶜ, ∀ y ∈ I i₀, y < v → y < t := by
    intro t ht y hy hyv
    by_contra h; push Not at h
    exact hJ.out ht hvJ ⟨h, hyv.le⟩ hy
  have hgt : ∀ t ∈ (I i₀)ᶜ, ∀ y ∈ I i₀, v < y → t < y := by
    intro t ht y hy hyv
    by_contra h; push Not at h
    exact hJ.out hvJ ht ⟨hyv.le, h⟩ hy
  have hmem : ∀ j, j ≠ i₀ → ∀ t ∈ I j, t ∈ (I i₀)ᶜ := fun j hj t ht h => hdisj i₀ j hj.symm t h ht
  have hOC : ∀ j, j ≠ i₀ → (I j).OrdConnected := by
    intro j hj
    by_contra hcon
    have h1 := (hI j).resolve_left hcon
    have huj : u ∈ (I j)ᶜ := hdisj i₀ j hj.symm u hu
    have hwj : w ∈ (I j)ᶜ := hdisj i₀ j hj.symm w hw
    set t := x j (Classical.arbitrary κ) with ht
    have htj : t ∈ I j := hx j _
    have htJ := hmem j hj t htj
    rcases lt_or_ge t u with h2 | h2
    · have huv : u < v := lt_of_le_of_ne hv.1 (fun h => hvI (h ▸ hu))
      exact absurd (hlt t htJ u hu huv) h2.not_gt
    · rcases le_or_gt t w with h3 | h3
      · exact h1.out huj hwj ⟨h2, h3⟩ htj
      · have hvw : v < w := lt_of_le_of_ne hv.2 (fun h => hvI (h ▸ hw))
        exact absurd (hgt t htJ w hw hvw) h3.not_gt
  have hne : ∀ k, x i₀ k ≠ v := fun k h => hvI (h ▸ hx i₀ k)
  by_cases hR : ∀ k, x i₀ k < v
  · -- the block lies to the left of the gap
    have h1 : ∀ j, j ≠ i₀ → b i₀ < a j := by
      intro j hj
      obtain ⟨k, hk⟩ := hbk i₀
      obtain ⟨k', hk'⟩ := hak j
      rw [hk, hk']
      exact hlt _ (hmem j hj _ (hx j k')) _ (hx i₀ k) (hR k)
    refine case1 fun i j hij => ?_
    rcases eq_or_ne i i₀ with rfl | hi
    · exact Or.inl (h1 j hij.symm)
    · rcases eq_or_ne j i₀ with rfl | hj
      · exact Or.inr (h1 i hi)
      · exact hsep i j hij (hOC i hi) (hOC j hj)
  by_cases hL : ∀ k, v < x i₀ k
  · have h1 : ∀ j, j ≠ i₀ → b j < a i₀ := by
      intro j hj
      obtain ⟨k, hk⟩ := hak i₀
      obtain ⟨k', hk'⟩ := hbk j
      rw [hk, hk']
      exact hgt _ (hmem j hj _ (hx j k')) _ (hx i₀ k) (hL k)
    refine case1 fun i j hij => ?_
    rcases eq_or_ne i i₀ with rfl | hi
    · exact Or.inr (h1 j hij.symm)
    · rcases eq_or_ne j i₀ with rfl | hj
      · exact Or.inl (h1 i hi)
      · exact hsep i j hij (hOC i hi) (hOC j hj)
  -- the block lies on both sides of the gap
  push Not at hR hL
  obtain ⟨kR, hkR⟩ := hR
  obtain ⟨kL, hkL⟩ := hL
  have hkR' : v < x i₀ kR := lt_of_le_of_ne hkR (hne kR).symm
  have hkL' : x i₀ kL < v := lt_of_le_of_ne hkL (hne kL)
  have hLne : (Finset.univ.filter fun k => x i₀ k < v).Nonempty := ⟨kL, by simp [hkL']⟩
  have hRne : (Finset.univ.filter fun k => v < x i₀ k).Nonempty := ⟨kR, by simp [hkR']⟩
  set aL : ℝ := (Finset.univ.filter fun k => x i₀ k < v).sup' hLne (x i₀) with haL
  set bR : ℝ := (Finset.univ.filter fun k => v < x i₀ k).inf' hRne (x i₀) with hbR
  obtain ⟨k1, hk1, hk1'⟩ := Finset.exists_mem_eq_sup' hLne (x i₀)
  obtain ⟨k2, hk2, hk2'⟩ := Finset.exists_mem_eq_inf' hRne (x i₀)
  have haLv : aL < v := by rw [haL, hk1']; exact (Finset.mem_filter.mp hk1).2
  have hbRv : v < bR := by rw [hbR, hk2']; exact (Finset.mem_filter.mp hk2).2
  have haLI : aL ∈ I i₀ := by rw [haL, hk1']; exact hx i₀ k1
  have hbRI : bR ∈ I i₀ := by rw [hbR, hk2']; exact hx i₀ k2
  have hleft : ∀ k, x i₀ k < v → x i₀ k ≤ aL := fun k hk =>
    Finset.le_sup' (x i₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  have hright : ∀ k, v < x i₀ k → bR ≤ x i₀ k := fun k hk =>
    Finset.inf'_le (x i₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  set a' : ι → ℝ := fun i => if i = i₀ then bR else a i with ha'
  set b' : ι → ℝ := fun i => if i = i₀ then aL else b i with hb'
  have ha0 : a' i₀ = bR := by simp [ha']
  have hb0 : b' i₀ = aL := by simp [hb']
  have hai : ∀ i, i ≠ i₀ → a' i = a i := fun i hi => by simp [ha', hi]
  have hbi : ∀ i, i ≠ i₀ → b' i = b i := fun i hi => by simp [hb', hi]
  obtain ⟨δ, hδ, h1, h2⟩ := exists_margin (fun i j => b' i < a' j) a' b' (fun _ _ h => h)
    (fun i => (fun δ => a' i - δ) ⁻¹' S ∪ (fun δ => b' i + δ) ⁻¹' S) (fun i =>
      (hS.preimage (sub_right_injective.injOn)).union (hS.preimage (add_right_injective _).injOn))
  have h00 : aL + 2 * δ < bR - 2 * δ := by
    have := h1 i₀ i₀ (by rw [ha0, hb0]; exact haLv.trans hbRv)
    rwa [ha0, hb0] at this
  have h0j : ∀ j, j ≠ i₀ → aL + 2 * δ < a j - 2 * δ := by
    intro j hj
    have := h1 i₀ j (by
      rw [hai j hj, hb0]
      obtain ⟨k', hk'⟩ := hak j
      rw [hk']; exact hlt _ (hmem j hj _ (hx j k')) _ haLI haLv)
    rwa [hai j hj, hb0] at this
  have hj0 : ∀ j, j ≠ i₀ → b j + 2 * δ < bR - 2 * δ := by
    intro j hj
    have := h1 j i₀ (by
      rw [hbi j hj, ha0]
      obtain ⟨k', hk'⟩ := hbk j
      rw [hk']; exact hgt _ (hmem j hj _ (hx j k')) _ hbRI hbRv)
    rwa [hbi j hj, ha0] at this
  refine ⟨fun i => a' i - δ, fun i => b' i + δ, fun i => a' i - 2 * δ, fun i => b' i + 2 * δ,
    fun i => if i = i₀ then -1 else 1, fun i => ⟨by linarith, by linarith, ?_⟩,
    fun i => ⟨fun h => h2 i (Or.inl h), fun h => h2 i (Or.inr h)⟩, fun i k => ?_, ?_⟩
  · rcases eq_or_ne i i₀ with rfl | hi
    · right; exact ⟨by simp, by dsimp only; rw [ha0, hb0]; exact h00⟩
    · left; refine ⟨by simp [hi], ?_⟩
      dsimp only; rw [hai i hi, hbi i hi]; have := hab i; linarith
  · rcases eq_or_ne i i₀ with rfl | hi
    · simp only [ite_true, ha0, hb0]
      rcases lt_or_gt_of_ne (hne k) with h | h
      · have := hleft k h
        apply div_pos <;> linarith
      · have := hright k h
        apply div_pos_of_neg_of_neg <;> linarith
    · simp only [hi, ite_false, hai i hi, hbi i hi, one_mul]
      have := hax i k; have := hxb i k
      apply div_pos <;> linarith
  · intro F hF hFb
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h3 : ∀ i ∈ Finset.univ.erase i₀, (F (b' i + 2 * δ) - F (a' i - 2 * δ) +
        if (if i = i₀ then (-1 : ℝ) else 1) = -1 then π else 0) =
        F (b i + 2 * δ) - F (a i - 2 * δ) := by
      intro i hi
      have hi' : i ≠ i₀ := by simpa using hi
      rw [hai i hi', hbi i hi', ite_eq_right hi', ite_eq_right (by norm_num), add_zero]
    rw [Finset.sum_congr rfl h3]
    dsimp only
    rw [ha0, hb0]
    simp only [ite_true]
    have h4 := sum_intervals F hF (Finset.univ.erase i₀) (fun i => a i - 2 * δ)
      (fun i => b i + 2 * δ) (aL + 2 * δ) (bR - 2 * δ) h00.le
      (fun i hi => by
        have hi' : i ≠ i₀ := by simpa using hi
        exact ⟨(h0j i hi').le, by have := hab i; linarith, (hj0 i hi').le⟩)
      (fun i hi j hj hij => by
        have hi' : i ≠ i₀ := by simpa using hi
        have hj' : j ≠ i₀ := by simpa using hj
        rcases hsep i j hij (hOC i hi') (hOC j hj') with h | h
        · left
          have := h1 i j (by rw [hai j hj', hbi i hi']; exact h)
          rw [hai j hj', hbi i hi'] at this; linarith
        · right
          have := h1 j i (by rw [hai i hi', hbi j hj']; exact h)
          rw [hai i hi', hbi j hj'] at this; linarith)
    linarith

end SecantConjecture
