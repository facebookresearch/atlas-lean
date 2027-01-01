/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FiniteFieldLine.FrobeniusTrace
public import MathlibExt.NumberTheory.FiniteFieldLine.PowerFibers

/-!
# Character sums along a line

Apply the uniform estimate over extensions of increasing degree. A fixed linear
combination of shifts isolates each distinct exponential in the resulting power sums.
-/

open Finset Filter Topology

namespace MetaMathlibExt.FiniteFieldLine

private lemma spectrum_bound (s : Multiset ℂ) {n : ℕ} (hn : 0 < n) {r c : ℝ} (hr : 0 < r)
    (h : ∀ k : ℕ, 0 < k → ‖(s.map (· ^ (n * k))).sum‖ ≤ c * r ^ (n * k)) :
    ∀ z ∈ s, ‖z‖ ≤ r := by
  classical
  intro z hz
  by_contra! hlt
  have hz0 := hr.trans hlt
  let t := s.map fun a => (a / z) ^ n
  have ht : 1 ∈ t := Multiset.mem_map.mpr
    ⟨z, hz, by rw [div_self (norm_pos_iff.mp hz0), one_pow]⟩
  have lim : Tendsto (fun k : ℕ => (t.map (· ^ k)).sum) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlt' : (r / ‖z‖) ^ n < 1 :=
      pow_lt_one₀ (by positivity) ((div_lt_one hz0).mpr hlt) hn.ne'
    have hdec := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt').const_mul c
    rw [mul_zero] at hdec
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdec
    filter_upwards [eventually_gt_atTop 0] with k hk
    have eq : (t.map (· ^ k)).sum = (s.map (· ^ (n * k))).sum * (z ^ (n * k))⁻¹ := by
      simp only [t, Multiset.map_map, Function.comp_def, ← pow_mul, div_pow]
      simp only [div_eq_mul_inv, Multiset.sum_map_mul_right]
    rw [eq, norm_mul, norm_inv, norm_pow, ← pow_mul, div_pow, div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h k hk) (by positivity)
  have filter_lim (u : Finset ℂ) : Tendsto (fun k : ℕ =>
      (t.map fun x => x ^ k * ∏ a ∈ u, (x - a)).sum) atTop (𝓝 0) := by
    induction u using Finset.induction_on with
    | empty => simpa using lim
    | @insert a u ha ih =>
      have he := (ih.comp (tendsto_add_atTop_nat 1)).sub (ih.mul_const a)
      rw [zero_mul, sub_zero] at he
      refine he.congr' (Eventually.of_forall fun k => ?_)
      simp only [Function.comp_apply, ← Multiset.sum_map_mul_right,
        ← Multiset.sum_map_sub, prod_insert ha]
      congr 2
      funext x; ring
  let u := t.toFinset.erase 1
  have hne : (t.count 1 : ℂ) * ∏ a ∈ u, (1 - a) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Multiset.count_pos.mpr ht).ne')
      (prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr (mem_erase.mp ha).1.symm)
  apply hne
  refine tendsto_nhds_unique (f := fun k : ℕ => (t.map fun x =>
    x ^ k * ∏ a ∈ u, (x - a)).sum) ?_ (filter_lim u)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [Multiset.sum_map_eq_nsmul_single 1, one_pow, one_mul, nsmul_eq_mul]
  intro x hx hx'
  rw [prod_eq_zero (mem_erase.mpr ⟨hx, Multiset.mem_toFinset.mpr hx'⟩ : x ∈ u)
    (sub_self x), mul_zero]

variable {K L : Type} [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]

private lemma extension_bound [DecidableEq K] {θ : L} (hθ : IntermediateField.adjoin K {θ} = ⊤)
    {χ : MulChar L ℂ} (hχ : χ ≠ 1) :
    ∃ c : ℝ, ∀ k : ℕ, 0 < k →
      ‖moment (weight K θ χ) (Module.finrank K L * k)‖ ≤
        c * Real.sqrt (Fintype.card K) ^ (Module.finrank K L * k) := by
  let := Fintype.ofFinite L
  obtain ⟨c, _, hc⟩ := power_sum_bound
    (∑ i ∈ range (Module.finrank K L), Fintype.card K ^ i) hχ
  refine ⟨c, fun k hk => ?_⟩
  obtain ⟨p, hp⟩ := CharP.exists L
  let : Fact p.Prime := ⟨CharP.char_is_prime L p⟩
  let : NeZero k := ⟨hk.ne'⟩
  let F := FiniteField.Extension L p k
  let := Fintype.ofFinite F
  let := Algebra.compHom F (algebraMap K L)
  let : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨E, f, t, he, hd, hf, ht, hsum⟩ := trace_representation (F := F) hθ χ
  have hr : Module.finrank K L * k = Module.finrank K F := by
    rw [← Module.finrank_mul_finrank K L F, show Module.finrank L F = k from
      FiniteField.finrank_extension L p k]
  have heq : Real.sqrt (Fintype.card F) = Real.sqrt (Fintype.card K) ^ Module.finrank K F := by
    rw [Module.card_eq_pow_finrank (K := K) (V := F), Nat.cast_pow]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (by positivity)]
  rw [hr, hsum, ← heq]
  exact hc F E he f hd hf t ht

/-- Over finite fields, the sum of a nonprincipal multiplicative character along
`a ↦ a b + c` is bounded in norm by `([L : K] - 1) √|K|` when `b ≠ 0` and `c / b`
generates the extension. -/
public theorem line_bound {b c : L} (hb : b ≠ 0) (hθ : IntermediateField.adjoin K {c / b} = ⊤)
    (χ : MulChar L ℂ) (hχ : χ ≠ 1) :
    ‖∑ a : K, χ (algebraMap K L a * b + c)‖ ≤
      ((Module.finrank K L : ℝ) - 1) * Real.sqrt (Fintype.card K) := by
  classical
  let := Fintype.ofFinite L
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  obtain ⟨s, hs, hspec⟩ := exists_spectrum (weight K (c / b) χ)
    (n := Module.finrank K L) (fun _ hj => sliceSum_eq_zero hθ hχ hj)
  obtain ⟨d, hd⟩ := extension_bound hθ hχ
  have hr : 0 < Real.sqrt (Fintype.card K) := by positivity
  have hroot := spectrum_bound s hn (c := d) hr (by
    intro k hk
    have h := hd k hk
    rwa [hspec _ (Nat.mul_pos hn hk), norm_neg] at h)
  have hfirst : moment (weight K (c / b) χ) 1 = ∑ a : K, χ (c / b + algebraMap K L a) := by
    have h := recurrence (weight K (c / b) χ) 0
    simpa only [zero_add, sum_range_one, Nat.sub_zero, sliceSum_zero, mul_one, Nat.cast_zero,
      one_mul, sliceSum_one] using h
  have hnorm : ‖χ b‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by
    rw [← map_pow, FiniteField.pow_card_sub_one_eq_one _ hb, map_one])
    (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := L))).ne'
  have he : ∑ a : K, χ (algebraMap K L a * b + c) =
      (∑ a : K, χ (c / b + algebraMap K L a)) * χ b := by
    rw [sum_mul]
    exact sum_congr rfl fun a _ => by rw [← map_mul, add_mul, div_mul_cancel₀ _ hb, add_comm]
  rw [he, norm_mul, hnorm, mul_one, ← hfirst, hspec 1 one_pos, norm_neg]
  simp only [pow_one, Multiset.map_id']
  refine (norm_multiset_sum_le s).trans ?_
  calc
    _ ≤ (s.map fun _ => Real.sqrt (Fintype.card K)).sum :=
      Multiset.sum_map_le_sum_map _ _ hroot
    _ = (s.card : ℝ) * Real.sqrt (Fintype.card K) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hn]
      exact_mod_cast hs) hr.le

end MetaMathlibExt.FiniteFieldLine
