/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.RoughSandwich
import MathlibExt.NumberTheory.PrimeClosure.BlockMass
import Mathlib.Tactic

/-!
# A weighted sieve with an explicit level

Let `S` consist of primes through `Y ≥ 1` and give a finite sample complex weights of norm at
most one. Take `‖z‖ ≤ M` and `E ≥ 0`. For each subset `t` of `S` of product at most
`Y^(2k+4)`, assume simultaneous hit sums and counts are within `E` of `weight t * z` and
`weight t * M` respectively. There exist absolute `a > 1` and `L > 0` for the error bound in
`weighted_sieve`. The induction increases `k` by one at each square root of the cutoff.
-/

open Finset Real

namespace MathlibExt.NumberTheory.PrimeClosure

private theorem level_split {Y : ℝ} (hy : 2 ≤ Y) (k : ℕ) :
    2 * Y ^ k * (√Y) ^ (2 * (k + 1) + 4) ≤ Y ^ (2 * k + 4) := by
  have hy' : 0 ≤ Y := by linarith
  rw [show 2 * (k + 1) + 4 = 2 * (k + 3) by omega, pow_mul, sq_sqrt hy',
    mul_assoc, ← pow_add, show 2 * k + 4 = k + (k + 3) + 1 by omega, pow_succ']
  exact mul_le_mul_of_nonneg_right hy (by positivity)

private theorem combine {a C L V W M E Y : ℝ} (k : ℕ) (ha : 1 < a) (hl : 0 < L)
    (hcost : 2 * (exp C * L / a + exp (a * C)) ≤ L * exp (-2 * C))
    (hv : 0 ≤ V) (hw : exp (-2 * C) ≤ W) (hm : 0 ≤ M) (he : 0 ≤ E) (hy : 2 ≤ Y) :
    2 * (exp C * (L / a ^ (k + 1) * V * M) +
      Y ^ k * ((√Y) ^ (2 * (k + 1) + 4) * E) + exp (a * C) / a ^ k * (V * M)) ≤
      L / a ^ k * (V * W) * M + Y ^ (2 * k + 4) * E := by
  have ha' : 0 < a := by linarith
  have h := mul_le_mul_of_nonneg_right
    (hcost.trans (mul_le_mul_of_nonneg_left hw hl.le))
    (by positivity : 0 ≤ V * M / a ^ k)
  have h' := mul_le_mul_of_nonneg_right (level_split hy k) he
  rw [pow_succ a]
  convert add_le_add h h' using 1 <;> ring

private theorem sift_union (X S T : Finset ℕ) :
    sift X (S ∪ T) = sift (sift X S) T := by
  ext x
  simp [sift, union_inter_distrib_right, and_assoc]

private theorem hits_sift (X S T : Finset ℕ) :
    hits (sift X S) T = sift (hits X T) S := by
  ext x
  simp [hits, sift, and_assoc, and_comm, and_left_comm]

private theorem hits_union (X S T : Finset ℕ) :
    hits X (S ∪ T) = hits (hits X S) T := by
  ext x
  simp [hits, union_subset_iff, and_assoc]

private def LocalEstimate (X S : Finset ℕ) (f : ℕ → ℂ) (z : ℂ) (M E D : ℝ) : Prop :=
  ∀ t ⊆ S, (∏ p ∈ t, (p : ℝ)) ≤ D →
    ‖(∑ x ∈ hits X t, f x) - (weight t : ℂ) * z‖ ≤ E ∧
    |((hits X t).card : ℝ) - weight t * M| ≤ E

private theorem LocalEstimate.ones {X S : Finset ℕ} {f : ℕ → ℂ} {z : ℂ} {M E D : ℝ}
    (h : LocalEstimate X S f z M E D) : LocalEstimate X S (fun _ => 1) M M E D := by
  intro t ht hd
  have hh := (h t ht hd).2
  refine ⟨?_, hh⟩
  simpa [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Real.norm_eq_abs] using hh

private theorem LocalEstimate.restrict {X S T t : Finset ℕ} {f : ℕ → ℂ} {z : ℂ}
    {M E Y : ℝ} {k : ℕ} (hy : 2 ≤ Y) (hs : Disjoint S T) (ht : t ⊆ T)
    (hsize : (∏ p ∈ t, (p : ℝ)) ≤ Y ^ k)
    (h : LocalEstimate X (S ∪ T) f z M E (Y ^ (2 * k + 4))) :
    LocalEstimate (hits X t) S f ((weight t : ℂ) * z) (weight t * M) E
      ((√Y) ^ (2 * (k + 1) + 4)) := by
  intro u hu hd
  have hdj := (hs.mono hu ht).symm
  have hprod : (∏ p ∈ t ∪ u, (p : ℝ)) ≤ Y ^ (2 * k + 4) := by
    rw [prod_union hdj]
    have hx : 0 < Y := by linarith
    refine (mul_le_mul hsize hd (by positivity) (by positivity)).trans ?_
    exact le_trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)) (by positivity))
      (level_split hy k)
  have hh := h (t ∪ u) (union_subset (ht.trans subset_union_right)
    (hu.trans subset_union_left)) hprod
  have hw : weight (t ∪ u) = weight t * weight u := prod_union hdj
  rw [hits_union, hw, mul_comm (weight t), Complex.ofReal_mul, mul_assoc,
    mul_assoc] at hh
  exact hh

private theorem recursive_bound {a C L : ℝ} (ha : 1 < a) (hl : 0 < L)
    (hcost : 2 * (exp C * L / a + exp (a * C)) ≤ L * exp (-2 * C))
    (hc : ∀ Y : ℝ, 1 ≤ Y → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ √Y < (p : ℝ) ∧ (p : ℝ) ≤ Y) → ∑ p ∈ S, (p : ℝ)⁻¹ ≤ C)
    (X S : Finset ℕ) (f : ℕ → ℂ) (z : ℂ) (k : ℕ) {M E Y : ℝ}
    (hy : 1 ≤ Y) (hs : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Y)
    (he : 0 ≤ E) (hz : ‖z‖ ≤ M) (hf : ∀ x ∈ X, ‖f x‖ ≤ 1)
    (h : LocalEstimate X S f z M E (Y ^ (2 * k + 4))) :
    ‖(∑ x ∈ sift X S, f x) - Complex.ofReal (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * z‖ ≤
      L / a ^ k * (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * M + Y ^ (2 * k + 4) * E := by
  have ha₀ : 0 < a := by linarith
  generalize hn : ⌊Y⌋₊ = n
  induction n using Nat.strong_induction_on generalizing X S f z k M Y with
  | ind n ih =>
    have hm := (norm_nonneg _).trans hz
    by_cases hy₂ : 2 ≤ Y
    · let A := S.filter fun p : ℕ => (p : ℝ) ≤ √Y
      let B := S \ A
      have hsA : A ⊆ S := filter_subset _ _
      have hAB : Disjoint A B := disjoint_left.mpr fun _ hp hb => (mem_sdiff.mp hb).2 hp
      have hu : S = A ∪ B := (union_sdiff_of_subset hsA).symm
      have hA (p) (hp : p ∈ A) : p.Prime ∧ (p : ℝ) ≤ √Y :=
        ⟨(hs p (hsA hp)).1, (mem_filter.mp hp).2⟩
      have hB (p) (hp : p ∈ B) := hs p (mem_sdiff.mp hp).1
      have hC : ∑ p ∈ B, (p : ℝ)⁻¹ ≤ C := by
        refine hc Y hy B fun p hp => ⟨(hB p hp).1, lt_of_not_ge fun hle => ?_, (hB p hp).2⟩
        exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hle⟩)
      let V := ∏ p ∈ A, (1 - (p : ℝ)⁻¹)
      let W := ∏ p ∈ B, (1 - (p : ℝ)⁻¹)
      have hV : 0 ≤ V := (exp_pos _).le.trans
        (survival_bounds A (fun p hp => (hA p hp).1)).1
      have hW : exp (-2 * C) ≤ W :=
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hC (by norm_num))).trans
          (survival_bounds B (fun p hp => (hB p hp).1)).1
      have hsmall : ⌊√Y⌋₊ < n := by
        have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (hn ▸ Nat.le_floor hy₂ : 2 ≤ n)
        have hlt : Y < (n : ℝ) + 1 := hn ▸ Nat.lt_floor_add_one Y
        rw [Nat.floor_lt (sqrt_nonneg _)]
        nlinarith [sq_sqrt (by linarith : 0 ≤ Y)]
      have hy₁ : 1 ≤ √Y := by nlinarith [sqrt_nonneg Y, sq_sqrt (by linarith : 0 ≤ Y)]
      have hsurv : (∏ p ∈ A ∪ B, (1 - (p : ℝ)⁻¹)) = V * W := prod_union hAB
      rw [hu, sift_union, hsurv, mul_comm V, Complex.ofReal_mul, mul_assoc]
      rw [mul_comm W V]
      refine le_trans (block_sieve (sift X A) B f ((V : ℂ) * z) k hy hB hC ha.le
        (by positivity : 0 ≤ L / a ^ (k + 1) * V * M)
        (by positivity : 0 ≤ (√Y) ^ (2 * (k + 1) + 4) * E) ?_
        (fun x hx => hf x (mem_filter.mp hx).1) ?_) (combine k ha hl hcost hV hW hm he hy₂)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hV]
        exact mul_le_mul_of_nonneg_left hz hV
      intro t ht hk
      have htY : (∏ p ∈ t, (p : ℝ)) ≤ Y ^ k := by
        calc
          _ ≤ ∏ _ ∈ t, Y := prod_le_prod₀ (fun p _ => by positivity)
            fun p hp => (hB p (ht hp)).2
          _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ hy hk
      rw [hu] at h
      have hres := LocalEstimate.restrict hy₂ hAB ht htY h
      have hw : 0 ≤ weight t := by unfold weight; positivity
      have hzm : ‖(weight t : ℂ) * z‖ ≤ weight t * M := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left hz hw
      have h₁ := ih _ hsmall (hits X t) A f _ (k + 1) hy₁ hA hzm
        (fun x hx => hf x (mem_filter.mp hx).1) hres rfl
      have h₂ := ih _ hsmall _ A (fun _ => 1) _ (k + 1) hy₁ hA
        (by simp [abs_of_nonneg hw, abs_of_nonneg hm] : ‖((weight t * M : ℝ) : ℂ)‖ ≤
          weight t * M) (by simp) hres.ones rfl
      rw [hits_sift]
      constructor
      · convert h₁ using 2 <;> ring
      · have h₃ : |((sift (hits X t) A).card : ℝ) - V * (weight t * M)| ≤
            L / a ^ (k + 1) * V * (weight t * M) + (√Y) ^ (2 * (k + 1) + 4) * E := by
          simpa [-Complex.ofReal_prod, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
            ← Complex.ofReal_sub, Real.norm_eq_abs] using h₂
        linarith [(abs_le.mp h₃).2]
    · have hS : S = ∅ := by
        refine eq_empty_of_forall_notMem fun p hp => hy₂ ?_
        exact le_trans (by exact_mod_cast (hs p hp).1.two_le) (hs p hp).2
      have h₀ := (h ∅ (empty_subset _) (by simpa using one_le_pow₀ hy (n := 2 * k + 4))).1
      simp [hits, weight] at h₀
      rw [hS]
      simp only [sift, empty_inter, filter_true, prod_empty, Complex.ofReal_one, one_mul]
      exact h₀.trans (le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_left he
        (one_le_pow₀ hy)))

/-- There are absolute constants `a > 1` and `L > 0` with this property.
Let `X` be a finite sample of naturals with complex weights of norm at most
one, let `‖z‖ ≤ M`, and let `S` consist of primes at most `Y ≥ 1`.
For any natural `k`, suppose that for every subset of `S` with product at
most `Y^(2k+4)`, the sum and count of simultaneous hits approximate
`weight t * z` and `weight t * M` to within `E ≥ 0`. The error for the sifted
sum relative to `V * z` is at most `L / a^k * V * M + Y^(2k+4) * E`,
where `V = ∏ p ∈ S, (1 - 1/p)`. -/
public theorem weighted_sieve :
    ∃ a L : ℝ, 1 < a ∧ 0 < L ∧ ∀ (X S : Finset ℕ) (f : ℕ → ℂ) (z : ℂ) (k : ℕ)
      {M E Y : ℝ}, 1 ≤ Y → (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Y) →
      0 ≤ E → ‖z‖ ≤ M → (∀ x ∈ X, ‖f x‖ ≤ 1) →
      (∀ t ⊆ S, (∏ p ∈ t, (p : ℝ)) ≤ Y ^ (2 * k + 4) →
        ‖(∑ x ∈ hits X t, f x) - (weight t : ℂ) * z‖ ≤ E ∧
        |((hits X t).card : ℝ) - weight t * M| ≤ E) →
      ‖(∑ x ∈ sift X S, f x) - Complex.ofReal (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * z‖ ≤
        L / a ^ k * (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * M + Y ^ (2 * k + 4) * E := by
  obtain ⟨C, hC, hc⟩ := prime_block_mass
  let a := 4 * exp C / exp (-2 * C)
  let L := 4 * exp (a * C) / exp (-2 * C)
  have ha : 1 < a := by
    unfold a
    rw [lt_div_iff₀ (exp_pos _)]
    nlinarith [exp_pos C, exp_le_exp.mpr (by linarith : -2 * C ≤ C)]
  have hl : 0 < L := by unfold L; positivity
  have hcost : 2 * (exp C * L / a + exp (a * C)) ≤ L * exp (-2 * C) := by
    unfold L a
    exact le_of_eq (by field_simp; ring)
  exact ⟨a, L, ha, hl, fun X S f z k => recursive_bound ha hl hcost hc X S f z k⟩

end MathlibExt.NumberTheory.PrimeClosure
