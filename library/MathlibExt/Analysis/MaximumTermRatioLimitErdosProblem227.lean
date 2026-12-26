/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Maximum term versus maximum modulus

`MathlibExt.Analysis.MaximumTermRatioLimitErdosProblem227Wanted.maximumTermRatioLimitIsZero_refuted`
gives an entire series with infinitely many nonzero coefficients whose maximum term divided by
its maximum modulus tends to a nonzero limit.

Source: T. F. Bloom, Erdős Problems, Problem #227, https://www.erdosproblems.com/227 (status
DISPROVED). UnsolvedMath record UM-30006779 (`EP-227`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Analysis.MaximumTermRatioLimitErdosProblem227Wanted

open Filter Topology

/-- The real supremum `μ(r) = sup_n |a_n| r^n`, for arbitrary coefficients `a` and real `r`: `0`
when the family is not bounded above, and not attained in general (for `r = 1` and
`a_n = 1 - 1/(n+2)` it is `1`, which no term equals). When the power series `∑ a_n z^n` converges
on `ℂ` and `r ≥ 0`, the terms are nonnegative and tend to `0`, so the supremum is attained and is
the maximum term `max_n |a_n| r^n`. -/
noncomputable def maxTerm (a : ℕ → ℂ) (r : ℝ) : ℝ :=
  ⨆ n : ℕ, ‖a n‖ * r ^ n

/-- The real supremum `M(r) = sup_{|z| = r} |∑' n, a_n z^n|` over the circle of radius `r`, where
the unconditional sum is `0` where the series does not converge and the supremum of an empty family
or of one not bounded above is `0`; in particular `M(r) = 0` for `r < 0`. When the series
converges on `ℂ` (`f(z) = ∑ a_n z^n` entire) and `r ≥ 0`, `|f|` is continuous on the compact
circle, so the supremum is attained and is the maximum modulus `max_{|z| = r} |f(z)|`. -/
noncomputable def maxModulus (a : ℕ → ℂ) (r : ℝ) : ℝ :=
  ⨆ z : Metric.sphere (0 : ℂ) r, ‖∑' n : ℕ, a n * (z : ℂ) ^ n‖

/-- Erdős Problem 227: for every entire `f(z) = ∑ a_n z^n` that is not a polynomial (the series
converges everywhere and infinitely many `a_n ≠ 0`), if `μ(r) / M(r)` has a limit as `r → ∞`, the
limit is `0`. -/
def maximumTermRatioLimitIsZero : Prop :=
  ∀ a : ℕ → ℂ, (∀ z : ℂ, Summable (fun n => a n * z ^ n)) → {n | a n ≠ 0}.Infinite →
    ∀ L : ℝ, Tendsto (fun r => maxTerm a r / maxModulus a r) atTop (𝓝 L) → L = 0

section Helpers

-- Choose the scales so consecutive central terms cross at radius `n + 2`.
-- The growing degree gaps suppress all but two blocks on each radial interval.
private def gap (n : ℕ) : ℕ := 16 * (n + 2) ^ 2

private def degree : ℕ → ℕ
  | 0 => 0
  | n + 1 => degree n + gap n

private def radius (n : ℕ) : ℝ := n + 2

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private noncomputable def scale : ℕ → ℝ
  | 0 => 1
  | n + 1 => scale n / radius n ^ gap n

private theorem scale_pos (n : ℕ) : 0 < scale n := by
  induction n with
  | zero => norm_num [scale]
  | succ n ih => exact div_pos ih (pow_pos (radius_pos n) _)

private noncomputable def stem (r : ℝ) (n : ℕ) : ℝ := scale n * r ^ degree n

private noncomputable def weight (r : ℝ) (n : ℕ) : ℝ := stem r n * r

private noncomputable def factor (r : ℝ) (n : ℕ) : ℝ :=
  radius n / 2 + r + r ^ 2 / (2 * radius n)

private noncomputable def envelope (r : ℝ) (n : ℕ) : ℝ := stem r n * factor r n

private theorem stem_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ stem r n :=
  mul_nonneg (scale_pos n).le (pow_nonneg hr _)

private theorem weight_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < weight r n :=
  mul_pos (mul_pos (scale_pos n) (pow_pos hr _)) hr

private theorem factor_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ factor r n := by
  have := radius_pos n
  unfold factor
  positivity

private theorem envelope_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ envelope r n :=
  mul_nonneg (stem_nonneg hr n) (factor_nonneg hr n)

private theorem stem_succ (r : ℝ) (n : ℕ) :
    stem r (n + 1) = stem r n * (r / radius n) ^ gap n := by
  simp only [stem, scale, degree, div_pow, pow_add]
  ring

private theorem factor_compare {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    factor r (n + 1) ≤ 2 * factor r n ∧ factor r n ≤ 2 * factor r (n + 1) := by
  have hp := radius_pos n
  have hq := radius_pos (n + 1)
  have h₁ : radius n ≤ radius (n + 1) := by simp [radius]
  have h₂ : radius (n + 1) ≤ 2 * radius n := by
    simp only [radius, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha : r ^ 2 / (2 * radius (n + 1)) ≤ r ^ 2 / (2 * radius n) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hb : r ^ 2 / (2 * radius n) ≤ 2 * (r ^ 2 / (2 * radius (n + 1))) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg r)]
  unfold factor
  constructor <;> linarith

private theorem gap_pow (n : ℕ) {t : ℝ} (ht : 1 + 1 / (2 * radius n) ≤ t) :
    4 * radius n ≤ t ^ gap n := by
  have hp := radius_pos n
  have hδ : 0 ≤ 1 / (2 * radius n) := by positivity
  have h := one_add_mul_le_pow (a := 1 / (2 * radius n)) (by linarith) (gap n)
  have hg : (gap n : ℝ) = 16 * radius n ^ 2 := by simp [gap, radius]
  calc
    4 * radius n ≤ 1 + (gap n : ℝ) * (1 / (2 * radius n)) := by
      rw [hg]
      field_simp
      nlinarith
    _ ≤ (1 + 1 / (2 * radius n)) ^ gap n := h
    _ ≤ t ^ gap n := pow_le_pow_left₀ (by linarith) ht _

private theorem envelope_rise {r : ℝ} {n : ℕ} (h : radius n + 1 / 2 ≤ r) :
    2 * radius n * envelope r n ≤ envelope r (n + 1) := by
  have hp := radius_pos n
  have hr : 0 ≤ r := by linarith
  have ht : 1 + 1 / (2 * radius n) ≤ r / radius n := by
    calc
      1 + 1 / (2 * radius n) = (radius n + 1 / 2) / radius n := by field_simp
      _ ≤ r / radius n := div_le_div_of_nonneg_right h hp.le
  have hg := gap_pow n ht
  have hf := (factor_compare hr n).2
  have hs := stem_nonneg hr n
  have hfn := factor_nonneg hr (n + 1)
  rw [envelope, envelope, stem_succ]
  calc
    2 * radius n * (stem r n * factor r n)
        ≤ 2 * radius n * (stem r n * (2 * factor r (n + 1))) := by gcongr
    _ = (stem r n * (4 * radius n)) * factor r (n + 1) := by ring
    _ ≤ _ := by gcongr

private theorem envelope_fall {r : ℝ} {n : ℕ} (hr : 0 ≤ r) (h : r + 1 / 2 ≤ radius n) :
    2 * radius n * envelope r (n + 1) ≤ envelope r n := by
  have hp := radius_pos n
  have hpow : 4 * radius n * (r / radius n) ^ gap n ≤ 1 := by
    by_cases hz : r = 0
    · subst r
      have hg : gap n ≠ 0 := by unfold gap; positivity
      simp [zero_pow hg]
    have hr' := lt_of_le_of_ne hr (Ne.symm hz)
    have ht : 1 + 1 / (2 * radius n) ≤ radius n / r := by
      apply (le_div_iff₀ hr').2
      have : 1 / (2 * radius n) * r ≤ 1 / 2 := by
        calc
          _ ≤ 1 / (2 * radius n) * radius n :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 1 / 2 := by field_simp
      linarith
    calc
      _ ≤ (radius n / r) ^ gap n * (r / radius n) ^ gap n :=
        mul_le_mul_of_nonneg_right (gap_pow n ht) (by positivity)
      _ = 1 := by rw [← mul_pow]; field_simp; simp
  have hf := (factor_compare hr n).1
  have hs := stem_nonneg hr n
  have hfn := factor_nonneg hr n
  rw [envelope, envelope, stem_succ]
  calc
    _ ≤ 2 * radius n * ((stem r n * (r / radius n) ^ gap n) * (2 * factor r n)) := by
      gcongr
    _ = (4 * radius n * (r / radius n) ^ gap n) * (stem r n * factor r n) := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hpow (mul_nonneg hs hfn)

private theorem envelope_summable {r : ℝ} (hr : 0 ≤ r) : Summable (envelope r) := by
  apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt r
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hnr : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h := envelope_fall hr (n := n) (by unfold radius; linarith)
  have hrad : 1 ≤ radius n := by
    unfold radius
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Real.norm_of_nonneg (envelope_nonneg hr _), Real.norm_of_nonneg (envelope_nonneg hr _)]
  nlinarith [mul_le_mul_of_nonneg_right hrad (envelope_nonneg hr (n + 1))]

private theorem degree_separated (n : ℕ) : degree n + 3 ≤ degree (n + 1) := by
  rw [degree]
  unfold gap
  have : 0 < (n + 2) ^ 2 := by positivity
  omega

private theorem degree_mono : StrictMono degree :=
  strictMono_nat_of_lt_succ fun n => by have := degree_separated n; omega

private def slot (p : ℕ × Fin 3) : ℕ := degree p.1 + p.2.val

private theorem slot_injective : Function.Injective slot := by
  rintro ⟨n, i⟩ ⟨m, j⟩ h
  change degree n + i.val = degree m + j.val at h
  have hnm : n = m := by
    rcases lt_trichotomy n m with hnm | hnm | hnm
    · have hle := (degree_separated n).trans (degree_mono.monotone (Nat.succ_le_of_lt hnm))
      omega
    · exact hnm
    · have hle := (degree_separated m).trans (degree_mono.monotone (Nat.succ_le_of_lt hnm))
      omega
  subst m
  have : i = j := Fin.ext (by omega)
  subst j
  rfl

private def paritySign (n : ℕ) : ℝ := (-1) ^ n

private theorem abs_paritySign (n : ℕ) : |paritySign n| = 1 := by simp [paritySign, abs_pow]

private theorem paritySign_sq (n : ℕ) : paritySign n ^ 2 = 1 := by
  rw [← sq_abs, abs_paritySign, one_pow]

private theorem paritySign_succ (n : ℕ) : paritySign (n + 1) = -paritySign n := by
  simp [paritySign, pow_succ]

-- Each block has three terms. Its two outer coefficients change sign from block to block.
private noncomputable def raw (n : ℕ) (i : Fin 3) : ℝ :=
  if i = 0 then paritySign n * radius n / 2 else
  if i = 1 then 1 else paritySign n / (2 * radius n)

private noncomputable def coeff (p : ℕ × Fin 3) : ℂ := (scale p.1 * raw p.1 p.2 : ℝ)

private noncomputable def witness : ℕ → ℂ := Function.extend slot coeff 0

private theorem witness_at_slot (p : ℕ × Fin 3) : witness (slot p) = coeff p :=
  slot_injective.extend_apply coeff 0 p

private theorem witness_off_slot {j : ℕ} (hj : j ∉ Set.range slot) : witness j = 0 :=
  Function.extend_apply' _ _ _ hj

private noncomputable def term (z : ℂ) (p : ℕ × Fin 3) : ℂ := coeff p * z ^ slot p

private noncomputable def block (z : ℂ) (n : ℕ) : ℂ := ∑ i : Fin 3, term z (n, i)

private theorem norm_term_zero (z : ℂ) (n : ℕ) :
    ‖term z (n, 0)‖ = stem ‖z‖ n * (radius n / 2) := by
  simp [term, coeff, slot, raw, stem, norm_pow, abs_paritySign,
    abs_of_pos (scale_pos n), abs_of_pos (radius_pos n)]
  ring

private theorem norm_term_one (z : ℂ) (n : ℕ) :
    ‖term z (n, 1)‖ = weight ‖z‖ n := by
  simp [term, coeff, slot, raw, weight, stem, norm_pow, pow_succ,
    abs_of_pos (scale_pos n)]
  ring

private theorem norm_term_two (z : ℂ) (n : ℕ) :
    ‖term z (n, 2)‖ = stem ‖z‖ n * (‖z‖ ^ 2 / (2 * radius n)) := by
  simp [term, coeff, slot, raw, stem, norm_pow, abs_paritySign, pow_add,
    abs_of_pos (scale_pos n), abs_of_pos (radius_pos n)]
  ring

private theorem sum_norm_term (z : ℂ) (n : ℕ) :
    ∑ i : Fin 3, ‖term z (n, i)‖ = envelope ‖z‖ n := by
  rw [Fin.sum_univ_three, norm_term_zero, norm_term_one, norm_term_two]
  unfold envelope factor weight
  ring

private theorem norm_block_le (z : ℂ) (n : ℕ) : ‖block z n‖ ≤ envelope ‖z‖ n :=
  (norm_sum_le _ _).trans_eq (sum_norm_term z n)

private theorem summable_term (z : ℂ) : Summable (term z) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun p => norm_nonneg (term z p))).2
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simpa only [tsum_fintype, sum_norm_term] using envelope_summable (norm_nonneg z)

private theorem hasSum_witness (z : ℂ) :
    HasSum (fun n => witness n * z ^ n) (∑' n, block z n) := by
  have h := summable_term z
  have hb : (∑' p, term z p) = ∑' n, block z n := by
    simpa only [tsum_fintype, block] using h.tsum_prod' (fun n => (hasSum_fintype _).summable)
  apply (slot_injective.hasSum_iff (f := fun n => witness n * z ^ n) ?_).1
  · rw [← hb]
    exact h.hasSum.congr_fun (fun p => by simp [term, witness_at_slot])
  · intro n hn
    simp [witness_off_slot hn]

private theorem summable_block (z : ℂ) : Summable (block z) :=
  Summable.of_norm_bounded (envelope_summable (norm_nonneg z)) (norm_block_le z)

private theorem infinite_witness : {n | witness n ≠ 0}.Infinite := by
  refine (Set.infinite_range_of_injective
    (slot_injective.comp (fun _ _ h => congrArg Prod.fst h :
      Function.Injective (fun n : ℕ => (n, (1 : Fin 3)))))).mono ?_
  rintro _ ⟨n, rfl⟩
  change witness (slot (n, 1)) ≠ 0
  rw [witness_at_slot]
  simpa [coeff, raw] using (scale_pos n).ne'

-- After removing radial drift, consecutive blocks have complementary angular profiles.
private noncomputable def ideal (r : ℝ) (u : ℂ) (n : ℕ) : ℂ :=
  (weight r n : ℂ) * u ^ degree n *
    ((paritySign n : ℂ) * (u + (paritySign n : ℂ)) ^ 2 / 2)

private theorem norm_ideal {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u‖ = 1) (n : ℕ) :
    ‖ideal r u n‖ = weight r n * (1 + paritySign n * u.re) := by
  have hnorm : ‖u + (paritySign n : ℂ)‖ ^ 2 = 2 * (1 + paritySign n * u.re) := by
    have h := Complex.sq_norm u
    rw [hu, Complex.normSq_apply] at h
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    nlinarith [paritySign_sq n]
  simp only [ideal, norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (weight_pos hr n), hu, one_pow, mul_one, abs_paritySign, one_mul, hnorm]
  have ht : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [ht]
  ring

private theorem block_error {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u‖ = 1) (n : ℕ) :
    ‖block ((r : ℂ) * u) n - ideal r u n‖ ≤
      weight r n * (|radius n / r - 1| + |r / radius n - 1|) / 2 := by
  have hs : (paritySign n : ℂ) ^ 2 = 1 := by exact_mod_cast paritySign_sq n
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hR : (radius n : ℂ) ≠ 0 := by exact_mod_cast (radius_pos n).ne'
  have heq : block ((r : ℂ) * u) n - ideal r u n =
      (weight r n : ℂ) * u ^ degree n * (paritySign n : ℂ) *
        (((radius n / r - 1 : ℝ) : ℂ) / 2 + ((r / radius n - 1 : ℝ) : ℂ) * u ^ 2 / 2) := by
    have hquad : (paritySign n : ℂ) * (u + (paritySign n : ℂ)) ^ 2 / 2 =
        (paritySign n : ℂ) / 2 + u + (paritySign n : ℂ) * u ^ 2 / 2 := by
      linear_combination (u + (paritySign n : ℂ) / 2) * hs
    simp only [block, Fin.sum_univ_three, term, coeff, slot, raw, ideal, hquad, weight, stem]
    norm_num [pow_add, mul_pow]
    field_simp
    ring
  rw [heq, norm_mul]
  calc
    _ ≤ _ * (‖((radius n / r - 1 : ℝ) : ℂ) / 2‖ +
        ‖((r / radius n - 1 : ℝ) : ℂ) * u ^ 2 / 2‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = _ := by
      have ht : ‖(2 : ℂ)‖ = 2 := by norm_num
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (weight_pos hr n), abs_paritySign, hu, ht, one_pow]
      ring

private noncomputable def peak (r : ℝ) (k : ℕ) : ℝ := max (weight r k) (weight r (k + 1))

private theorem peak_pos {r : ℝ} (hr : 0 < r) (k : ℕ) : 0 < peak r k :=
  (weight_pos hr k).trans_le (le_max_left _ _)

private theorem core_ratios {r : ℝ} {k i : ℕ} (hl : (k : ℝ) + 3 / 2 ≤ r)
    (hh : r ≤ (k : ℝ) + 5 / 2) (hi : i = k ∨ i = k + 1) :
    |radius i / r - 1| ≤ 2 / (k + 1 : ℝ) ∧ |r / radius i - 1| ≤ 2 / (k + 1 : ℝ) := by
  have hk : 0 < (k + 1 : ℝ) := by positivity
  have hr : 0 < r := by linarith
  have hR : (k + 1 : ℝ) ≤ radius i := by
    rcases hi with rfl | rfl <;> simp [radius]
  have habs : |radius i - r| ≤ 2 := by
    apply abs_le.2
    rcases hi with rfl | rfl <;> simp only [radius, Nat.cast_add, Nat.cast_one] <;>
      constructor <;> linarith
  have estimate : ∀ {x : ℝ}, (k + 1 : ℝ) ≤ x → |radius i - r| / x ≤ 2 / (k + 1 : ℝ) := by
    intro x hx
    exact (div_le_div_of_nonneg_right habs (hk.le.trans hx)).trans
      (div_le_div_of_nonneg_left (by norm_num) hk hx)
  constructor
  · rw [div_sub_one hr.ne', abs_div, abs_of_pos hr]
    exact estimate (by linarith)
  · rw [div_sub_one (radius_pos i).ne', abs_div, abs_of_pos (radius_pos i), abs_sub_comm]
    exact estimate hR

private theorem core_envelope {r : ℝ} {k i : ℕ} (hl : (k : ℝ) + 3 / 2 ≤ r)
    (hh : r ≤ (k : ℝ) + 5 / 2) (hi : i = k ∨ i = k + 1) :
    envelope r i ≤ 4 * weight r i := by
  have hnon : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hr : 0 < r := by linarith
  have hR := radius_pos i
  have htwo : 2 / ((k : ℝ) + 1) ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have h := core_ratios hl hh hi
  have ha : radius i / r ≤ 3 := by linarith [(le_abs_self _).trans (h.1.trans htwo)]
  have hb : r / radius i ≤ 3 := by linarith [(le_abs_self _).trans (h.2.trans htwo)]
  have hf : factor r i ≤ 4 * r := by
    unfold factor
    have ha' := (div_le_iff₀ hr).1 ha
    have hb' := (div_le_iff₀ hR).1 hb
    have he : r ^ 2 / (2 * radius i) ≤ 3 * r / 2 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_left hb' hr.le]
    linarith
  calc
    envelope r i ≤ stem r i * (4 * r) :=
      mul_le_mul_of_nonneg_left hf (stem_nonneg hr.le i)
    _ = 4 * weight r i := by unfold weight; ring

-- The envelope decays geometrically on both sides of the two blocks near the crossing.
private theorem tail_left {r : ℝ} {k : ℕ} (hl : (k : ℝ) + 3 / 2 ≤ r) :
    (∑ n ∈ Finset.range k, envelope r n) ≤ envelope r k / (k + 1 : ℝ) := by
  have hr : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) k]
  induction k with
  | zero => simp [envelope_nonneg hr]
  | succ k ih =>
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_num
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hk' : (k : ℝ) + 3 / 2 ≤ r := by linarith
    have hprev := ih hk'
    have hsmall : envelope r k / (k + 1 : ℝ) ≤ envelope r k := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [envelope_nonneg hr k]
    rw [Finset.sum_range_succ]
    apply (le_div_iff₀ (by positivity)).2
    rw [hcast]
    have hg := envelope_rise (r := r) (n := k) (by unfold radius; linarith)
    rw [radius] at hg
    nlinarith [mul_le_mul_of_nonneg_right (hprev.trans hsmall) (show 0 ≤ (k : ℝ) + 2 by positivity)]

private theorem tail_right {r : ℝ} {k : ℕ} (hr : 0 ≤ r) (hh : r ≤ (k : ℝ) + 5 / 2) :
    (∑' n, envelope r (n + (k + 2))) ≤ envelope r (k + 1) / radius (k + 1) := by
  have hfall : ∀ j ≥ k + 1, 2 * radius j * envelope r (j + 1) ≤ envelope r j := by
    intro j hj
    have hcast : ((k : ℝ) + 1) ≤ j := by exact_mod_cast hj
    exact envelope_fall hr (by unfold radius; linarith)
  have hg (n : ℕ) :
      envelope r (n + (k + 2)) ≤ ((1 : ℝ) / 2) ^ n * envelope r (k + 2) := by
    have hstep (j : ℕ) :
        envelope r (j + 1 + (k + 2)) ≤ (1 / 2) * envelope r (j + (k + 2)) := by
      have h := hfall (j + (k + 2)) (by omega)
      have hR : 1 ≤ radius (j + (k + 2)) := by
        unfold radius
        linarith [Nat.cast_nonneg (α := ℝ) (j + (k + 2))]
      rw [show j + 1 + (k + 2) = j + (k + 2) + 1 by omega]
      nlinarith [mul_le_mul_of_nonneg_right hR (envelope_nonneg hr (j + (k + 2) + 1))]
    simpa only [Nat.zero_add] using
      le_geom (u := fun j => envelope r (j + (k + 2))) (by norm_num) n (fun j _ => hstep j)
  have hs : Summable (fun n => envelope r (n + (k + 2))) :=
    (summable_nat_add_iff (k + 2)).2 (envelope_summable hr)
  calc
    _ ≤ ∑' n : ℕ, ((1 : ℝ) / 2) ^ n * envelope r (k + 2) :=
      hs.tsum_le_tsum hg (summable_geometric_two.mul_right _)
    _ = 2 * envelope r (k + 2) := by rw [tsum_mul_right, tsum_geometric_two]
    _ ≤ _ := by
      apply (le_div_iff₀ (radius_pos (k + 1))).2
      nlinarith [hfall (k + 1) le_rfl]

private theorem tail_bounds {r : ℝ} {k : ℕ} (hl : (k : ℝ) + 3 / 2 ≤ r)
    (hh : r ≤ (k : ℝ) + 5 / 2) :
    (∑ n ∈ Finset.range k, envelope r n) + (∑' n, envelope r (n + (k + 2))) ≤
      8 * peak r k / (k + 1 : ℝ) := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hr : 0 < r := by linarith
  have hL := (tail_left hl).trans (div_le_div_of_nonneg_right
    ((core_envelope hl hh (Or.inl rfl)).trans
      (mul_le_mul_of_nonneg_left (le_max_left (weight r k) (weight r (k + 1))) (by norm_num)))
    (by positivity : 0 ≤ (k + 1 : ℝ)))
  have hR := (tail_right hr.le hh).trans (div_le_div_of_nonneg_right
    ((core_envelope hl hh (Or.inr rfl)).trans
      (mul_le_mul_of_nonneg_left (le_max_right (weight r k) (weight r (k + 1))) (by norm_num)))
    (radius_pos (k + 1)).le)
  have hden : (k + 1 : ℝ) ≤ radius (k + 1) := by simp [radius]
  have hp := peak_pos hr k
  change _ ≤ 4 * peak r k / (k + 1 : ℝ) at hL
  change _ ≤ 4 * peak r k / radius (k + 1) at hR
  have hR' := hR.trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * peak r k)
    (by positivity : 0 < (k + 1 : ℝ)) hden)
  exact (add_le_add hL hR').trans_eq (by ring)

private theorem term_le_envelope (z : ℂ) (n : ℕ) (i : Fin 3) :
    ‖term z (n, i)‖ ≤ envelope ‖z‖ n := by
  rw [← sum_norm_term]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (term z (n, j))) (Finset.mem_univ i)

private theorem term_le_core {r : ℝ} {k i : ℕ} (hk : 1 ≤ k)
    (hl : (k : ℝ) + 3 / 2 ≤ r) (hh : r ≤ (k : ℝ) + 5 / 2) (hi : i = k ∨ i = k + 1)
    (j : Fin 3) : ‖term (r : ℂ) (i, j)‖ ≤ weight r i := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 0 < r := by linarith
  have hnorm : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
  have htwo : 2 / (k + 1 : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have h := core_ratios hl hh hi
  have ha : radius i ≤ 2 * r := (div_le_iff₀ hr).1 (by
    linarith [(le_abs_self _).trans (h.1.trans htwo)])
  have hb : r ≤ 2 * radius i := (div_le_iff₀ (radius_pos i)).1 (by
    linarith [(le_abs_self _).trans (h.2.trans htwo)])
  fin_cases j
  · change ‖term (r : ℂ) (i, 0)‖ ≤ weight r i
    rw [norm_term_zero, hnorm, weight]
    exact mul_le_mul_of_nonneg_left (by linarith) (stem_nonneg hr.le i)
  · change ‖term (r : ℂ) (i, 1)‖ ≤ weight r i
    rw [norm_term_one, hnorm]
  · change ‖term (r : ℂ) (i, 2)‖ ≤ weight r i
    rw [norm_term_two, hnorm, weight]
    apply mul_le_mul_of_nonneg_left _ (stem_nonneg hr.le i)
    have hR := radius_pos i
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith [mul_le_mul_of_nonneg_left hb hr.le])

private theorem maxTerm_eq_peak {r : ℝ} {k : ℕ} (hk : 7 ≤ k)
    (hl : (k : ℝ) + 3 / 2 ≤ r) (hh : r ≤ (k : ℝ) + 5 / 2) :
    maxTerm witness r = peak r k := by
  have hk' : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 0 < r := by linarith
  have hz : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
  have hn (p : ℕ × Fin 3) : ‖witness (slot p)‖ * r ^ slot p = ‖term (r : ℂ) p‖ := by
    rw [term, witness_at_slot, norm_mul, norm_pow, hz]
  have ht := tail_bounds hl hh
  have htail : 8 * peak r k / (k + 1 : ℝ) ≤ peak r k := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [peak_pos hr k]
  have hL : 0 ≤ ∑ n ∈ Finset.range k, envelope r n :=
    Finset.sum_nonneg (fun n _ => envelope_nonneg hr.le n)
  have hR : 0 ≤ ∑' n, envelope r (n + (k + 2)) := tsum_nonneg (fun _ => envelope_nonneg hr.le _)
  have hall : ∀ j, ‖witness j‖ * r ^ j ≤ peak r k := by
    intro j
    by_cases hj : j ∈ Set.range slot
    · obtain ⟨⟨i, t⟩, rfl⟩ := hj
      rw [hn]
      by_cases hi : i = k ∨ i = k + 1
      · apply (term_le_core (by omega) hl hh hi t).trans
        rcases hi with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      have he := term_le_envelope (r : ℂ) i t
      rw [hz] at he
      apply he.trans
      by_cases hlt : i < k
      · have hsingle := Finset.single_le_sum
          (f := envelope r) (fun j _ => envelope_nonneg hr.le j) (Finset.mem_range.2 hlt)
        linarith
      · have hij : i = (i - (k + 2)) + (k + 2) := by omega
        have hs := (summable_nat_add_iff (k + 2)).2 (envelope_summable hr.le)
        have hsingle := hs.le_tsum (i - (k + 2)) (fun j _ => envelope_nonneg hr.le _)
        rw [← hij] at hsingle
        linarith
    · rw [witness_off_slot hj, norm_zero, zero_mul]
      exact (peak_pos hr k).le
  unfold maxTerm
  apply le_antisymm (ciSup_le hall)
  have hbd : BddAbove (Set.range fun j => ‖witness j‖ * r ^ j) := ⟨peak r k, by
    rintro _ ⟨j, rfl⟩
    exact hall j⟩
  apply max_le
  · have h := le_ciSup hbd (slot (k, 1))
    rw [hn, norm_term_one, hz] at h
    exact h
  · have h := le_ciSup hbd (slot (k + 1, 1))
    rw [hn, norm_term_one, hz] at h
    exact h

private noncomputable def pair (r : ℝ) (k : ℕ) (u : ℂ) : ℂ :=
  ideal r u k + ideal r u (k + 1)

private theorem pair_upper {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) :
    ‖pair r k u‖ ≤ 2 * peak r k := by
  have h₁ : 0 ≤ 1 + paritySign k * u.re := by
    have h := norm_ideal hr hu k
    by_contra! hn
    have := mul_neg_of_pos_of_neg (weight_pos hr k) hn
    linarith [norm_nonneg (ideal r u k)]
  have h₂ : 0 ≤ 1 + paritySign (k + 1) * u.re := by
    have h := norm_ideal hr hu (k + 1)
    by_contra! hn
    have := mul_neg_of_pos_of_neg (weight_pos hr (k + 1)) hn
    linarith [norm_nonneg (ideal r u (k + 1))]
  calc
    ‖pair r k u‖ ≤ ‖ideal r u k‖ + ‖ideal r u (k + 1)‖ := norm_add_le _ _
    _ ≤ peak r k * (1 + paritySign k * u.re) + peak r k * (1 + paritySign (k + 1) * u.re) := by
      rw [norm_ideal hr hu, norm_ideal hr hu]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h₁)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) h₂)
    _ = 2 * peak r k := by rw [paritySign_succ]; ring

-- At the peak of either profile the adjacent profile vanishes.
private theorem pair_attained {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖pair r k u‖ = 2 * peak r k := by
  rcases le_total (weight r k) (weight r (k + 1)) with h | h
  · have hu : ‖(paritySign (k + 1) : ℂ)‖ = 1 := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_paritySign]
    refine ⟨_, hu, ?_⟩
    have ha := norm_ideal hr hu k
    have hb := norm_ideal hr hu (k + 1)
    simp only [Complex.ofReal_re] at ha hb
    have hz : ‖ideal r (paritySign (k + 1) : ℂ) k‖ = 0 := by
      rw [ha, paritySign_succ k, mul_neg, ← pow_two, paritySign_sq]
      ring
    rw [pair, norm_eq_zero.mp hz, zero_add, hb, peak, max_eq_right h]
    rw [← pow_two, paritySign_sq]
    ring
  · have hu : ‖(paritySign k : ℂ)‖ = 1 := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_paritySign]
    refine ⟨_, hu, ?_⟩
    have ha := norm_ideal hr hu k
    have hb := norm_ideal hr hu (k + 1)
    simp only [Complex.ofReal_re, paritySign_succ k] at ha hb
    have hh := paritySign_sq k
    rw [pow_two] at hh
    have hz : ‖ideal r (paritySign k : ℂ) (k + 1)‖ = 0 := by rw [hb, neg_mul, hh]; ring
    rw [pair, norm_eq_zero.mp hz, add_zero, ha, peak, max_eq_left h, hh]
    ring

private theorem pair_error {r : ℝ} {k : ℕ} (hl : (k : ℝ) + 3 / 2 ≤ r)
    (hh : r ≤ (k : ℝ) + 5 / 2) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖(∑' n, witness n * ((r : ℂ) * u) ^ n) - pair r k u‖ ≤
      12 * peak r k / (k + 1 : ℝ) := by
  have hr : 0 < r := by linarith [Nat.cast_nonneg (α := ℝ) k]
  let z : ℂ := (r : ℂ) * u
  have hz : ‖z‖ = r := by simp [z, hu, abs_of_pos hr]
  have hb (n : ℕ) : ‖block z n‖ ≤ envelope r n := by simpa [hz] using norm_block_le z n
  have hL : ‖∑ n ∈ Finset.range k, block z n‖ ≤ ∑ n ∈ Finset.range k, envelope r n :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hb n)
  have hR : ‖∑' n, block z (n + (k + 2))‖ ≤ ∑' n, envelope r (n + (k + 2)) :=
    tsum_of_norm_bounded ((summable_nat_add_iff (k + 2)).2 (envelope_summable hr.le)).hasSum
      (fun n => hb (n + (k + 2)))
  have hc (i : ℕ) (hi : i = k ∨ i = k + 1) :
      ‖block z i - ideal r u i‖ ≤ 2 * peak r k / (k + 1 : ℝ) := by
    have hw : weight r i ≤ peak r k := by
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have h := core_ratios hl hh hi
    calc
      _ ≤ weight r i * (|radius i / r - 1| + |r / radius i - 1|) / 2 := block_error hr hu i
      _ ≤ peak r k * (2 / (k + 1 : ℝ) + 2 / (k + 1 : ℝ)) / 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul hw (add_le_add h.1 h.2) (by positivity) (peak_pos hr k).le) (by norm_num)
      _ = _ := by ring
  change ‖(∑' n, witness n * z ^ n) - pair r k u‖ ≤ _
  rw [(hasSum_witness z).tsum_eq]
  rw [← (summable_block z).sum_add_tsum_nat_add (k + 2),
    Finset.sum_range_succ, Finset.sum_range_succ, pair]
  calc
    _ = ‖((∑ n ∈ Finset.range k, block z n) + (∑' n, block z (n + (k + 2)))) +
        ((block z k - ideal r u k) + (block z (k + 1) - ideal r u (k + 1)))‖ := by
      congr 1
      abel
    _ ≤ (‖∑ n ∈ Finset.range k, block z n‖ + ‖∑' n, block z (n + (k + 2))‖) +
        (‖block z k - ideal r u k‖ + ‖block z (k + 1) - ideal r u (k + 1)‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ _ := by
      apply (add_le_add ((add_le_add hL hR).trans (tail_bounds hl hh))
        (add_le_add (hc k (Or.inl rfl)) (hc (k + 1) (Or.inr rfl)))).trans_eq
      ring

private theorem modulus_bounds {r : ℝ} {k : ℕ} (hl : (k : ℝ) + 3 / 2 ≤ r)
    (hh : r ≤ (k : ℝ) + 5 / 2) :
    |maxModulus witness r - 2 * peak r k| ≤ 12 * peak r k / (k + 1 : ℝ) := by
  have hr : 0 < r := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let E := 12 * peak r k / (k + 1 : ℝ)
  let f (z : ℂ) := ∑' n, witness n * z ^ n
  have hnorm : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
  have hupp (z : Metric.sphere (0 : ℂ) r) : ‖f z‖ ≤ 2 * peak r k + E := by
    have hz : ‖(z : ℂ)‖ = r := by
      simpa only [Metric.mem_sphere, Complex.dist_eq, sub_zero] using z.property
    let u := (z : ℂ) / (r : ℂ)
    have hu : ‖u‖ = 1 := by dsimp [u]; rw [norm_div, hz, hnorm, div_self hr.ne']
    have heq : (r : ℂ) * u = z := by dsimp [u]; field_simp
    have he := pair_error hl hh hu
    rw [heq] at he
    change ‖f z - pair r k u‖ ≤ E at he
    linarith [pair_upper hr hu k, (norm_sub_norm_le (f z) (pair r k u)).trans he]
  obtain ⟨u, hu, hpair⟩ := pair_attained hr k
  have hz : (r : ℂ) * u ∈ Metric.sphere (0 : ℂ) r := by
    rw [Metric.mem_sphere, Complex.dist_eq, sub_zero, norm_mul, hnorm, hu, mul_one]
  let z : Metric.sphere (0 : ℂ) r := ⟨_, hz⟩
  have hbd : BddAbove (Set.range fun z : Metric.sphere (0 : ℂ) r => ‖f z‖) :=
    ⟨2 * peak r k + E, by rintro _ ⟨x, rfl⟩; exact hupp x⟩
  have hhigh : maxModulus witness r ≤ 2 * peak r k + E := by
    let : Nonempty (Metric.sphere (0 : ℂ) r) := ⟨z⟩
    exact ciSup_le hupp
  have hlow : 2 * peak r k - E ≤ maxModulus witness r := by
    apply le_trans _ (le_ciSup hbd z)
    have he := pair_error hl hh hu
    change ‖f z - pair r k u‖ ≤ E at he
    have h := (norm_sub_norm_le (pair r k u) (f z)).trans (by rw [norm_sub_rev])
    linarith
  apply abs_le.2
  constructor <;> linarith

private noncomputable def pivot (r : ℝ) : ℕ := ⌊r - 3 / 2⌋₊

private theorem pivot_bounds {r : ℝ} (hr : 3 / 2 ≤ r) :
    (pivot r : ℝ) + 3 / 2 ≤ r ∧ r ≤ (pivot r : ℝ) + 5 / 2 := by
  unfold pivot
  constructor
  · linarith [Nat.floor_le (sub_nonneg.mpr hr)]
  · linarith [Nat.lt_floor_add_one (r - 3 / 2)]

private theorem normalized_modulus_limit :
    Tendsto (fun r => maxModulus witness r / peak r (pivot r)) atTop (𝓝 2) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (12 / ε)
  refine ⟨(N : ℝ) + 2, fun r hr => ?_⟩
  have hr' : 0 < r := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hk : N ≤ pivot r := Nat.le_floor (by linarith)
  have hk' : (N : ℝ) ≤ pivot r := by exact_mod_cast hk
  have h := pivot_bounds (r := r) (by linarith)
  have hp := peak_pos hr' (pivot r)
  have he := modulus_bounds h.1 h.2
  rw [Real.dist_eq]
  have heq : maxModulus witness r / peak r (pivot r) - 2 =
      (maxModulus witness r - 2 * peak r (pivot r)) / peak r (pivot r) := by
    field_simp
  rw [heq, abs_div, abs_of_pos hp]
  apply (div_lt_iff₀ hp).2
  apply he.trans_lt
  apply (div_lt_iff₀ (by positivity)).2
  have h₁ := (div_lt_iff₀ hε).1 hN
  have h₂ : 12 < ε * ((pivot r : ℝ) + 1) := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left h₂ hp]

private theorem witness_limit :
    Tendsto (fun r => maxTerm witness r / maxModulus witness r) atTop (𝓝 (1 / 2)) := by
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := hconst.div normalized_modulus_limit (by norm_num : (2 : ℝ) ≠ 0)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (9 : ℝ)] with r hr
  have hk : 7 ≤ pivot r := Nat.le_floor (by norm_num; linarith)
  have hb := pivot_bounds (r := r) (by linarith)
  rw [maxTerm_eq_peak hk hb.1 hb.2]
  simp [div_div_eq_mul_div]

end Helpers

/--
**Negation of Erdős Problem 227 on maximum term and maximum modulus, as a statement.**
This is the statement that some entire function $f(z) = \sum a_n z^n$ that is not a polynomial has
$\mu(r)/M(r)$ converging, as $r \to \infty$, to a limit other than $0$, where
$\mu(r) = \max_n |a_n| r^n$ is the maximum term and $M(r) = \max_{|z| = r} |f(z)|$ the maximum
modulus.

Source claims: T. F. Bloom, *Erdős Problems*, Problem #227: "Let $f=\sum_{n=0}^\infty a_nz^n$ be an
entire function which is not a polynomial. Is it true that if
$\lim_{r\to \infty} \frac{\max_n\lvert a_nr^n\rvert}{\max_{\lvert z\rvert=r}\lvert f(z)\rvert}$
exists then it must be $0$?" "Clunie (unpublished) proved this if $a_n\geq 0$ for all $n$. This was
disproved in general by Clunie and Hayman [ClHa64], who showed that the limit can take any value in
$[0,1/2]$."

Source: J. Clunie and W. K. Hayman, The maximum term of a power series, J. Analyse Math. 12 (1964),
143–186, as reported in T. F. Bloom, *Erdős Problems*, Problem #227, resolution paragraph following
the displayed quotient, <https://www.erdosproblems.com/latex/227>.
-/
public theorem maximumTermRatioLimitIsZero_refuted : ¬ maximumTermRatioLimitIsZero
    := by
  intro h
  have hz := h witness (fun z => (hasSum_witness z).summable) infinite_witness (1 / 2) witness_limit
  norm_num at hz

end MathlibExt.Analysis.MaximumTermRatioLimitErdosProblem227Wanted
