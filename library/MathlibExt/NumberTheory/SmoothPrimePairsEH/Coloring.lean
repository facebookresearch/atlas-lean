/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Box
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Common and exclusive factors in the two main terms

The ordinary diagonal uses six colors. In the prime sum there are five colors for
the shared factor and two further coordinates for primes exclusive to one divisor.
-/

namespace MetaMathlibExt.SmoothPrimePairsEH

open Finset Real

noncomputable section

/-- The affine logarithmic profile on `reduced W X`, extended by zero. -/
@[expose] public def profile (W : ℕ) (X : ℝ) (d : ℕ) : ℝ :=
  if d ∈ reduced W X then 1 + 12 * (log X - log d) / log X else 0

/-- The reciprocal sum of the profile on the multiples `g * a` with `a ∈ reduced W X`,
weighted by `1 / a`. -/
@[expose] public def inner (W : ℕ) (X : ℝ) (g : ℕ) : ℝ :=
  ∑ a ∈ reduced W X, profile W X (g * a) / a

/-- Lower kernel for a prime-weighted pair of divisors: five choices for each shared prime
and one factor `(1 - 6/p)² / p` for each prime of the union. -/
@[expose] public def shared (d e : ℕ) : ℝ :=
  (5 : ℝ) ^ (d.primeFactors ∩ e.primeFactors).card *
    ∏ p ∈ d.primeFactors ∪ e.primeFactors, ((1 - (6 : ℝ) / p) ^ 2 / p)

variable {W v n g a b : ℕ} {X : ℝ}

/-- For `X > 1` the profile lies in `[0,13]` everywhere. -/
public theorem profile_bounds (hX : 1 < X) (W n : ℕ) :
    0 ≤ profile W X n ∧ profile W X n ≤ 13 := by
  unfold profile
  split_ifs with hn
  · obtain ⟨hn, hle, _⟩ := mem_reduced.mp hn
    have hx := Real.log_pos hX
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 := Real.log_nonneg h1
    have hlog := Real.log_le_log (by positivity) hle
    constructor
    · exact add_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num)
        (sub_nonneg.mpr hlog)) hx.le)
    · rw [← le_sub_iff_add_le', div_le_iff₀ hx]
      linarith
  · norm_num

/-- The six-coordinate sum of the squared profile bounds the squarefree diagonal above. -/
public theorem ordinary_colors (W : ℕ) (X : ℝ) :
    (∑ d ∈ sift W X, (6 : ℝ) ^ d.primeFactors.card * profile W X d ^ 2 / d) ≤
      box W X 6 (fun d => profile W X d ^ 2) := by
  have h := box_colors W X 6 (fun d => profile W X d ^ 2)
  norm_num only [Nat.cast_ofNat] at h
  rw [← h]
  apply box_le
  intro n _ _
  split <;> simp [sq_nonneg]

private theorem discount_le (H : Presieve W v) (hc : W.Coprime n) : discount n ≤ 1 := by
  unfold discount
  split
  · apply prod_le_one₀ (fun _ _ => sq_nonneg _)
    intro p h
    have hb := H.large (Nat.prime_of_mem_primeFactors h)
      (hc.of_dvd_right (Nat.dvd_of_mem_primeFactors h))
    have he : (6 : ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
    have h0 : 0 ≤ (6 : ℝ) / p := by positivity
    have h1 := (div_le_one (by linarith : (0 : ℝ) < p)).mpr he
    nlinarith
  · exact zero_le_one

private def part (W : ℕ) (X : ℝ) (g a b : ℕ) :=
  profile W X (g * a) * profile W X (g * b) * discount (g * a * b)

private def block (W : ℕ) (X : ℝ) (g : ℕ) :=
  ∑ a ∈ reduced W X, (∑ b ∈ reduced W X, part W X g a b / b) / a

private theorem loss (H : Presieve W v) (hX : 1 < X) :
    box W X 5 (fun g => inner W X g ^ 2) - 169 * box W X 7 (fun n => 1 - discount n) ≤
      box W X 5 (block W X) := by
  rw [box_succ W X 6, box_succ W X 5]
  unfold box
  rw [Finset.mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro x hx
  let g := ∏ i, x i
  have hc : W.Coprime g := Nat.coprime_prod_right_iff.mpr fun i _ =>
    (mem_reduced.mp (Fintype.mem_piFinset.mp hx i)).2.2
  rw [← mul_div_assoc, ← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  dsimp only
  rw [inner, sq, sum_mul_sum, block, Finset.mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro a ha
  rw [← mul_div_assoc, sum_div, Finset.mul_sum, sum_div, ← sum_sub_distrib]
  apply sum_le_sum
  intro b hb
  have hd := discount_le H ((hc.mul_right (mem_reduced.mp ha).2.2).mul_right
    (mem_reduced.mp hb).2.2)
  have h1 := profile_bounds hX W (g * a)
  have h2 := profile_bounds hX W (g * b)
  have h3 : profile W X (g * a) * profile W X (g * b) ≤ 169 :=
    (mul_le_mul h1.2 h2.2 h2.1 (by norm_num)).trans (by norm_num)
  have h4 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hd)
  change profile W X (g * a) / a * (profile W X (g * b) / b) -
    169 * ((1 - discount (g * a * b)) / b) / a ≤ part W X g a b / b / a
  unfold part
  rw [show profile W X (g * a) / a * (profile W X (g * b) / b) -
      169 * ((1 - discount (g * a * b)) / b) / a =
      (profile W X (g * a) * profile W X (g * b) - 169 * (1 - discount (g * a * b))) / b / a by
    ring]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

private theorem block_zero (hn : g ∉ sift W X) : block W X g = 0 := by
  unfold block
  apply sum_eq_zero
  intro a _
  apply (div_eq_zero_iff.mpr ∘ Or.inl)
  apply sum_eq_zero
  intro b _
  by_cases h : g * a ∈ reduced W X
  · have hns : ¬Squarefree (g * a * b) := fun hs => hn <| mem_filter.mpr
      ⟨reduced_dvd h (dvd_mul_right ..), hs.squarefree_of_dvd
        (dvd_mul_of_dvd_left (dvd_mul_right ..) _)⟩
    simp [part, discount, hns]
  · simp [part, profile, h]

private def triples (W : ℕ) (X : ℝ) :=
  ((sift W X) ×ˢ (reduced W X) ×ˢ (reduced W X)).filter fun y =>
    y.1 * y.2.1 ∈ reduced W X ∧ y.1 * y.2.2 ∈ reduced W X ∧ Squarefree (y.1 * y.2.1 * y.2.2)

private theorem grouped (W : ℕ) (X : ℝ) :
    box W X 5 (block W X) = ∑ y ∈ triples W X,
      5 ^ y.1.primeFactors.card * part W X y.1 y.2.1 y.2.2 / (y.1 * y.2.1 * y.2.2 : ℕ) := by
  have h (n : ℕ) : (if n ∈ sift W X then block W X n else 0) = block W X n := by
    split_ifs with hn
    · rfl
    · exact (block_zero hn).symm
  have he := box_colors W X 5 (block W X)
  simp only [h, Nat.cast_ofNat] at he
  rw [he, triples, sum_filter, sum_product]
  apply sum_congr rfl
  intro g _
  rw [block, Finset.mul_sum, sum_div, sum_product]
  apply sum_congr rfl
  intro a _
  rw [← mul_div_assoc, Finset.mul_sum, sum_div, sum_div]
  apply sum_congr rfl
  intro b _
  simp only [Nat.cast_mul]
  split_ifs with ht
  · ring
  · have hz : part W X g a b = 0 := by
      unfold part profile discount
      split_ifs <;> first | simp; done | tauto
    rw [hz]
    ring

private theorem factor_data (hs : Squarefree (g * a * b)) :
    (g * a).gcd (g * b) = g ∧ Squarefree (g * a) ∧ Squarefree (g * b) ∧
      shared (g * a) (g * b) =
        5 ^ g.primeFactors.card * discount (g * a * b) / (g * a * b : ℕ) := by
  have ha := (Nat.squarefree_mul_iff.mp hs).2.1
  have hb := (Nat.squarefree_mul_iff.mp (show Squarefree (g * b * a) by
    rwa [mul_right_comm])).2.1
  have hc := (Nat.coprime_mul_iff_left.mp (Nat.squarefree_mul_iff.mp hs).1).2
  have hg : (g * a).gcd (g * b) = g := by rw [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]
  refine ⟨hg, ha, hb, ?_⟩
  obtain ⟨hg0, ha0⟩ := mul_ne_zero_iff.mp ha.ne_zero
  have hb0 := (mul_ne_zero_iff.mp hb.ne_zero).2
  have hu : (g * a).primeFactors ∪ (g * b).primeFactors = (g * a * b).primeFactors := by
    rw [Nat.primeFactors_mul ha.ne_zero hb0, Nat.primeFactors_mul hg0 ha0,
      Nat.primeFactors_mul hg0 hb0]
    ext
    simp only [mem_union]
    tauto
  rw [shared, ← Nat.primeFactors_gcd ha.ne_zero hb.ne_zero, hg, hu, prod_div_distrib,
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs, discount, ite_eq_left hs,
    mul_div_assoc]

private theorem inject_pairs (hX : 1 < X) (W : ℕ) :
    (∑ y ∈ triples W X, 5 ^ y.1.primeFactors.card * part W X y.1 y.2.1 y.2.2 /
        (y.1 * y.2.1 * y.2.2 : ℕ)) ≤
      ∑ d ∈ sift W X, ∑ e ∈ sift W X, profile W X d * profile W X e * shared d e := by
  let E (y : ℕ × ℕ × ℕ) := (y.1 * y.2.1, y.1 * y.2.2)
  apply le_trans (b := ∑ z ∈ (sift W X) ×ˢ (sift W X),
    profile W X z.1 * profile W X z.2 * shared z.1 z.2) _ (by rw [sum_product])
  refine sum_le_sum_of_injOn E ?_ ?_ ?_ ?_
  · rintro ⟨g, a, b⟩ h ⟨u, c, d⟩ k he
    obtain ⟨hh, _, _, hs⟩ := mem_filter.mp h
    obtain ⟨_, _, _, ht⟩ := mem_filter.mp k
    have hg := (mem_reduced.mp (mem_filter.mp (mem_product.mp hh).1).1).1
    change 0 < g at hg
    change (g * a, g * b) = (u * c, u * d) at he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have hgu := (factor_data hs).1.symm.trans
      ((congrArg₂ Nat.gcd h1 h2).trans (factor_data ht).1)
    change g = u at hgu
    subst u
    rw [Nat.eq_of_mul_eq_mul_left hg h1, Nat.eq_of_mul_eq_mul_left hg h2]
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨_, h1, h2, h3⟩ := mem_filter.mp hy
    obtain ⟨_, ha, hb, _⟩ := factor_data h3
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h1, ha⟩, mem_filter.mpr ⟨h2, hb⟩⟩
  · intro y hy
    dsimp only [E, part]
    rw [(factor_data (mem_filter.mp hy).2.2.2).2.2.2]
    exact le_of_eq (by ring)
  · rintro ⟨d, e⟩ _ _
    have hd := (profile_bounds hX W d).1
    have he := (profile_bounds hX W e).1
    dsimp only [shared]
    positivity

/-- With a presieve and `X > 1`, the weighted sum of the shared kernel on ordered pairs
from `sift W X` is at least the five-coordinate sum of the squared inner sums minus
`169 * 112 / 10^10 * mass W X ^ 7`. -/
public theorem prime_colors (H : Presieve W v) (hX : 1 < X) :
    box W X 5 (fun g => inner W X g ^ 2) - 169 * (112 / 10 ^ 10 * mass W X ^ 7) ≤
      ∑ d ∈ sift W X, ∑ e ∈ sift W X, profile W X d * profile W X e * shared d e := by
  apply le_trans _ (inject_pairs hX W)
  rw [← grouped]
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (box_loss H X) (by norm_num)) _)
    (loss H hX)

end

end MetaMathlibExt.SmoothPrimePairsEH
