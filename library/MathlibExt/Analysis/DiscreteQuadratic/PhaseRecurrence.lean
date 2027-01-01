/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import MathlibExt.NumberTheory.DiophantineApproximation.DistToNearestInt
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination

/-!
# Rational approximations from frequent returns to an integer

Choose a Dirichlet approximation `p / q` first. A return `h` then determines a small
integer `hp - q round(ha)`. This integer fixes `h` modulo `q`, so counting returns bounds
`q`. The resulting bound makes all these small integers zero.
-/

@[expose] public section

namespace MathlibExt.Analysis.DiscreteQuadratic

noncomputable section

open Finset MetaMathlibExt

/-- The reduced denominator lies in the half-open interval `[Q, 2Q)`. -/
def InBand (Q : ℕ) (r : ℚ) : Prop := Q ≤ r.den ∧ r.den < 2 * Q

private lemma count_interval {B : ℝ} (hB : 0 ≤ B) :
    ((Icc (-⌊B⌋) ⌊B⌋).card : ℝ) ≤ 2 * B + 1 := by
  have h := Int.floor_nonneg.mpr hB
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le B]

private lemma mem_interval {B : ℝ} {x : ℤ} (h : |(x : ℝ)| ≤ B) : x ∈ Icc (-⌊B⌋) ⌊B⌋ := by
  rw [mem_Icc, neg_le, Int.le_floor, Int.le_floor, Int.cast_neg]
  exact ⟨neg_le_abs _ |>.trans h, le_abs_self _ |>.trans h⟩

private lemma count_residues (r : ℚ) (T : ℕ) (S : Finset ℤ) (n : ℤ → ℤ)
    (B : ℝ) (hB : 0 ≤ B) (hT : ∀ x ∈ S, x.natAbs ≤ T)
    (hh : ∀ x ∈ S, |((r.num * x - r.den * n x : ℤ) : ℝ)| ≤ B) :
    (S.card : ℝ) * r.den ≤ (2 * T + (r.den : ℝ)) * (2 * B + 1) := by
  let q : ℤ := r.den
  have hq : 0 < q := by unfold q; exact_mod_cast r.den_pos
  let D := Icc (0 : ℤ) (2 * T / q)
  let E := Icc (-⌊B⌋) ⌊B⌋
  have hD : (D.card : ℝ) * r.den ≤ 2 * T + (r.den : ℝ) := by
    have hi := Int.ediv_mul_le (2 * (T : ℤ)) hq.ne'
    have hn := Int.ediv_nonneg (by omega : (0 : ℤ) ≤ 2 * T) hq.le
    have h : (D.card : ℤ) * q ≤ 2 * T + q := by
      dsimp [D]
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega), sub_zero, add_mul, one_mul]
      exact add_le_add_left hi _
    unfold q at h
    exact_mod_cast h
  let g := fun x : ℤ => ((x + T) / q, r.num * x - q * n x)
  have hc : S.card ≤ (D ×ˢ E).card := by
    apply card_le_card_of_injOn g
    · intro x hx
      have ht := hT x hx
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) hq.le,
        Int.ediv_le_ediv hq (by omega)⟩, mem_interval (hh x hx)⟩
    · intro x _ y _ hxy
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj hxy
      have hd : q ∣ r.num * (x - y) := by
        refine ⟨n x - n y, ?_⟩
        linear_combination h₂
      have hm : (x - y).natAbs < q.natAbs := by
        have ht := Int.emod_add_mul_ediv (x + T) q
        rw [h₁] at ht
        have := Int.emod_add_mul_ediv (y + T) q
        have := Int.emod_nonneg (x + T) hq.ne'
        have := Int.emod_nonneg (y + T) hq.ne'
        have := Int.emod_lt_of_pos (x + T) hq
        have := Int.emod_lt_of_pos (y + T) hq
        omega
      exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        (r.isCoprime_num_den.symm.dvd_of_dvd_mul_left hd) hm)
  rw [card_product] at hc
  calc
    _ ≤ ((D.card : ℝ) * E.card) * r.den := by gcongr; exact_mod_cast hc
    _ = (D.card * (r.den : ℝ)) * E.card := by ring
    _ ≤ _ := mul_le_mul hD (count_interval hB) (by positivity) (by positivity)

private lemma large_hit {S : Finset ℤ} {A : ℝ} (hA : 100 ≤ A) (hS : A ≤ S.card) :
    ∃ x ∈ S, A ≤ 8 * |(x : ℝ)| := by
  by_contra! h
  have hsub : S ⊆ Icc (-⌊A / 8⌋) ⌊A / 8⌋ :=
    fun x hx => mem_interval (by linarith [h x hx])
  have hcard : (S.card : ℝ) ≤ 2 * (A / 8) + 1 :=
    (Nat.cast_le.mpr (card_le_card hsub)).trans (count_interval (by linarith))
  linarith

/-- Let `0 ≤ 100σ ≤ ρ` and `ρT ≥ 100`. If at least `ρT` integers `|h| ≤ T` have
`h * a` within `σ` of an integer, some rational `r` satisfies `r.den * ρ ≤ 16` and
`|a - r| * (ρ * T) ≤ 8σ`. -/
lemma recurrence (a ρ σ : ℝ) (T : ℕ) (S : Finset ℤ)
    (hs : 0 ≤ σ) (hsmall : 100 * σ ≤ ρ) (hT : 100 ≤ ρ * T)
    (hcard : ρ * T ≤ S.card) (hh : ∀ h ∈ S, h.natAbs ≤ T ∧ distToNearestInt (h * a) ≤ σ) :
    ∃ r : ℚ, r.den * ρ ≤ 16 ∧ |a - r| * (ρ * T) ≤ 8 * σ := by
  have ht : 0 < T := Nat.pos_of_ne_zero (by intro hz; norm_num [hz] at hT)
  have ht' : 0 < (T : ℝ) := by positivity
  obtain ⟨r, hr, hq⟩ := Real.exists_rat_abs_sub_le_and_den_le a
    (show 0 < 4 * T by omega)
  have hq' : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hp : (r.den : ℝ) * r = r.num := by exact_mod_cast r.den_mul_eq_num
  let n (x : ℤ) := round (x * a)
  let B := (r.den : ℝ) * σ + 1 / 4
  have hB : 0 ≤ B := by unfold B; positivity
  have hdet (x : ℤ) (hx : x ∈ S) : |((r.num * x - r.den * n x : ℤ) : ℝ)| ≤ B := by
    have hxt : |(x : ℝ)| ≤ T := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast (hh x hx).1
    have hdist : |x * a - n x| ≤ σ := (hh x hx).2
    push_cast at hr ⊢
    rw [← hp, show (r.den : ℝ) * (r : ℝ) * x - r.den * n x =
      r.den * (x * a - n x) - (x : ℝ) * (r.den : ℝ) * (a - r) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hq']
    apply add_le_add (mul_le_mul_of_nonneg_left hdist hq'.le)
    calc
      _ ≤ T * (r.den : ℝ) * (1 / ((4 * T + 1) * (r.den : ℝ))) := by gcongr
      _ ≤ 1 / 4 := by field_simp; linarith
  have hc := count_residues r T S n B hB (fun x hx => (hh x hx).1) hdet
  have hden : (r.den : ℝ) * ρ ≤ 16 := by
    have hb : (r.den : ℝ) ≤ 4 * T := by exact_mod_cast hq
    have h₁ := (mul_le_mul_of_nonneg_right hcard hq'.le).trans hc
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
      (by linarith : 2 * (T : ℝ) + r.den ≤ 6 * T) (by positivity))
    unfold B at h₂
    apply le_of_mul_le_mul_left _ ht'
    nlinarith [mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (T : ℝ) * r.den)]
  refine ⟨r, hden, ?_⟩
  obtain ⟨x, hx, hbig⟩ := large_hit hT hcard
  have hb : B < 1 := by unfold B; nlinarith [mul_le_mul_of_nonneg_left hsmall hq'.le]
  have hd : r.num * x - (r.den : ℤ) * n x = 0 := by
    apply Int.abs_lt_one_iff.mp
    exact_mod_cast (hdet x hx).trans_lt hb
  have hxe : (x : ℝ) * r = n x := by
    have he : (r.num : ℝ) * x = (r.den : ℝ) * n x := by exact_mod_cast sub_eq_zero.mp hd
    apply mul_left_cancel₀ hq'.ne'
    rw [← he, ← hp]
    ring
  calc
    _ ≤ |a - r| * (8 * |(x : ℝ)|) := by gcongr
    _ = 8 * |x * a - n x| := by rw [← hxe, ← mul_sub, abs_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hh x hx).2 (by norm_num)

end

end MathlibExt.Analysis.DiscreteQuadratic
