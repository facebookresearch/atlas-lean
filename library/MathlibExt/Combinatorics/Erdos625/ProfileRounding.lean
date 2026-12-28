/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace DiscreteGaussian

open Finset

-- Integer mass and moment can be realized on two adjacent bins.
private theorem fill {j R s w : ℕ} (hl : j * s ≤ w) (hu : w ≤ R * s) :
    ∃ f : ℕ → ℕ, (∀ i, i ∉ Icc j R → f i = 0) ∧
      ∑ i ∈ Icc j R, f i = s ∧ ∑ i ∈ Icc j R, i * f i = w := by
  by_cases hz : s = 0
  · have hw : w = 0 := by simpa [hz] using hu
    exact ⟨fun _ => 0, by simp [hz, hw]⟩
  have hs : 0 < s := Nat.pos_of_ne_zero hz
  let q := w / s
  let b := w % s
  have hq : q ∈ Icc j R := mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hs).mpr hl,
    Nat.div_le_of_le_mul (by simpa [mul_comm] using hu)⟩
  have hrem : b < s := Nat.mod_lt _ hs
  have hdecomp : s * q + b = w := Nat.div_add_mod w s
  by_cases hend : q = R
  · have hb : b = 0 := by rw [hend, mul_comm] at hdecomp; omega
    refine ⟨fun i => if i = q then s else 0, fun i hi => by
      simp only [ite_eq_right (show i ≠ q from fun he => hi (he ▸ hq))], ?_, ?_⟩
    · simp [hq]
    · simp only [mul_ite, mul_zero, sum_ite_eq', ite_eq_left hq]
      simpa only [hb, add_zero, mul_comm] using hdecomp
  · have hq' : q + 1 ∈ Icc j R := mem_Icc.mpr ⟨by have h := (mem_Icc.mp hq).1; omega,
      by have h := (mem_Icc.mp hq).2; omega⟩
    let f (i : ℕ) := (if i = q then s - b else 0) + (if i = q + 1 then b else 0)
    refine ⟨f, fun i hi => by
      have h1 : i ≠ q := fun he => hi (he ▸ hq)
      have h2 : i ≠ q + 1 := fun he => hi (he ▸ hq')
      simp [f, h1, h2], ?_, ?_⟩
    · simp [f, sum_add_distrib, hq, hq', Nat.sub_add_cancel hrem.le]
    · simp only [f, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', ite_eq_left hq,
        ite_eq_left hq']
      rw [add_mul, one_mul, ← add_assoc, ← mul_add, Nat.sub_add_cancel hrem.le, mul_comm]
      exact hdecomp

/-- **Rounding an integer mass and moment with a negligible tail.** Fix integers
$0\le j\le R<a$. Let $x_i\ge0$ for $j\le i<a$, with integer totals $k=\sum_i x_i$ and
$m=\sum_i i x_i$. If $\sum_{i>R}(i-R)x_i<1$, there exist nonnegative integers $y_i$ supported
on $[j,R]$ with the same two totals and $\sum_{j\le i<a}|y_i-x_i|\le2(R-j+1)$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The integer construction preserving both moments is given here.
The remaining integer moment is filled on two adjacent bins. -/
public theorem round_profile {a j R k m : ℕ} (hj : j ≤ R) (hR : R < a) (x : ℕ → ℝ)
    (hx : ∀ i ∈ Ico j a, 0 ≤ x i) (hk : ∑ i ∈ Ico j a, x i = k)
    (hm : ∑ i ∈ Ico j a, i * x i = m)
    (htail : ∑ i ∈ Ico (R + 1) a, ((i : ℝ) - R) * x i < 1) :
    ∃ y : ℕ → ℕ, (∀ i, i ∉ Icc j R → y i = 0) ∧ (∑ i ∈ Ico j a, y i) = k ∧
      (∑ i ∈ Ico j a, i * y i) = m ∧ ∑ i ∈ Ico j a, |(y i : ℝ) - x i| ≤ 2 * (R - j + 1 : ℕ) := by
  classical
  let I := Ico j a
  let J := Icc j R
  let U := Ico (R + 1) a
  change ∑ i ∈ I, x i = (k : ℝ) at hk
  change ∑ i ∈ I, i * x i = (m : ℝ) at hm
  have hJI : J ⊆ I := fun i hi => mem_Ico.mpr ⟨(mem_Icc.mp hi).1, ((mem_Icc.mp hi).2).trans_lt hR⟩
  have hsub : I \ J = U := by ext i; simp only [I, J, U, mem_sdiff, mem_Ico, mem_Icc]; omega
  let f (i : ℕ) := if i ∈ J then ⌊x i⌋₊ else 0
  let z (i : ℕ) := x i - f i
  have hz (i : ℕ) (hi : i ∈ I) : 0 ≤ z i := by
    dsimp [z, f]; split_ifs with h
    · exact sub_nonneg.mpr (Nat.floor_le (hx _ hi))
    · simpa using hx _ hi
  have hfl (i : ℕ) (hi : i ∈ J) : z i < 1 := by
    simp only [z, f, ite_eq_left hi]; linarith [Nat.lt_floor_add_one (x i)]
  have htail' (i : ℕ) (hi : i ∈ U) : z i = x i := by
    have hnot := (mem_sdiff.mp (hsub ▸ hi)).2
    simp [z, f, hnot]
  let k₀ := ∑ i ∈ I, f i
  let m₀ := ∑ i ∈ I, i * f i
  have h0 : k₀ ≤ k := by
    have h := sum_nonneg hz
    simp only [z, sum_sub_distrib, hk, ← Nat.cast_sum] at h
    exact_mod_cast sub_nonneg.mp h
  have hm0 : m₀ ≤ m := by
    have h := sum_nonneg (s := I) fun i hi => mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (hz i hi)
    simp only [z, mul_sub, sum_sub_distrib, hm, ← Nat.cast_mul, ← Nat.cast_sum] at h
    exact_mod_cast sub_nonneg.mp h
  let s := k - k₀
  let w := m - m₀
  have hsum : ∑ i ∈ I, z i = (s : ℝ) := by
    rw [Nat.cast_sub h0, Nat.cast_sum]; simp only [z, sum_sub_distrib, hk]
  have hw : ∑ i ∈ I, (i : ℝ) * z i = w := by
    rw [Nat.cast_sub hm0, Nat.cast_sum]; simp only [z, mul_sub, sum_sub_distrib, hm, Nat.cast_mul]
  have hl : j * s ≤ w := by
    have hl' : (j : ℝ) * s ≤ w := by
      rw [← hw, ← hsum, mul_sum]; exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (by exact_mod_cast (mem_Ico.mp hi).1) (hz i hi)
    exact_mod_cast hl'
  have hu : w ≤ R * s := by
    have he : (w : ℝ) - R * (s : ℝ) = ∑ i ∈ I, ((i : ℝ) - R) * z i := by
      rw [← hw, ← hsum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [← sum_sdiff hJI, hsub] at he
    have hlow : (∑ i ∈ J, ((i : ℝ) - R) * z i) ≤ 0 := sum_nonpos fun i hi =>
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast (mem_Icc.mp hi).2))
        (hz i (hJI hi))
    have hup : (∑ i ∈ U, ((i : ℝ) - R) * z i) = ∑ i ∈ U, ((i : ℝ) - R) * x i :=
      sum_congr rfl fun i hi => congrArg (fun q => ((i : ℝ) - R) * q) (htail' i hi)
    change ∑ i ∈ U, ((i : ℝ) - R) * x i < 1 at htail
    have hh : (w : ℝ) < ((R * s + 1 : ℕ) : ℝ) := by push_cast; linarith only [he, hlow, hup, htail]
    exact Nat.le_of_lt_succ (by exact_mod_cast hh)
  have hs : s ≤ J.card := by
    have hf : (∑ i ∈ J, z i) ≤ J.card := by
      simpa using sum_le_sum (s := J) (g := fun _ => (1 : ℝ)) (fun i hi => (hfl i hi).le)
    have hU : ∑ i ∈ U, z i ≤ ∑ i ∈ U, ((i : ℝ) - R) * x i := sum_le_sum fun i hi => by
      rw [htail' i hi]
      have hi' : (R : ℝ) + 1 ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
      have hI := (mem_sdiff.mp (hsub ▸ hi)).1
      nlinarith only [mul_nonneg (show 0 ≤ (i : ℝ) - R - 1 by linarith) (hx i hI)]
    rw [← sum_sdiff hJI, hsub] at hsum
    have hh : (s : ℝ) < ((J.card + 1 : ℕ) : ℝ) := by push_cast; linarith only [hf, hU, htail, hsum]
    exact Nat.le_of_lt_succ (by exact_mod_cast hh)
  obtain ⟨g, hg, hgk, hgm⟩ := fill hl hu
  have hgk' : ∑ i ∈ I, g i = s := (sum_subset hJI (fun i _ hi => hg i hi)).symm.trans hgk
  have hgm' : ∑ i ∈ I, i * g i = w :=
    (sum_subset hJI (fun i _ hi => by rw [hg i hi, mul_zero])).symm.trans hgm
  refine ⟨fun i => f i + g i, fun i hi => by
    change i ∉ J at hi; simp only [f, ite_eq_right hi, hg i hi, add_zero], ?_, ?_, ?_⟩
  · rw [sum_add_distrib, hgk']; change k₀ + (k - k₀) = k; omega
  · change ∑ i ∈ I, i * (f i + g i) = m
    simp only [mul_add, sum_add_distrib, hgm']; change m₀ + (m - m₀) = m; omega
  · have hpt (i : ℕ) (hi : i ∈ I) : |((f i + g i : ℕ) : ℝ) - x i| ≤ (g i : ℝ) + z i := by
      have hh := hz i hi
      rw [Nat.cast_add, abs_le]; dsimp only [z] at hh ⊢
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (g i)]
    calc
      _ ≤ ∑ i ∈ I, ((g i : ℝ) + z i) := sum_le_sum hpt
      _ = (s : ℝ) + s := by rw [sum_add_distrib, ← Nat.cast_sum, hgk', hsum]
      _ ≤ _ := by
        have he : J.card = R - j + 1 := by dsimp [J]; rw [Nat.card_Icc]; omega
        rw [he] at hs; exact_mod_cast (show s + s ≤ 2 * (R - j + 1) by omega)

end DiscreteGaussian
