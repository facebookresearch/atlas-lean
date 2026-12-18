/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Completing three unimodular rows in dimension six

The missing two entries in each of two rows determine three sums: their two row sums and
their mutual inner product. When both row sums are nonzero, the relative ordering of the two
pairs is encoded by the roots of a quadratic; at zero row sum there is a free phase instead.
-/

public section

open scoped ComplexConjugate

namespace Matrix

private abbrev N := Complex.normSq

private lemma sum_unit_pair (a : ℂ) (ha : ‖a‖ ≤ 2) :
    ∃ x y : ℂ, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ x + y = a := by
  by_cases hz : a = 0
  · exact ⟨1, -1, by simp, by simp, by simp [hz]⟩
  let t := ‖a‖ / 2
  let w : ℂ := ⟨t, Real.sqrt (1 - t ^ 2)⟩
  have ht : t ^ 2 ≤ 1 := by
    dsimp [t]; nlinarith [norm_nonneg a, mul_nonneg (norm_nonneg a) (sub_nonneg.mpr ha)]
  have hw : ‖w‖ = 1 := by
    rw [Complex.norm_def]; suffices Complex.normSq w = 1 by rw [this, Real.sqrt_one]
    change t * t + Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1
    rw [Real.mul_self_sqrt (by linarith)]; ring
  let z := a / (‖a‖ : ℂ)
  have hnorm : ‖z‖ = 1 := by simp [z, hz]
  refine ⟨z * w, z * conj w, by simp [hnorm, hw], by simp [hnorm, hw], ?_⟩
  rw [← mul_add, Complex.add_conj]; change a / (‖a‖ : ℂ) * ((2 * (‖a‖ / 2) : ℝ) : ℂ) = a
  rw [show 2 * (‖a‖ / 2) = ‖a‖ by ring]; field_simp [hz]

-- Haagerup's identity comes from two pairs of unit entries. Here the three sums are
-- the tails (not their negatives, which are the given leading partial sums).
private lemma tail_identity {x y u v : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let a := x + y
    let b := u + v
    let c := u * conj x + v * conj y
    a * conj b * c = (N a : ℂ) + N b + N c - 4 := by
  have inv {z : ℂ} (h : ‖z‖ = 1) : conj z = z⁻¹ := by
    symm; apply inv_eq_of_mul_eq_one_right
    rw [Complex.mul_conj', h]; norm_num
  have nz {z : ℂ} (h : ‖z‖ = 1) : z ≠ 0 := by intro hz; simp [hz] at h
  dsimp only
  simp only [N, ← Complex.mul_conj, map_add, map_mul, map_inv₀, inv_inv, inv hx, inv hy, inv hu,
    inv hv]
  field_simp [nz hx, nz hy, nz hu, nz hv]; ring

private lemma rotate_to {c d : ℂ} (h : ‖d‖ = ‖c‖) : ∃ z : ℂ, ‖z‖ = 1 ∧ z * d = c := by
  by_cases hd : d = 0
  · have hc : c = 0 := norm_eq_zero.mp (by simpa [hd] using h.symm)
    exact ⟨1, by simp, by simp [hc, hd]⟩
  exact ⟨c / d, by rw [norm_div, ← h, div_self (norm_ne_zero_iff.mpr hd)], div_mul_cancel₀ _ hd⟩

-- The bound on the product excludes the large solutions of the algebraic identity.
private lemma bounds {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : (a + b + c - 4) ^ 2 = a * b * c) (hle : a + b + c - 4 ≤ 8) : a ≤ 4 := by
  by_contra! h
  have aux (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (e : (a + b + c - 4) ^ 2 = a * b * c) : 4 ≤ b := by
    by_contra! h'
    by_cases hz : c = 0
    · rw [hz] at e; nlinarith [sq_nonneg (a + b - 4)]
    · nlinarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr h'))
        (lt_of_le_of_ne hc (Ne.symm hz)), sq_nonneg (a + b - 4 - c)]
  have h₁ := aux b c hb hc he
  have h₂ := aux c b hc hb (by linarith [he])
  linarith

private lemma completion {a b c : ℂ}
    (h : a * conj b * c = (N a : ℂ) + N b + N c - 4) (hle : ‖a * conj b * c‖ ≤ 8) :
    ∃ x y u v : ℂ, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      x + y = a ∧ u + v = b ∧ u * conj x + v * conj y = c := by
  let s (c : ℂ) := N a + N b + N c - 4
  have idR (z : ℂ) (hz : a * conj b * z = (s z : ℂ)) : (s z) ^ 2 = N a * N b * N z := by
    have e := congrArg Complex.normSq hz
    simpa only [Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_ofReal, sq, N] using e.symm
  have h' : a * conj b * c = (s c : ℂ) := by dsimp [s]; push_cast; exact h
  have he := idR c h'
  have hl : s c ≤ 8 := by
    rw [h', Complex.norm_real, Real.norm_eq_abs] at hle; exact (abs_le.mp hle).2
  have hab (z : ℂ) (hz : N z ≤ 4) : ‖z‖ ≤ 2 := by rw [Complex.normSq_eq_norm_sq] at hz; nlinarith
  dsimp only [s] at he hl
  have ha := bounds (Complex.normSq_nonneg b) (Complex.normSq_nonneg c) he hl
  have hb := bounds (Complex.normSq_nonneg a) (Complex.normSq_nonneg c)
    (by simpa only [add_comm (N b) (N a), mul_comm (N b) (N a)] using he :
      (N b + N a + N c - 4) ^ 2 = N b * N a * N c) (by simpa only [add_comm (N b) (N a)] using hl)
  obtain ⟨x, y, hx, hy, hxy⟩ := sum_unit_pair a (hab _ ha)
  obtain ⟨u, v, hu, hv, huv⟩ := sum_unit_pair b (hab _ hb)
  let d := u * conj x + v * conj y
  let e := v * conj x + u * conj y
  have hd : a * conj b * d = (s d : ℂ) := by
    dsimp only [s, d]; push_cast; rw [← hxy, ← huv]; exact tail_identity hx hy hu hv
  have hf : a * conj b * e = (s e : ℂ) := by
    dsimp [s, e]; push_cast; rw [← hxy, ← huv, add_comm u v]; exact tail_identity hx hy hv hu
  by_cases h0 : a * conj b = 0
  · have ed : s d = 0 := by exact_mod_cast (show (s d : ℂ) = 0 by rw [← hd, h0, zero_mul])
    have ec : s c = 0 := by exact_mod_cast (show (s c : ℂ) = 0 by rw [← h', h0, zero_mul])
    obtain ⟨z, hz, heq⟩ := rotate_to (c := c) (d := d) (by
      have hN : N d = N c := by dsimp [s] at ed ec; linarith
      simp only [N, Complex.normSq_eq_norm_sq] at hN
      nlinarith [norm_nonneg d, norm_nonneg c])
    rcases mul_eq_zero.mp h0 with ha | hb
    · refine ⟨conj z * x, conj z * y, u, v, by simp [hz, hx], by simp [hz, hy], hu, hv, ?_, huv, ?_⟩
      · rw [← mul_add, hxy, ha, mul_zero]
      · rw [← heq]; simp only [d, map_mul, Complex.conj_conj]; ring
    · have hb' : b = 0 := by simpa using congrArg (starRingEnd ℂ) hb
      refine ⟨x, y, z * u, z * v, hx, hy, by simp [hz, hu], by simp [hz, hv], hxy, ?_, ?_⟩
      · rw [← mul_add, huv, hb', mul_zero]
      · rw [← heq]; dsimp [d]; ring
  · have hsum : s d + s e = N a * N b := by
      apply Complex.ofReal_injective; push_cast
      rw [← hd, ← hf, ← Complex.mul_conj, ← Complex.mul_conj, ← hxy, ← huv]
      simp only [d, e, map_add]; ring
    have root (z : ℂ) (hz : a * conj b * z = (s z : ℂ)) :
        s z ^ 2 = N a * N b * (s z - (N a + N b - 4)) := by rw [idR z hz]; dsimp [s]; ring
    have hroot : (s c - s d) * (s c - s e) = 0 := by
      nlinarith only [root c h', root d hd, congrArg (fun r : ℝ ↦ r * (s c - s d)) hsum]
    rcases mul_eq_zero.mp hroot with hd' | he'
    · refine ⟨x, y, u, v, hx, hy, hu, hv, hxy, huv, mul_left_cancel₀ h0 ?_⟩
      rw [h', hd, sub_eq_zero.mp hd']
    · refine ⟨x, y, v, u, hx, hy, hv, hu, hxy, (add_comm v u).trans huv, mul_left_cancel₀ h0 ?_⟩
      change a * conj b * e = a * conj b * c
      rw [h', hf, sub_eq_zero.mp he']

/-- **Haagerup criterion for completing three orthogonal rows in order six.**
Suppose $p,q$ are rows of four unit complex entries. Write $A=\sum_j p_j$, $B=\sum_j q_j$,
$C=\sum_j q_j\overline{p_j}$ and $H=A\overline B C$. One can append two entries to each row
so that both completed rows still have unit entries and, together with the all-ones row,
are pairwise orthogonal if and only if $H=4-|A|^2-|B|^2-|C|^2$ and $|H|\le8$.

Source: F. Szöllősi, *Complex Hadamard matrices of order 6: a four-parameter family*,
Journal of the London Mathematical Society 85 (2012), 616–632, §2, Definition 2.3 and
Theorem 2.4, pp. 4–6 of arXiv:1008.0632v1 (https://arxiv.org/pdf/1008.0632v1), for partial
rows beginning with one. The version without this normalization is derived here. -/
theorem exists_orthogonal_row_tails_iff_haagerup (p q : Fin 4 → ℂ)
    (hp : ∀ j, ‖p j‖ = 1) (hq : ∀ j, ‖q j‖ = 1) :
    let A := ∑ j, p j
    let B := ∑ j, q j
    let C := ∑ j, q j * conj (p j)
    (∃ x u : Fin 2 → ℂ, (∀ j, ‖Fin.append p x j‖ = 1 ∧ ‖Fin.append q u j‖ = 1) ∧
      ∑ j, Fin.append p x j = 0 ∧ ∑ j, Fin.append q u j = 0 ∧
        ∑ j, Fin.append q u j * conj (Fin.append p x j) = 0) ↔
      A * conj B * C = 4 - (Complex.normSq A : ℂ) - Complex.normSq B - Complex.normSq C ∧
        ‖A * conj B * C‖ ≤ 8 := by
  let A := ∑ j, p j
  let B := ∑ j, q j
  let C := ∑ j, q j * conj (p j)
  have sum' (p : Fin 4 → ℂ) (x : Fin 2 → ℂ) :
      ∑ j, Fin.append p x j = ∑ j, p j + (x 0 + x 1) := by
    rw [Fin.sum_univ_add]; simp [Fin.sum_univ_two]
  have dot (x u : Fin 2 → ℂ) : ∑ j, Fin.append q u j * conj (Fin.append p x j) =
      C + (u 0 * conj (x 0) + u 1 * conj (x 1)) := by
    rw [Fin.sum_univ_add]; simp [C, Fin.sum_univ_two]
  dsimp only
  constructor
  · rintro ⟨x, u, hunit, hx, hu, hc⟩
    rw [sum'] at hx hu; rw [dot] at hc
    have unit (j : Fin 2) := hunit (Fin.natAdd 4 j)
    simp only [Fin.append_right] at unit
    have t := tail_identity (unit 0).1 (unit 1).1 (unit 0).2 (unit 1).2
    change A + (x 0 + x 1) = 0 at hx
    change B + (u 0 + u 1) = 0 at hu
    change A * conj B * C = _ ∧ ‖A * conj B * C‖ ≤ _
    have ax := eq_neg_of_add_eq_zero_right hx
    have bu := eq_neg_of_add_eq_zero_right hu
    have cc := eq_neg_of_add_eq_zero_right hc
    dsimp only at t
    rw [ax, bu, cc] at t
    constructor
    · simp only [map_neg, neg_mul, mul_neg, neg_neg, N, Complex.normSq_neg] at t
      linear_combination -t
    · have bound {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) : ‖z + w‖ ≤ 2 := by
        calc ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le _ _
             _ = 2 := by rw [hz, hw]; norm_num
      have hA := bound (unit 0).1 (unit 1).1
      have hB := bound (unit 0).2 (unit 1).2
      have hC := bound (z := u 0 * conj (x 0)) (w := u 1 * conj (x 1))
        (by simp [(unit 0).1, (unit 0).2]) (by simp [(unit 1).1, (unit 1).2])
      rw [ax, norm_neg] at hA; rw [bu, norm_neg] at hB; rw [cc, norm_neg] at hC
      rw [norm_mul, norm_mul, Complex.norm_conj]
      calc
        _ ≤ (2 * 2 : ℝ) * 2 := by gcongr
        _ = _ := by norm_num
  · rintro ⟨h, hle⟩
    change A * conj B * C = 4 - (N A : ℂ) - N B - N C at h
    change ‖A * conj B * C‖ ≤ 8 at hle
    obtain ⟨x, y, u, v, hx, hy, hu, hv, h₁, h₂, h₃⟩ := completion (a := -A) (b := -B) (c := -C)
      (by simp only [map_neg, neg_mul, mul_neg, neg_neg, N, Complex.normSq_neg]
          linear_combination -h)
      (by simpa only [map_neg, neg_mul, mul_neg, neg_neg, norm_neg] using hle)
    refine ⟨![x, y], ![u, v], ?_, ?_, ?_, ?_⟩
    · intro j; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · simpa only [Fin.append_left] using And.intro (hp i) (hq i)
      · simp only [Fin.append_right]; fin_cases i
        · exact ⟨hx, hu⟩
        · exact ⟨hy, hv⟩
    · rw [sum']; change A + (x + y) = 0; rw [h₁, add_neg_cancel]
    · rw [sum']; change B + (u + v) = 0; rw [h₂, add_neg_cancel]
    · rw [dot]; change C + (u * conj x + v * conj y) = 0; rw [h₃, add_neg_cancel]

end Matrix
