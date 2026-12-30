/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.VinogradovMeanValue.Jets
public import MathlibExt.NumberTheory.VinogradovMeanValue.Phases
import Mathlib.Tactic.Ring

/-!
# Restriction to a progression

We keep the sample space fixed. The same permutation that realizes a rescaled phase on
one class multiplies the sum on the other class by a scalar of norm one. Thus the first
class can be weighted by any function of the modulus of the second sum.
-/

open Finset Polynomial

noncomputable section

namespace VinogradovMeanValue

variable {ι Ω : Type*} {p a b l k n h : ℕ} {c d : ℤ} {t : ι → ℤ} {f : ι → Ω → ℂ}
  {A B T : Finset ι}

/-- The sum of the functions indexed by `A`, evaluated at the sample `w`. -/
@[expose] public def total (f : ι → Ω → ℂ) (A : Finset ι) (w : Ω) : ℂ := ∑ i ∈ A, f i w

/-- Every label of `A` belongs to the progression `c` modulo `p ^ a`. -/
@[expose] public def OnCap (p a : ℕ) (t : ι → ℤ) (A : Finset ι) (c : ℤ) : Prop :=
  ∀ i ∈ A, (p : ℤ) ^ a ∣ t i - c

/-- Integer labels after translation by `-c` and division by `p ^ a`. -/
@[expose] public def zoom (p a : ℕ) (t : ι → ℤ) (c : ℤ) (i : ι) : ℤ :=
  (t i - c) / (p : ℤ) ^ a

/-- Multiply each summand by the same function of the magnitude of the sum on `B`. -/
@[expose] public def weighted (f : ι → Ω → ℂ) (B : Finset ι) (φ : ℝ → ℂ) (i : ι) (w : Ω) : ℂ :=
  φ ‖total f B w‖ * f i w

/-- In a class with center `c` modulo `p ^ a`, undoing the change of labels recovers `t i`
for each index `i` in the class by `Int.mul_ediv_cancel_of_dvd`. -/
public lemma OnCap.undo (hA : OnCap p a t A c) {i : ι} (hi : i ∈ A) :
    (p : ℤ) ^ a * zoom p a t c i + c = t i := by
  rw [zoom, Int.mul_ediv_cancel_of_dvd (hA i hi), sub_add_cancel]

/-- Zooming a class at depth `a` changes congruence at depth `h ≥ a` to congruence at depth
`h - a` for any nonzero base `p`. -/
public lemma OnCap.zoom_iff (hA : OnCap p a t A c) (hp : p ≠ 0) (hah : a ≤ h)
    {i j : ι} (hi : i ∈ A) (hj : j ∈ A) :
    (p : ℤ) ^ (h - a) ∣ zoom p a t c i - zoom p a t c j ↔ (p : ℤ) ^ h ∣ t i - t j := by
  have hn : (p : ℤ) ^ a ≠ 0 := pow_ne_zero _ (Int.ofNat_ne_zero.mpr hp)
  rw [← mul_dvd_mul_iff_left hn, ← pow_add, Nat.add_sub_of_le hah, mul_sub]
  rw [show (p : ℤ) ^ a * zoom p a t c i = t i - c from eq_sub_of_add_eq (hA.undo hi),
    show (p : ℤ) ^ a * zoom p a t c j = t j - c from eq_sub_of_add_eq (hA.undo hj),
    sub_sub_sub_cancel_right]

variable [Fact p.Prime]

private lemma invariant {Q : ℤ[X]} {L : ℕ} {σ : Equiv.Perm Ω} {z : ℂ} (hz : ‖z‖ = 1)
    (hσ : ∀ i ∈ T, ∀ w, f i (σ w) = z * phase p L (Q.eval (t i)) * f i w)
    (hBT : B ⊆ T) (hB : OnCap p b t B d)
    (hd : ∀ v, (p : ℤ) ^ L ∣ Q.eval ((p : ℤ) ^ b * v + d) - Q.eval d) (w : Ω) :
    ‖total f B (σ w)‖ = ‖total f B w‖ := by
  have he : total f B (σ w) = z * phase p L (Q.eval d) * total f B w := by
    rw [total, total, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hv := hd (zoom p b t d i)
    rw [hB.undo hi] at hv
    rw [hσ i (hBT hi), (phase_eq_iff _ _ _).mpr hv]
  rw [he, norm_mul, norm_mul, hz, norm_phase, one_mul, one_mul]

/-- In a system at prime `p > k`, take classes `A,B` inside its index set `T` with centers
`c,d` distinct modulo `p`, at depths `a,b`. If `1 ≤ a ≤ h ≤ n`, `l ≤ k`, and
`l * h ≤ (k - l + 1) * b`, then zooming `A` and weighting it by any complex function of the
magnitude of the sum over `B` gives a system of degree `l` and depth `h - a` on `Ω`. -/
public theorem System.restrict_weighted (H : System p k n t f T) (hp : k < p)
    (hAT : A ⊆ T) (hBT : B ⊆ T) (hA : OnCap p a t A c) (hB : OnCap p b t B d)
    (hne : (c : ZMod p) ≠ d) (ha : 1 ≤ a) (hah : a ≤ h) (hn : h ≤ n) (hl : l ≤ k)
    (hb : l * h ≤ (k - l + 1) * b) (φ : ℝ → ℂ) :
    System p l (h - a) (zoom p a t c) (weighted f B φ) A := by
  apply system_of_monomials
  intro j hj hjl
  let L := a * j + l * (h - a)
  have hL : L ≤ l * h := by
    calc
      _ ≤ a * l + l * (h - a) := Nat.add_le_add_right (Nat.mul_le_mul_left a hjl) _
      _ = _ := by rw [mul_comm a, ← mul_add, Nat.add_sub_of_le hah]
  have hlk := Nat.add_sub_of_le hl
  obtain ⟨Q, hQ, R, hR, hc, hd⟩ := rescaling_polynomial (available p (k * n) t f T)
    (show l + (k - l) < p by rwa [hlk]) (by rw [hlk]; exact H) c d hne ha hj hjl (hL.trans hb)
  obtain ⟨σ, z, hz, hσ⟩ := available_lower hQ (hL.trans (Nat.mul_le_mul hl hn))
  refine ⟨R, ⟨σ, z * phase p L (Q.eval c), by simp [hz], fun i hi w ↦ ?_⟩, hR⟩
  have he := hc (zoom p a t c i)
  rw [hA.undo hi] at he
  rw [weighted, weighted, invariant hz hσ hBT hB hd w, hσ i (hAT hi), he, phase_add]
  dsimp [L]
  rw [phase_scale]
  ring

/-- For a system at prime `p > k`, zooming a subset of the indices in one class at depth
`1 ≤ a ≤ n` gives a system of the same degree and depth `n - a`. -/
public theorem System.restrict (H : System p k n t f T) (hp : k < p) (hAT : A ⊆ T)
    (hA : OnCap p a t A c) (ha : 1 ≤ a) (han : a ≤ n) :
    System p k (n - a) (zoom p a t c) f A := by
  have hd : (c : ZMod p) ≠ ((c + 1 : ℤ) : ZMod p) := by simp
  have hB : OnCap p (k * n) t ∅ (c + 1) := by simp [OnCap]
  have H' := H.restrict_weighted hp hAT (empty_subset _) hA hB hd ha han le_rfl le_rfl
    (by simp) (fun _ ↦ 1)
  have he : weighted f ∅ (fun _ ↦ 1) = f := by funext i w; simp [weighted]
  rwa [he] at H'

end VinogradovMeanValue
