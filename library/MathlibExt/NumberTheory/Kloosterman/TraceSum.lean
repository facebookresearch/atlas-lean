/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.Real.Sqrt
import MathlibExt.NumberTheory.Kloosterman.TraceFiber
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Square root cancellation over extensions with a constant depending on the prime

Over a finite extension of the prime field, sum a nontrivial complex additive character
of the base field at the trace of `a x + b / x` over nonzero `x`, with `a ≠ 0`.
Choose the multiplicity using the integer square root of the field size. Subtract
a common upper bound from every fiber size before applying the triangle inequality.
-/

namespace MetaMathlibExt.Kloosterman

open Finset

variable {p m : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]

private theorem dimension (E H p M : ℕ) (hE : H * H ≤ E * p) (hH : 0 < H) (hp : 0 < p)
    (hM : M + 4 * p ^ 2 * (1 + 2 * p) = H * p) :
    M * (E + H + M * 2) < E * H * p := by
  have h : M ≤ H * p := by omega
  have h₁ : M * (H + M * 2) ≤ E * p * p * (1 + 2 * p) := by
    calc
      _ ≤ H * p * (H + H * p * 2) := by gcongr
      _ = H * H * p * (1 + 2 * p) := by ring
      _ ≤ _ := by gcongr
  have he : 0 < E := Nat.pos_of_mul_pos_right ((Nat.mul_pos hH hH).trans_le hE)
  have h₂ : 0 < E * p ^ 2 * (1 + 2 * p) := by positivity
  linarith [congrArg (fun n ↦ E * n) hM]

private theorem fiber_card [CharP F p] {a b t : F} (ha : a ≠ 0)
    (hQ : Fintype.card F = p ^ (m + 1))
    (s : Finset F) (hs : ∀ x ∈ s, x ≠ 0 ∧ ∑ i ∈ range (m + 1), (a * x + b * x⁻¹) ^ p ^ i = t) :
    s.card ≤ p ^ m + 4 * (4 * p ^ 2 * (1 + 2 * p) + 3) * Nat.sqrt (Fintype.card F) := by
  let Q := Fintype.card F
  let H := Nat.sqrt Q
  let D := 4 * p ^ 2 * (1 + 2 * p)
  have hp := (Fact.out : p.Prime)
  have hH : 0 < H := Nat.sqrt_pos.mpr Fintype.card_pos
  have h₁ : H * H ≤ Q := Nat.sqrt_le Q
  have h₂ : Q ≤ 4 * H * H := by
    have h : Q < (H + 1) * (H + 1) := Nat.lt_succ_sqrt Q
    nlinarith
  change s.card ≤ p ^ m + 4 * (D + 3) * H
  by_cases hD : D ≤ H
  · let M := H * p - D
    have hpD : p ≤ D := by
      dsimp only [D]
      nlinarith [hp.two_le, Nat.zero_le (p ^ 3)]
    have hM : H ≤ M := by
      have := Nat.mul_le_mul_left H hp.two_le
      dsimp [M]
      omega
    have hM' : M + D = H * p := Nat.sub_add_cancel (hD.trans (Nat.le_mul_of_pos_right H hp.pos))
    have hQ' : Q = p ^ m * p := hQ.trans (pow_succ ..)
    have hd := dimension (p ^ m) H p M (h₁.trans_eq hQ') hH hp.pos hM'
    have hle : M ≤ Q := (Nat.sub_le _ _).trans ((Nat.mul_le_mul_left H (hpD.trans hD)).trans h₁)
    have hb := traceFiber ha hQ (hle.trans_eq hQ) hd s hs
    rw [← hQ] at hb
    have he : p ^ m ≤ Q := by rw [hQ']; exact Nat.le_mul_of_pos_right _ hp.pos
    have h₃ : (D + 3) * Q ≤ 4 * (D + 3) * H * M := by
      calc
        _ ≤ (D + 3) * (4 * H * M) := by gcongr; exact h₂.trans (by gcongr)
        _ = _ := by ring
    apply Nat.le_of_mul_le_mul_right _ (hH.trans_le hM)
    change s.card * M ≤ p ^ m + Q * H + 2 * Q at hb
    have h₄ : p ^ m * (M + D) = Q * H := by rw [hM', hQ']; ring
    linarith [Nat.mul_le_mul_right D he]
  · have h : Q ≤ 4 * (D + 3) * H := h₂.trans (by gcongr; omega)
    exact (card_le_univ s).trans (h.trans (Nat.le_add_left _ _))

omit [Field F] [Fintype F] in
private theorem norm_sum_fibers (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 1)
    (g : F → ZMod p) (s : Finset F) (L : ℕ) (hL : ∀ t, (s.filter fun x ↦ g x = t).card ≤ L) :
    ‖∑ x ∈ s, ψ (g x)‖ ≤ (p : ℝ) * L - s.card := by
  let N (t : ZMod p) := (s.filter fun x ↦ g x = t).card
  have hN : s.card = ∑ t, N t := card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _
  have hsum : ∑ x ∈ s, ψ (g x) = ∑ t, (N t : ℂ) * ψ t := by
    rw [← sum_fiberwise s g]
    apply sum_congr rfl
    intro t _
    calc
      _ = ∑ _x ∈ s.filter (fun x ↦ g x = t), ψ t := by
        exact sum_congr rfl fun x hx ↦ congrArg ψ (mem_filter.mp hx).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [hsum, ← sub_zero (∑ t, (N t : ℂ) * ψ t),
    ← mul_zero (L : ℂ), ← AddChar.sum_eq_zero_of_ne_one hψ, Finset.mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ = ∑ t, ((L : ℝ) - N t) := by
      apply sum_congr rfl
      intro t _
      rw [← sub_mul, norm_mul, AddChar.norm_apply, mul_one, norm_sub_rev,
        ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hL t))]
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, hN, Nat.cast_sum]

/-- For a finite field `F` over `ZMod p` with `p` prime, a nontrivial complex additive
character `ψ` of `ZMod p`, and coefficients `a ≠ 0` and `b` in `F`, the sum of `ψ` on
the traces of `a*x+b/x` over nonzero `x` is bounded by the square root of the field
size times `4 p (4 p² (1+2p) + 3) + 1`, independently of the extension degree. -/
public theorem norm_trace_sum [DecidableEq F] [Algebra (ZMod p) F]
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 1) {a b : F} (ha : a ≠ 0) :
    ‖∑ x ∈ univ.erase (0 : F), ψ (Algebra.trace (ZMod p) F (a * x + b * x⁻¹))‖ ≤
      (p * 4 * (4 * (p : ℝ) ^ 2 * (1 + 2 * p) + 3) + 1) * Real.sqrt (Fintype.card F) := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) F) p (Fact.out : p.Prime).ne_zero
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Module.finrank_pos (R := ZMod p) (M := F)).ne'
  have hQ : Fintype.card F = p ^ (m + 1) := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hm]
  let g (x : F) := Algebra.trace (ZMod p) F (a * x + b * x⁻¹)
  let s := univ.erase (0 : F)
  let D := 4 * (4 * p ^ 2 * (1 + 2 * p) + 3)
  have hL (t : ZMod p) :
      (s.filter fun x ↦ g x = t).card ≤ p ^ m + D * Nat.sqrt (Fintype.card F) := by
    apply fiber_card (b := b) (t := algebraMap (ZMod p) F t) ha hQ
    intro x hx
    obtain ⟨hxs, rfl⟩ := mem_filter.mp hx
    refine ⟨(mem_erase.mp hxs).1, ?_⟩
    dsimp only [g]
    rw [FiniteField.algebraMap_trace_eq_sum_pow, hm, Nat.card_eq_fintype_card, ZMod.card]
  refine (norm_sum_fibers ψ hψ g s _ hL).trans ?_
  have hs : s.card = Fintype.card F - 1 := by
    dsimp only [s]
    rw [card_erase_of_mem (mem_univ _), card_univ]
  have hpos := Fintype.card_pos (α := F)
  rw [hs, Nat.cast_sub hpos]
  have h₁ : (Nat.sqrt (Fintype.card F) : ℝ) ≤ Real.sqrt (Fintype.card F) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le _
  have h₂ : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) :=
    le_trans (by exact_mod_cast Nat.sqrt_pos.mpr hpos) h₁
  have h₃ : (Fintype.card F : ℝ) = (p : ℝ) ^ m * p := by
    exact_mod_cast hQ.trans (pow_succ ..)
  dsimp only [D]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (p : ℝ) * 4 * (4 * p ^ 2 * (1 + 2 * p) + 3) by positivity)]

end MetaMathlibExt.Kloosterman
