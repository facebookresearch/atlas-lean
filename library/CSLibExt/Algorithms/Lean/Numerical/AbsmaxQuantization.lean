/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absmax quantization with $Q \ge 1$ levels zeroes the entries of absolute value at most $M/(2Q)$

A vector $x$ of finitely many real entries is quantized with $Q \ge 1$ levels on each side of $0$
($Q = 127$ for 8-bit integers). Its scale is the largest absolute entry $M = \max_i |x_i|$, the step
is $\delta = M / Q$, and the entry $x_i$ becomes $\delta \cdot \operatorname{rne}(x_i / \delta)$,
with $\operatorname{rne}$ rounding to the nearest integer, ties to even. For every such $x$, the
zero vector included, and $Q \ge 1$: every entry moves by at most $M / (2Q)$ and its quantized value
lies in $[-M, M]$; an entry becomes $0$ if and only if $|x_i| \le M / (2Q)$; and an entry with
$|x_i| = M$ is kept.

* `quantize`: absmax quantization with $Q$ levels on each side of $0$, with Lean's convention
  $a / 0 = 0$.
* `abs_quantize_sub_le`, `abs_quantize_le`: for $Q \ge 1$ and every real vector $x$, every entry
  moves by at most $M / (2Q)$, and its quantized value has absolute value at most $M$.
* `quantize_eq_zero_iff`: for $Q \ge 1$ and every real vector $x$, an entry becomes $0$ if and only
  if $|x_i| \le M / (2Q)$.
* `quantize_eq_self_of_abs_eq`: for $Q \ge 1$ and every real vector $x$, an entry with $|x_i| = M$
  is kept.

**Reading.** In 8-bit quantization ($Q = 127$), when one outlier entry of size $60$ is the largest
in absolute value, the step is $60/127$ and every entry with $|x_i| \le 30/127$ becomes $0$: for
$x = (60, 1/5, -23/100, 1)$ the second and third entries become $0$, the first stays $60$ and the
last becomes $120/127$; with $Q = 7$ the last one becomes $0$ too (tests).

## References

* T. Dettmers, M. Lewis, Y. Belkada and L. Zettlemoyer, *LLM.int8(): 8-bit matrix multiplication for
  transformers at scale*, Advances in Neural Information Processing Systems (NeurIPS), 2022.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.AbsmaxQuantization

open Cslib.Algorithms.Lean.FloatingPoint

variable {ι : Type*} [Fintype ι]

/-- **Absmax quantization with $Q$ levels on each side of $0$.** For a vector $x$ of finitely many
real entries and a natural number $Q$, let $M = \lVert x \rVert = \max_i |x_i|$ (the largest
absolute entry, $0$ for an empty index set) and $\delta = M / Q$. The entry $x_i$ becomes
$\delta \cdot \operatorname{rne}(x_i / \delta)$, where $\operatorname{rne}$ rounds to the nearest
integer, ties to even. With Lean's convention $a / 0 = 0$, every entry becomes $0$ when $x = 0$ or
$Q = 0$.

Source: the absmax quantization of T. Dettmers, M. Lewis, Y. Belkada and L. Zettlemoyer,
*LLM.int8(): 8-bit matrix multiplication for transformers at scale*, Advances in Neural Information
Processing Systems (NeurIPS), 2022, here with rounding to the nearest integer, ties to even. -/
noncomputable def quantize (Q : ℕ) (x : ι → ℝ) (i : ι) : ℝ :=
  ‖x‖ / Q * rne (x i / (‖x‖ / Q))

-- an entry is at most the largest absolute entry
private lemma abs_le_norm (x : ι → ℝ) (i : ι) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x i

-- for the zero vector every entry becomes zero
private lemma quantize_of_norm_eq_zero {Q : ℕ} {x : ι → ℝ} (hx : ‖x‖ = 0) (i : ι) :
    quantize Q x i = 0 ∧ x i = 0 := by
  have h := abs_le_norm x i
  rw [hx] at h
  refine ⟨by simp [quantize, hx], abs_nonpos_iff.1 h⟩

-- the rounded value is zero exactly when the argument is at most one half in absolute value
private lemma rne_eq_zero_iff (m : ℝ) : rne m = 0 ↔ |m| ≤ 1 / 2 := by
  have herr := abs_rne_sub_le_half m
  constructor
  · intro h
    rw [h] at herr
    simpa [abs_sub_comm] using herr
  · intro hm
    have h1 := abs_le.1 herr
    have h2 := abs_le.1 hm
    have hup : rne m ≤ 1 := by
      have : (rne m : ℝ) ≤ 1 := by linarith
      exact_mod_cast this
    have hlo : -1 ≤ rne m := by
      have : (-1 : ℝ) ≤ rne m := by linarith
      exact_mod_cast this
    rcases (show rne m = -1 ∨ rne m = 0 ∨ rne m = 1 by omega) with h | h | h
    · have hm' : m = -1 / 2 := by
        have : ((rne m : ℤ) : ℝ) = -1 := by exact_mod_cast h
        linarith
      have hhalf : |(rne m : ℝ) - m| = 1 / 2 := by
        rw [h, hm']
        norm_num
      have := even_rne_of_abs_sub_eq_half hhalf
      rw [h] at this
      exact absurd this (by decide)
    · exact h
    · have hm' : m = 1 / 2 := by
        have : ((rne m : ℤ) : ℝ) = 1 := by exact_mod_cast h
        linarith
      have hhalf : |(rne m : ℝ) - m| = 1 / 2 := by
        rw [h, hm']
        norm_num
      have := even_rne_of_abs_sub_eq_half hhalf
      rw [h] at this
      exact absurd this (by decide)

/-- **For $Q \ge 1$ and every real vector $x$ with largest absolute entry $M$, every entry moves by
at most $M / (2Q)$.** For a vector $x$ of finitely many real entries with largest absolute entry
$M$, the zero vector included, and $Q \ge 1$, the quantized value of every entry $x_i$ is within
$M / (2Q)$ of $x_i$.

Source: derived here, with its proof. -/
theorem abs_quantize_sub_le {Q : ℕ} (hQ : 1 ≤ Q) (x : ι → ℝ) (i : ι) :
    |quantize Q x i - x i| ≤ ‖x‖ / (2 * Q) := by
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · obtain ⟨h1, h2⟩ := quantize_of_norm_eq_zero hx.symm i
    rw [h1, h2, ← hx]
    simp
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hδ : 0 < ‖x‖ / Q := div_pos hx hQ'
  have herr := abs_rne_sub_le_half (x i / (‖x‖ / Q))
  have heq : quantize Q x i - x i =
      ‖x‖ / Q * ((rne (x i / (‖x‖ / Q)) : ℝ) - x i / (‖x‖ / Q)) := by
    unfold quantize
    field_simp
  rw [heq, abs_mul, abs_of_pos hδ]
  calc ‖x‖ / Q * |(rne (x i / (‖x‖ / Q)) : ℝ) - x i / (‖x‖ / Q)| ≤ ‖x‖ / Q * (1 / 2) :=
        mul_le_mul_of_nonneg_left herr hδ.le
    _ = ‖x‖ / (2 * Q) := by field_simp

/-- **For $Q \ge 1$ and every real vector $x$ with largest absolute entry $M$, quantized values have
absolute value at most $M$.** For a vector $x$ of finitely many real entries with largest absolute
entry $M$, the zero vector included, and $Q \ge 1$, the quantized value of every entry lies in
$[-M, M]$.

Source: derived here, with its proof. -/
theorem abs_quantize_le {Q : ℕ} (hQ : 1 ≤ Q) (x : ι → ℝ) (i : ι) : |quantize Q x i| ≤ ‖x‖ := by
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · rw [(quantize_of_norm_eq_zero hx.symm i).1, ← hx]
    simp
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hδ : 0 < ‖x‖ / Q := div_pos hx hQ'
  have hm : |x i / (‖x‖ / Q)| ≤ Q := by
    rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
    have := abs_le_norm x i
    field_simp
    linarith
  have hm' := abs_le.1 hm
  have hup : rne (x i / (‖x‖ / Q)) ≤ (Q : ℤ) := rne_le_of_le (by push_cast; linarith)
  have hlo : -(Q : ℤ) ≤ rne (x i / (‖x‖ / Q)) := le_rne_of_le (by push_cast; linarith)
  have hr : |(rne (x i / (‖x‖ / Q)) : ℝ)| ≤ Q := by
    rw [abs_le]
    constructor
    · have : ((-(Q : ℤ) : ℤ) : ℝ) ≤ rne (x i / (‖x‖ / Q)) := by exact_mod_cast hlo
      push_cast at this
      linarith
    · have : ((rne (x i / (‖x‖ / Q)) : ℤ) : ℝ) ≤ ((Q : ℤ) : ℝ) := by exact_mod_cast hup
      push_cast at this
      linarith
  unfold quantize
  rw [abs_mul, abs_of_pos hδ]
  calc ‖x‖ / Q * |(rne (x i / (‖x‖ / Q)) : ℝ)| ≤ ‖x‖ / Q * Q := mul_le_mul_of_nonneg_left hr hδ.le
    _ = ‖x‖ := by field_simp

/-- **For $Q \ge 1$ and every real vector $x$ with largest absolute entry $M$, an entry becomes $0$
if and only if $|x_i| \le M / (2Q)$.** For a vector $x$ of finitely many real entries with largest
absolute entry $M$, the zero vector included, and $Q \ge 1$, the quantized value of $x_i$ is $0$ if
and only if $|x_i| \le M / (2Q)$; in particular an entry of absolute value $M / (2Q)$, half a step,
becomes $0$.

Source: derived here, with its proof. -/
theorem quantize_eq_zero_iff {Q : ℕ} (hQ : 1 ≤ Q) (x : ι → ℝ) (i : ι) :
    quantize Q x i = 0 ↔ |x i| ≤ ‖x‖ / (2 * Q) := by
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · obtain ⟨h1, h2⟩ := quantize_of_norm_eq_zero hx.symm i
    rw [h1, h2, ← hx]
    simp
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hδ : 0 < ‖x‖ / Q := div_pos hx hQ'
  unfold quantize
  rw [mul_eq_zero, or_iff_right hδ.ne', Int.cast_eq_zero, rne_eq_zero_iff, abs_div,
    abs_of_pos hδ, div_le_iff₀ hδ]
  constructor <;> intro h
  · calc |x i| ≤ 1 / 2 * (‖x‖ / Q) := h
      _ = ‖x‖ / (2 * Q) := by field_simp
  · calc |x i| ≤ ‖x‖ / (2 * Q) := h
      _ = 1 / 2 * (‖x‖ / Q) := by field_simp

/-- **For $Q \ge 1$ and every real vector $x$ with largest absolute entry $M$, an entry with
$|x_i| = M$ is kept.** For a vector $x$ of finitely many real entries with largest absolute entry
$M$, the zero vector included, and $Q \ge 1$, if $|x_i| = M$ then the quantized value of $x_i$ is
$x_i$.

Source: derived here, with its proof. -/
theorem quantize_eq_self_of_abs_eq {Q : ℕ} (hQ : 1 ≤ Q) (x : ι → ℝ) (i : ι) (h : |x i| = ‖x‖) :
    quantize Q x i = x i := by
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · obtain ⟨h1, h2⟩ := quantize_of_norm_eq_zero hx.symm i
    rw [h1, h2]
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hδ : 0 < ‖x‖ / Q := div_pos hx hQ'
  unfold quantize
  rcases abs_eq (norm_nonneg x) |>.1 h with hp | hn
  · have hm : x i / (‖x‖ / Q) = ((Q : ℤ) : ℝ) := by
      rw [hp]
      push_cast
      field_simp
    rw [hm, rne_intCast, hp]
    push_cast
    field_simp
  · have hm : x i / (‖x‖ / Q) = ((-(Q : ℤ) : ℤ) : ℝ) := by
      rw [hn]
      push_cast
      field_simp
    rw [hm, rne_intCast, hn]
    push_cast
    field_simp

end Cslib.Algorithms.Lean.AbsmaxQuantization
