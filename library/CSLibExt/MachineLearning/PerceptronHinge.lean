/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Perceptron

import Mathlib.Tactic.FieldSimp

/-!
# The perceptron mistake bound without separability

The usual perceptron mistake bound assumes that one vector separates every labelled example by a
positive margin. This module instead charges each example its hinge loss against an arbitrary
comparison vector. The resulting bound reduces to the separable mistake bound when all hinge losses
are zero.

## Main result

* `mistakes_le_add_hingeLoss`: the number of mistakes is at most the squared-radius term of the
  separable bound plus twice the total hinge loss divided by the margin parameter.

## Implementation notes

The proof tracks progress toward the comparison vector and the squared norm of the perceptron
weights. It uses Mathlib's Cauchy--Schwarz inequality for finite sums directly; it does not copy the
private helper in the separable perceptron module.

## References

* Y. Freund and R. E. Schapire, *Large Margin Classification Using the Perceptron Algorithm*,
  Machine Learning, 1999 (not read; unverified), as background.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Perceptron

open Matrix

variable {ι F : Type*} [Fintype ι] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

-- The hinge loss of one labelled example against a comparison vector and margin parameter.
@[nolint docBlame]
def hingeLoss (u : ι → F) (γ : F) (e : (ι → F) × Bool) : F :=
  max 0 (γ - sign e.2 * (u ⬝ᵥ e.1))

-- The sum of the hinge losses of a finite list of labelled examples.
@[nolint docBlame]
def totalHingeLoss (u : ι → F) (γ : F) (xs : List ((ι → F) × Bool)) : F :=
  (xs.map (hingeLoss u γ)).sum

private theorem run_hinge_invariant {u : ι → F} {γ R : F}
    (xs : List ((ι → F) × Bool)) (hR : ∀ e ∈ xs, e.1 ⬝ᵥ e.1 ≤ R ^ 2) :
    ∀ (w : ι → F) (m : ℕ) (d : F), (m : F) * γ - d ≤ u ⬝ᵥ w →
      w ⬝ᵥ w ≤ m * R ^ 2 →
      ((run w m xs).2 : F) * γ - (d + totalHingeLoss u γ xs) ≤
          u ⬝ᵥ (run w m xs).1 ∧
        (run w m xs).1 ⬝ᵥ (run w m xs).1 ≤ (run w m xs).2 * R ^ 2 := by
  induction xs with
  | nil =>
      intro w m d h1 h2
      simpa [run, totalHingeLoss] using And.intro h1 h2
  | cons e xs ih =>
      intro w m d h1 h2
      have ih' := ih (fun e' he' => hR e' (List.mem_cons_of_mem _ he'))
      have heR := hR e List.mem_cons_self
      have hloss : 0 ≤ hingeLoss u γ e := le_max_left _ _
      have hprogress : γ - hingeLoss u γ e ≤ sign e.2 * (u ⬝ᵥ e.1) := by
        have := le_max_right 0 (γ - sign e.2 * (u ⬝ᵥ e.1))
        simp only [hingeLoss]
        linarith
      simp only [run, List.foldl_cons, totalHingeLoss, List.map_cons, List.sum_cons] at ih' ⊢
      by_cases hm : (sign e.2 : F) * (w ⬝ᵥ e.1) ≤ 0
      · rw [step_of_mistake hm]
        have h1' : ((m + 1 : ℕ) : F) * γ - (d + hingeLoss u γ e) ≤
            u ⬝ᵥ (w + (sign e.2 : F) • e.1) := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          push_cast
          linarith
        have h2' : (w + (sign e.2 : F) • e.1) ⬝ᵥ (w + (sign e.2 : F) • e.1) ≤
            (m + 1 : ℕ) * R ^ 2 := by
          have hs := sign_mul_sign (K := F) e.2
          have hc : e.1 ⬝ᵥ w = w ⬝ᵥ e.1 := dotProduct_comm _ _
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, hc]
          push_cast
          nlinarith
        simpa only [add_assoc] using
          ih' (w + (sign e.2 : F) • e.1) (m + 1) (d + hingeLoss u γ e) h1' h2'
      · rw [step_of_correct hm]
        have h1' : (m : F) * γ - (d + hingeLoss u γ e) ≤ u ⬝ᵥ w := by linarith
        simpa only [add_assoc] using ih' w m (d + hingeLoss u γ e) h1' h2

/-- **Perceptron mistake bound without separability.** Let $F$ be a linearly ordered field,
$\iota$ a finite type, $v \cdot w = \sum_{i \in \iota} v_i w_i$ the dot product on $F^\iota$,
$u \in F^\iota$, and $\gamma, R \in F$ with $\gamma > 0$. Let $L$ be a finite list of labelled
examples $(x, y)$ with $x \in F^\iota$ and $y$ a Boolean, such that $x \cdot x \le R^2$ for every
example. Define the hinge loss

$$d_{(x,y)} = \max\{0,\,\gamma - \operatorname{sign}(y)(u \cdot x)\}$$

and let $D = \sum_{(x,y) \in L} d_{(x,y)}$, an example that occurs several times in $L$ being
counted each time. If the perceptron run over $L$ from zero weights ends
with weights $w$ after $k$ mistakes, then

1. $k\gamma-D \le u \cdot w$, and, if $D \le k\gamma$, then
   $(k\gamma-D)^2 \le (u \cdot u)R^2 k$;
2. $k \le (u \cdot u)R^2/\gamma^2 + 2D/\gamma$.

When $D = 0$, the second inequality is the separable perceptron mistake bound.

Source: derived here. Background: Y. Freund and R. E. Schapire, *Large Margin Classification Using
the Perceptron Algorithm*, Machine Learning, 1999 (not read; unverified). -/
theorem mistakes_le_add_hingeLoss {u : ι → F} {γ R : F} (xs : List ((ι → F) × Bool))
    (hR : ∀ e ∈ xs, e.1 ⬝ᵥ e.1 ≤ R ^ 2) (hγ : 0 < γ) :
    let k : F := ((run 0 0 xs).2 : F)
    let D := totalHingeLoss u γ xs
    let w := (run 0 0 xs).1
    (k * γ - D ≤ u ⬝ᵥ w ∧
      (D ≤ k * γ → (k * γ - D) ^ 2 ≤ (u ⬝ᵥ u) * R ^ 2 * k)) ∧
      k ≤ (u ⬝ᵥ u) * R ^ 2 / γ ^ 2 + 2 * D / γ := by
  dsimp only
  obtain ⟨hprogress, hnorm⟩ :=
    run_hinge_invariant xs hR (0 : ι → F) 0 0 (by simp) (by simp)
  set k : F := ((run 0 0 xs).2 : F)
  set D : F := totalHingeLoss u γ xs
  set w := (run 0 0 xs).1
  have hprogress0 : k * γ - D ≤ u ⬝ᵥ w := by simpa using hprogress
  have hk : 0 ≤ k := by
    change (0 : F) ≤ ((run 0 0 xs).2 : F)
    positivity
  have hD : 0 ≤ D := by
    exact List.sum_nonneg fun d hd => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
      exact le_max_left _ _
  have huu : 0 ≤ u ⬝ᵥ u := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => by simpa [pow_two] using sq_nonneg (u i)
  have hA : 0 ≤ (u ⬝ᵥ u) * R ^ 2 := mul_nonneg huu (sq_nonneg R)
  have hsq (hDk : D ≤ k * γ) :
      (k * γ - D) ^ 2 ≤ (u ⬝ᵥ u) * R ^ 2 * k := by
    have hcs : (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
      simpa [dotProduct, sq] using this
    have hleft : (k * γ - D) ^ 2 ≤ (u ⬝ᵥ w) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.2 hDk) hprogress0 2
    calc
      (k * γ - D) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := hleft.trans hcs
      _ ≤ (u ⬝ᵥ u) * (k * R ^ 2) := mul_le_mul_of_nonneg_left hnorm huu
      _ = (u ⬝ᵥ u) * R ^ 2 * k := by ring
  refine ⟨⟨hprogress0, hsq⟩, ?_⟩
  have hscaled : k * γ ^ 2 ≤ (u ⬝ᵥ u) * R ^ 2 + 2 * D * γ := by
    by_cases hsmall : k * γ ≤ D
    · have := mul_le_mul_of_nonneg_right hsmall hγ.le
      nlinarith
    · have hkγ : D ≤ k * γ := (not_le.1 hsmall).le
      have hk0 : 0 < k := by
        rcases hk.eq_or_lt with hk0 | hk0
        · rw [← hk0, zero_mul] at hsmall
          exact absurd hD hsmall
        · exact hk0
      have h := hsq hkγ
      have hmul : k * (k * γ ^ 2) ≤ k * ((u ⬝ᵥ u) * R ^ 2 + 2 * D * γ) := by
        nlinarith [sq_nonneg D]
      exact le_of_mul_le_mul_left hmul hk0
  rw [show (u ⬝ᵥ u) * R ^ 2 / γ ^ 2 + 2 * D / γ =
      ((u ⬝ᵥ u) * R ^ 2 + 2 * D * γ) / γ ^ 2 by field_simp]
  exact (le_div_iff₀ (sq_pos_of_pos hγ)).2 hscaled

end Cslib.MachineLearning.Perceptron
