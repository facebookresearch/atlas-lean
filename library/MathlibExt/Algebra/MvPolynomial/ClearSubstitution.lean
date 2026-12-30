/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Clearing the denominators of a polynomial after rational substitution -/

@[expose] public section

namespace MvPolynomial

/-- Over a semifield (for example a field), substitute `n i / d i` (polynomial numerator and
denominator) for each variable of a polynomial `p`. There are polynomials `a, b` in the remaining
variables, independent of the evaluation point `x`, such that whenever `d i` evaluates nonzero for
every variable `i` occurring in `p`, so does `b`, and the substitution evaluates to `a(x)/b(x)`.
The version over a field in which every `d i` evaluates nonzero is a special case. No finiteness
of the ambient variable types is required.

Sources: Feliu and Wiuf, SIAM J. Appl. Math. 72 (2012), §9, removal of denominators,
https://doi.org/10.1137/110847305, whose setting over the positive reals is a special case;
the semifield-general version is derived here. -/
theorem exists_fraction_after_substitution {K σ τ : Type*} [Semifield K]
    (n d : σ → MvPolynomial τ K) (p : MvPolynomial σ K) :
    ∃ a b : MvPolynomial τ K, ∀ x : τ → K, (∀ i ∈ p.vars, eval x (d i) ≠ 0) →
      eval x b ≠ 0 ∧ eval (fun i => eval x (n i) / eval x (d i)) p = eval x a / eval x b := by
  classical
  have main : ∀ (n d : σ → MvPolynomial τ K) (p : MvPolynomial σ K),
      ∃ a b : MvPolynomial τ K, ∀ x : τ → K, (∀ i, eval x (d i) ≠ 0) →
        eval x b ≠ 0 ∧ eval (fun i => eval x (n i) / eval x (d i)) p = eval x a / eval x b := by
    intro n d p
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨C c, 1, fun _ _ => by simp⟩
    | add p q hp hq =>
      obtain ⟨a, b, hab⟩ := hp
      obtain ⟨c, e, hce⟩ := hq
      refine ⟨a * e + c * b, b * e, fun x hx => ?_⟩
      obtain ⟨hb, h₁⟩ := hab x hx
      obtain ⟨he, h₂⟩ := hce x hx
      simp only [eval_mul, eval_add, h₁, h₂]
      exact ⟨mul_ne_zero hb he, by field_simp⟩
    | mul_X p i hp =>
      obtain ⟨a, b, hab⟩ := hp
      refine ⟨a * n i, b * d i, fun x hx => ?_⟩
      obtain ⟨hb, he⟩ := hab x hx
      simp only [eval_mul, eval_X, he]
      exact ⟨mul_ne_zero hb (hx i), div_mul_div_comm ..⟩
  obtain ⟨a, b, h⟩ := main (fun i => if i ∈ p.vars then n i else 0)
    (fun i => if i ∈ p.vars then d i else 1) p
  refine ⟨a, b, fun x hx => ?_⟩
  have hx' : ∀ i, eval x (if i ∈ p.vars then d i else 1) ≠ 0 := fun i => by
    split_ifs with hi
    · exact hx i hi
    · simp
  obtain ⟨hb, he⟩ := h x hx'
  refine ⟨hb, ?_⟩
  rw [← he]
  exact MvPolynomial.hom_congr_vars (by ext; simp) (fun i hi _ => by simp [hi]) rfl

end MvPolynomial
