/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.MvPolynomial.EqPolynomial
public import MathlibExt.Probability.Combinatorics.RandomSubset
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Ring

/-!
# Multilinear extension of a set function

The extension used in submodular optimization is Boolean interpolation with real values.
The interpolation, expectation and derivative formulas hold for every real set function:
none needs diminishing returns. We pair subsets differing at one coordinate to compute the
slope without dividing by a probability, so the argument works at the boundary too.

## References

* [G. Calinescu, C. Chekuri, M. Pál and J. Vondrák, *Maximizing a monotone submodular function
  subject to a matroid constraint* (§3.1) (not read; unverified)][calinescu2011maximizing].
-/

@[expose] public section

namespace MetaMathlibExt.SetFunction

open Finset Function MeasureTheory MvPolynomial
open MathlibExt.Probability.Combinatorics.RandomSubset
open scoped ContDiff unitInterval

variable {E : Type*} [Fintype E] (f : Finset E → ℝ)

/-- **Multilinear extension of a set function.** For a real-valued function `f` on subsets of a
finite ground set `E`, in particular a submodular function, take the unique polynomial of degree
at most one per variable whose value at the indicator of each subset `S` is `f S`.

Source: [G. Calinescu, C. Chekuri, M. Pál and J. Vondrák, *Maximizing a monotone submodular
function subject to a matroid constraint* (§3.1) (not read; unverified)][calinescu2011maximizing].
-/
noncomputable def multilinearExtension : MvPolynomial E ℝ :=
  (existsUnique_degreeOf_le_one_eval_eq (fun b : E → Bool =>
    f (univ.filter fun i => b i))).exists.choose

/-- The multilinear extension of a real set function has degree at most one in each variable. -/
theorem degreeOf_multilinearExtension_le (i : E) : (multilinearExtension f).degreeOf i ≤ 1 :=
  (existsUnique_degreeOf_le_one_eval_eq (fun b : E → Bool =>
    f (univ.filter fun j => b j))).exists.choose_spec.1 i

private theorem eval_bits (b : E → Bool) :
    eval (fun i => bit ℝ (b i)) (multilinearExtension f) = f (univ.filter fun i => b i) :=
  (existsUnique_degreeOf_le_one_eval_eq (fun c : E → Bool =>
    f (univ.filter fun j => c j))).exists.choose_spec.2 b

variable [DecidableEq E]

/-- At the indicator vector of a subset, the multilinear extension returns the set's value. -/
theorem eval_multilinearExtension_indicator (S : Finset E) :
    eval (fun i => if i ∈ S then 1 else 0) (multilinearExtension f) = f S := by
  simpa [bit, filter_mem_eq_inter] using eval_bits f (fun i => decide (i ∈ S))

/-- A real polynomial of degree at most one in each variable agreeing with `f` on all subset
indicators equals the multilinear extension of `f`. -/
theorem multilinearExtension_unique (P : MvPolynomial E ℝ) (hd : ∀ i, P.degreeOf i ≤ 1)
    (he : ∀ S : Finset E, eval (fun i => if i ∈ S then 1 else 0) P = f S) :
    P = multilinearExtension f := by
  refine multilinear_eq_of_eval_on_cube _ _ hd (degreeOf_multilinearExtension_le f) fun b => ?_
  rw [eval_bits]
  simpa [bit] using he (univ.filter fun i => b i)

private theorem eval_sum_bits (x : E → ℝ) :
    eval x (multilinearExtension f) = ∑ b : E → Bool,
      (∏ j, if b j then x j else 1 - x j) * f (univ.filter fun j => b j) := by
  rw [eval_eq_sum_eval_eqPolynomial_mul (degreeOf_multilinearExtension_le f) (eval_bits f)]
  refine sum_congr rfl fun b _ => ?_
  rw [eval_eqPolynomial]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  cases h : b j <;> simp [bit, h]

/-- The multilinear extension is a sum over all subsets, weighting a subset by the product of
`x i` over its members and of `1 - x i` over its complement. The identity holds on all of `ℝᴱ`. -/
theorem eval_multilinearExtension (x : E → ℝ) :
    eval x (multilinearExtension f) =
      ∑ S : Finset E, f S * (∏ i ∈ S, x i) * ∏ i ∈ Sᶜ, (1 - x i) := by
  rw [eval_sum_bits]
  symm
  let e : Finset E ≃ (E → Bool) :=
    { toFun := fun S i => decide (i ∈ S)
      invFun := fun b => univ.filter fun j => b j
      left_inv := by intro S; ext; simp
      right_inv := by intro b; funext; simp }
  refine Fintype.sum_equiv e _ _ fun S => ?_
  simp only [e, Equiv.coe_fn_mk, decide_eq_true_eq, prod_ite, filter_mem_eq_inter,
    univ_inter, filter_notMem_eq_sdiff]
  rw [mul_assoc, mul_comm (f S)]
  rfl

omit [DecidableEq E] in
/-- On the unit cube the multilinear extension is the expectation of `f` on a random subset
whose membership indicators are independent Bernoulli variables with probabilities `p i`. -/
theorem eval_multilinearExtension_eq_integral (p : E → I) :
    eval (fun i => (p i : ℝ)) (multilinearExtension f) =
      ∫ b, f (univ.filter fun i => b i) ∂randomSubsetLaw p := by
  classical
  rw [eval_sum_bits, integral_fintype Integrable.of_finite]
  simp only [randomSubsetLaw_real_singleton, smul_eq_mul]

omit [DecidableEq E] in
/-- The multilinear extension of any real set function on a finite ground set is smooth on
all of real coordinate space, hence also on the closed unit cube. -/
theorem contDiff_multilinearExtension :
    ContDiff ℝ ∞ (fun x => eval x (multilinearExtension f)) := by
  classical
  simp_rw [eval_sum_bits]
  refine ContDiff.sum fun b _ => ContDiff.mul ?_ contDiff_const
  refine contDiff_prod fun j _ => ?_
  by_cases h : b j
  · simpa only [h, ↓reduceIte] using (contDiff_apply ℝ (fun _ : E => ℝ) j (n := ∞))
  · simp only [h]
    exact contDiff_const.sub (contDiff_apply ℝ _ j)

/-- Changing just `x i` to `t` changes the extension by `t - x i` times the extension of the
marginal gain `S ↦ f (insert i S) - f (S.erase i)`. -/
theorem eval_multilinearExtension_update (x : E → ℝ) (i : E) (t : ℝ) :
    eval (update x i t) (multilinearExtension f) = eval x (multilinearExtension f) +
      (t - x i) * eval x (multilinearExtension fun S => f (insert i S) - f (S.erase i)) := by
  -- Group outcomes into pairs agreeing away from i.
  let e := (Equiv.funSplitAt i Bool).symm
  simp only [eval_sum_bits, ← e.sum_comp, Fintype.sum_prod_type_right, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  let B (c : Bool) := e (c, y)
  let S (c : Bool) := univ.filter fun j => B c j
  have hi (c : Bool) : B c i = c := by simp [B, e]
  have ho (c : Bool) (j : E) (hj : j ≠ i) : B c j = B false j := by simp [B, e, hj]
  have hins (c : Bool) : insert i (S c) = S true := by
    ext j
    by_cases h : j = i
    · simp [S, h, hi]
    · simp [S, h, ho c j h, ho true j h]
  have herase (c : Bool) : (S c).erase i = S false := by
    ext j
    by_cases h : j = i
    · simp [S, h, hi]
    · simp [S, h, ho c j h]
  -- The factors away from i are common to both members of the pair.
  let w := ∏ j ∈ univ.erase i, if B false j then x j else 1 - x j
  have hw (c : Bool) (u : ℝ) :
      (∏ j, if B c j then update x i u j else 1 - update x i u j) =
        (if c then u else 1 - u) * w := by
    rw [← mul_prod_erase _ _ (mem_univ i), hi, update_self]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have h := (mem_erase.mp hj).1
    rw [ho c j h, update_of_ne h]
  have hw' (c : Bool) := hw c (x i)
  simp only [update_eq_self] at hw'
  simp only [Fintype.sum_bool, ← show ∀ c, B c = e (c, y) from fun _ => rfl, hw, hw',
    ← show ∀ c, S c = univ.filter fun j => B c j from fun _ => rfl, hins, herase,
    Bool.false_eq_true, ↓reduceIte]
  ring

/-- **First partial derivatives of the multilinear extension.** At any point `p` of the closed
unit cube, the partial derivative in coordinate `i` is the expected difference between forcing
`i` into and out of a random subset drawn with independent inclusion probabilities `p`.
The derivative is taken on the whole coordinate line, even at an endpoint. -/
theorem hasDerivAt_multilinearExtension (p : E → I) (i : E) :
    HasDerivAt (fun t => eval (update (fun j => (p j : ℝ)) i t) (multilinearExtension f))
      (∫ b, f (insert i (univ.filter fun j => b j)) - f ((univ.filter fun j => b j).erase i)
        ∂randomSubsetLaw p) (p i : ℝ) := by
  let g := fun S : Finset E => f (insert i S) - f (S.erase i)
  let x := fun j => (p j : ℝ)
  simp_rw [eval_multilinearExtension_update]
  have h := (((hasDerivAt_id' (x i)).sub_const (x i)).mul_const
    (eval x (multilinearExtension g))).const_add (eval x (multilinearExtension f))
  rw [one_mul] at h
  exact h.congr_deriv (eval_multilinearExtension_eq_integral g p)

end MetaMathlibExt.SetFunction
