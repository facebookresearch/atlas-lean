/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.FisherInformation
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open scoped BigOperators
open MeasureTheory
open MathlibExt.Probability.Statistics.FisherInformation

namespace InformationTheory

noncomputable section

private def binaryMarkovFlips {n : ℕ} (x : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => Bool.xor (x i.castSucc) (x i.succ)

private def binaryMarkovPathMass {n : ℕ} (p : ℝ) (x : Fin (n + 1) → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∏ i : Fin n,
    if Bool.xor (x i.castSucc) (x i.succ) then p else 1 - p

private lemma xor_cancel_left (a b : Bool) :
    Bool.xor a (Bool.xor a b) = b := by
  cases a <;> cases b <;> rfl

-- Only times 0,...,n are used. The branch past the end makes `after` total.
private def after {n : ℕ} (b : Bool) (z : Fin n → Bool) : ℕ → Bool
  | 0 => b
  | k + 1 =>
      if h : k < n then Bool.xor (after b z k) (z ⟨k, h⟩) else b

private def decode {n : ℕ} (b : Bool) (z : Fin n → Bool) :
    Fin (n + 1) → Bool :=
  fun i => after b z i.val

private lemma decode_succ {n : ℕ} (b : Bool) (z : Fin n → Bool) (i : Fin n) :
    decode b z i.succ = Bool.xor (decode b z i.castSucc) (z i) := by
  change after b z (i.val + 1) = Bool.xor (after b z i.val) (z i)
  simp only [after, dite_eq_left i.isLt]

private def binaryMarkovFlipEquiv (n : ℕ) :
    (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun x := (x 0, binaryMarkovFlips x)
  invFun w := decode w.1 w.2
  left_inv x := by
    funext i
    change decode (x 0) (binaryMarkovFlips x) i = x i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
        rw [decode_succ, ih]
        exact xor_cancel_left (x i.castSucc) (x i.succ)
  right_inv := by
    rintro ⟨b, z⟩
    apply Prod.ext
    · rfl
    · funext i
      change Bool.xor (decode b z i.castSucc) (decode b z i.succ) = z i
      rw [decode_succ, xor_cancel_left]

private def bitMass (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

private def bitScore (p : ℝ) (b : Bool) : ℝ :=
  if b then 1 / p else -1 / (1 - p)

private def weight {n : ℕ} (p : ℝ) (z : Fin n → Bool) : ℝ :=
  ∏ i, bitMass p (z i)

private def scoreSum {n : ℕ} (p : ℝ) (z : Fin n → Bool) : ℝ :=
  ∑ i, bitScore p (z i)

-- This identity uses the inverse of the encoding, not a hypothesis about
-- the distribution of the number of flips.
private lemma sum_over_paths (n : ℕ) (F : (Fin n → Bool) → ℝ) :
    (∑ x : Fin (n + 1) → Bool, (1 / 2 : ℝ) * F (binaryMarkovFlips x)) =
      ∑ z, F z := by
  classical
  let G : Bool × (Fin n → Bool) → ℝ := fun w => (1 / 2 : ℝ) * F w.2
  calc
    _ = ∑ w : Bool × (Fin n → Bool), G w := (binaryMarkovFlipEquiv n).sum_comp G
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [G, ← Finset.mul_sum]
      ring

-- The fair-start transition product has total mass one.
private theorem binaryMarkovPathMass_sum (n : ℕ) (p : ℝ) :
    ∑ x : Fin (n + 1) → Bool, binaryMarkovPathMass p x = 1 := by
  classical
  have hb : ∑ b : Bool, bitMass p b = 1 := by
    rw [Fintype.sum_bool]
    simp [bitMass]
  calc
    _ = ∑ z : Fin n → Bool, weight p z := sum_over_paths n (weight p)
    _ = 1 := by
      unfold weight
      rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => bitMass p b)]
      simp only [hb, Finset.prod_const_one]

private lemma mass_pos {n : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (x : Fin (n + 1) → Bool) : 0 < binaryMarkovPathMass p x := by
  change 0 < (1 / 2 : ℝ) * ∏ i, bitMass p (binaryMarkovFlips x i)
  refine mul_pos (by norm_num) (Finset.prod_pos fun i _ => ?_)
  cases binaryMarkovFlips x i <;> simp [bitMass, hp, sub_pos.mpr hp']

private lemma bit_deriv {p : ℝ} (hp : 0 < p) (hp' : p < 1) (b : Bool) :
    HasDerivAt (fun t => bitMass t b) (bitMass p b * bitScore p b) p := by
  cases b
  · change HasDerivAt (fun t : ℝ => 1 - t) ((1-p) * (-1 / (1-p))) p
    rw [show (1-p)*(-1/(1-p)) = -1 by field_simp [(sub_pos.mpr hp').ne']]
    simpa using (hasDerivAt_id p).const_sub 1
  · change HasDerivAt (fun t : ℝ => t) (p * (1 / p)) p
    rw [one_div, mul_inv_cancel₀ hp.ne']
    exact hasDerivAt_id p

private lemma weight_deriv {n : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (z : Fin n → Bool) :
    HasDerivAt (fun t => weight t z) (weight p z * scoreSum p z) p := by
  classical
  have aux (s : Finset (Fin n)) :
      HasDerivAt (fun t => ∏ i ∈ s, bitMass t (z i))
        ((∏ i ∈ s, bitMass p (z i)) * ∑ i ∈ s, bitScore p (z i)) p := by
    induction s using Finset.induction_on with
    | empty => simpa using (hasDerivAt_const p (1 : ℝ))
    | @insert i s hi ih =>
        simp only [Finset.prod_insert hi, Finset.sum_insert hi]
        convert (bit_deriv hp hp' (z i)).mul ih using 1; ring
  exact aux Finset.univ

private lemma path_deriv {n : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (x : Fin (n + 1) → Bool) :
    HasDerivAt (fun t => binaryMarkovPathMass t x)
      (binaryMarkovPathMass p x * scoreSum p (binaryMarkovFlips x)) p := by
  change HasDerivAt (fun t => (1 / 2 : ℝ) * weight t (binaryMarkovFlips x))
    (((1 / 2 : ℝ) * weight p (binaryMarkovFlips x)) * scoreSum p (binaryMarkovFlips x)) p
  simpa only [mul_assoc] using
    (weight_deriv hp hp' (binaryMarkovFlips x)).const_mul (1 / 2 : ℝ)

-- Keeping a free offset c lets the induction account for the cross terms
-- without assuming that the trajectory score has a binomial distribution.
private lemma shifted_second_moment {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (n : ℕ) (c : ℝ) :
    (∑ z : Fin n → Bool, weight p z * (c + scoreSum p z)^2) =
      c^2 + (n : ℝ) / (p * (1-p)) := by
  classical
  induction n generalizing c with
  | zero =>
      simp [weight, scoreSum]
  | succ n ih =>
      let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
      calc
        _ = ∑ a : Bool, ∑ z : Fin n → Bool,
              bitMass p a * (weight p z * ((c + bitScore p a) + scoreSum p z)^2) := by
          rw [← e.sum_comp (fun z => weight p z * (c + scoreSum p z)^2),
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
          simp only [e, Fin.consEquiv_apply, weight, scoreSum, Fin.prod_univ_succ,
            Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          ring
        _ = ∑ a : Bool, bitMass p a *
              ((c + bitScore p a)^2 + (n : ℝ) / (p * (1-p))) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum, ih]
        _ = _ := by
          rw [Fintype.sum_bool]
          simp only [bitMass, bitScore, Bool.false_eq_true, ↓reduceIte, Nat.cast_succ]
          field_simp [hp.ne', (sub_pos.mpr hp').ne']; ring

/-- **Fisher information of a fair-start binary Markov trajectory.**
Starting from a fair bit,
observe $n$ transitions, each of which changes the current state with
probability $p$. For $0<p<1$ the Fisher information for $p$ is
$n/(p(1-p))$, with the likelihood taken on the whole observed trajectory.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.17(a), p. 270, asks for the Fisher information of the
stationary binary chain. The explicit transition-count formula, including zero transitions,
is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_markov_flip_information (n : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    let mass := fun (t : ℝ) (x : Fin (n + 1) → Bool) => (1 / 2 : ℝ) * ∏ i : Fin n,
      if Bool.xor (x i.castSucc) (x i.succ) then t else 1-t
    (∑ x, mass p x) = 1 ∧ fisherInformation (Measure.count : Measure (Fin (n + 1) → Bool))
      mass p = (n : ℝ) / (p * (1-p)) := by
  classical
  intro mass; refine ⟨binaryMarkovPathMass_sum n p, ?_⟩
  change fisherInformation _ (binaryMarkovPathMass (n := n)) p = _
  rw [fisherInformation, integral_fintype Integrable.of_finite]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  calc
    _ = ∑ x : Fin (n + 1) → Bool, (1 / 2 : ℝ) *
          (weight p (binaryMarkovFlips x) * scoreSum p (binaryMarkovFlips x)^2) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [(path_deriv hp hp' x).deriv]
      have hn := (mass_pos hp hp' x).ne'
      calc
        _ = binaryMarkovPathMass p x * scoreSum p (binaryMarkovFlips x)^2 := by
          field_simp [hn]
        _ = _ := by
          change ((1 / 2 : ℝ) * weight p (binaryMarkovFlips x)) * _ =
            (1 / 2 : ℝ) * (weight p (binaryMarkovFlips x) * _)
          ring
    _ = ∑ z : Fin n → Bool, weight p z * scoreSum p z ^ 2 :=
      sum_over_paths n (fun z => weight p z * scoreSum p z ^ 2)
    _ = _ := by simpa using shifted_second_moment hp hp' n 0

end

end InformationTheory
