/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.PrimeSupport
public import MathlibExt.NumberTheory.GapCover.RatioEnergy
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

/-!
# Centered expansion of the prime-ratio model

For each retained pair of masks, expand the local factors around their unit
means. A nonconstant term involves a nonempty subset of the selected primes,
so the product of its primes is at most the square of the cutoff. After
applying the exact energy estimate, the absolute costs of a given subset can
be summed over all pairs of masks by factoring one product of sums.
-/

open Finset Real
open scoped BigOperators

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (r : I → ℕ) [∀ i, Fact (r i).Prime]

private def supports (R : ℕ) : Finset (Finset I) :=
  {d ∈ univ.erase ∅ | ∏ i ∈ d, r i ≤ R ^ 2}

private lemma centered_expansion {R : ℕ} {s : I → Bool × Bool} (hs : s ∈ pairedMasks r R)
    (x m : I → ℝ) (hx : ∀ i, s i = (false, false) → x i = m i) :
    (∏ i, x i) - ∏ i, m i =
      ∑ d ∈ supports r R, (∏ i ∈ d, (x i - m i)) * ∏ i ∈ dᶜ, m i := by
  have h := Fintype.prod_add (fun i => x i - m i) m
  rw [← add_sum_erase _ _ (mem_univ ∅)] at h
  simp only [sub_add_cancel, prod_empty, compl_empty, one_mul] at h
  rw [h, add_sub_cancel_left, supports]
  symm
  apply sum_filter_of_ne
  intro d _ hd
  have hd' : d ⊆ used s := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, fun h => hd ?_⟩
    exact mul_eq_zero_of_left (prod_eq_zero hi (sub_eq_zero.mpr (hx i h))) _
  exact (prod_le_prod_of_subset_of_one_le hd' (fun i _ _ =>
    (Fact.out : (r i).Prime).one_le)).trans (used_prod_le r hs)

variable (P A : Finset ℕ)

omit [Fintype I] [DecidableEq I] in
private lemma single_support (hr : Function.Injective r)
    (hP : ∀ p ∈ P, ∀ i, p.Coprime (r i)) (hA : ∀ q ∈ A, ∀ i, q.Coprime (r i))
    (d : Finset I) (K : ∀ i, ZMod (r i) → ℝ) (hK : ∀ i, ∑ u : (ZMod (r i))ˣ, K i u = 0) :
    |∑ q ∈ A, ∑ p ∈ P, ∏ i ∈ d, K i ((q : ZMod (r i)) * (p : ZMod (r i))⁻¹)| ≤
      (∏ i ∈ d, 𝔼 u : (ZMod (r i))ˣ, |K i u|) *
        (√(exactEnergy (∏ i ∈ d, r i) A) * √(exactEnergy (∏ i ∈ d, r i) P)) := by
  have h := abs_sum_ratio_le (fun i : d => r i) (hr.comp Subtype.val_injective) P A
    (fun p hp i => hP p hp i) (fun q hq i => hA q hq i) (fun i => K i) (fun i => hK i)
  simp only [← prod_attach d]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  rw [Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [Fintype.card_units, ZMod.card]
  exact_mod_cast Nat.sub_le _ _

omit [∀ i, Fact (r i).Prime] in
private lemma mixed_mass (d : Finset I) (S : Finset (I → Bool × Bool))
    (m v : I → Bool × Bool → ℝ) (b : I → ℝ)
    (hv : ∀ i a, 0 ≤ v i a) (hb : ∀ i, 0 ≤ b i)
    (hm : ∀ i, ∑ a, |m i a| ≤ exp (b i)) (hdev : ∀ i, ∑ a, v i a ≤ 1 / √(r i)) :
    (∑ s ∈ S, (∏ i ∈ d, v i (s i)) * ∏ i ∈ dᶜ, |m i (s i)|) ≤
      exp (∑ i, b i) / √(∏ i ∈ d, (r i : ℝ)) := by
  let f (i : I) (a : Bool × Bool) := if i ∈ d then v i a else |m i a|
  have h (s : I → Bool × Bool) :
      (∏ i ∈ d, v i (s i)) * (∏ i ∈ dᶜ, |m i (s i)|) = ∏ i, f i (s i) := by
    rw [← prod_mul_prod_compl d (fun i => f i (s i))]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => by simp [f, hi])
      (prod_congr rfl fun i hi => by simp [f, mem_compl.mp hi])
  have hf (i : I) (a : Bool × Bool) : 0 ≤ f i a := by
    unfold f
    split
    · exact hv i _
    · exact abs_nonneg _
  simp_rw [h]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ =>
    prod_nonneg fun i _ => hf i (s i))).trans ?_
  rw [← Fintype.prod_sum, ← prod_mul_prod_compl d, div_eq_mul_inv, mul_comm (exp _)]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun i _ => sum_nonneg fun a _ => hf i a) (by positivity)
  · rw [sqrt_prod _ (fun i _ => by positivity), ← prod_inv_distrib]
    apply prod_le_prod₀
    · intro i hi
      simpa [f, hi] using sum_nonneg (s := univ) (fun a _ => hv i a)
    · intro i hi
      simpa [f, hi] using hdev i
  · rw [exp_sum]
    refine le_trans (b := ∏ i ∈ dᶜ, exp (b i)) ?_
      (prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun _ _ => (exp_pos _).le)
        (fun i _ _ => one_le_exp_iff.mpr (hb i)))
    refine prod_le_prod₀ ?_ ?_
    · intro i hi
      simp only [f, ite_eq_right (mem_compl.mp hi)]
      positivity
    · intro i hi
      simpa [f, mem_compl.mp hi] using hm i

private lemma centered_sum {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) :
    ∑ u, (X u - 𝔼 v, X v) = 0 := by
  rw [sum_sub_distrib, Fintype.expect_eq_sum_div_card, sum_const, card_univ,
    nsmul_eq_mul, mul_div_cancel₀ _ (by positivity), sub_self]

private lemma one_mask (hr : Function.Injective r)
    (hP : ∀ p ∈ P, ∀ i, p.Coprime (r i)) (hA : ∀ q ∈ A, ∀ i, q.Coprime (r i))
    {R : ℕ} {s : I → Bool × Bool} (hs : s ∈ pairedMasks r R)
    (K : ∀ i, ZMod (r i) → ℝ) (h0 : ∀ i, s i = (false, false) → ∀ x, K i x = 1) :
    let m := fun i => 𝔼 u : (ZMod (r i))ˣ, K i u
    let v := fun i => 𝔼 u : (ZMod (r i))ˣ, |K i u - m i|
    |∑ q ∈ A, ∑ p ∈ P, ((∏ i, K i ((q : ZMod (r i)) * (p : ZMod (r i))⁻¹)) - ∏ i, m i)| ≤
      ∑ d ∈ supports r R, ((∏ i ∈ d, v i) * ∏ i ∈ dᶜ, |m i|) *
        (√(exactEnergy (∏ i ∈ d, r i) A) * √(exactEnergy (∏ i ∈ d, r i) P)) := by
  intro m v
  let X (q p : ℕ) (i : I) := K i ((q : ZMod (r i)) * (p : ZMod (r i))⁻¹)
  have eq (q p : ℕ) := centered_expansion r hs (X q p) m
    (fun i hi => by simp [X, m, h0 i hi])
  change |∑ q ∈ A, ∑ p ∈ P, ((∏ i, X q p i) - ∏ i, m i)| ≤ _
  simp_rw [eq, sum_comm (s := P) (t := supports r R), sum_comm (s := A) (t := supports r R)]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d _ => ?_)
  simp only [← sum_mul, abs_mul, abs_prod]
  rw [mul_right_comm _ (∏ i ∈ dᶜ, |m i|)]
  exact mul_le_mul_of_nonneg_right (single_support r P A hr hP hA d (fun i x => K i x - m i)
    (fun i => centered_sum (fun u : (ZMod (r i))ˣ => K i u))) (by positivity)

/-- For pairs of masks at cutoff `R`, a finite set of denominators suffices
for every collection of local kernels obeying the stated bounds. Assume
the moduli are distinct primes greater than `w` and coprime to every element
of `P` and `A`. At each prime the empty pair has kernel one, the absolute unit
means sum to at most `exp (b i)` with `b i ≥ 0`, and the mean absolute deviations
sum to at most the reciprocal square root of the prime. The sum of absolute
discrepancies from unit means over the retained pairs is then at most
`exp (∑ i, b i)` times the sum of the geometric mean energies divided by the
square roots of these denominators, all in `(w, R²]`. -/
public theorem ratio_expansion (hr : Function.Injective r)
    (hP : ∀ p ∈ P, ∀ i, p.Coprime (r i)) (hA : ∀ q ∈ A, ∀ i, q.Coprime (r i))
    (R w : ℕ) (hw : ∀ i, w < r i) :
    ∃ D : Finset ℕ, (∀ f ∈ D, w < f ∧ f ≤ R ^ 2) ∧
      ∀ (K : ∀ i, Bool × Bool → ZMod (r i) → ℝ) (b : I → ℝ),
        let m := fun i a => 𝔼 u : (ZMod (r i))ˣ, K i a u
        (∀ i, 0 ≤ b i) → (∀ i x, K i (false, false) x = 1) →
        (∀ i, ∑ a, |m i a| ≤ exp (b i)) →
        (∀ i, ∑ a, 𝔼 u : (ZMod (r i))ˣ, |K i a u - m i a| ≤ 1 / √(r i)) →
        ∑ s ∈ pairedMasks r R, |∑ q ∈ A, ∑ p ∈ P,
            ((∏ i, K i (s i) ((q : ZMod (r i)) * (p : ZMod (r i))⁻¹)) - ∏ i, m i (s i))| ≤
          exp (∑ i, b i) * ∑ f ∈ D, (√(exactEnergy f A) * √(exactEnergy f P)) / √f := by
  refine ⟨(supports r R).image (fun d => ∏ i ∈ d, r i), ?_, ?_⟩
  · intro f hf
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hf
    obtain ⟨hd₀, hd₁⟩ := mem_filter.mp hd
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hd₀).1
    refine ⟨(hw i).trans_le ?_, hd₁⟩
    exact Nat.le_of_dvd (prod_pos fun j _ => (Fact.out : (r j).Prime).pos) (dvd_prod_of_mem r hi)
  · intro K b m hb h0 hm hdev
    let v := fun i a => 𝔼 u : (ZMod (r i))ˣ, |K i a u - m i a|
    have hv (i : I) (a : Bool × Bool) : 0 ≤ v i a := expect_nonneg fun _ _ => abs_nonneg _
    refine (sum_le_sum (fun s hs => one_mask r P A hr hP hA hs (fun i => K i (s i))
      (fun i hi x => by rw [hi, h0]))).trans ?_
    rw [sum_comm, sum_image (prime_prod_injective r hr).injOn, mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [← sum_mul, ← mul_div_assoc, mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Nat.cast_prod]
    exact mixed_mass r d (pairedMasks r R) m v b hv hb hm hdev

end

end MathlibExt.NumberTheory.GapCover
