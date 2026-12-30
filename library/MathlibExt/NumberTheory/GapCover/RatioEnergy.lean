/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RamanujanSum.Identities
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Exact denominators in residue ratio sums

The squared norms of the additive sums at reduced frequencies can be computed in
prime coordinates by multiplicativity of Ramanujan sums. At a prime, removing the
zero frequency subtracts a constant, which disappears against a centered kernel.
-/

open Finset MetaMathlibExt
open scoped ComplexConjugate

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

/-- For a positive modulus `f`, sum the squared norms of the exponential sums over
`A` at all reduced frequencies of denominator `f`. The value at modulus zero is zero. -/
@[expose] public def exactEnergy (f : ℕ) (A : Finset ℕ) : ℝ :=
  if hf : f = 0 then 0 else
    letI : NeZero f := ⟨hf⟩
    ∑ a : (ZMod f)ˣ, ‖∑ n ∈ A, ZMod.stdAddChar ((a : ZMod f) * (n : ZMod f))‖ ^ 2

private def phase {f : ℕ} [NeZero f] (a : (ZMod f)ˣ) (n : ℕ) : ℂ :=
  ZMod.stdAddChar ((a : ZMod f) * (n : ZMod f))

private lemma phase_pair {f : ℕ} [NeZero f] (m n : ℕ) :
    ∑ a : (ZMod f)ˣ, phase a m * conj (phase a n) = ramanujanSum f (m - (n : ℤ)) := by
  simp only [phase, ramanujanSum, Int.cast_sub, Int.cast_natCast, mul_sub]
  simp only [sub_eq_add_neg,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

private lemma energy_of_pair {f : ℕ} [NeZero f] {ι : Type} [Fintype ι] (A : Finset ℕ)
    (χ : ι → ℕ → ℂ)
    (h : ∀ m n : ℕ, ∑ i, χ i m * conj (χ i n) = ramanujanSum f (m - (n : ℤ))) :
    (∑ i, ‖∑ n ∈ A, χ i n‖ ^ 2) = exactEnergy f A := by
  have expand {α : Type} [Fintype α] (g : α → ℕ → ℂ)
      (hg : ∀ m n : ℕ, ∑ i, g i m * conj (g i n) = ramanujanSum f (m - (n : ℤ))) :
      ((∑ i, ‖∑ n ∈ A, g i n‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ A, ∑ n ∈ A, ramanujanSum f (m - (n : ℤ)) := by
    simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      map_sum, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_comm]
    simp_rw [hg]
  rw [exactEnergy, dite_eq_right (NeZero.ne f)]
  exact Complex.ofReal_injective ((expand χ h).trans (expand phase (phase_pair (f := f))).symm)

private lemma reduced_sum {r : ℕ} [Fact r.Prime] (x : ZMod r) :
    ∑ a : (ZMod r)ˣ, ZMod.stdAddChar ((a : ZMod r) * x) =
      (if x = 0 then (r : ℂ) else 0) - 1 := by
  have h := AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar r)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0, ZMod.card, zero_mul, AddChar.map_zero_eq_one,
    Nat.cast_ite, Nat.cast_zero, add_comm] at h
  rw [eq_sub_iff_add_eq]
  exact (congrArg (· + (1 : ℂ)) (Fintype.sum_equiv unitsEquivNeZero _ _ (fun _ => rfl))).trans h

/-- If a prime `r` is coprime to a positive modulus `f` and no element of `A` is
divisible by `r`, adjoining `r` to `f` retains at least `1 / (r - 1)` of the energy. -/
public theorem exactEnergy_amplify {f r : ℕ} [NeZero f] (hr : r.Prime)
    (hc : f.Coprime r) (A : Finset ℕ) (hA : ∀ n ∈ A, ¬r ∣ n) :
    exactEnergy f A / (r - 1 : ℝ) ≤ exactEnergy (f * r) A := by
  let : Fact r.Prime := ⟨hr⟩
  let χ (a : (ZMod f)ˣ × (ZMod r)ˣ) (n : ℕ) := phase a.1 n * phase a.2 n
  have pair (m n : ℕ) : ∑ i, χ i m * conj (χ i n) = ramanujanSum (f * r) (m - (n : ℤ)) := by
    rw [ramanujanSum_coprime_mul hc, ← phase_pair, ← phase_pair, sum_mul_sum,
      Fintype.sum_prod_type]
    simp only [χ, map_mul, mul_mul_mul_comm (phase _ m) (phase _ m)]
  rw [div_le_iff₀ (sub_pos.mpr (by exact_mod_cast hr.one_lt : (1 : ℝ) < r)),
    ← energy_of_pair A χ pair, Fintype.sum_prod_type, mul_comm,
    ← energy_of_pair A phase (phase_pair (f := f)), mul_sum]
  refine sum_le_sum fun a _ => ?_
  let S (b : (ZMod r)ˣ) := ∑ n ∈ A, χ (a, b) n
  have missing : ∑ b, S b = -(∑ n ∈ A, phase a n) := by
    unfold S χ
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun n hn => ?_
    simp only [← mul_sum, phase, reduced_sum, ZMod.natCast_eq_zero_iff, hA n hn,
      ite_false, zero_sub, mul_neg, mul_one]
  have cs := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ S) 2).trans
    sq_sum_le_card_mul_sum_sq
  rw [missing, norm_neg, card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hr,
    Nat.cast_sub hr.one_le, Nat.cast_one] at cs
  exact cs

private lemma local_projection {r : ℕ} [hr : Fact r.Prime] (K : ZMod r → ℝ)
    (hK : ∑ u : (ZMod r)ˣ, K u = 0) {p q : ℕ} (hp : p.Coprime r) (hq : q.Coprime r) :
    (K ((q : ZMod r) * (p : ZMod r)⁻¹) : ℂ) =
      ∑ u : (ZMod r)ˣ, ((K u / (r : ℝ) : ℝ) : ℂ) *
        ∑ a : (ZMod r)ˣ, phase a q * conj (phase (a * u) p) := by
  let v := ZMod.unitOfCoprime q hq * (ZMod.unitOfCoprime p hp)⁻¹
  have hv : (v : ZMod r) = (q : ZMod r) * (p : ZMod r)⁻¹ := by
    simp only [v, Units.val_mul, ← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime]
  have delta (u : (ZMod r)ˣ) :
      ∑ a : (ZMod r)ˣ, phase a q * conj (phase (a * u) p) =
        (if u = v then (r : ℂ) else 0) - 1 := by
    have hu : (q : ZMod r) - u.val * (p : ZMod r) = 0 ↔ u = v := by
      rw [sub_eq_zero, Units.ext_iff, hv, ← div_eq_mul_inv, eq_div_iff
        ((ZMod.isUnit_iff_coprime p r).mpr hp).ne_zero, eq_comm]
    simp only [phase, Units.val_mul, mul_assoc, ← AddChar.map_neg_eq_conj,
      ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub, reduced_sum, hu]
  simp_rw [delta, mul_sub, mul_one, mul_ite, mul_zero]
  rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ v), ← Complex.ofReal_sum, ← sum_div,
    hK, zero_div, Complex.ofReal_zero, sub_zero, Complex.ofReal_div, Complex.ofReal_natCast,
    div_mul_cancel₀ _ (by exact_mod_cast hr.out.ne_zero : (r : ℂ) ≠ 0), hv]

section Product

variable {ι : Type} (r : ι → ℕ) [∀ i, Fact (r i).Prime]

private lemma ramanujan_product (hr : Function.Injective r) (t : ℤ)
    (s : Finset ι) :
    letI : NeZero (∏ i ∈ s, r i) :=
      ⟨prod_ne_zero_iff.mpr fun i _ => (Fact.out : (r i).Prime).ne_zero⟩
    ramanujanSum (∏ i ∈ s, r i) t = ∏ i ∈ s, ramanujanSum (r i) t := by
  classical
  have prime (i : ι) : (r i).Prime := Fact.out
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have : NeZero (∏ j ∈ s, r j) :=
      ⟨prod_ne_zero_iff.mpr fun j _ => (prime j).ne_zero⟩
    have h : (r i).Coprime (∏ j ∈ s, r j) := by
      refine Nat.coprime_prod_right_iff.mpr fun j hj => ?_
      exact (Nat.coprime_primes (prime i) (prime j)).mpr
        (fun e => hi ((hr e).symm ▸ hj))
    simp only [prod_insert hi, ramanujanSum_coprime_mul h, ih]

variable [Fintype ι]

private def productPhase (a : ∀ i, (ZMod (r i))ˣ) (n : ℕ) : ℂ :=
  ∏ i, phase (a i) n

private lemma product_energy [DecidableEq ι] (hr : Function.Injective r) (A : Finset ℕ) :
    ∑ a, ‖∑ n ∈ A, productPhase r a n‖ ^ 2 = exactEnergy (∏ i, r i) A := by
  have : NeZero (∏ i, r i) :=
    ⟨prod_ne_zero_iff.mpr fun i _ => (Fact.out : (r i).Prime).ne_zero⟩
  apply energy_of_pair
  intro m n
  rw [ramanujan_product r hr]
  simp only [productPhase, map_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (a : (ZMod (r i))ˣ) => phase a m * conj (phase a n))]
  simp_rw [phase_pair]

private lemma product_projection [DecidableEq ι] (K : ∀ i, ZMod (r i) → ℝ)
    (hK : ∀ i, ∑ u : (ZMod (r i))ˣ, K i u = 0)
    {p q : ℕ} (hp : ∀ i, p.Coprime (r i)) (hq : ∀ i, q.Coprime (r i)) :
    ((∏ i, K i ((q : ZMod (r i)) * (p : ZMod (r i))⁻¹) : ℝ) : ℂ) =
      ∑ u : ∀ i, (ZMod (r i))ˣ, ((∏ i, K i (u i) / (r i : ℝ) : ℝ) : ℂ) *
        ∑ a, productPhase r a q * conj (productPhase r (a * u) p) := by
  rw [Complex.ofReal_prod]
  simp_rw [fun i => local_projection (K i) (hK i) (hp i) (hq i)]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [prod_mul_distrib, Complex.ofReal_prod, Fintype.prod_sum]
  simp only [productPhase, Pi.mul_apply, map_prod, prod_mul_distrib]

/-- Let `r` be a finite family of distinct primes and let `P` and `A` consist of
naturals coprime to every prime in the family. If each real kernel sums to zero
on the units at its prime, the absolute sum of their product on the ratios `q/p`
is bounded by the product of their unit ℓ¹ norms divided by the respective primes,
times the geometric mean of the two energies at the product modulus. -/
public theorem abs_sum_ratio_le (hr : Function.Injective r) (P A : Finset ℕ)
    (hP : ∀ p ∈ P, ∀ i, p.Coprime (r i)) (hA : ∀ q ∈ A, ∀ i, q.Coprime (r i))
    (K : ∀ i, ZMod (r i) → ℝ) (hK : ∀ i, ∑ u : (ZMod (r i))ˣ, K i u = 0) :
    |∑ q ∈ A, ∑ p ∈ P, ∏ i, K i ((q : ZMod (r i)) * (p : ZMod (r i))⁻¹)| ≤
      (∏ i, (∑ u : (ZMod (r i))ˣ, |K i u|) / (r i : ℝ)) *
        (Real.sqrt (exactEnergy (∏ i, r i) A) * Real.sqrt (exactEnergy (∏ i, r i) P)) := by
  classical
  let S (X : Finset ℕ) (a : ∀ i, (ZMod (r i))ˣ) := ∑ n ∈ X, productPhase r a n
  let W (u : ∀ i, (ZMod (r i))ˣ) := ∏ i, K i (u i) / (r i : ℝ)
  have expand :
      ((∑ q ∈ A, ∑ p ∈ P, ∏ i, K i ((q : ZMod (r i)) * (p : ZMod (r i))⁻¹) : ℝ) : ℂ) =
        ∑ u, (W u : ℂ) * ∑ a, S A a * conj (S P (a * u)) := by
    simp only [Complex.ofReal_sum, S, map_sum, sum_mul_sum]
    simp only [mul_sum,
      sum_comm (s := univ) (t := A), sum_comm (s := univ) (t := P)]
    refine sum_congr rfl fun q hq => sum_congr rfl fun p hp => ?_
    simpa only [W, mul_sum] using product_projection r K hK (hP p hp) (hA q hq)
  have mass : (∏ i, (∑ u : (ZMod (r i))ˣ, |K i u|) / (r i : ℝ)) = ∑ u, |W u| := by
    simp_rw [W, sum_div, abs_prod, abs_div, Nat.abs_cast]
    rw [Fintype.prod_sum]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, expand, mass, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg _)
  simp only [norm_mul, RCLike.norm_conj]
  have perm : ∑ a, ‖S P (a * u)‖ ^ 2 = exactEnergy (∏ i, r i) P :=
    (Equiv.sum_comp (Equiv.mulRight u) (fun a => ‖S P a‖ ^ 2)).trans (product_energy r hr P)
  rw [← perm, ← product_energy r hr A]
  exact Real.sum_mul_le_sqrt_mul_sqrt univ (fun a => ‖S A a‖) (fun a => ‖S P (a * u)‖)

end Product

end

end MathlibExt.NumberTheory.GapCover
