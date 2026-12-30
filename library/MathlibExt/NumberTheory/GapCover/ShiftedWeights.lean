/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.MaskedGram
public import MathlibExt.NumberTheory.GapCover.RatioExpansion
import MathlibExt.NumberTheory.GapCover.BoxAverage
import Mathlib.Tactic

/-!
# Shifted weights in the two residue models

Over a full interval the roots are the negatives of the shifts times the
step. At a prime lying at a distinguished shift, rescaling by the inverse
step gives roots equal to differences of shifts. Precisely the distinguished
root is then missing from the units.
-/

open Finset Real
open scoped BigOperators

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} (r : I → ℕ)

/-- The exponential of the total load for active sets `U,V` and missing roots `B`. -/
@[expose] public def shiftMass (B : Finset (Fin k)) (U V : I → Finset (Fin k)) : ℝ :=
  exp (∑ i, shiftLoad (r i) B (U i) (V i))

/-- The total load weighted by the logarithm of the corresponding modulus. -/
@[expose] public def shiftCost (B : Finset (Fin k)) (U V : I → Finset (Fin k)) : ℝ :=
  ∑ i, shiftLoad (r i) B (U i) (V i) * log (r i)

/-- For `k > 0` and `R > 1`, the moduli are distinct in `[100 k,R]` and satisfy
`20 k²/r ≤ 1/√r` at each modulus `r`. The errors `100 (k/r)²` sum to at most `1/100`. The
shifts are distinct modulo each modulus. -/
public structure ShiftData (R : ℕ) (h : Fin k → ℕ) : Prop where
  pos : 0 < k
  cutoff : 1 < R
  inj : Function.Injective r
  upper : ∀ i, r i ≤ R
  large : ∀ i, 100 * (k : ℝ) ≤ r i
  decay : ∀ i, 20 * (k : ℝ) ^ 2 / r i ≤ 1 / √(r i)
  small : ∑ i, 100 * ((k : ℝ) / r i) ^ 2 ≤ 1 / 100
  distinct : ∀ i, Function.Injective (fun j => (h j : ZMod (r i)))

variable [∀ i, Fact (r i).Prime] (R : ℕ) (h : Fin k → ℕ)

/-- For prime moduli indexed by a finite type with decidable equality, sum the products
of active tests at `n` for the shifts `h j * p` over masks of product at most `R`. -/
@[expose] public def shiftRow (U : I → Finset (Fin k)) (p n : ℕ) : ℝ :=
  masked r R fun i => shiftTest (r i) (fun j => -(h j : ZMod (r i)) * p) (U i) n

private def kernel (a : ∀ i, Fin k → ZMod (r i)) (U V : I → Finset (Fin k))
    (i : I) (b : Bool × Bool) (x : ZMod (r i)) : ℝ :=
  pairFactor b (shiftTest (r i) (a i) (U i) x) (shiftTest (r i) (a i) (V i) x)

variable {r R h}

private lemma root_bounds (H : ShiftData r R h) {Ω : I → Type} [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] (v : ∀ i, Ω i → ZMod (r i)) (hv : ∀ i, Function.Injective (v i))
    (a : ∀ i, Fin k → ZMod (r i)) (ha : ∀ i, Function.Injective (a i))
    (B : Finset (Fin k)) (hB : ∀ i j, j ∈ B ↔ a i j ∉ Set.range (v i))
    (hn : ∀ i, (r i : ℝ) - 1 ≤ Fintype.card (Ω i))
    (hn' : ∀ i, (Fintype.card (Ω i) : ℝ) ≤ r i) (U V : I → Finset (Fin k)) :
    let K := kernel r a U V
    let w := fun i b => 𝔼 x, K i b (v i x)
    let b := fun i => shiftLoad (r i) B (U i) (V i) + 100 * ((k : ℝ) / r i) ^ 2
    shiftMass r B U V * (1 / 2 - 2 * shiftCost r B U V / log R) ≤
      (∑ s ∈ pairedMasks r R, ∏ i, w i (s i)) ∧
    exp (∑ i, b i) ≤ 2 * shiftMass r B U V ∧
    (∀ i, ∑ c, |w i c| ≤ exp (b i)) ∧ (∀ i, 0 ≤ b i) ∧
    (∀ i, ∑ c, 𝔼 x, |K i c (v i x) - w i c| ≤ 1 / √(r i)) := by
  intro K w b
  have hcard (S : Finset (Fin k)) : (S.card : ℝ) ≤ k := by
    exact_mod_cast (show S.card ≤ k by simpa using card_le_univ S)
  have hg (i : I) := pairFactor_bounds (by exact_mod_cast H.pos : 1 ≤ (k : ℝ)) (H.large i)
    (hn i) (hn' i) (hv i) (ha i) (hB i) (U i) (V i) (hcard _) (hcard _)
  have hm := masked_bounds r H.cutoff H.upper w (fun i => shiftLoad (r i) B (U i) (V i))
    _ (fun i => (hg i).1) (fun i => by positivity) H.small
    (fun i => by simp [w, K, kernel, pairFactor])
    (fun i => (hg i).2.1) (fun i => (hg i).2.2.1)
  exact ⟨hm.1, hm.2.1, hm.2.2, fun i => add_nonneg (hg i).1 (by positivity),
    fun i => (hg i).2.2.2.trans (H.decay i)⟩

omit [DecidableEq I] in
private lemma test_bound (H : ShiftData r R h) (i : I) (a : Fin k → ZMod (r i))
    (S : Finset (Fin k)) (x : ZMod (r i)) :
    |shiftTest (r i) a S x| ≤ (r i : ℝ) := by
  have hk : (S.card : ℝ) ≤ k := by exact_mod_cast (show S.card ≤ k by simpa using card_le_univ S)
  exact (abs_shiftTest_le (by exact_mod_cast (Fact.out : (r i).Prime).one_le) a S x).trans
    (hk.trans (by linarith [H.large i, Nat.cast_nonneg (α := ℝ) k]))

/-- For distinct prime moduli and shifts satisfying `ShiftData`, each row
has absolute value at most `R²` for every active family, step and input. -/
public theorem abs_shiftRow_le (H : ShiftData r R h) (U : I → Finset (Fin k)) (p n : ℕ) :
    |shiftRow r R h U p n| ≤ (R : ℝ) ^ 2 :=
  abs_masked_le r H.inj R _ (fun i => test_bound H i _ _ _)

/-- For prime moduli and shifts satisfying `ShiftData`, if the step `p` and
positive modulus `W` are coprime to each prime, the sum of two rows multiplied
pointwise over inputs in `[1,y]` coprime to `W` is at most twice the unconditioned
mass times `y φ(W)/W`, plus `2 W R⁸`. -/
public theorem sum_shiftRow_mul_le (H : ShiftData r R h) (U V : I → Finset (Fin k))
    (W : ℕ) [NeZero W] (hW : ∀ i, W.Coprime (r i)) (p y : ℕ)
    (hp : ∀ i, p.Coprime (r i)) :
    (∑ j ∈ range y, (if (j + 1).Coprime W then 1 else 0) *
      (shiftRow r R h U p (j + 1) * shiftRow r R h V p (j + 1))) ≤
      y * ((W.totient : ℝ) / W * (2 * shiftMass r ∅ U V)) + 2 * W * (R : ℝ) ^ 8 := by
  let a := fun i j => -(h j : ZMod (r i)) * p
  have ha (i : I) : Function.Injective (a i) := fun _ _ hij =>
    H.distinct i (neg_injective (mul_right_cancel₀ ((ZMod.isUnit_iff_coprime _ _).mpr
      (hp i)).ne_zero hij))
  let K := kernel r a U V
  have hm := root_bounds H (fun _ => id) (fun _ => Function.injective_id) a ha ∅
    (by simp) (by intro i; rw [ZMod.card]; linarith) (by simp [ZMod.card]) U V
  have hK (i : I) (c : Bool × Bool) (x : ZMod (r i)) : |K i c x| ≤ (r i : ℝ) ^ 2 := by
    have hi : 1 ≤ (r i : ℝ) := by exact_mod_cast (Fact.out : (r i).Prime).one_le
    have hU := test_bound H i (a i) (U i) x
    have hV := test_bound H i (a i) (V i) x
    simp only [K, kernel, pairFactor, abs_mul, sq]
    apply mul_le_mul
    · split <;> simp [hU, hi]
    · split <;> simp [hV, hi]
    · exact abs_nonneg _
    · positivity
  have havg := (le_abs_self _).trans (box_average W r H.inj hW R y K hK
    (by simp [K, kernel, pairFactor]))
  simp only [shiftRow, masked_mul]
  refine (sub_le_iff_le_add'.mp havg).trans (add_le_add ?_ le_rfl)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ hm.2.1
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs ..).trans ?_)
  simp only [abs_prod]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans ?_
  rw [← Fintype.prod_sum (fun i c => |𝔼 x, K i c x|), exp_sum]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hm.2.2.1 i

private lemma rescale {p q a b n : ℕ} {r : ℕ} [Fact r.Prime] (hp : p.Coprime r)
    (hn : n + a * p = q) :
    ((n : ZMod r) = -(b : ZMod r) * p) ↔
      (q : ZMod r) * (p : ZMod r)⁻¹ = (a : ZMod r) - b := by
  have hp' := ((ZMod.isUnit_iff_coprime _ _).mpr hp).ne_zero
  rw [← hn, Nat.cast_add, Nat.cast_mul, ← div_eq_mul_inv, div_eq_iff hp']
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    linear_combination h

omit [Fintype I] [DecidableEq I] in
private lemma rescale_test (i : I) {p q : ℕ} (j : Fin k) (U : Finset (Fin k))
    (hp : p.Coprime (r i)) (hq : h j * p ≤ q) :
    shiftTest (r i) (fun b => -(h b : ZMod (r i)) * p) U (q - h j * p : ℕ) =
      shiftTest (r i) (fun b => (h j : ZMod (r i)) - h b) U
        ((q : ZMod (r i)) * (p : ZMod (r i))⁻¹) := by
  unfold shiftTest
  apply sum_congr rfl
  intro b _
  simp only [rescale hp (Nat.sub_add_cancel hq)]

omit [DecidableEq I] in
private lemma missed_unit (H : ShiftData r R h) (i : I) (j l : Fin k) :
    l ∈ ({j} : Finset (Fin k)) ↔
      (h j : ZMod (r i)) - h l ∉ Set.range (fun x : (ZMod (r i))ˣ => (x : ZMod (r i))) := by
  change l ∈ ({j} : Finset (Fin k)) ↔ ¬ IsUnit ((h j : ZMod (r i)) - h l)
  rw [isUnit_iff_ne_zero, not_not, sub_eq_zero, mem_singleton]
  exact ⟨fun e => by rw [e], fun e => (H.distinct i e).symm⟩

private lemma transfer_lower {S P A : Type*} (s : Finset S) (p : Finset P) (a : Finset A)
    (f : S → A → P → ℝ) (m : S → ℝ) {B M : ℝ}
    (hm : M ≤ ∑ i ∈ s, m i)
    (he : ∑ i ∈ s, |∑ x ∈ a, ∑ y ∈ p, (f i x y - m i)| ≤ B) :
    (a.card : ℝ) * p.card * M - B ≤ ∑ x ∈ a, ∑ y ∈ p, ∑ i ∈ s, f i x y := by
  have h := (neg_le_abs _).trans ((abs_sum_le_sum_abs ..).trans he)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h
  simp only [sum_comm (s := p) (t := s), sum_comm (s := a) (t := s)]
  linarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (a.card : ℝ) * p.card)]

/-- Suppose the prime moduli are greater than `w` and satisfy `ShiftData`.
Assume the sets `A,P` contain only numbers coprime to all these primes, and
`q ≥ h j * p` for every `q ∈ A, p ∈ P`. Suppose the sum of
`√(exactEnergy f A) √(exactEnergy f P) / √f` over any subset of `(w,R²]` is at most `E ≥ 0`.
Then the sum over `A × P` of the product of rows `U,V` at step `p` and input `q - h j * p`
is at least `shiftMass r {j} U V * (|A| |P| (1/2 - 2 shiftCost r {j} U V / log R) - 2 E)`. -/
public theorem le_sum_shiftRow_mul (H : ShiftData r R h) (U V : I → Finset (Fin k))
    (P A : Finset ℕ) (j : Fin k)
    (hP : ∀ p ∈ P, ∀ i, p.Coprime (r i)) (hA : ∀ q ∈ A, ∀ i, q.Coprime (r i))
    (hq : ∀ q ∈ A, ∀ p ∈ P, h j * p ≤ q)
    (w : ℕ) (hw : ∀ i, w < r i) (E : ℝ) (hE : 0 ≤ E)
    (hD : ∀ D : Finset ℕ, (∀ f ∈ D, w < f ∧ f ≤ R ^ 2) →
      ∑ f ∈ D, (√(exactEnergy f A) * √(exactEnergy f P)) / √f ≤ E) :
    shiftMass r {j} U V * (A.card * (P.card : ℝ) *
      (1 / 2 - 2 * shiftCost r {j} U V / log R) - 2 * E) ≤
      ∑ q ∈ A, ∑ p ∈ P,
        shiftRow r R h U p (q - h j * p) * shiftRow r R h V p (q - h j * p) := by
  let a := fun i l => (h j : ZMod (r i)) - h l
  have ha (i : I) : Function.Injective (a i) :=
    fun _ _ e => H.distinct i (sub_right_injective e)
  let K := kernel r a U V
  let b := fun i => shiftLoad (r i) {j} (U i) (V i) + 100 * ((k : ℝ) / r i) ^ 2
  have hn (i : I) : (r i : ℝ) - 1 ≤ Fintype.card (ZMod (r i))ˣ := by
    rw [Fintype.card_units, ZMod.card, Nat.cast_sub (Fact.out : (r i).Prime).one_le, Nat.cast_one]
  have hn' (i : I) : (Fintype.card (ZMod (r i))ˣ : ℝ) ≤ r i := by
    rw [Fintype.card_units, ZMod.card]
    exact_mod_cast Nat.sub_le _ _
  have hm := root_bounds H (fun i x => ((x : (ZMod (r i))ˣ) : ZMod (r i)))
    (fun _ => Units.val_injective) a ha {j} (fun i l => missed_unit H i j l) hn hn' U V
  obtain ⟨D, hDw, he⟩ := ratio_expansion r P A H.inj hP hA R w hw
  have hd := he K b hm.2.2.2.1 (by simp [K, kernel, pairFactor]) hm.2.2.1 hm.2.2.2.2
  have he' := hd.trans (mul_le_mul_of_nonneg_left (hD D hDw) (exp_pos _).le)
  have ht := transfer_lower (pairedMasks r R) P A
    (fun s q p => ∏ i, K i (s i) ((q : ZMod (r i)) * (p : ZMod (r i))⁻¹))
    _ hm.1 (he'.trans (mul_le_mul_of_nonneg_right hm.2.1 hE))
  refine le_trans (le_of_eq (by ring)) (ht.trans_eq ?_)
  refine sum_congr rfl fun q hq' => sum_congr rfl fun p hp => ?_
  simp only [shiftRow, masked_mul]
  refine sum_congr rfl fun s _ => prod_congr rfl fun i _ => ?_
  simp only [K, kernel, a, rescale_test i j _ (hP p hp i) (hq q hq' p hp)]

end

end MathlibExt.NumberTheory.GapCover
