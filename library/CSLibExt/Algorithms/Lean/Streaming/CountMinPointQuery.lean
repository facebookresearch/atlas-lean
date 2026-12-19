/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.CountMin
public import CSLibExt.Algorithms.Lean.DataStructures.UniversalHashing
public import MathlibExt.Complexity.AffineHash
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.Bertrand

/-!
# Count-Min sketches with independent hash rows

A seed selects one hash from a finite family. Independent uniform row seeds are sampled by
choosing one function from the row indices to the seed space uniformly. Frequencies are natural
weights, so a strict upper-tail event also has the right meaning when all off-query mass is zero.

Source: A. Chakrabarti, *Data Stream Algorithms*, July 2025, Algorithm 9 and §5.4.1.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CountMin

/-- The frequency vector after a stream of weighted insertions. A zero insertion is a no-op. -/
def weightedFreq {X : Type*} [DecidableEq X] (stream : List (X × ℕ)) (x : X) : ℕ :=
  (stream.map fun u => if u.1 = x then u.2 else 0).sum

/-- Query the existing Count-Min table with one seed per row, from a fixed tuple of seeds that
may repeat a seed. Outside the queried row range the extension uses row zero; the deterministic
estimator never visits those indices. -/
def seededEstimate {S X : Type*} [Fintype X] [DecidableEq X] {k t : ℕ} (ht : 0 < t)
    (h : S → X → Fin k) (seeds : Fin t → S) (f : X → ℕ) (x : X) : ℕ :=
  estimate f (fun j y => h (seeds (if hj : j < t then ⟨j, hj⟩ else ⟨0, ht⟩)) y) t ht x

/-- The seeded point query never underestimates, for every choice of the hashes. -/
theorem le_seededEstimate {S X : Type*} [Fintype X] [DecidableEq X] {k t : ℕ} (ht : 0 < t)
    (h : S → X → Fin k) (seeds : Fin t → S) (f : X → ℕ) (x : X) :
    f x ≤ seededEstimate ht h seeds f x := freq_le_estimate ..

private def noise {S X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (h : S → X → Fin k) (f : X → ℕ) (x : X) (s : S) : ℕ :=
  ∑ y ∈ Finset.univ.erase x, if h s y = h s x then f y else 0

private theorem counter_eq_freq_add_noise {S X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (h : S → X → Fin k) (f : X → ℕ) (x : X) (s : S) :
    counter f (fun y => (h s y).val) (h s x).val = f x + noise h f x s := by
  classical
  unfold counter noise
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  simp [Fin.val_inj]
/-- For a hash family `h` with the collision condition (for every two distinct keys, at most a
`1/k` fraction of the seeds make them collide), summing the collision excess over all one-row
seeds costs at most the off-query mass times the number of seeds divided by the width `k`. This
counts only colliding *other* keys.

Source version: Chakrabarti, Algorithm 9 and §5.4.1, uses a pairwise-independent family and
positive update weights and gets equality for the one-row mean; this result needs only the
collision condition, allows zero weights and gives an upper bound. -/
theorem total_collision_le {S X : Type*} [Fintype S] [Fintype X] [DecidableEq X] {k : ℕ}
    (h : S → X → Fin k) (hu : UniversalHashing.IsUniversalOn Finset.univ h) (f : X → ℕ) (x : X) :
    k * ∑ s, (counter f (fun y => (h s y).val) (h s x).val - f x) ≤
      Fintype.card S * ∑ y ∈ Finset.univ.erase x, f y := by
  classical
  simp only [counter_eq_freq_add_noise, Nat.add_sub_cancel_left, noise]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have he := hu.2.2 y x (Finset.ne_of_mem_erase hy)
  rw [Nat.mul_comm, Finset.card_univ] at he
  rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ he

private noncomputable def badRows {S X : Type*} [Fintype S] [Fintype X] [DecidableEq X]
    {k : ℕ} (h : S → X → Fin k) (f : X → ℕ) (x : X) (ε : ℝ) : Finset S :=
  Finset.univ.filter fun s => ε * (∑ y ∈ Finset.univ.erase x, f y : ℕ) < (noise h f x s : ℝ)

private theorem badRows_bound {S X : Type*} [Fintype S] [Fintype X] [DecidableEq X] {k : ℕ}
    (h : S → X → Fin k) (hu : UniversalHashing.IsUniversalOn Finset.univ h)
    (f : X → ℕ) (x : X) (ε : ℝ)
    (hw : 2 ≤ (k : ℝ) * ε) (hk : 0 < k) :
    2 * (badRows h f x ε).card ≤ Fintype.card S := by
  classical
  let B := badRows h f x ε
  let tail := ∑ y ∈ Finset.univ.erase x, f y
  change 2 * B.card ≤ _
  by_cases hb : B.Nonempty
  · have hlt : (B.card : ℝ) * (ε * tail) < (∑ s ∈ B, noise h f x s : ℕ) := by
      push_cast
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty hb fun s hs => (Finset.mem_filter.mp hs).2
    have htotal := total_collision_le h hu f x
    simp only [counter_eq_freq_add_noise, Nat.add_sub_cancel_left] at htotal
    have hsub : ∑ s ∈ B, noise h f x s ≤ ∑ s, noise h f x s :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hbound : (k : ℝ) * (∑ s ∈ B, noise h f x s : ℕ) ≤ (Fintype.card S : ℝ) * tail := by
      exact_mod_cast (Nat.mul_le_mul_left k hsub).trans htotal
    have hstrict := (mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr hk)).trans_le hbound
    have hw' := mul_le_mul_of_nonneg_right hw (show (0 : ℝ) ≤ B.card * (tail : ℝ) by positivity)
    by_contra! hn
    have hlarge : (Fintype.card S : ℝ) * tail ≤ (2 * (B.card : ℝ)) * tail := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) (Nat.cast_nonneg _)
    nlinarith only [hstrict, hw', hlarge]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hb]

/-- For a hash family `h` with the collision condition (for every two distinct keys, at most a
`1/k` fraction of the seeds make them collide) and a uniform, independent choice of the `t` row
seeds, the event of a strict point overestimate by more than `ε` times the off-query mass has
probability at most `2⁻ᵗ` once `k * ε ≥ 2`. The cardinality ratio is the uniform probability on
the row choices.

Source version: Chakrabarti, Algorithm 9 and §5.4.1, uses independent rows from a
pairwise-independent family and positive update weights; this result needs only the collision
condition and allows zero weights. -/
theorem pointQuery_tail {S X : Type*} [Fintype S] [Nonempty S] [Fintype X] [DecidableEq X]
    {k t : ℕ} (ht : 0 < t) (hk : 0 < k) (h : S → X → Fin k)
    (hu : UniversalHashing.IsUniversalOn Finset.univ h) (f : X → ℕ) (x : X) (ε : ℝ)
    (hw : 2 ≤ (k : ℝ) * ε) :
    ((Finset.univ.filter fun seeds : Fin t → S =>
      (f x : ℝ) + ε * (∑ y ∈ Finset.univ.erase x, f y : ℕ) <
        (seededEstimate ht h seeds f x : ℝ)).card : ℝ) / (Fintype.card S : ℝ) ^ t ≤
      1 / (2 : ℝ) ^ t := by
  classical
  let B := badRows h f x ε
  let bad := Finset.univ.filter fun seeds : Fin t → S =>
    (f x : ℝ) + ε * (∑ y ∈ Finset.univ.erase x, f y : ℕ) <
      (seededEstimate ht h seeds f x : ℝ)
  have hs : bad ⊆ Fintype.piFinset (fun _ : Fin t => B) := by
    intro v hv
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have he := estimate_le_counter f
      (fun j y => (h (v (if hj : j < t then ⟨j, hj⟩ else ⟨0, ht⟩)) y).val) t ht x i.val
      (by omega)
    change seededEstimate ht h v f x ≤ _ at he
    simp only [dite_eq_left i.isLt, Fin.eta, counter_eq_freq_add_noise] at he
    have hvr := (Finset.mem_filter.mp hv).2
    have he' : (seededEstimate ht h v f x : ℝ) ≤ f x + (noise h f x (v i) : ℝ) := by
      exact_mod_cast he
    linarith
  have hc : bad.card ≤ B.card ^ t :=
    (Finset.card_le_card hs).trans_eq (Fintype.card_piFinset_const _ _)
  have hb := Nat.pow_le_pow_left (badRows_bound h hu f x ε hw hk) t
  have hn : bad.card * 2 ^ t ≤ Fintype.card S ^ t := by
    calc bad.card * 2 ^ t ≤ B.card ^ t * 2 ^ t := Nat.mul_le_mul_right _ hc
         _ = (2 * B.card) ^ t := by rw [mul_pow, Nat.mul_comm]
         _ ≤ _ := hb
  change (bad.card : ℝ) / _ ≤ _
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hn

/-- The point query with width `⌈2/ε⌉` and depth `⌈log₂(1/δ)⌉`, for `ε > 0`, `0 < δ < 1` and a
hash family with the collision condition (for every two distinct keys, at most a `1/k` fraction
of the seeds make them collide): for a fixed stream of cash-register updates and a fixed query
`x`, the estimate never undercounts `f(x)`, and it exceeds `f(x)` by more than `ε` times the
off-query mass with probability at most `δ` over a uniform, independent choice of the row seeds.

Source version: Chakrabarti, Algorithm 9 and §5.4.1, uses independent rows from a
pairwise-independent family and positive update weights; this result needs only the collision
condition and allows zero weights. -/
theorem cashRegister_pointQuery {S X : Type*} [Fintype S] [Nonempty S] [Fintype X] [DecidableEq X]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1)
    (h : S → X → Fin ⌈2 / ε⌉₊) (hu : UniversalHashing.IsUniversalOn Finset.univ h)
    (stream : List (X × ℕ)) (x : X) :
    let t := ⌈Real.logb 2 (1 / δ)⌉₊
    let f := weightedFreq stream
    ∃ ht : 0 < t, (∀ seeds, f x ≤ seededEstimate ht h seeds f x) ∧
      ((Finset.univ.filter fun seeds : Fin t → S =>
        (f x : ℝ) + ε * (∑ y ∈ Finset.univ.erase x, f y : ℕ) <
          (seededEstimate ht h seeds f x : ℝ)).card : ℝ) / (Fintype.card S : ℝ) ^ t ≤ δ := by
  dsimp only
  have hx : 1 < 1 / δ := (lt_div_iff₀ hδ).mpr (by simpa using hδ')
  have ht : 0 < ⌈Real.logb 2 (1 / δ)⌉₊ := by
    apply Nat.lt_ceil.mpr
    simpa using Real.logb_pos (by norm_num : (1 : ℝ) < 2) hx
  have hk : 0 < ⌈2 / ε⌉₊ := Nat.lt_ceil.mpr (by simpa using div_pos (by norm_num : (0 : ℝ) < 2) hε)
  have hw := (div_le_iff₀ hε).mp (Nat.le_ceil (2 / ε))
  refine ⟨ht, fun v => le_seededEstimate ht h v _ x, (pointQuery_tail ht hk h hu _ x ε hw).trans ?_⟩
  have hp := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (one_div_pos.mpr hδ)).mp (Nat.le_ceil (Real.logb 2 (1 / δ)))
  rw [Real.rpow_natCast] at hp
  rw [div_le_iff₀ (by positivity)]
  simpa only [mul_comm] using (div_le_iff₀ hδ).mp hp

/-- Appending a weighted insertion increments exactly its bucket, so the mathematical row
counter can be maintained without retaining the input stream. -/
theorem counter_append_update {X : Type*} [Fintype X] [DecidableEq X] (stream : List (X × ℕ))
    (h : X → ℕ) (b : ℕ) (x : X) (c : ℕ) :
    counter (weightedFreq (stream ++ [(x, c)])) h b =
      counter (weightedFreq stream) h b + (if h x = b then c else 0) := by
  classical
  have he (y : X) : (if h y = b then weightedFreq (stream ++ [(x, c)]) y else 0) =
      (if h y = b then weightedFreq stream y else 0) +
        (if y = x then (if h x = b then c else 0) else 0) := by
    by_cases hy : y = x
    · subst y
      by_cases hh : h x = b <;> simp [weightedFreq, hh]
    · by_cases hh : h y = b <;> simp [weightedFreq, hh, hy, Ne.symm hy]
  simp only [counter, he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- For a final frequency vector of total weight at most `m`, each bucket counter lies in
`0, …, m`. This holds at each prefix of an insertion-only stream. -/
theorem counter_le_total {X : Type*} [Fintype X] [DecidableEq X] (f : X → ℕ) (h : X → ℕ)
    (b : ℕ) : counter f h b ≤ ∑ y, f y := by
  apply Finset.sum_le_sum
  intro y _
  split <;> omega

/-- Bits for `t` row seeds and `t*k` counters of values `0, …, m`, using fixed-width fields.
The seed is charged for every row, not treated as free randomness. -/
def tableBits (seedCount k t m : ℕ) : ℕ := t * Nat.clog 2 seedCount + (t * k) * Nat.clog 2 (m + 1)

/-- Every configuration of the retained seeds and bounded counter array fits in the stated
bit budget; this is a cardinality bound on the actual storage fields. -/
theorem sketchState_fits (S : Type*) [Fintype S] (k t m : ℕ) :
    Fintype.card ((Fin t → S) × (Fin t → Fin k → Fin (m + 1))) ≤
      2 ^ tableBits (Fintype.card S) k t m := by
  classical
  simp only [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin, tableBits, pow_add]
  have hs := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card S)) t
  have hc := Nat.pow_le_pow_left (Nat.pow_le_pow_left
    (Nat.le_pow_clog (by decide : 1 < 2) (m + 1)) k) t
  convert Nat.mul_le_mul hs hc using 1
  simp [← pow_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- For positive `n` and `k`, there are a prime `p` and a family of hashes `Fin n → Fin k` indexed
by `UniversalHashing.ModPrimeIndex p` with the collision condition, whose number of seeds has
bit width at most twice that of `2*n`. Together with `sketchState_fits` this charges at most twice
the bit width of `2*n` per hash row, in addition to the counters. -/
theorem exists_small_universal_family (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (h : UniversalHashing.ModPrimeIndex p → Fin n → Fin k),
      ∃ _ : NeZero p, UniversalHashing.IsUniversalOn Finset.univ h ∧
        Nat.clog 2 (Fintype.card (UniversalHashing.ModPrimeIndex p)) ≤ 2 * Nat.clog 2 (2 * n) := by
  obtain ⟨p, hp, hnp, hpn⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let e (x : Fin n) : ZMod p := x.val
  have hi : Function.Injective e := by
    intro x y he
    have hv := congrArg ZMod.val he
    exact Fin.ext (by simpa [e, ZMod.val_natCast_of_lt (x.isLt.trans hnp),
      ZMod.val_natCast_of_lt (y.isLt.trans hnp)] using hv)
  let h := UniversalHashing.modPrimeHashes p k hk
  have hu := UniversalHashing.modPrime_isUniversalOn (p := p) hk
  refine ⟨p, inferInstance, fun s x => h s (e x), inferInstance,
    ⟨hk, hu.2.1, fun x y hne => hu.2.2 (e x) (e y) (hi.ne hne)⟩, ?_⟩
  rw [UniversalHashing.modPrimeIndex_card]
  apply Nat.clog_le_of_le_pow
  have hz := Nat.le_pow_clog (by decide : 1 < 2) (2 * n)
  calc p * (p - 1) ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hpn (by omega)
       _ ≤ (2 ^ Nat.clog 2 (2 * n)) ^ 2 := by simpa [sq] using Nat.mul_le_mul hz hz
       _ = _ := by rw [← pow_mul, Nat.mul_comm]

open MathlibExt.Complexity.AffineHash in
/-- Pairwise independence in the sense of Chakrabarti's Definition 0.4.5 implies the
collision condition used in the point-query proof. Sum the exact joint counts on the diagonal. -/
theorem universalOn_of_pairwiseIndependent {S X : Type*} [Fintype S] [Nonempty S] {k : ℕ}
    (hk : 0 < k) (h : S → X → Fin k) (hi : IsPairwiseIndependent h) :
    UniversalHashing.IsUniversalOn Finset.univ h := by
  classical
  refine ⟨hk, Finset.univ_nonempty, fun x y hxy => ?_⟩
  have cell (b : Fin k) : jointCount h x y b b * (k * k) = Fintype.card S := by
    have hp := hi hxy b b
    unfold jointProbability at hp
    rw [Fintype.card_prod, Fintype.card_fin, inv_eq_one_div] at hp
    have hm := (div_eq_div_iff (by positivity) (by positivity)).mp hp
    rw [one_mul] at hm
    exact_mod_cast hm
  let C := Finset.univ.filter fun s => h s x = h s y
  have hC : C.card = ∑ b : Fin k, jointCount h x y b b := by
    rw [Finset.card_eq_sum_card_fiberwise (s := C) (t := Finset.univ) (f := fun s => h s x)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro b _
    apply congrArg Finset.card
    ext s
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨a, hb⟩ => ⟨hb, a ▸ hb⟩, fun ⟨a, hb⟩ => ⟨a.trans hb.symm, a⟩⟩
  have eq : C.card * (k * k) = Fintype.card S * k := by
    rw [hC, Finset.sum_mul]
    simp [cell, Nat.mul_comm]
  change C.card * k ≤ Fintype.card S
  exact Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_assoc] using eq.le) hk

end Cslib.Algorithms.Lean.CountMin
