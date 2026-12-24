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
public import Mathlib.Analysis.Asymptotics.Defs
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

open Filter Topology MathlibExt.Complexity.AffineHash in
/-- **The Count-Min sketch.** Let $n \in \mathbb{N}$ be the number of keys, $\varepsilon > 0$ and
$0 < \delta < 1$, and put $k = \lceil 2/\varepsilon \rceil$ and
$t = \lceil \log_2(1/\delta) \rceil$, so that $t \ge 1$. A stream is a finite list of updates
$(j, c)$ with a key $j \in \{0, \dots, n - 1\}$ and a weight $c \in \mathbb{N}$, zero allowed;
the frequency $f_j$ is the total weight of the updates to $j$. A hash family is a finite set $S$
of seeds with a function $h_s$ from the keys to $\{0, \dots, k - 1\}$ for each seed $s$; it has
the *collision condition* when $S$ is nonempty and, for all distinct keys $x \ne y$, at most
$|S|/k$ seeds $s$ give $h_s(x) = h_s(y)$. A *2-universal* family has nonempty $S$ and, for
any two distinct keys, a uniform seed gives a uniform ordered pair of outputs among all $k^2$
pairs. This implies the collision condition. With row seeds
$s_0, \dots, s_{t-1} \in S$, the counter $C[i][b] = \sum_{j : h_{s_i}(j) = b} f_j$ is the total
weight of the updates whose key row $i$ hashes to $b$, and the estimate for a key $a$ is
$\hat f_a = \min_i C[i][h_{s_i}(a)]$.

1. For every hash family with the collision condition, every stream and every key $a$,
   $\hat f_a \ge f_a$ for every choice of the row seeds.
2. For the same data, if the $t$ row seeds are drawn uniformly and independently from $S$, the
   event $\hat f_a > f_a + \varepsilon \sum_{j \ne a} f_j$ has probability at most $\delta$.
3. There is a function $B(\varepsilon, \delta, m, n)$, with
   $B = O(\varepsilon^{-1} \log_2(1/\delta) (\log_2 m + \log_2 n))$ as $\varepsilon \to 0^+$,
   $\delta \to 0^+$, $m \to \infty$ and $n \to \infty$ jointly, such that for all $n$,
   $\varepsilon$ and $\delta$ as above some 2-universal family has the following properties for
   every $m \in \mathbb{N}$: every counter of every stream of total weight at most $m$ lies in
   $\{0, \dots, m\}$, and there are at most $2^{B(\varepsilon, \delta, m, n)}$ sketch states, a
   state being $t$ row seeds and a $t \times k$ table of counters in $\{0, \dots, m\}$. So the
   states can be written injectively as strings of $B(\varepsilon, \delta, m, n)$ bits.

Items 1 and 2 hold for every hash family with the collision condition; item 3 gives one
2-universal family for each $n$, $\varepsilon$ and $\delta$, not a bound for all families.

Source: [A. Chakrabarti, *Data Stream Algorithms* (§5.4, Algorithm 9 and the space bound
stated after it; §5.4.1; §0.3; Definition 0.4.5)][chakrabarti2025datastreams]: the sketch with
$k = 2/\varepsilon$ (Algorithm 9), items 1 and 2 for 2-universal families (Definition 0.4.5)
and positive weights (§5.4.1), and the space bound, which the source states with no proof and no
named family, with $m$ bounding $\sum_j f_j$ (§0.3). The weaker collision hypothesis in items
1 and 2, zero weights, the ceiling in $k$, and the family, the bit budget and the
asymptotic form of item 3 are derived here. -/
theorem countMin_sketch :
    ∃ bits : ℝ → ℝ → ℕ → ℕ → ℕ,
      (fun q : ℝ × ℝ × ℕ × ℕ => (bits q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ)) =O[𝓝[>] (0 : ℝ) ×ˢ
          𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)]
        (fun q => q.1⁻¹ * Real.logb 2 (1 / q.2.1) * (Real.logb 2 q.2.2.1 + Real.logb 2 q.2.2.2)) ∧
      ∀ (n : ℕ) {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
        let k := ⌈2 / ε⌉₊
        let t := ⌈Real.logb 2 (1 / δ)⌉₊
        ∃ ht : 0 < t,
          (∀ {S : Type*} [Fintype S] (h : S → Fin n → Fin k),
            UniversalHashing.IsUniversalOn Finset.univ h →
            ∀ (stream : List (Fin n × ℕ)) (a : Fin n),
              let f := weightedFreq stream
              (∀ seeds, f a ≤ seededEstimate ht h seeds f a) ∧
              ((Finset.univ.filter fun seeds : Fin t → S =>
                (f a : ℝ) + ε * (∑ y ∈ Finset.univ.erase a, f y : ℕ) <
                  (seededEstimate ht h seeds f a : ℝ)).card : ℝ) / (Fintype.card S : ℝ) ^ t ≤ δ) ∧
          ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (h : S → Fin n → Fin k),
            IsPairwiseIndependent h ∧ UniversalHashing.IsUniversalOn Finset.univ h ∧
            ∀ m : ℕ,
              (∀ stream : List (Fin n × ℕ), (stream.map Prod.snd).sum ≤ m →
                ∀ s b, counter (weightedFreq stream) (fun y => (h s y).val) b ≤ m) ∧
              Fintype.card ((Fin t → S) × (Fin t → Fin k → Fin (m + 1))) ≤ 2 ^ bits ε δ m n := by
  -- Budget k bits per table entry of a row seed (a loose bound), and ⌈log₂ (m + 1)⌉ per counter.
  let bits : ℝ → ℝ → ℕ → ℕ → ℕ := fun ε δ m n =>
    ⌈Real.logb 2 (1 / δ)⌉₊ * (⌈2 / ε⌉₊ * 2 * Nat.clog 2 (2 * n)) +
      ⌈Real.logb 2 (1 / δ)⌉₊ * ⌈2 / ε⌉₊ * Nat.clog 2 (m + 1)
  refine ⟨bits, ?_, ?_⟩
  · -- `⌈log₂ x⌉ ≤ log₂ x + 1` for a positive integer `x`.
    have hclog (x : ℕ) (hx : 1 ≤ x) : (Nat.clog 2 x : ℝ) ≤ Real.logb 2 x + 1 := by
      rw [← Real.natCeil_logb_natCast]
      exact (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by exact_mod_cast hx))).le
    refine Asymptotics.IsBigO.of_bound 36 ?_
    have hmem : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ici (2 : ℕ) ×ˢ
        Set.Ici (2 : ℕ) ∈ 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℕ) ×ˢ
          (atTop : Filter ℕ) :=
      prod_mem_prod (Ioo_mem_nhdsGT one_pos) (prod_mem_prod (Ioo_mem_nhdsGT (by norm_num))
        (prod_mem_prod (Ici_mem_atTop 2) (Ici_mem_atTop 2)))
    filter_upwards [hmem] with ⟨ε, δ, m, n⟩ ⟨⟨hε, hε1⟩, ⟨hδ, hδ2⟩, hm, hn⟩
    simp only [Set.mem_Ici] at hm hn
    -- Write `A = log₂ (1/δ)`, `M = log₂ m` and `N = log₂ n`; with `1/ε`, all are at least `1`.
    set A := Real.logb 2 (1 / δ)
    set M := Real.logb 2 (m : ℝ)
    set N := Real.logb 2 (n : ℝ)
    have h2 : (1 : ℝ) < 2 := by norm_num
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hA1 : 1 ≤ A := (Real.le_logb_iff_rpow_le h2 (by positivity)).mpr (by
      rw [Real.rpow_one, le_div_iff₀ hδ]; linarith)
    have hM1 : 1 ≤ M := (Real.le_logb_iff_rpow_le h2 (by positivity)).mpr (by
      rw [Real.rpow_one]; exact hm')
    have hN1 : 1 ≤ N := (Real.le_logb_iff_rpow_le h2 (by positivity)).mpr (by
      rw [Real.rpow_one]; exact_mod_cast hn)
    have he1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1.le
    -- The number of rows, the width and the two field widths.
    have hT : (⌈A⌉₊ : ℝ) ≤ 2 * A := by
      linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ A)]
    have hK : (⌈2 / ε⌉₊ : ℝ) ≤ 3 * ε⁻¹ := by
      have h3 : 2 / ε = 2 * ε⁻¹ := div_eq_mul_inv _ _
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 / ε)]
    have hCm : (Nat.clog 2 (m + 1) : ℝ) ≤ 3 * M := by
      have h1 := hclog (m + 1) (by omega)
      have h2' : Real.logb 2 ((m + 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * m) :=
        Real.logb_le_logb_of_le h2 (by positivity) (by push_cast; linarith)
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one h2] at h2'
      linarith
    have hCn : (Nat.clog 2 (2 * n) : ℝ) ≤ 3 * N := by
      have h1 := hclog (2 * n) (by omega)
      push_cast at h1
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one h2] at h1
      linarith
    have hnorm : ‖ε⁻¹ * A * (M + N)‖ = ε⁻¹ * A * (M + N) :=
      Real.norm_of_nonneg (by positivity)
    simp only [bits, Real.norm_natCast, hnorm]
    push_cast
    have hK0 : (0 : ℝ) ≤ ⌈2 / ε⌉₊ := Nat.cast_nonneg _
    have hCm0 : (0 : ℝ) ≤ Nat.clog 2 (m + 1) := Nat.cast_nonneg _
    have hs1 : (⌈A⌉₊ : ℝ) * (⌈2 / ε⌉₊ * 2 * Nat.clog 2 (2 * n)) ≤
        (2 * A) * (3 * ε⁻¹ * 2 * (3 * N)) := by
      gcongr
    have hs2 : (⌈A⌉₊ : ℝ) * ⌈2 / ε⌉₊ * Nat.clog 2 (m + 1) ≤ (2 * A) * (3 * ε⁻¹) * (3 * M) :=
      mul_le_mul (mul_le_mul hT hK hK0 (by positivity)) hCm hCm0 (by positivity)
    linarith only [hs1, hs2, show 0 ≤ ε⁻¹ * A * M by positivity]
  · intro n ε δ hε hδ hδ' k t
    have hx : 1 < 1 / δ := (lt_div_iff₀ hδ).mpr (by simpa using hδ')
    have ht : 0 < t :=
      Nat.lt_ceil.mpr (by simpa using Real.logb_pos (by norm_num : (1 : ℝ) < 2) hx)
    have hk : 0 < k := Nat.lt_ceil.mpr (by simpa using div_pos (by norm_num : (0 : ℝ) < 2) hε)
    refine ⟨ht, fun h hu stream a => ?_, ?_⟩
    · have : Nonempty _ := Finset.univ_nonempty_iff.mp hu.2.1
      have hq := cashRegister_pointQuery hε hδ hδ' h hu stream a
      dsimp only at hq
      obtain ⟨_, h1, h2⟩ := hq
      exact ⟨h1, h2⟩
    · -- Give each key a distinct bit string. A row seed stores two residues per bit position;
      -- add the entries selected by the key, modulo k. No field structure is needed.
      let _ : NeZero k := ⟨hk.ne'⟩
      let d := Nat.clog 2 (2 * n)
      obtain ⟨code⟩ : Nonempty (Fin n ↪ (Fin d → Bool)) := by
        apply Function.Embedding.nonempty_of_card_le
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact (show n ≤ 2 * n by omega).trans (Nat.le_pow_clog (by decide) _)
      let S := Fin d → Bool → Fin k
      let h (s : S) (x : Fin n) := ∑ i, s i (code x i)
      have hi : IsPairwiseIndependent h := by
        intro x z hx a b
        obtain ⟨j, hj⟩ := Function.ne_iff.mp (code.injective.ne hx)
        let g (s : S) := (h s x, h s z)
        -- At a differing bit j the keys use distinct entries. Translating those two entries
        -- gives a bijection from the seeds for any output pair v to the seeds for (a, b).
        have same (v : Fin k × Fin k) : (Finset.univ.filter fun s => g s = v).card =
            jointCount h x z a b := by
          let r : S := fun i c => if i = j then (if c = code x j then a - v.1 else b - v.2) else 0
          have shift (s : S) : g (s + r) = g s + ((a, b) - v) := by
            have app (i : Fin d) (c : Bool) : (s + r) i c = s i c + r i c := rfl
            apply Prod.ext <;> simp only [g, h, app, Finset.sum_add_distrib] <;> simp [r, hj.symm]
          apply Finset.card_equiv (Equiv.addRight r)
          intro s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight]
          change g s = v ↔ g (s + r) = (a, b)
          rw [shift, ← add_left_inj ((a, b) - v) (b := g s) (c := v), add_sub_cancel]
        have cnt := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ g
        simp only [same, Finset.sum_const, smul_eq_mul, Finset.card_univ, Finset.mem_univ,
          Finset.filter_true] at cnt
        unfold jointProbability
        rw [inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul]
        exact_mod_cast (Nat.mul_comm _ _).trans cnt
      have hc : Nat.clog 2 (Fintype.card S) ≤ k * 2 * d := by
        apply Nat.clog_le_of_le_pow
        simp only [S, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2) d
      refine ⟨S, inferInstance, inferInstance, h, hi, universalOn_of_pairwiseIndependent hk h hi,
        fun m => ⟨fun stream hs s b => ?_, ?_⟩⟩
      · have htotal : ∑ y, weightedFreq stream y = (stream.map Prod.snd).sum := by
          clear hs
          induction stream with
          | nil => simp [weightedFreq]
          | cons u s ih =>
            simp only [weightedFreq, List.map_cons, List.sum_cons] at ih ⊢
            rw [Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
            simp
        exact (counter_le_total _ _ b).trans (htotal ▸ hs)
      · refine (sketchState_fits S k t m).trans (Nat.pow_le_pow_right two_pos ?_)
        simp only [tableBits, bits]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left t hc) _

end Cslib.Algorithms.Lean.CountMin
