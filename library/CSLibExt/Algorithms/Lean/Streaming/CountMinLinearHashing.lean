/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Streaming.CountMinPointQuery
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Count-Min sketch with binary linear hashing

Each row of a Count-Min sketch hashes an $n$-bit item $x$ to the bucket whose $m$-bit index is
$A x$, for an $m \times n$ matrix $A$ over the field with two elements, so each row has $2^m$
buckets. With one matrix per row, drawn uniformly and independently, the hash family is universal,
the point query never underestimates, and it overestimates by more than $\varepsilon$ times the
total weight of the stream with probability at most $(1 / (2^m \varepsilon))^d$, for $d$ rows.

## Main results

* `Cslib.Algorithms.Lean.CountMin.countMin_binaryLinearHashing`: the number of seeds, the
  universality of the family, the one-sided error, the tail bound, the merge of tables by
  entrywise addition, and the bound on every counter by the total weight of the stream.

## Implementation notes

* Items are `MathlibExt.Complexity.AffineHash.Bits`, and the bucket of `A *ᵥ x` is its base-2
  number `finFunctionFinEquiv (A *ᵥ x)`.
* The sketch, its counters and its estimate are `counter`, `seededEstimate` and `weightedFreq`;
  probabilities are fractions of the seed tuples, as in `pointQuery_tail`.
* Universality comes from the pairwise independence of the affine family
  (`MathlibExt.Complexity.AffineHash.isPairwiseIndependent_eval`), whose shift cancels in a
  collision.

## References

* G. Cormode and S. Muthukrishnan, "An improved data stream summary: the count-min sketch and its
  applications", *Journal of Algorithms* 55(1) (2005), 58–75, read in the authors' copy: Section 3
  (the data structure and its update), Section 4.1, Theorem 1 and the remark after it (the point
  query), and Section 6 (the sketch as a linear projection).
* J. L. Carter and M. N. Wegman, "Universal classes of hash functions", *Journal of Computer and
  System Sciences* 18(2) (1979), 143–154 (not read).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CountMin

open Matrix MathlibExt.Complexity.AffineHash

-- Relabelling the outputs of a pairwise-independent family by a bijection keeps it pairwise
-- independent.
private lemma isPairwiseIndependent_comp {K X Y Z : Type*} [Fintype K] [Nonempty K] [Fintype Y]
    [DecidableEq Y] [Fintype Z] [DecidableEq Z] (f : K → X → Y) (e : Y ≃ Z)
    (hf : IsPairwiseIndependent f) : IsPairwiseIndependent fun s x => e (f s x) := by
  intro x x' hxx' z z'
  have h := hf hxx' (e.symm z) (e.symm z')
  unfold jointProbability jointCount at h ⊢
  have hc : (Finset.univ.filter fun s => (e (f s x), e (f s x')) = (z, z')) =
      Finset.univ.filter fun s => (f s x, f s x') = (e.symm z, e.symm z') := by
    ext s
    simp [Equiv.eq_symm_apply]
  rw [hc, h, Fintype.card_prod, Fintype.card_prod, Fintype.card_congr e]

-- A counter at the bucket of `x` contains the frequency of `x`: main's `freq_le_estimate` and
-- `estimate_le_counter` for a single row.
private lemma le_counter {X : Type*} [Fintype X] [DecidableEq X] (f : X → ℕ) (h : X → ℕ)
    (x : X) : f x ≤ counter f h (h x) :=
  (freq_le_estimate f (fun _ => h) 1 one_pos x).trans
    (estimate_le_counter f (fun _ => h) 1 one_pos x 0 le_rfl)

-- The total frequency of a weighted stream is its total weight.
private lemma sum_weightedFreq {X : Type*} [Fintype X] [DecidableEq X] (s : List (X × ℕ)) :
    ∑ y, weightedFreq s y = (s.map Prod.snd).sum := by
  induction s with
  | nil => simp [weightedFreq]
  | cons u s ih =>
    simp only [weightedFreq, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
    simp

-- For a universal family into `k` buckets, the seeds whose counter at the bucket of `x` exceeds
-- `f x + ε ∑ f`, times `k ε`, are at most the seeds (Markov's inequality).
private lemma card_badRow_mul_le {S X : Type*} [Fintype S] [Fintype X] [DecidableEq X] {k : ℕ}
    (h : S → X → Fin k) (hu : UniversalHashing.IsUniversalOn Finset.univ h) (f : X → ℕ) (x : X)
    (ε : ℝ) :
    ((Finset.univ.filter fun s => (f x : ℝ) + ε * (∑ y, f y : ℕ) <
        (counter f (fun y => (h s y).val) (h s x).val : ℝ)).card : ℝ) * (k * ε) ≤
      Fintype.card S := by
  classical
  set B := Finset.univ.filter fun s => (f x : ℝ) + ε * (∑ y, f y : ℕ) <
    (counter f (fun y => (h s y).val) (h s x).val : ℝ) with hB
  set M : ℕ := ∑ y, f y with hM
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · -- With no weight at all, every counter is zero and no seed is bad.
    have hempty : B = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun s _ => ?_
      have hc := counter_le_total f (fun y => (h s y).val) (h s x).val
      rw [← hM, hM0] at hc
      have hc0 : (counter f (fun y => (h s y).val) (h s x).val : ℝ) = 0 := by
        exact_mod_cast Nat.le_zero.mp hc
      have hsum : (∑ y, f y) = 0 := by rw [← hM]; exact hM0
      rw [hc0, hsum, Nat.cast_zero, mul_zero, add_zero, not_lt]
      exact Nat.cast_nonneg _
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact Nat.cast_nonneg _
  · -- Markov's inequality, with the total collision mass of `total_collision_le`.
    have htot := total_collision_le h hu f x
    have htail : ∑ y ∈ Finset.univ.erase x, f y ≤ M :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    have hexc (s : S) : ((counter f (fun y => (h s y).val) (h s x).val - f x : ℕ) : ℝ) =
        (counter f (fun y => (h s y).val) (h s x).val : ℝ) - f x :=
      Nat.cast_sub (le_counter f _ x)
    have hbad : (B.card : ℝ) * (ε * M) ≤
        ∑ s ∈ B, ((counter f (fun y => (h s y).val) (h s x).val - f x : ℕ) : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun s hs => ?_
      have := (Finset.mem_filter.mp hs).2
      rw [hexc]
      linarith
    have hsub : ∑ s ∈ B, ((counter f (fun y => (h s y).val) (h s x).val - f x : ℕ) : ℝ) ≤
        ∑ s, ((counter f (fun y => (h s y).val) (h s x).val - f x : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    have htot' : (k : ℝ) * ∑ s, ((counter f (fun y => (h s y).val) (h s x).val - f x : ℕ) : ℝ) ≤
        Fintype.card S * M := by
      have := htot.trans (Nat.mul_le_mul_left _ htail)
      exact_mod_cast this
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
    have hmain : (B.card : ℝ) * (k * ε) * M ≤ Fintype.card S * M := by
      calc (B.card : ℝ) * (k * ε) * M = (k : ℝ) * ((B.card : ℝ) * (ε * M)) := by ring
        _ ≤ (k : ℝ) * ∑ s, ((counter f (fun y => (h s y).val) (h s x).val - f x : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (hbad.trans hsub) hk0
        _ ≤ _ := htot'
    exact le_of_mul_le_mul_right hmain hMr

-- For a universal family into `k` buckets and `ε > 0`, the seed tuples of `t` independent rows on
-- which the estimate exceeds `f x + ε ∑ f` are at most a `(1 / (k ε))^t` fraction: on each of
-- them every row's counter exceeds the threshold.
private lemma tail_le_pow {S X : Type*} [Fintype S] [Nonempty S] [Fintype X] [DecidableEq X]
    {k t : ℕ} (ht : 0 < t) (hk : 0 < k) (h : S → X → Fin k)
    (hu : UniversalHashing.IsUniversalOn Finset.univ h) (f : X → ℕ) (x : X) {ε : ℝ}
    (hε : 0 < ε) :
    ((Finset.univ.filter fun seeds : Fin t → S => (f x : ℝ) + ε * (∑ y, f y : ℕ) <
        (seededEstimate ht h seeds f x : ℝ)).card : ℝ) / (Fintype.card S : ℝ) ^ t ≤
      (1 / (k * ε)) ^ t := by
  classical
  set B := Finset.univ.filter fun s => (f x : ℝ) + ε * (∑ y, f y : ℕ) <
    (counter f (fun y => (h s y).val) (h s x).val : ℝ) with hB
  set bad := Finset.univ.filter fun seeds : Fin t → S => (f x : ℝ) + ε * (∑ y, f y : ℕ) <
    (seededEstimate ht h seeds f x : ℝ) with hbad
  have hs : bad ⊆ Fintype.piFinset fun _ : Fin t => B := by
    intro v hv
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have he := estimate_le_counter f
      (fun j y => (h (v (if hj : j < t then ⟨j, hj⟩ else ⟨0, ht⟩)) y).val) t ht x i.val
      (by omega)
    change seededEstimate ht h v f x ≤ _ at he
    simp only [dite_eq_left i.isLt, Fin.eta] at he
    have hvr := (Finset.mem_filter.mp hv).2
    have he' : (seededEstimate ht h v f x : ℝ) ≤
        (counter f (fun y => (h (v i) y).val) (h (v i) x).val : ℝ) := by
      exact_mod_cast he
    linarith
  have hc : bad.card ≤ B.card ^ t :=
    (Finset.card_le_card hs).trans_eq (Fintype.card_piFinset_const _ _)
  have hB := card_badRow_mul_le h hu f x ε
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hkε : (0 : ℝ) < k * ε := mul_pos (by exact_mod_cast hk) hε
  have hratio : (B.card : ℝ) / Fintype.card S ≤ 1 / (k * ε) := by
    rw [div_le_div_iff₀ hS hkε, one_mul]
    exact hB
  calc (bad.card : ℝ) / (Fintype.card S : ℝ) ^ t ≤ (B.card : ℝ) ^ t / (Fintype.card S : ℝ) ^ t := by
        gcongr
        exact_mod_cast hc
    _ = ((B.card : ℝ) / Fintype.card S) ^ t := (div_pow _ _ _).symm
    _ ≤ (1 / (k * ε)) ^ t := by gcongr

/-- **Count-Min sketch with binary linear hashing.** Let $n, m \ge 0$ and $d \ge 1$, and identify
$\{0, 1\}$ with the field $\mathbb F_2$. For an $m \times n$ matrix $A$ over $\mathbb F_2$, the
hash $h_A$ sends an $n$-bit item $x$ to the bucket whose $m$-bit index, read in base $2$, is
$A x$, one of $2^m$ buckets. A Count-Min sketch with $d$ rows uses $h_{A_j}$ in row $j$, for a
seed $(A_1, \dots, A_d)$ drawn uniformly from the tuples of $d$ matrices. For a weighted
insertion-only stream, a finite list of items with natural-number weights, the frequency $f_y$ of
an item $y$ is the total weight of its insertions, the counter of a row at a bucket is the total
frequency of the items that the row hashes there, and the estimate $\hat f_x$ of an item $x$ is
the least of the counters at the buckets of $x$. Then:

1. there are $2^{mnd}$ seeds;
2. the family $(h_A)_A$ is universal: for distinct items $x \ne y$, at most a fraction $2^{-m}$
   of the matrices $A$ give $h_A(x) = h_A(y)$;
3. for every stream, every item $x$ and every seed, $\hat f_x \ge f_x$;
4. for every stream, every item $x$ and every $\varepsilon > 0$, the fraction of the seeds with
   $\hat f_x > f_x + \varepsilon \|f\|_1$, where $\|f\|_1 = \sum_y f_y$, is at most
   $(1 / (2^m \varepsilon))^d$;
5. if moreover $2 \le 2^m \varepsilon$, that fraction is at most $2^{-d}$;
6. for every matrix $A$, every bucket and every second stream, the counter of the concatenated
   stream is the sum of the two counters, so tables built with the same hashes merge by entrywise
   addition;
7. every counter is at most the total weight of the stream.

The stream and the item are fixed before the seed is drawn.

Source: G. Cormode and S. Muthukrishnan, "An improved data stream summary: the count-min sketch and
its applications", Journal of Algorithms 55(1) (2005), 58–75, in the numbering of the authors' copy
(the version read): the data structure and its update procedure (Section 3, pp. 5–6), and
Theorem 1 with its proof and the remark after it that $\lceil b/\varepsilon \rceil$ buckets and
$\lceil \log_b(1/\delta) \rceil$ rows give the same guarantee for every $b > 1$ (Section 4.1,
p. 7), which is stated there for hash functions drawn from a pairwise-independent family and for
updates that keep every count non-negative (Section 2, p. 4). Item 3 is the first guarantee of
Theorem 1, and item 5 its second with $b = 2$, whose proof needs only the collision bound of item 2
(the linear family is not pairwise independent, as every matrix sends $0$ to bucket $0$); item 4
is derived here from the Markov bound in that proof; item 6 is the linearity of the sketch, which
Section 6 (pp. 14–15) states: each entry is the sum of the counts of the items hashed to it, a
linear projection of the count vector; and items 1, 2 and 7 are derived here. Universal classes of
hash functions go back to J. L. Carter and M. N. Wegman, "Universal classes of hash functions",
Journal of Computer and System Sciences 18(2) (1979), 143–154 (not read). -/
theorem countMin_binaryLinearHashing (n m d : ℕ) (hd : 0 < d) :
    let h : Matrix (Fin m) (Fin n) (ZMod 2) → Bits n → Fin (2 ^ m) :=
      fun A x => finFunctionFinEquiv (A *ᵥ x)
    Fintype.card (Fin d → Matrix (Fin m) (Fin n) (ZMod 2)) = 2 ^ (m * n * d) ∧
    UniversalHashing.IsUniversalOn Finset.univ h ∧
    ∀ (s : List (Bits n × ℕ)) (x : Bits n),
      (∀ seeds : Fin d → Matrix (Fin m) (Fin n) (ZMod 2),
        weightedFreq s x ≤ seededEstimate hd h seeds (weightedFreq s) x) ∧
      (∀ ε : ℝ, 0 < ε →
        ((Finset.univ.filter fun seeds : Fin d → Matrix (Fin m) (Fin n) (ZMod 2) =>
            (weightedFreq s x : ℝ) + ε * (∑ y, weightedFreq s y : ℕ) <
              (seededEstimate hd h seeds (weightedFreq s) x : ℝ)).card : ℝ) /
            Fintype.card (Fin d → Matrix (Fin m) (Fin n) (ZMod 2)) ≤
          (1 / (2 ^ m * ε)) ^ d) ∧
      (∀ ε : ℝ, 2 ≤ 2 ^ m * ε →
        ((Finset.univ.filter fun seeds : Fin d → Matrix (Fin m) (Fin n) (ZMod 2) =>
            (weightedFreq s x : ℝ) + ε * (∑ y, weightedFreq s y : ℕ) <
              (seededEstimate hd h seeds (weightedFreq s) x : ℝ)).card : ℝ) /
            Fintype.card (Fin d → Matrix (Fin m) (Fin n) (ZMod 2)) ≤
          1 / 2 ^ d) ∧
      (∀ (s' : List (Bits n × ℕ)) (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : ℕ),
        counter (weightedFreq (s ++ s')) (fun y => (h A y).val) b =
          counter (weightedFreq s) (fun y => (h A y).val) b +
            counter (weightedFreq s') (fun y => (h A y).val) b) ∧
      (∀ (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : ℕ),
        counter (weightedFreq s) (fun y => (h A y).val) b ≤ (s.map Prod.snd).sum) := by
  intro h
  classical
  have hk : 0 < 2 ^ m := Nat.pos_of_ne_zero (pow_ne_zero m two_ne_zero)
  have hcard : Fintype.card (Fin d → Matrix (Fin m) (Fin n) (ZMod 2)) =
      Fintype.card (Matrix (Fin m) (Fin n) (ZMod 2)) ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin]
  -- The binary numbering of the buckets.
  let e : Bits m ≃ Fin (2 ^ m) := finFunctionFinEquiv
  -- The affine family `A x + b` is universal; its shift `b` cancels in a collision, so the linear
  -- family `A x` is universal too.
  have hu : UniversalHashing.IsUniversalOn Finset.univ h := by
    refine ⟨hk, Finset.univ_nonempty, fun x y hxy => ?_⟩
    have haff := (universalOn_of_pairwiseIndependent hk (fun s x => e (eval s x))
      (isPairwiseIndependent_comp eval e (isPairwiseIndependent_eval n m))).2.2 x y hxy
    have hset : (Finset.univ.filter fun s : Seed n m => e (eval s x) = e (eval s y)) =
        (Finset.univ.filter fun A => h A x = h A y) ×ˢ (Finset.univ : Finset (Bits m)) := by
      ext ⟨A, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
      change e (A *ᵥ x + b) = e (A *ᵥ y + b) ↔ e (A *ᵥ x) = e (A *ᵥ y)
      rw [e.apply_eq_iff_eq, e.apply_eq_iff_eq, add_left_inj]
    rw [hset, Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_prod] at haff
    have hb : 0 < Fintype.card (Bits m) := Fintype.card_pos
    rw [Finset.card_univ]
    refine Nat.le_of_mul_le_mul_right ?_ hb
    calc _ = (Finset.univ.filter fun A => h A x = h A y).card * Fintype.card (Bits m) * 2 ^ m := by
          ring
      _ ≤ _ := haff
  refine ⟨?_, hu, fun s x => ⟨fun seeds => le_seededEstimate hd h seeds _ x, fun ε hε => ?_,
    fun ε hw => ?_, fun s' A b => ?_, fun A b => ?_⟩⟩
  · rw [hcard, show Fintype.card (Matrix (Fin m) (Fin n) (ZMod 2)) =
      Fintype.card (Fin m → Fin n → ZMod 2) from rfl]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
    ring_nf
  · -- The tail bound, by Markov's inequality in each row and the independence of the rows.
    have := tail_le_pow hd hk h hu (weightedFreq s) x hε
    rw [hcard, Nat.cast_pow]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
  · -- With at least `2/ε` buckets, main's point-query tail bound applies; its threshold uses the
    -- weight off `x`, which is at most the total weight.
    have hε : 0 < ε := by
      by_contra hne
      have hle : ε ≤ 0 := not_lt.mp hne
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) m]
    have hw' : 2 ≤ ((2 ^ m : ℕ) : ℝ) * ε := by exact_mod_cast hw
    have htail := pointQuery_tail hd hk h hu (weightedFreq s) x ε hw'
    rw [hcard, Nat.cast_pow]
    refine le_trans ?_ htail
    gcongr
    exact Finset.erase_subset _ _
  · -- Counters add over concatenated streams.
    unfold counter
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : (h A y).val = b <;> simp [hy, weightedFreq]
  · exact (counter_le_total _ _ _).trans (sum_weightedFreq s).le

end Cslib.Algorithms.Lean.CountMin
