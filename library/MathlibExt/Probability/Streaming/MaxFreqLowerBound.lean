/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Streaming.ClockedAlgorithm
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Space lower bound for approximating the largest multiplicity

`space_lower_bound_maxFreq` shows that a streaming algorithm which estimates the largest
multiplicity to relative error less than a third needs linearly many bits of memory.
Appending one symbol tests a membership bit of the prefix. We count how many bit strings the
algorithm can encode using the binary entropy bound for this random access scheme.

The bound also holds for algorithms with a clock (`clocked_space_lower_bound_maxFreq`).
-/

public section

namespace MathlibExt.Probability.Streaming

open Finset Real

-- One symbol from each of `m` disjoint pairs. Every word gives a prefix of length `m`, so the
-- position of the next symbol reveals nothing about the word.
private def wordPrefix {m n : ℕ} (e : Fin m × Bool ↪ Fin n) (x : Fin m → Bool) : List (Fin n) :=
  List.ofFn fun i => e (i, x i)

private lemma maxFreq_query {m n : ℕ} (e : Fin m × Bool ↪ Fin n) (x : Fin m → Bool) (i : Fin m) :
    maxFreq (wordPrefix e x ++ [e (i, true)]) = if x i then 2 else 1 := by
  have hcount (j : Fin n) : (wordPrefix e x).count j = if j ∈ wordPrefix e x then 1 else 0 :=
    (List.nodup_ofFn.mpr fun _ _ h => congrArg Prod.fst (e.injective h)).count
  have hi : e (i, true) ∈ wordPrefix e x ↔ x i = true := by
    simp [wordPrefix]
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    rw [List.count_append, hcount, List.count_singleton]
    by_cases hij : e (i, true) = j
    · subst j
      cases h : x i <;> simp [hi, h]
    · simp only [beq_iff_eq, hij, ite_false, Nat.add_zero]
      split <;> split <;> decide
  · calc
      _ = (wordPrefix e x ++ [e (i, true)]).count (e (i, true)) := by
        rw [List.count_append, hcount]
        cases h : x i <;> simp [hi, h]
      _ ≤ _ := Finset.le_sup (f := (wordPrefix e x ++ [e (i, true)]).count) (mem_univ _)

private lemma maxFreq_replicate {n : ℕ} (k : ℕ) (a : Fin n) :
    maxFreq (List.replicate k a) = k := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => List.count_le_length.trans_eq List.length_replicate
  · simpa [maxFreq] using Finset.le_sup (f := (List.replicate k a).count) (mem_univ a)

-- The sum of the log likelihoods of one bit is smallest at the allowed error rate.
private lemma bit_log_bound {R : Type} [Fintype R] (bad : R → Prop) [DecidablePred bad]
    {ε : ℝ} (hε : 0 < ε) (hhalf : ε < 1 / 2)
    (herr : ((univ.filter bad).card : ℝ) ≤ ε * Fintype.card R) :
    -(Fintype.card R : ℝ) * binEntropy ε ≤
      ∑ r, log (if bad r then ε else 1 - ε) := by
  have hs (r : R) : log (if bad r then ε else 1 - ε) =
      log (1 - ε) + (if bad r then 1 else 0) * (log ε - log (1 - ε)) := by
    by_cases h : bad r <;> simp [h]
  simp_rw [hs]
  rw [sum_add_distrib, ← sum_mul, sum_boole, sum_const, card_univ, nsmul_eq_mul,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  have hlog := log_le_log hε (show ε ≤ 1 - ε by linarith)
  nlinarith [mul_le_mul_of_nonpos_right herr (sub_nonpos.mpr hlog)]

-- Average over the public seed, for a fixed input word.
private lemma word_weight_bound {n : ℕ} {R : Type} [Fintype R] [Nonempty R]
    (x : Fin n → Bool) (guess : R → Fin n → Bool) {ε : ℝ} (hε : 0 < ε)
    (hhalf : ε < 1 / 2)
    (herr : ∀ i, ((univ.filter fun r => guess r i ≠ x i).card : ℝ) ≤ ε * Fintype.card R) :
    Fintype.card R * exp (-(n : ℝ) * binEntropy ε) ≤
      ∑ r, ∏ i, if guess r i ≠ x i then ε else 1 - ε := by
  let N : ℝ := Fintype.card R
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let w (r : R) (i : Fin n) := if guess r i ≠ x i then ε else 1 - ε
  have hw (r i) : 0 < w r i := by dsimp [w]; split <;> linarith
  have hsum := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ =>
    bit_log_bound (fun r => guess r i ≠ x i) hε hhalf (herr i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_comm] at hsum
  have hmean : -(n : ℝ) * binEntropy ε ≤ (∑ r, ∑ i, log (w r i)) / N := by
    apply (le_div_iff₀ hN).2
    linarith only [hsum]
  have hJ := convexOn_exp.map_sum_le (t := (univ : Finset R)) (w := fun _ => N⁻¹)
    (p := fun r => ∑ i, log (w r i)) (fun _ _ => (inv_pos.mpr hN).le)
    (by simp [N, Fintype.card_ne_zero]) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum, exp_sum, exp_log (hw _ _)] at hJ
  have h : exp (-(n : ℝ) * binEntropy ε) ≤ (∑ r, ∏ i, w r i) / N :=
    (exp_le_exp.mpr hmean).trans (by simpa only [div_eq_inv_mul] using hJ)
  rw [mul_comm (Fintype.card R : ℝ)]
  exact (le_div_iff₀ hN).mp h

-- For a fixed seed every state predicts one word. The product weights around each word sum to one.
private lemma state_weight_bound {n s : ℕ} (encode : (Fin n → Bool) → Fin (2 ^ s))
    (guess : Fin (2 ^ s) → Fin n → Bool) {ε : ℝ} (hε : 0 < ε) (hhalf : ε < 1 / 2) :
    (∑ x : Fin n → Bool, ∏ i, if guess (encode x) i ≠ x i then ε else 1 - ε) ≤
      (2 : ℝ) ^ s := by
  let w (m : Fin (2 ^ s)) (i : Fin n) (b : Bool) := if guess m i ≠ b then ε else 1 - ε
  have hw (m i b) : 0 ≤ w m i b := by dsimp [w]; split <;> linarith
  have htotal (m : Fin (2 ^ s)) : (∑ x : Fin n → Bool, ∏ i, w m i (x i)) = 1 := by
    rw [← Fintype.prod_sum (w m)]
    apply prod_eq_one
    intro i _
    cases h : guess m i <;> simp [w, h]
  calc
    _ ≤ ∑ x : Fin n → Bool, ∑ m, ∏ i, w m i (x i) :=
      sum_le_sum fun x _ => single_le_sum (fun m _ => prod_nonneg fun i _ => hw m i (x i))
        (mem_univ (encode x))
    _ = _ := by rw [sum_comm]; simp [htotal]

-- The words `x` have `m` bits. The largest multiplicity of `stream x i` tells the bit `x i`, and
-- the output of `A` on this stream is computed from the seed, an `s`-bit code of `x` and `i`.
private lemma word_length_bound {m n s : ℕ} {R : Type} [Fintype R] [Nonempty R]
    (A : ClockedAlgorithm (Fin n) R s) {ε : ℝ} (hε : 0 < ε) (hhalf : ε < 1 / 2)
    (stream : (Fin m → Bool) → Fin m → List (Fin n))
    (hstream : ∀ x i, maxFreq (stream x i) = if x i then 2 else 1)
    (hA : ∀ x i, A.failProb (fun l y => |y - maxFreq l| < (maxFreq l : ℝ) / 3) (stream x i) < ε)
    (encode : R → (Fin m → Bool) → Fin (2 ^ s)) (read : R → Fin (2 ^ s) → Fin m → ℝ)
    (hread : ∀ r x i, A.output r (stream x i) = read r (encode r x) i) :
    (log 2 - binEntropy ε) * m ≤ s * log 2 := by
  classical
  let guess (r : R) (q : Fin (2 ^ s)) (i : Fin m) := decide (4 / 3 ≤ read r q i)
  have herr (x : Fin m → Bool) (i : Fin m) :
      ((univ.filter fun r => guess r (encode r x) i ≠ x i).card : ℝ) ≤ ε * Fintype.card R := by
    have hfail := hA x i
    rw [ClockedAlgorithm.failProb, div_lt_iff₀ (by exact_mod_cast Fintype.card_pos)] at hfail
    apply le_trans _ hfail.le
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    intro hgood
    apply hr
    rw [hread, hstream] at hgood
    cases hi : x i <;> simp [hi, abs_lt] at hgood <;> simp [guess] <;> linarith
  let weight (r : R) (x : Fin m → Bool) :=
    ∏ i, if guess r (encode r x) i ≠ x i then ε else 1 - ε
  have hlower (x : Fin m → Bool) :
      Fintype.card R * exp (-(m : ℝ) * binEntropy ε) ≤ ∑ r, weight r x :=
    word_weight_bound x (fun r => guess r (encode r x)) hε hhalf (herr x)
  have hupper (r : R) : (∑ x, weight r x) ≤ (2 : ℝ) ^ s :=
    state_weight_bound (encode r) (guess r) hε hhalf
  have h := sum_le_sum (s := univ) (fun x _ => hlower x)
  rw [sum_comm] at h
  have hcard := h.trans (sum_le_sum (s := univ) fun r _ => hupper r)
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hcard
  rw [mul_left_comm] at hcard
  have hsize := (le_of_mul_le_mul_left hcard (by exact_mod_cast Fintype.card_pos))
  have hlog := log_le_log (by positivity) hsize
  rw [log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp, log_pow] at hlog
  linarith

/-- **Linear space for approximating the largest multiplicity, with a clock.** Fix `0 < ε < 1/2`.
Then some `c > 0`, which depends on `ε` alone, has the following property: if a `ClockedAlgorithm`
over `Fin n` outputs, on each nonempty stream of at most `2n` elements, a number `Y` that satisfies
`|Y - F*_∞| ≥ F*_∞ / 3` with probability less than `ε`, then it has `s ≥ c n` bits of memory,
whatever the finite nonempty set `R` on which its seed is uniform. The empty stream is left out
because its largest multiplicity is `0`, which no output approximates in this strict sense. The
theorem `space_lower_bound_maxFreq`, where the source is cited, is the case of a transition that
ignores the position. -/
theorem clocked_space_lower_bound_maxFreq :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ c : ℝ, 0 < c ∧
      ∀ (n s : ℕ) (R : Type) [Fintype R] [Nonempty R] (A : ClockedAlgorithm (Fin n) R s),
        (∀ l : List (Fin n), l ≠ [] → l.length ≤ 2 * n →
          A.failProb (fun l y => |y - maxFreq l| < (maxFreq l : ℝ) / 3) l < ε) →
        c * n ≤ s := by
  intro ε hε hhalf
  have htwo : 0 < log 2 := log_pos (by norm_num)
  have hgap : 0 < log 2 - binEntropy ε :=
    sub_pos.mpr (binEntropy_lt_log_two.mpr (by linarith))
  refine ⟨(log 2 - binEntropy ε) / (3 * log 2), by positivity, ?_⟩
  intro n s R _ _ A hA
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  obtain ⟨e⟩ : Nonempty (Fin (n / 2) × Bool ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  -- Words of `n / 2` bits, one for each pair of symbols.
  have hpairs := word_length_bound A hε hhalf (fun x i => wordPrefix e x ++ [e (i, true)])
    (maxFreq_query e) (fun x i => hA _ (by simp) (by simp [wordPrefix]; omega))
    (fun r x => (wordPrefix e x).foldlIdx (A.step r) (A.init r))
    (fun r q i => A.out r (A.step r (n / 2) q (e (i, true)))) fun r x i => by
      simp [ClockedAlgorithm.output, List.foldlIdx_eq_foldl_zipIdx, List.zipIdx_append, wordPrefix]
  -- Words of one bit, for which the streams `[a]` and `[a, a]` suffice. This covers `n = 1`.
  let a : Fin n := ⟨0, hn⟩
  have hone := word_length_bound (m := 1) A hε hhalf
    (fun x _ => List.replicate (if x 0 then 2 else 1) a)
    (fun x i => by rw [Subsingleton.elim i 0, maxFreq_replicate])
    (fun x _ => hA _ (by cases x 0 <;> simp) (by cases x 0 <;> simp <;> omega))
    (fun r x => (List.replicate (if x 0 then 2 else 1) a).foldlIdx (A.step r) (A.init r))
    (fun r q _ => A.out r q) fun _ _ _ => rfl
  have hnm : (n : ℝ) ≤ 2 * (n / 2 : ℕ) + 1 := by
    exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  push_cast at hone
  linarith [mul_le_mul_of_nonneg_left hnm hgap.le]

/-- **Linear space for approximating the largest multiplicity.** For every fixed `0 < ε < 1/2`
there is `c > 0` such that every randomized streaming algorithm over `Fin n` with `s` bits of
memory that, on every nonempty stream of length at most `2n`, outputs `Y` with
`|Y - F*_∞| ≥ F*_∞ / 3` with probability less than `ε` uses `s ≥ c n` bits (N. Alon, Y. Matias and
M. Szegedy, J. Comput. System Sci. 58 (1999), Proposition 3.1). The source does not exclude the
empty stream; it is excluded here because there `F*_∞ = 0` and no output meets the strict
accuracy requirement; the source's proof only uses streams with `F*_∞ ∈ {1, 2}`.

Proof (the source's, in the public-randomness model): Alice and Bob share the seed as a public
coin. Alice runs the algorithm on the elements of `x` and sends the `s`-bit memory content. Bob
answers "disjoint" at once if `y = ∅`; otherwise the stream `x` followed by `y` is nonempty, and
he finishes the run on `y` and answers "intersect" iff the output is at least `4/3`. Since
`(2/3, 4/3)` and `(4/3, 8/3)` are disjoint, this is a public-coin protocol of cost `s + O(1)` with
error less than `ε`. So `s + O(1) ≥ randComplexity (disjFn n) ε = Ω(n)`
(`randComplexity_disjFn_ge`), and `s ≥ 1` for `n ≥ 1`, because one memory state cannot separate
the streams `[0]` and `[0, 0]`. -/
theorem space_lower_bound_maxFreq :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ c : ℝ, 0 < c ∧
      ∀ (n s : ℕ) (R : Type) [Fintype R] [Nonempty R] (A : StreamingAlgorithm (Fin n) R s),
        (∀ l : List (Fin n), l ≠ [] → l.length ≤ 2 * n →
          A.failProb (fun l y => |y - maxFreq l| < (maxFreq l : ℝ) / 3) l < ε) →
        c * n ≤ s := by
  intro ε hε hhalf
  obtain ⟨c, hc, h⟩ := clocked_space_lower_bound_maxFreq ε hε hhalf
  refine ⟨c, hc, fun n s R _ _ A hA => h n s R (.ofStreaming A) fun l hl0 hl => ?_⟩
  have hout : (ClockedAlgorithm.ofStreaming A).output = A.output :=
    funext₂ fun r _ => congrArg (A.out r) List.foldlIdx_const
  rw [ClockedAlgorithm.failProb, hout]
  exact hA l hl0 hl

end MathlibExt.Probability.Streaming
