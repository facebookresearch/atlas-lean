/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Motifs.PWM
public import MathlibExt.Data.Fintype.Oscillation
public import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Algebra.Order.Rearrangement

/-!
# Good prefixes of a position weight matrix

For i.i.d. letters with a nonnegative, normalized background law, a threshold above the
full worst score has a tail probability given by the sum over first guarantees. At or below
the worst score all words pass already at the empty prefix. Cuts range from `0` to `m`;
column `j : Fin m` advances from cut `j.castSucc` to cut `j.succ`.

Reference: H. Touzet and J.-S. Varré, *Efficient and accurate P-value computation for
Position Weight Matrices*, Algorithms for Molecular Biology 2 (2007), 15,
Definitions 1–2 and Lemmas 2–7. <https://doi.org/10.1186/1748-7188-2-15>
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Motifs.PWM.GoodWord

open Finset Cslib.MachineLearning.LatentVariable.ExpectationMaximization

variable {α : Type*} {m : ℕ}

/-- The columns left after reading `k` letters (in particular none at the last cut). -/
def remaining (k : Fin (m + 1)) : Finset (Fin m) := univ.filter (fun j => k.val ≤ j.val)

variable [Fintype α] [Nonempty α]

/-- Worst score on a set of columns: sum of their minima. Use `remaining k` for a suffix
or its complement for the corresponding prefix. The sum on an empty slice is zero. -/
noncomputable def worst (W : Fin m → α → ℝ) (J : Finset (Fin m)) : ℝ :=
  ∑ j ∈ J, univ.inf' univ_nonempty (W j)

/-- Best score on a set of columns: sum of their maxima. -/
noncomputable def best (W : Fin m → α → ℝ) (J : Finset (Fin m)) : ℝ :=
  ∑ j ∈ J, univ.sup' univ_nonempty (W j)

private theorem remaining_step (j : Fin m) :
    remaining j.castSucc = insert j (remaining j.succ) := by
  ext i
  simp only [remaining, mem_filter, mem_univ, true_and, mem_insert, Fin.val_castSucc,
    Fin.val_succ, Fin.ext_iff]
  omega

@[simp] private lemma remaining_zero : remaining (0 : Fin (m + 1)) = univ := by
  simp [remaining]

@[simp] private lemma remaining_last : remaining (Fin.last m) = ∅ := by
  ext j
  simp [remaining, j.isLt.not_ge]

private lemma not_mem_remaining (j : Fin m) : j ∉ remaining j.succ := by simp [remaining]

private lemma worst_step (W : Fin m → α → ℝ) (j : Fin m) :
    worst W (remaining j.castSucc) =
      univ.inf' univ_nonempty (W j) + worst W (remaining j.succ) := by
  rw [remaining_step, worst, sum_insert (not_mem_remaining j), worst]

private lemma best_step (W : Fin m → α → ℝ) (j : Fin m) :
    best W (remaining j.castSucc) = univ.sup' univ_nonempty (W j) + best W (remaining j.succ) := by
  rw [remaining_step, best, sum_insert (not_mem_remaining j), best]

omit [Fintype α] [Nonempty α] in
private lemma score_take_step (W : Fin m → α → ℝ) (w : Fin m → α) (j : Fin m) :
    score (Fin.take j.succ j.succ.is_le W) (Fin.take j.succ j.succ.is_le w) =
      score (Fin.take j.castSucc j.castSucc.is_le W) (Fin.take j.castSucc j.castSucc.is_le w) +
        W j (w j) := by
  unfold score
  exact Fin.sum_univ_castSucc _

-- Replacing the next minimum by the observed letter can only raise the guaranteed score.
private noncomputable def floorAt (W : Fin m → α → ℝ) (w : Fin m → α) (k : Fin (m + 1)) : ℝ :=
  score (Fin.take k k.is_le W) (Fin.take k k.is_le w) + worst W (remaining k)

private lemma floorAt_mono (W : Fin m → α → ℝ) (w : Fin m → α) : Monotone (floorAt W w) := by
  refine Fin.monotone_iff_le_succ.mpr fun j => ?_
  simp only [floorAt, score_take_step, worst_step W j]
  linarith [inf'_le (W j) (mem_univ (w j))]

@[simp] private lemma floorAt_zero (W : Fin m → α → ℝ) (w : Fin m → α) :
    floorAt W w 0 = worst W univ := by
  have h : score (Fin.take 0 (Nat.zero_le m) W) (Fin.take 0 (Nat.zero_le m) w) = 0 := by
    change (∑ i : Fin 0, _) = 0
    simp
  rw [floorAt, remaining_zero]
  exact (congrArg (· + worst W univ) h).trans (zero_add _)

@[simp] private lemma floorAt_last (W : Fin m → α → ℝ) (w : Fin m → α) :
    floorAt W w (Fin.last m) = score W w := by
  rw [floorAt, remaining_last, worst, sum_empty, add_zero]
  rfl

/-- The two tests of Definition 2 on the previous score `s` and the next letter `b`:
no guarantee before the letter, but a guarantee afterwards. -/
def Crosses (W : Fin m → α → ℝ) (t : ℝ) (j : Fin m) (s : ℝ) (b : α) : Prop :=
  s < t - worst W (remaining j.castSucc) ∧ t - worst W (remaining j.succ) ≤ s + W j b

/-- A positive-length prefix is good when its last letter first guarantees the threshold. -/
def IsGood (W : Fin m → α → ℝ) (t : ℝ) (j : Fin m) (u : Fin (j.val + 1) → α) : Prop :=
  Crosses W t j (score (Fin.take j.castSucc j.castSucc.is_le W) (Fin.init u)) (u (Fin.last j.val))

private lemma good_iff (W : Fin m → α → ℝ) (t : ℝ) (j : Fin m) (w : Fin m → α) :
    IsGood W t j (Fin.take j.succ j.succ.is_le w) ↔
      floorAt W w j.castSucc < t ∧ t ≤ floorAt W w j.succ := by
  unfold IsGood Crosses floorAt
  rw [score_take_step]
  exact and_congr lt_sub_iff_add_lt sub_le_iff_le_add

/-- Every full extension of a good prefix passes the threshold (Lemma 3). -/
theorem le_score_of_isGood {W : Fin m → α → ℝ} {t : ℝ} {j : Fin m} {w : Fin m → α}
    (h : IsGood W t j (Fin.take j.succ j.succ.is_le w)) : t ≤ score W w := by
  rw [← floorAt_last W w]
  exact ((good_iff W t j w).mp h).2.trans (floorAt_mono W w (Fin.le_last _))

/-- A passing word has exactly one good prefix when the empty prefix does not guarantee
success (Lemma 4 with its necessary initial condition). -/
theorem existsUnique_isGood {W : Fin m → α → ℝ} {t : ℝ} (ht : worst W univ < t)
    (w : Fin m → α) (hw : t ≤ score W w) : ∃! j, IsGood W t j (Fin.take j.succ j.succ.is_le w) := by
  classical
  let S := univ.filter (fun k => t ≤ floorAt W w k)
  have hS : S.Nonempty := ⟨Fin.last m, mem_filter.mpr ⟨mem_univ _, by simpa using hw⟩⟩
  let k := S.min' hS
  have hk : t ≤ floorAt W w k := (mem_filter.mp (S.min'_mem hS)).2
  have hn : k ≠ 0 := fun e => ht.not_ge (by simpa [e] using hk)
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hn
  have hprev : floorAt W w j.castSucc < t := by
    by_contra! h
    have hle := S.min'_le _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    change k ≤ j.castSucc at hle
    rw [← hj] at hle
    exact Fin.castSucc_lt_succ.not_ge hle
  refine ⟨j, (good_iff ..).mpr ⟨hprev, hj ▸ hk⟩, ?_⟩
  intro i hi
  obtain ⟨hi₀, hi₁⟩ := (good_iff ..).mp hi
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hprev.not_ge (hi₁.trans (floorAt_mono W w (by exact h))))
  · exact h
  · exact False.elim (hi₀.not_ge ((hj ▸ hk).trans (floorAt_mono W w (by exact h))))

/-- At or below the worst score, even the empty prefix guarantees success; no positive
prefix can be the first one to do so. -/
theorem not_isGood_of_le_worst {W : Fin m → α → ℝ} {t : ℝ} (ht : t ≤ worst W univ)
    (w : Fin m → α) (j : Fin m) : ¬IsGood W t j (Fin.take j.succ j.succ.is_le w) := by
  intro h
  rw [← floorAt_zero W w] at ht
  exact ((good_iff ..).mp h).1.not_ge (ht.trans (floorAt_mono W w (Fin.zero_le _)))

section Distribution

open scoped Classical in
/-- Background-weighted mass of all words tied at score `s`. When `IsDist p`, this is
`Q(W,s)`, the probability that the score equals `s`. -/
noncomputable def scoreMass (p : α → ℝ) (W : Fin m → α → ℝ) (s : ℝ) : ℝ :=
  ∑ w with score W w = s, bgLik p w

/-- Background-weighted mass of full words whose score is at least `t`. When `IsDist p`, this
is the probability of passing the threshold. -/
noncomputable def tail (p : α → ℝ) (W : Fin m → α → ℝ) (t : ℝ) : ℝ :=
  ∑ w with t ≤ score W w, bgLik p w

/-- All attainable scores of a matrix, even scores attained only by zero-mass words. -/
noncomputable def attainable (W : Fin m → α → ℝ) : Finset ℝ := univ.image (score W)

omit [Nonempty α] in
/-- On integer entries and an integer score, the real score fiber agrees with `scoreDist`. -/
theorem scoreMass_intCast (p : α → ℝ) (M : Fin m → α → ℤ) (s : ℤ) :
    scoreMass p (fun i b => (M i b : ℝ)) s = scoreDist p M s := by
  rw [scoreMass, scoreDist_apply]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  simp only [score, ← Int.cast_sum, Int.cast_inj]

omit [Nonempty α] in
/-- On integer entries and an integer threshold, `tail` agrees with the convolution sum
`pValue` for arbitrary weights `p`; it is a probability when `IsDist p`. -/
theorem tail_intCast (p : α → ℝ) (M : Fin m → α → ℤ) (t : ℤ) :
    tail p (fun i b => (M i b : ℝ)) t = pValue p M t := by
  rw [tail, pValue_eq]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  simp only [score, ← Int.cast_sum, Int.cast_le]

/-- For a normalized nonnegative background law, a threshold at or below the worst possible
score has tail probability one: every full word passes. -/
theorem tail_eq_one_of_le_worst {p : α → ℝ} (hp : IsDist p) {W : Fin m → α → ℝ} {t : ℝ}
    (ht : t ≤ worst W univ) : tail p W t = 1 := by
  rw [tail, filter_true_of_mem, sum_bgLik hp]
  intro w _
  exact ht.trans (sum_le_sum fun j _ => inf'_le (W j) (mem_univ (w j)))

open scoped Classical in
/-- Background-weighted mass of first crossings at column `j`, grouped by the preceding prefix
score and next letter. When `IsDist p`, this is the probability of first crossing at `j`. -/
noncomputable def crossingMass (p : α → ℝ) (W : Fin m → α → ℝ) (t : ℝ) (j : Fin m) : ℝ :=
  ∑ b, ∑ s ∈ attainable (Fin.take j.castSucc j.castSucc.is_le W) with Crosses W t j s b,
    scoreMass p (Fin.take j.castSucc j.castSucc.is_le W) s * p b

open scoped Classical in
private lemma crossingMass_eq_words (p : α → ℝ) (W : Fin m → α → ℝ) (t : ℝ) (j : Fin m) :
    crossingMass p W t j = ∑ b, ∑ u,
      if Crosses W t j (score (Fin.take j.castSucc j.castSucc.is_le W) u) b
        then bgLik p u * p b else 0 := by
  classical
  unfold crossingMass
  refine sum_congr rfl fun b _ => ?_
  let V := Fin.take j.castSucc j.castSucc.is_le W
  let S := (attainable V).filter (fun s => Crosses W t j s b)
  change ∑ s ∈ S, scoreMass p V s * p b = _
  simp only [scoreMass, sum_mul]
  rw [sum_fiberwise_eq_sum_filter, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  have hu : score V u ∈ attainable V := mem_image_of_mem (score V) (mem_univ u)
  simp only [S, mem_filter, hu, true_and, V]

-- Weight of the prefixes at cut `k` that already guarantee the threshold.
private noncomputable def guaranteed (p : α → ℝ) (W : Fin m → α → ℝ) (t : ℝ)
    (k : Fin (m + 1)) : ℝ := tail p (Fin.take k k.is_le W) (t - worst W (remaining k))

omit [Nonempty α] in
private lemma tail_snoc (p : α → ℝ) (W : Fin m → α → ℝ) (z : ℝ) (j : Fin m) :
    tail p (Fin.take j.succ j.succ.is_le W) z = ∑ b, ∑ u : Fin j.val → α,
      if z ≤ score (Fin.take j.castSucc j.castSucc.is_le W) u + W j b
        then bgLik p u * p b else 0 := by
  classical
  rw [tail, sum_filter]
  let f (w : Fin (j.val + 1) → α) :=
    if z ≤ score (Fin.take j.succ j.succ.is_le W) w then bgLik p w else 0
  change ∑ w, f w = _
  rw [← (Fin.snocEquiv (fun _ : Fin (j.val + 1) => α)).sum_comp f, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => ?_
  let v := Fin.snoc (α := fun _ : Fin (j.val + 1) => α) u b
  have hs : score (Fin.take j.succ j.succ.is_le W) v =
      score (Fin.take j.castSucc j.castSucc.is_le W) u + W j b := by
    calc _ = (∑ i : Fin j.val, Fin.take j.succ j.succ.is_le W i.castSucc (v i.castSucc)) +
        Fin.take j.succ j.succ.is_le W (Fin.last _) (v (Fin.last _)) :=
          Fin.sum_univ_castSucc (fun i => Fin.take j.succ j.succ.is_le W i (v i))
      _ = _ := by simp only [v, Fin.snoc_castSucc, Fin.snoc_last]; rfl
  have hp : bgLik p v = bgLik p u * p b := by
    calc _ = (∏ i : Fin j.val, p (v i.castSucc)) * p (v (Fin.last _)) :=
            Fin.prod_univ_castSucc (fun i => p (v i))
      _ = _ := by simp only [v, Fin.snoc_castSucc, Fin.snoc_last]; rfl
  change (if z ≤ score (Fin.take j.succ j.succ.is_le W) v then bgLik p v else 0) = _
  rw [hs, hp]

private lemma guaranteed_step {p : α → ℝ} (hp : IsDist p) (W : Fin m → α → ℝ) (t : ℝ)
    (j : Fin m) : guaranteed p W t j.succ = guaranteed p W t j.castSucc + crossingMass p W t j := by
  classical
  let V := Fin.take j.castSucc j.castSucc.is_le W
  let z := t - worst W (remaining j.castSucc)
  have hprev : guaranteed p W t j.castSucc = ∑ b, ∑ u,
      if z ≤ score V u then bgLik p u * p b else 0 := by
    calc _ = (∑ u with z ≤ score V u, bgLik p u) * ∑ b, p b := by rw [hp.2, mul_one]; rfl
      _ = _ := by simp only [mul_sum, sum_mul, sum_filter, ite_mul, zero_mul]
  rw [hprev, crossingMass_eq_words, ← sum_add_distrib, guaranteed, tail_snoc]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  change (if _ ≤ score V u + W j b then _ else _) =
    (if z ≤ score V u then _ else _) + (if Crosses W t j (score V u) b then _ else _)
  by_cases h : z ≤ score V u
  · have hnext : t - worst W (remaining j.succ) ≤ score V u + W j b := by
      dsimp only [z] at h
      rw [worst_step] at h
      linarith [inf'_le (W j) (mem_univ b)]
    have hn : ¬Crosses W t j (score V u) b := fun hcross => h.not_gt hcross.1
    rw [ite_eq_left hnext, ite_eq_left h, ite_eq_right hn, add_zero]
  · simp only [Crosses, ← show z = t - worst W (remaining j.castSucc) from rfl,
      lt_of_not_ge h, true_and, h, ite_false, zero_add]

/-- **Good-word decomposition of the PWM p-value** (Lemma 5). For i.i.d. letters with law `p`
satisfying `IsDist p` and threshold above the full worst score, the tail probability is the
sum of first-crossing masses: each prior score fiber contributes its mass times the probability
of the crossing letter. -/
theorem tail_eq_sum_crossingMass {p : α → ℝ} (hp : IsDist p) (W : Fin m → α → ℝ) {t : ℝ}
    (ht : worst W univ < t) : tail p W t = ∑ j, crossingMass p W t j := by
  let G := guaranteed p W t
  have h0 : G 0 = 0 := by
    change tail p (Fin.take 0 (Nat.zero_le m) W) (t - worst W (remaining 0)) = 0
    rw [remaining_zero, tail, sum_filter]
    refine sum_eq_zero fun u _ => ite_eq_right ?_
    have hs : score (Fin.take 0 (Nat.zero_le m) W) u = 0 := by
      change (∑ i : Fin 0, _) = 0
      simp
    linarith
  have hm : G (Fin.last m) = tail p W t := by
    simp only [G, guaranteed, remaining_last, worst, sum_empty, sub_zero]
    rfl
  have hstep (j : Fin m) : G j.succ = G j.castSucc + crossingMass p W t j :=
    guaranteed_step hp W t j
  have h := (Fin.sum_univ_succ G).symm.trans (Fin.sum_univ_castSucc G)
  rw [h0, zero_add, hm] at h
  simp only [hstep, sum_add_distrib] at h
  linarith

omit [Nonempty α] in
/-- Width zero has just the empty word, of mass one and score zero. -/
theorem tail_empty (p : α → ℝ) (W : Fin 0 → α → ℝ) (t : ℝ) :
    tail p W t = if t ≤ 0 then 1 else 0 := by
  by_cases h : t ≤ 0 <;> simp [tail, score, bgLik, h]

end Distribution

/-- If a word finishes in the target interval, its prefix score lies in the lookahead
interval (Lemma 2). The converse need not hold: attainable suffix scores can have gaps. -/
theorem score_take_mem_Icc (W : Fin m → α → ℝ) (w : Fin m → α) (k : Fin (m + 1))
    {a b : ℝ} (hw : score W w ∈ Set.Icc a b) :
    score (Fin.take k k.is_le W) (Fin.take k k.is_le w) ∈
      Set.Icc (a - best W (remaining k)) (b - worst W (remaining k)) := by
  let U (i : Fin (m + 1)) :=
    score (Fin.take i i.is_le W) (Fin.take i i.is_le w) + best W (remaining i)
  have hU : Antitone U := by
    refine Fin.antitone_iff_succ_le.mpr fun j => ?_
    simp only [U, score_take_step, best_step W j]
    linarith [le_sup' (W j) (mem_univ (w j))]
  have hlast : U (Fin.last m) = score W w := by
    dsimp only [U]
    rw [remaining_last, best, sum_empty, add_zero]
    rfl
  have lo := hU (Fin.le_last k)
  have hi := floorAt_mono W w (Fin.le_last k)
  rw [hlast] at lo
  rw [floorAt_last] at hi
  exact ⟨sub_le_iff_le_add.mpr (hw.1.trans lo), le_sub_iff_add_le.mpr (hi.trans hw.2)⟩

omit [Nonempty α] in
/-- Reindexing columns preserves each score fiber's total weight (Lemma 6). Using the same
letter weights `p` at every position preserves the product weight under reindexing. -/
theorem scoreMass_perm (p : α → ℝ) (W : Fin m → α → ℝ) (π : Equiv.Perm (Fin m)) (s : ℝ) :
    scoreMass p (W ∘ π) s = scoreMass p W s := by
  classical
  let e := π.symm.arrowCongr (Equiv.refl α)
  let f (w : Fin m → α) := if score (W ∘ π) w = s then bgLik p w else 0
  simp only [scoreMass, sum_filter]
  change ∑ w, f w = _
  rw [← e.sum_comp f]
  refine sum_congr rfl fun w _ => ?_
  change (if (∑ i, W (π i) (w (π i))) = s then ∏ i, p (w (π i)) else 0) = _
  rw [Equiv.sum_comp π (fun i => W i (w i)), Equiv.prod_comp π (fun i => p (w i))]
  rfl

/-- The spread of a column: largest score minus smallest score. -/
noncomputable abbrev spread (c : α → ℝ) : ℝ := Fintype.oscillation c

/-- Sum, over all nonempty prefix lengths, of the upper endpoint of the useful-score
bound minus its lower endpoint. For `a ≤ b` these are real interval widths, not counts
of attainable scores or running times. -/
noncomputable def totalRangeWidth (W : Fin m → α → ℝ) (a b : ℝ) : ℝ :=
  ∑ j : Fin m, ((b - worst W (remaining j.succ)) - (a - best W (remaining j.succ)))

/-- A column contributes its spread at every positive cut strictly preceding that column. -/
theorem totalRangeWidth_eq (W : Fin m → α → ℝ) (a b : ℝ) :
    totalRangeWidth W a b = m * (b - a) + ∑ j, (j.val : ℝ) * spread (W j) := by
  have hterm (j : Fin m) : (b - worst W (remaining j.succ)) - (a - best W (remaining j.succ)) =
      (b - a) + ∑ i ∈ remaining j.succ, spread (W i) := by
    simp only [best, worst, spread, Fintype.oscillation, sum_sub_distrib]
    ring
  simp only [totalRangeWidth, hterm, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  congr 1
  simp only [remaining, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  change (∑ i : Fin m, if i < j then spread (W j) else 0) = _
  rw [← sum_filter]
  have hs : univ.filter (· < j) = Iio j := by ext; simp
  simp [hs, Fin.card_Iio, nsmul_eq_mul]

/-- **Descending spreads minimize total range width** for a target interval `a ≤ b` (Lemma 7).
Ties need no tie-break rule. The endpoint-difference inequality holds for any `a`, `b`. -/
theorem totalRangeWidth_le_perm (W : Fin m → α → ℝ) (a b : ℝ)
    (hs : Antitone (fun j => spread (W j))) (π : Equiv.Perm (Fin m)) :
    totalRangeWidth W a b ≤ totalRangeWidth (W ∘ π) a b := by
  rw [totalRangeWidth_eq, totalRangeWidth_eq]
  have hpos : Monotone (fun j : Fin m => (j.val : ℝ)) := fun _ _ h => Nat.cast_le.mpr h
  exact add_le_add_right ((hpos.antivary hs).sum_mul_le_sum_mul_comp_perm (σ := π)) _

end Cslib.Bioinformatics.Motifs.PWM.GoodWord
