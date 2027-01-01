/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.NumberTheory.ContinuedFractions.LagrangePeriodic
public import MathlibExt.NumberTheory.MallowsTree
public import MathlibExt.NumberTheory.MallowsRepresentation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching fractions of Mallows representations

`MetaMathlibExt.mallowsRep_ae_matchingFraction_one` shows that for almost every irrational
in the open unit interval the matching fraction is one at every fixed lag.

At each step we prefer the endpoint with smaller denominator, breaking ties to the left.
Following this preference leaves the preferred letter unchanged. Thus a mismatch at lag
`ℓ` requires an exception in a window of `ℓ + 1` letters. We weight gaps by a function
of the denominator ratio to get a summable bound on the measure of paths with a positive
proportion of exceptions. Borel–Cantelli then gives the limit.

Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25 (2025),
Article A78, Theorem 7.
-/

namespace MetaMathlibExt

open MeasureTheory Filter MallowsLetter Real
open scoped ENNReal

private abbrev Gap := (ℕ × ℕ) × (ℕ × ℕ)

private def preferredLetter (I : Gap) : MallowsLetter := if I.1.2 ≤ I.2.2 then L else R

private noncomputable def exceptions (x : ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => exceptions x n +
      if mallowsRep x n = preferredLetter (mallowsInterval x n) then 0 else 1

private noncomputable def width (I : Gap) := natPairToReal I.2 - natPairToReal I.1

private noncomputable def ratio (I : Gap) : ℝ :=
  if I.1.2 ≤ I.2.2 then (I.2.2 : ℝ) / I.1.2 else (I.1.2 : ℝ) / I.2.2

private def Regular (I : Gap) : Prop :=
  0 < I.1.2 ∧ 0 < I.2.2 ∧ (I.2.1 : ℝ) * I.1.2 - I.1.1 * (I.2.2 : ℝ) = 1

private lemma Regular.child {I : Gap} (h : Regular I) (d : MallowsLetter) :
    Regular (mallowsChild I d) := by
  obtain ⟨ha, hb, he⟩ := h
  cases d <;> simp only [mallowsChild, mallowsInsert] <;> split <;>
    simp only [Regular] <;> refine ⟨by omega, by omega, ?_⟩ <;> push_cast <;> linarith

private lemma Regular.length {I : Gap} (h : Regular I) :
    width I = 1 / ((I.1.2 : ℝ) * I.2.2) := by
  obtain ⟨ha, hb, he⟩ := h
  unfold width natPairToReal
  field_simp
  linarith

private lemma Regular.pos {I : Gap} (h : Regular I) : 0 < width I := by
  rw [h.length]
  obtain ⟨ha, hb, _⟩ := h
  positivity

private lemma Regular.one_le {I : Gap} (h : Regular I) : 1 ≤ ratio I := by
  obtain ⟨ha, hb, _⟩ := h
  unfold ratio
  split <;> rw [one_le_div (by positivity)] <;> exact_mod_cast (by omega : _ ≤ _)

private lemma Regular.other {I : Gap} (h : Regular I) {d : MallowsLetter}
    (hd : d ≠ preferredLetter I) : ratio (mallowsChild I d) ≤ 3 := by
  obtain ⟨ha, hb, _⟩ := h
  unfold preferredLetter at hd
  split at hd <;> cases d <;> try contradiction
  all_goals
    simp only [ratio, mallowsChild, mallowsInsert]
    split <;> simp only <;> split <;>
      rw [div_le_iff₀ (by positivity)] <;> push_cast <;> norm_cast <;> omega

-- Following the preferred endpoint preserves width times ratio.
private lemma Regular.preferred {I : Gap} (h : Regular I) :
    preferredLetter (mallowsChild I (preferredLetter I)) = preferredLetter I ∧
      ratio (mallowsChild I (preferredLetter I)) ≤ ratio I + 2 ∧
      width (mallowsChild I (preferredLetter I)) * ratio (mallowsChild I (preferredLetter I)) =
        width I * ratio I := by
  rw [(h.child _).length, h.length]
  obtain ⟨ha, hb, _⟩ := h
  unfold preferredLetter ratio
  by_cases hab : I.1.2 ≤ I.2.2
  · simp only [ite_eq_left hab, mallowsChild, mallowsInsert]
    split <;> simp only [ite_eq_left (show I.1.2 ≤ I.1.2 + I.2.2 by omega),
      ite_eq_left (show I.1.2 ≤ 2 * I.1.2 + I.2.2 by omega), true_and] <;>
      push_cast <;> constructor <;> field_simp <;> linarith
  · simp only [ite_eq_right hab, mallowsChild, mallowsInsert]
    split <;> simp only [ite_eq_right (show ¬ I.1.2 + 2 * I.2.2 ≤ I.2.2 by omega),
      ite_eq_right (show ¬ I.1.2 + I.2.2 ≤ I.2.2 by omega), true_and] <;>
      push_cast <;> constructor <;> field_simp <;> linarith

-- The cutoff keeps the potential bounded even on arbitrarily long runs.
private noncomputable def scale (k : ℕ) := exp (6 * (k : ℝ) + 2)

private noncomputable def cutoff (k : ℕ) (r : ℝ) := max (6 * (k : ℝ) + 2 - log r) 0

private noncomputable def potential (k : ℕ) (r : ℝ) := 2 * scale k - r * cutoff k r

private lemma scale_pos (k : ℕ) : 0 < scale k := exp_pos _

private lemma potential_bounds (k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    scale k ≤ potential k r ∧ potential k r ≤ 2 * scale k := by
  have hp : 0 < r := by linarith
  have hs := scale_pos k
  have hlog := log_le_sub_one_of_pos (div_pos hs hp)
  rw [log_div hs.ne' hp.ne', show log (scale k) = 6 * (k : ℝ) + 2 from log_exp _] at hlog
  have h : cutoff k r ≤ scale k / r :=
    max_le (by linarith) (by positivity)
  unfold potential
  exact ⟨by linarith [(le_div_iff₀' hp).mp h],
    sub_le_self _ (mul_nonneg hp.le (le_max_right _ _))⟩

private lemma potential_short (k : ℕ) {r : ℝ} (hr : 1 ≤ r) (hu : r ≤ 3) :
    exp (3 * k / scale k) * potential k r ≤ 2 * scale k := by
  have hs := scale_pos k
  have hp : 0 < r := by linarith
  have hc : 6 * (k : ℝ) ≤ cutoff k r :=
    le_max_of_le_left (by linarith [log_le_sub_one_of_pos hp])
  have hm := mul_le_mul hr hc (by positivity) hp.le
  rw [← le_div_iff₀' (exp_pos _), div_eq_mul_inv, ← exp_neg]
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(3 * k / scale k)))
    (show 0 ≤ 2 * scale k by positivity)
  apply le_trans _ he
  unfold potential
  rw [show 2 * scale k * (-(3 * k / scale k) + 1) = 2 * scale k - 6 * k by
    field_simp
    ring]
  linarith

private lemma cutoff_diff (k : ℕ) {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hu : s ≤ r + 2) :
    r * cutoff k r ≤ r * cutoff k s + 2 := by
  have hp : 0 < r := by linarith
  have hq : 0 < s := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at hl
  have hc : cutoff k r ≤ cutoff k s + 2 / r := by
    have hd := (div_le_div_of_nonneg_right hu hp.le)
    rw [add_div, div_self hp.ne'] at hd
    unfold cutoff
    exact max_le (by linarith [le_max_left (6 * (k : ℝ) + 2 - log s) 0])
      (add_nonneg (le_max_right _ _) (by positivity))
  have hm := mul_le_mul_of_nonneg_left hc hp.le
  rwa [mul_add, mul_div_cancel₀ _ hp.ne'] at hm

-- An exception multiplies the weight by exp (3k / A), where A = scale k.
-- The new ratio is at most three, so potential_short absorbs this factor.
private noncomputable def cost (k : ℕ) (I : Gap) (d : MallowsLetter) :=
  exp (3 * k * (if d = preferredLetter I then 0 else 1) / scale k) *
    (width (mallowsChild I d) * potential k (ratio (mallowsChild I d)))

private lemma cost_other (k : ℕ) {I : Gap} (h : Regular I) {d : MallowsLetter}
    (hd : d ≠ preferredLetter I) : cost k I d ≤ width (mallowsChild I d) * (2 * scale k) := by
  unfold cost
  rw [ite_eq_right hd, mul_one, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (potential_short k (h.child d).one_le (h.other hd))
    (h.child d).pos.le

private lemma cost_preferred (k : ℕ) {I : Gap} (h : Regular I) :
    cost k I (preferredLetter I) ≤ width (mallowsChild I (preferredLetter I)) * (2 * scale k) +
      width I * (2 - ratio I * cutoff k (ratio I)) := by
  obtain ⟨_, hu, he⟩ := h.preferred
  have hd := mul_le_mul_of_nonneg_left
    (cutoff_diff k h.one_le (h.child _).one_le hu) h.pos.le
  simp only [cost, ↓reduceIte, mul_zero, zero_div, exp_zero, one_mul, potential]
  rw [mul_sub, ← mul_assoc _ (ratio _) _, he]
  linarith

-- The three weighted widths together grow by at most a factor exp (2 / A).
-- After n steps, k times the exception count reaching n thus gives decay exp (-n / A).
private lemma cost_sum (k : ℕ) {I : Gap} (h : Regular I) :
    cost k I L + cost k I M + cost k I R ≤
      exp (2 / scale k) * (width I * potential k (ratio I)) := by
  have hw : width (mallowsChild I L) + width (mallowsChild I M) +
      width (mallowsChild I R) = width I := by
    simp only [width, mallowsChild]
    ring
  have hp := cost_preferred k h
  have hm := cost_other k h (d := M) (by unfold preferredLetter; split <;> decide)
  have hd : cost k I L + cost k I M + cost k I R ≤
      width I * (potential k (ratio I) + 2) := by
    have he := congrArg (fun x => x * (2 * scale k)) hw
    unfold potential
    have hdir : preferredLetter I = L ∨ preferredLetter I = R := by
      unfold preferredLetter
      split <;> simp
    rcases hdir with hl | hr
    · rw [hl] at hp
      linarith [cost_other k h (d := R) (by simp [hl])]
    · rw [hr] at hp
      linarith [cost_other k h (d := L) (by simp [hr])]
  apply hd.trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  have hs := scale_pos k
  have hb := (potential_bounds k h.one_le).1
  have ha := mul_le_mul_of_nonneg_right (add_one_le_exp (2 / scale k)) (hs.le.trans hb)
  have he := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 / scale k by positivity)
  rw [div_mul_cancel₀ _ hs.ne'] at he
  linarith

private noncomputable def cell (I : Gap) := Set.Ico (natPairToReal I.1) (natPairToReal I.2)

private lemma choose_mem {x : ℝ} {I : Gap} (hx : x ∈ cell I) :
    x ∈ cell (mallowsChild I (mallowsChoose x I)) := by
  unfold mallowsChoose
  split
  · exact ⟨hx.1, by assumption⟩
  · split
    · exact ⟨le_of_not_gt (by assumption), by assumption⟩
    · exact ⟨le_of_not_gt (by assumption), hx.2⟩

-- At depth m the prefix has j exceptions. Test the count at depth t against the threshold.
private def tailSet (k t m j : ℕ) (I : Gap) : Set ℝ :=
  {x | x ∈ cell I ∧ mallowsInterval x m = I ∧ exceptions x m = j ∧ t ≤ k * exceptions x t}

private noncomputable def factor (k t j n : ℕ) : ℝ :=
  exp ((3 * k * j + 2 * n - 3 * t) / scale k)

private lemma tail_bound (k t n m j : ℕ) {I : Gap} (h : Regular I) (ht : m + n = t) :
    volume (tailSet k t m j I) ≤
      ENNReal.ofReal (factor k t j n * (width I * potential k (ratio I))) := by
  induction n generalizing m j I with
  | zero =>
    have hs : 1 ≤ scale k := one_le_exp (by positivity)
    have hp := hs.trans (potential_bounds k h.one_le).1
    by_cases hj : t ≤ k * j
    · have hj' : (t : ℝ) ≤ k * (j : ℝ) := by exact_mod_cast hj
      have hf : 1 ≤ factor k t j 0 := by
        apply one_le_exp
        apply div_nonneg _ (scale_pos k).le
        push_cast
        linarith
      apply (measure_mono (show tailSet k t m j I ⊆ cell I from fun _ hx => hx.1)).trans
      rw [cell, volume_Ico]
      apply ENNReal.ofReal_le_ofReal
      change width I ≤ _
      exact (le_mul_of_one_le_right h.pos.le hp).trans
        (le_mul_of_one_le_left (mul_nonneg h.pos.le (zero_le_one.trans hp)) hf)
    · have hem : tailSet k t m j I = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨_, _, hx, he⟩
        rw [← ht, Nat.add_zero, hx] at he
        exact hj (by omega)
      rw [hem, measure_empty]
      exact zero_le
  | succ n ih =>
    let S := fun d =>
      tailSet k t (m + 1) (j + if d = preferredLetter I then 0 else 1) (mallowsChild I d)
    have hsub : tailSet k t m j I ⊆ S L ∪ S M ∪ S R := by
      rintro x ⟨hc, hi, hj, hx⟩
      have hd : mallowsRep x m = mallowsChoose x I := by rw [mallowsRep, hi]
      have hs : x ∈ S (mallowsChoose x I) := by
        refine ⟨choose_mem hc, ?_, ?_, hx⟩
        · rw [mallowsInterval, hi]
        · rw [exceptions, hj, hd, hi]
      cases he : mallowsChoose x I <;> rw [he] at hs
      · exact Or.inl (Or.inl hs)
      · exact Or.inl (Or.inr hs)
      · exact Or.inr hs
    have hb (d : MallowsLetter) :
        volume (S d) ≤ ENNReal.ofReal (factor k t j n * cost k I d) := by
      apply (ih (m + 1) (j + if d = preferredLetter I then 0 else 1) (h.child d) (by omega)).trans
      apply le_of_eq
      unfold cost factor
      rw [← mul_assoc (exp _) (exp _), ← exp_add]
      congr 3
      split <;> push_cast <;> ring
    have hn (d : MallowsLetter) : 0 ≤ factor k t j n * cost k I d := by
      have hp := (scale_pos k).trans_le (potential_bounds k (h.child d).one_le).1
      have hw := (h.child d).pos
      unfold cost factor
      positivity
    apply (measure_mono hsub).trans
    apply (measure_union_le _ _).trans
    apply (add_le_add ((measure_union_le _ _).trans (add_le_add (hb L) (hb M))) (hb R)).trans
    rw [← ENNReal.ofReal_add (hn L) (hn M),
      ← ENNReal.ofReal_add (add_nonneg (hn L) (hn M)) (hn R), ← mul_add, ← mul_add]
    apply ENNReal.ofReal_le_ofReal
    have he : factor k t j (n + 1) = factor k t j n * exp (2 / scale k) := by
      unfold factor
      rw [← exp_add]
      push_cast
      congr 1
      ring
    rw [he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cost_sum k h) (exp_pos _).le

private def bad (k n : ℕ) : Set ℝ :=
  {x | x ∈ Set.Ioo 0 1 ∧ n ≤ k * exceptions x n}

private lemma bad_bound (k n : ℕ) :
    volume (bad k n) ≤ ENNReal.ofReal (exp (-1 / scale k) ^ n * (2 * scale k)) := by
  let root : Gap := ((0, 1), (1, 1))
  have h : Regular root := by norm_num [root, Regular]
  have hs : bad k n ⊆ tailSet k n 0 0 root := by
    rintro x ⟨⟨hl, hr⟩, hx⟩
    exact ⟨by simpa [cell, root, natPairToReal] using And.intro hl.le hr, rfl, rfl, hx⟩
  apply (measure_mono hs).trans
  apply (tail_bound k n n 0 0 h (zero_add n)).trans
  apply ENNReal.ofReal_le_ofReal
  have he : factor k n 0 n = exp (-1 / scale k) ^ n := by
    unfold factor
    rw [← exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [he, show width root = 1 by norm_num [root, width, natPairToReal], one_mul]
  exact mul_le_mul_of_nonneg_left (potential_bounds k h.one_le).2 (by positivity)

private lemma ae_few (k : ℕ) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ᶠ n in atTop, k * exceptions x n < n := by
  have hs := scale_pos k
  have hg : Summable fun n : ℕ => exp (-1 / scale k) ^ n * (2 * scale k) := by
    apply Summable.mul_right
    apply summable_geometric_of_lt_one (exp_pos _).le
    exact exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hs)
  have hb : ∑' n, volume (bad k n) ≠ ∞ :=
    ne_top_of_le_ne_top hg.tsum_ofReal_lt_top.ne (tsum_le_tsum (bad_bound k))
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (ae_eventually_notMem hb)] with x hx he
  filter_upwards [he] with n hn
  exact lt_of_not_ge fun hf => hn ⟨hx, hf⟩

private lemma exceptions_mono (x : ℝ) : Monotone (exceptions x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [exceptions]
  exact Nat.le_add_right _ _

private lemma regular_interval (x : ℝ) (i : ℕ) : Regular (mallowsInterval x i) := by
  induction i with
  | zero => norm_num [mallowsInterval, Regular]
  | succ i ih => exact ih.child _

private lemma constant_run (x : ℝ) (i ℓ : ℕ)
    (he : exceptions x i = exceptions x (i + ℓ + 1)) :
    mallowsRep x (i + ℓ) = preferredLetter (mallowsInterval x i) := by
  induction ℓ generalizing i with
  | zero =>
    rw [Nat.add_zero, exceptions] at he
    split at he
    · assumption
    · omega
  | succ ℓ ih =>
    have hi : exceptions x i = exceptions x (i + 1) := by
      apply le_antisymm (exceptions_mono x (by omega))
      rw [he]
      exact exceptions_mono x (by omega)
    have hl : mallowsRep x i = preferredLetter (mallowsInterval x i) := by
      rw [exceptions] at hi
      split at hi
      · assumption
      · omega
    rw [show i + ℓ.succ = i + 1 + ℓ by omega] at he ⊢
    rw [ih (i + 1) (hi.symm.trans he), mallowsInterval]
    change preferredLetter (mallowsChild _ (mallowsRep x i)) = _
    rw [hl, (regular_interval x i).preferred.1]

open Finset

-- Sum the change in the exception count over all windows. The interior terms cancel.
private lemma match_count (x : ℝ) (n ℓ : ℕ) :
    n ≤ (ℓ + 1) * exceptions x (n + (ℓ + 1)) +
      ((range n).filter fun i => mallowsRep x i = mallowsRep x (i + ℓ)).card := by
  have hi (i : ℕ) : exceptions x i + 1 ≤ exceptions x (i + (ℓ + 1)) +
      if mallowsRep x i = mallowsRep x (i + ℓ) then 1 else 0 := by
    rcases (exceptions_mono x (Nat.le_add_right i (ℓ + 1))).eq_or_lt with he | ht
    · have he' : exceptions x i = exceptions x (i + 1) := by
        apply le_antisymm (exceptions_mono x (by omega))
        rw [he]
        exact exceptions_mono x (by omega)
      have hi : mallowsRep x i = preferredLetter (mallowsInterval x i) := constant_run x i 0 he'
      rw [constant_run x i ℓ he, ite_eq_left hi, he]
    · omega
  have ha := sum_le_sum (s := range n) (fun i _ => hi i)
  rw [sum_add_distrib, sum_add_distrib, sum_boole, Nat.cast_id, sum_const, smul_eq_mul,
    card_range, mul_one] at ha
  have hb := sum_range_add (exceptions x) (ℓ + 1) n
  rw [Nat.add_comm (ℓ + 1) n, sum_range_add, sum_congr rfl
    (fun i (_ : i ∈ range n) => congrArg (exceptions x) (Nat.add_comm (ℓ + 1) i))] at hb
  have hc : ∑ i ∈ range (ℓ + 1), exceptions x (n + i) ≤
      (ℓ + 1) * exceptions x (n + (ℓ + 1)) := by
    simpa only [sum_const, smul_eq_mul, card_range] using
      (sum_le_sum (s := range (ℓ + 1)) fun i hi =>
        exceptions_mono x (Nat.add_le_add_left (mem_range.mp hi).le n))
  omega

/-- **Matching fractions of almost every Mallows representation.** For almost every irrational
$\alpha \in (0, 1)$, with respect to Lebesgue measure, the Mallows representation
$M(\alpha) = M_0(\alpha) M_1(\alpha) M_2(\alpha) \cdots$ satisfies, for every $\ell \ge 0$,

$$\lim_{n \to \infty} \frac{|\{i < n : M_i(\alpha) = M_{i+\ell}(\alpha)\}|}{n} = 1,$$

that is, its $\ell$-th matching fraction is $1$.

For $\ell = 0$ the statement is trivial; the source states it for $\ell \ge 1$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Theorem 7 (`integers-2025-A78-thm-7`). -/
public theorem mallowsRep_ae_matchingFraction_one :
    ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)), Irrational α → ∀ ℓ : ℕ,
      Filter.Tendsto (fun n : ℕ => ((((Finset.range n).filter fun i =>
          mallowsRep α i = mallowsRep α (i + ℓ)).card : ℕ) : ℝ) / n) Filter.atTop (nhds 1)
    := by
  filter_upwards [ae_all_iff.mpr ae_few] with x hx
  intro _ ℓ
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * ((ℓ : ℝ) + 1) / (1 - a))
    have ha' : 0 < 1 - a := by linarith
    have hk' := (div_lt_iff₀ ha').mp hk
    have he : ∀ᶠ n : ℕ in atTop,
        k * exceptions x (n + (ℓ + 1)) < n + (ℓ + 1) :=
      (tendsto_atTop_mono (fun n => Nat.le_add_right n (ℓ + 1)) tendsto_id).eventually (hx k)
    filter_upwards [he, eventually_ge_atTop (ℓ + 1)] with n hn hl
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hb : (k : ℝ) * exceptions x (n + (ℓ + 1)) < 2 * (n : ℝ) := by
      exact_mod_cast (by omega : k * exceptions x (n + (ℓ + 1)) < 2 * n)
    have hc' := (Nat.cast_le (α := ℝ)).mpr (match_count x n ℓ)
    push_cast at hc'
    apply (lt_div_iff₀ hn').mpr
    have hd := mul_le_mul_of_nonneg_right hk'.le (Nat.cast_nonneg (α := ℝ)
      (exceptions x (n + (ℓ + 1))))
    linarith [mul_lt_mul_of_pos_right hb ha']
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hc := card_filter_le (range n) (fun i => mallowsRep x i = mallowsRep x (i + ℓ))
    rw [card_range] at hc
    apply lt_of_le_of_lt _ hb
    rw [div_le_one (by positivity)]
    exact_mod_cast hc

end MetaMathlibExt
