/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardinessDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# SAT reduces to total tardiness in the two-machine unit robot flow shop

`satDec_polyManyOneRed_robotFlowShopUnitTotalTardiness` reduces via binary PARTITION.
A central transport and a pair of transports per entry suffice. A lower bound charges
the central position at half rate and the later positions at full rate. The due dates
force equality only when the centre finishes on time with no slack and each later
position takes one job from its prescribed pair.

The scheduling problem is classified by P. Brucker and S. Knust in *Complexity results
for scheduling problems*, class `f_1ro`, citing S. Knust, *Shop-scheduling problems with
transportation* (1999). The robot model is that of J. Hurink and S. Knust (2001).
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardiness

open Finset Partition
open RobotFlowShopUnitWeightedTardiness (IsUnitRobotFlowShopSchedule)

/-! ### Packing a permutation of positive transports -/

private def finish {m : ℕ} (p : Fin m → ℕ) (i : Fin m) := ∑ j ∈ Iic i, p j

private theorem finish_eq {m : ℕ} (p : Fin m → ℕ) (i : Fin m) :
    finish p i = (∑ j ∈ Iio i, p j) + p i := by
  have h : Iic i = insert i (Iio i) := by ext j; simp [le_iff_eq_or_lt]
  rw [finish, h, sum_insert (by simp), add_comm]

private theorem finish_sep {m : ℕ} (p : Fin m → ℕ) {i j : Fin m} (h : i < j) :
    finish p i + p j ≤ finish p j := by
  rw [finish_eq p j]
  exact Nat.add_le_add_right (sum_le_sum_of_subset fun k hk =>
    mem_Iio.mpr ((mem_Iic.mp hk).trans_lt h)) _

private theorem packed_iff {m : ℕ} (p d : Fin m → ℕ) (k : ℕ) (hp : ∀ i, 0 < p i) :
    (∃ σ : Fin 2 → Fin m → ℕ, ∃ ρ, IsUnitRobotFlowShopSchedule p σ ρ ∧
      ∑ i, (σ 1 i + 1 - d i) ≤ k) ↔
    ∃ e : Equiv.Perm (Fin m), ∑ i, (finish (p ∘ e) i + 2 - d (e i)) ≤ k := by
  constructor
  · rintro ⟨σ, ρ, ⟨-, htime, hsep⟩, hk⟩
    let e := Tuple.sort ρ
    have hbefore (i j : Fin m) (h : i < j) : ρ (e i) + p (e i) ≤ ρ (e j) := by
      have he : ρ (e i) ≤ ρ (e j) := Tuple.monotone_sort ρ h.le
      exact (hsep _ _ (e.injective.ne h.ne)).resolve_right (by have := hp (e j); omega)
    have cap (s : Finset (Fin m)) (i : Fin m) (hs : ∀ j ∈ s, j < i) :
        (∑ j ∈ s, (p ∘ e) j) + 1 ≤ ρ (e i) := by
      induction s using Finset.strongInductionOn generalizing i with
      | _ s ih =>
        rcases s.eq_empty_or_nonempty with rfl | hn
        · simpa using (Nat.le_trans (Nat.le_add_left 1 _) (htime (e i)).1)
        obtain ⟨a, ha, hmax⟩ := s.exists_max_image id hn
        have hb := ih (s.erase a) (erase_ssubset ha) a fun j hj =>
          lt_of_le_of_ne (hmax j (mem_erase.mp hj).2) (mem_erase.mp hj).1
        have := hbefore a i (hs a ha)
        rw [← sum_erase_add _ _ ha, Function.comp_apply]
        omega
    refine ⟨e, le_trans ?_ hk⟩
    rw [← Equiv.sum_comp e (fun i => σ 1 i + 1 - d i)]
    refine sum_le_sum fun i _ => ?_
    rw [finish_eq, Function.comp_apply]
    have := cap (Iio i) i fun _ h => mem_Iio.mp h
    have := (htime (e i)).2
    omega
  · rintro ⟨e, he⟩
    let c (i : Fin m) := finish (p ∘ e) (e.symm i)
    let a (i : Fin m) := c i - p i
    have eq (i) : a i + p i = c i := by simp [a, c, finish_eq]
    have sep (i j) (h : i ≠ j) : c i ≤ a j ∨ c j ≤ a i := by
      rcases lt_or_gt_of_ne (e.symm.injective.ne h) with h' | h'
      · have hb := finish_sep (p ∘ e) h'
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at hb
        exact .inl (Nat.le_sub_of_add_le hb)
      · have hb := finish_sep (p ∘ e) h'
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at hb
        exact .inr (Nat.le_sub_of_add_le hb)
    let σ (b : Fin 2) (i : Fin m) := if b = 0 then a i else c i + 1
    refine ⟨σ, fun i => a i + 1, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro b
      refine ⟨?_, fun _ _ h => h⟩
      intro i j hij
      by_contra hn
      have := sep i j hn
      have := hp i
      have := hp j
      have := eq i
      have := eq j
      unfold σ at hij
      split at hij <;> omega
    · intro i
      simp only [σ, one_ne_zero, ↓reduceIte]
      have := eq i
      omega
    · intro i
      simp only [σ, one_ne_zero, ↓reduceIte]
      have := eq i
      omega
    · intro i j hn
      have := sep i j hn
      have := eq i
      have := eq j
      dsimp only
      omega
    · rw [← Equiv.sum_comp e (fun i => σ 1 i + 1 - d i)]
      simpa [σ, c] using he

private theorem ofFn_iff {m : ℕ} (f : Fin m → ℕ × ℕ) (k : ℕ)
    (hp : ∀ i, 0 < (f i).1) :
    RobotFlowShopUnitTotalTardinessFeasible (List.ofFn f, k) ↔
      ∃ e : Equiv.Perm (Fin m),
        ∑ i, (finish (fun j => (f (e j)).1) i + 2 - (f (e i)).2) ≤ k := by
  let P (n : ℕ) (g : Fin n → ℕ × ℕ) :=
    ∃ σ : Fin 2 → Fin n → ℕ, ∃ ρ, IsUnitRobotFlowShopSchedule (fun i => (g i).1) σ ρ ∧
      ∑ i, (σ 1 i + 1 - (g i).2) ≤ k
  change P _ (List.ofFn f).get ↔ _
  have h (l : List (ℕ × ℕ)) (hl : l = List.ofFn f) : P _ l.get = P m f := by
    have hn : l.length = m := by simp [hl]
    subst m
    congr 1
    funext i
    simpa using congrArg (fun t => t[i.val]?) hl
  rw [h _ rfl]
  exact packed_iff _ _ _ hp

private abbrev Slot (n : ℕ) := Fin (n + (n + 1))
private def first {n} (i : Fin n) : Slot n := i.castAdd (n + 1)
private def mid (n) : Slot n := Fin.natAdd n 0
private def last {n} (i : Fin n) : Slot n := Fin.natAdd n i.succ

private theorem splitSum {n} (f : Slot n → ℕ) :
    ∑ i, f i = ∑ i, f (first i) + (f (mid n) + ∑ i, f (last i)) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_succ (fun i : Fin (n + 1) => f (Fin.natAdd n i))]
  rfl

private theorem slotCases {n} {P : Slot n → Prop} (l : ∀ i, P (first i))
    (c : P (mid n)) (r : ∀ i, P (last i)) : ∀ j, P j :=
  Fin.addCases l (Fin.cases c r)

/-! ### Paired jobs and their scores -/

-- All durations are even. The due date of a job is the common date minus its gap.
private def gap (s i a : ℕ) := (s + 1) * (2 * i * (i + 1) + 1) + (2 * i + 1) * a
private def base (n s : ℕ) := gap s n s + 1
private def q (n s i : ℕ) := base n s + 2 * (s + 1) * (i + 1)
private def gain (n s i : ℕ) := (2 * i + 1) * q n s i - gap s i 0
private def side (n s : ℕ) := 2 * (∑ i : Fin n, q n s i) + s
private def date (n s : ℕ) := side n s + 2 * base n s + 2
private def budget (n s : ℕ) := n * side n s - ∑ i : Fin n, gain n s i

private def item (n s i a : ℕ) : ℕ × ℕ :=
  (2 * (q n s i + a), date n s - gap s i a)

private def jobs {n} (w : Fin n → ℕ) (s : ℕ) : Slot n → ℕ × ℕ :=
  Fin.append (fun i => item n s i 0) (Fin.cons (2 * base n s, date n s)
    (fun i => item n s i (w i)))

private theorem gap_lt {n s a : ℕ} (i : Fin n) (h : a ≤ s) : gap s i a < base n s := by
  unfold base gap
  apply Nat.lt_succ_of_le
  have := i.isLt
  gcongr

private theorem gain_eq (n s i : ℕ) :
    gain n s i = (2 * i + 1) * base n s + (s + 1) * (2 * (i + 1)^2 - 1) := by
  have h : 2 * (i + 1)^2 - 1 = 2*i^2 + 4*i + 1 := by
    rw [Nat.sub_eq_of_eq_add (by ring : 2 * (i + 1)^2 = 2*i^2 + 4*i + 1 + 1)]
  rw [gain, h]
  apply Nat.sub_eq_of_eq_add
  unfold q gap
  ring

-- At late position i, only the two jobs from pair i attain the maximal score.
private theorem score {n s a : ℕ} (i j : Fin n) (ha : a ≤ s) :
    (2 * i.val + 1) * (q n s j + a) ≤ gain n s i + gap s j a ∧
    ((2 * i.val + 1) * (q n s j + a) = gain n s i + gap s j a ↔ i = j) := by
  rw [gain_eq, Nat.sub_eq_of_eq_add
    (by ring : 2 * (i.val + 1)^2 = 2*i.val^2 + 4*i.val + 1 + 1)]
  unfold q gap
  rcases lt_trichotomy i j with h | rfl | h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i.val + 1 ≤ j.val from h)
    rw [hk]
    have he : i ≠ j := h.ne
    simp only [he, iff_false]
    constructor <;> ring_nf <;> omega
  · exact ⟨le_of_eq (by ring), iff_of_true (by ring) rfl⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j.val + 1 ≤ i.val from h)
    rw [hk]
    have he : i ≠ j := h.ne'
    simp only [he, iff_false]
    have hh := Nat.mul_le_mul_left k ha
    have hh' := Nat.mul_le_mul_right k ha
    constructor <;> ring_nf <;> omega

private theorem budget_eq (n s : ℕ) :
    budget n s + ∑ i : Fin n, gain n s i = n * side n s := by
  apply Nat.sub_add_cancel
  calc
    _ ≤ ∑ i : Fin n, (n * 2) * q n s i := by
      refine sum_le_sum fun i _ => (Nat.sub_le _ _).trans ?_
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [← mul_sum, side, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)

private theorem finish_suffix {n} (p : Slot n → ℕ) (i : Slot n) :
    finish p i + (∑ j, if i < j then p j else 0) = ∑ j, p j := by
  have h : Iic i = univ.filter (fun j => ¬ i < j) := by ext; simp
  rw [finish, h, ← sum_filter, add_comm, sum_filter_add_sum_filter_not]

private theorem finish_mid {n} (p : Slot n → ℕ) :
    finish p (mid n) + ∑ j, p (last j) = ∑ j, p j := by
  have h := finish_suffix p (mid n)
  rw [splitSum (fun j => if mid n < j then p j else 0)] at h
  have h₁ (j : Fin n) : ¬ mid n < first j := by
    change ¬ n + 0 < j.val
    omega
  have h₂ (j : Fin n) : mid n < last j := by simp [mid, last]
  simpa [h₁, h₂] using h

private theorem finish_late {n} (p : Slot n → ℕ) :
    (∑ i, finish p (last i)) + (∑ i : Fin n, i.val * p (last i)) = n * ∑ j, p j := by
  have h (i : Fin n) :
      finish p (last i) + (∑ j : Fin n, if i < j then p (last j) else 0) = ∑ j, p j := by
    have he := finish_suffix p (last i)
    rw [splitSum (fun j => if last i < j then p j else 0)] at he
    have h₁ (j : Fin n) : ¬ last i < first j := by
      change ¬ n + (i.val + 1) < j.val
      omega
    have h₂ : ¬ last i < mid n := by simp [mid, last]
    have h₃ (j : Fin n) : last i < last j ↔ i < j := by simp [last]
    simpa [h₁, h₂, h₃] using he
  have he := sum_congr (s₁ := univ) rfl (fun i _ => h i)
  rw [sum_add_distrib, sum_comm, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at he
  have hc (i : Fin n) : univ.filter (· < i) = Iio i := by ext; simp
  simpa only [← sum_filter, hc, sum_const, Fin.card_Iio, smul_eq_mul] using he

-- The sum of the scores measures the saving in the lower bound on tardiness.
private def credit (i p d : ℕ) := (2 * i + 1) * p + 2 * d

private theorem tight {n s : ℕ} (p d : Slot n → ℕ)
    (ht : (∑ j, p j) + 2 = date n s + side n s)
    (hp : ∀ j, 2 * base n s ≤ p j)
    (hd : ∀ j, d j ≤ date n s ∧ date n s ≤ d j + base n s)
    (hc : ∀ i : Fin n, credit i (p (last i)) (d (last i)) ≤
      2 * (gain n s i + date n s)) :
    (∑ i, (finish p i + 2 - d i)) ≤ budget n s + side n s / 2 ↔
      (∑ i, p (last i)) = side n s ∧ d (mid n) = date n s ∧
      ∀ i : Fin n, credit i (p (last i)) (d (last i)) = 2 * (gain n s i + date n s) := by
  let t (i) := finish p i + 2 - d i
  let c (i : Fin n) := credit i (p (last i)) (d (last i))
  let b (i : Fin n) := 2 * (gain n s i + date n s)
  have hs : (∑ i, c i) ≤ ∑ i, b i := sum_le_sum fun i _ => hc i
  have he : (∑ i, c i) = ∑ i, b i ↔ ∀ i, c i = b i := by
    rw [sum_eq_sum_iff_of_le (fun i _ => hc i)]
    simp [c, b]
  have hb : (∑ i, b i) + 2 * budget n s = 2 * (n * (date n s + side n s)) := by
    unfold b
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_add n]
    have := budget_eq n s
    omega
  have hcredit : (∑ i, c i) = 2 * (∑ i : Fin n, i.val * p (last i)) +
      (∑ i, p (last i)) + 2 * ∑ i, d (last i) := by
    simp only [c, credit, add_mul, one_mul, mul_assoc, sum_add_distrib, mul_sum]
  have hf : (∑ i, (finish p (last i) + 2)) + (∑ i : Fin n, i.val * p (last i)) =
      n * (date n s + side n s) := by
    rw [← ht, mul_add, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have := finish_late p
    omega
  have hm := finish_mid p
  have hdm := hd (mid n)
  change (∑ i, t i) ≤ _ ↔ _ ∧ _ ∧ ∀ i, c i = b i
  rw [splitSum, ← he]
  have tm : t (mid n) = finish p (mid n) + 2 - d (mid n) := rfl
  constructor
  · intro hk
    have hl : (∑ i, (finish p (last i) + 2)) ≤ (∑ i, t (last i)) + ∑ i, d (last i) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      unfold t
      omega
    omega
  · rintro ⟨hload, hdate, heq⟩
    have hmid : finish p (mid n) + 2 = date n s := by omega
    have hzero : ∑ i, t (first i) = 0 := by
      apply sum_eq_zero
      intro i _
      have h := finish_sep p (i := first i) (j := mid n) (by
        change i.val < n + 0
        omega)
      have := hp (mid n)
      have := hd (first i)
      unfold t
      omega
    have hl : (∑ i, (finish p (last i) + 2)) = (∑ i, t (last i)) + ∑ i, d (last i) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => (Nat.sub_add_cancel ?_).symm
      have := finish_sep p (i := mid n) (j := last i) (by simp [mid, last])
      have := hd (last i)
      omega
    omega

private theorem item_credit {n s a} (i j : Fin n) (ha : a ≤ s) :
    credit i (item n s j a).1 (item n s j a).2 ≤ 2 * (gain n s i + date n s) ∧
    (credit i (item n s j a).1 (item n s j a).2 = 2 * (gain n s i + date n s) ↔
      i = j) := by
  have h := score i j ha
  have hd : gap s j a ≤ date n s := by
    have := gap_lt j ha
    unfold date
    omega
  simp only [credit, item, mul_left_comm (2 * i.val + 1) 2]
  omega

private theorem job_first {n} (w : Fin n → ℕ) (s : ℕ) (i : Fin n) :
    jobs w s (first i) = item n s i 0 := Fin.append_left _ _ _

private theorem job_last {n} (w : Fin n → ℕ) (s : ℕ) (i : Fin n) :
    jobs w s (last i) = item n s i (w i) := by
  rw [jobs, last, Fin.append_right, Fin.cons_succ]

private theorem job_mid {n} (w : Fin n → ℕ) (s : ℕ) :
    jobs w s (mid n) = (2 * base n s, date n s) := by
  rw [jobs, mid, Fin.append_right, Fin.cons_zero]

private theorem distinct {n} (i j : Fin n) : first i ≠ last j := by
  intro he
  have : i.val = n + (j.val + 1) := congrArg Fin.val he
  omega

private theorem job_credit {n s} (w : Fin n → ℕ) (hw : ∀ i, w i ≤ s) (i : Fin n) :
    ∀ j, credit i (jobs w s j).1 (jobs w s j).2 ≤ 2 * (gain n s i + date n s) ∧
      (credit i (jobs w s j).1 (jobs w s j).2 = 2 * (gain n s i + date n s) ↔
        j = first i ∨ j = last i) := by
  apply slotCases
  · intro j
    rw [job_first, or_iff_left (distinct j i)]
    have he : first j = first i ↔ i = j := by simp [first, eq_comm]
    rw [he]
    exact item_credit i j (Nat.zero_le s)
  · have h : 0 < (s + 1) * (2 * (i.val + 1)^2 - 1) := by
      apply Nat.mul_pos (by omega)
      have : 0 < (i.val + 1)^2 := by positivity
      omega
    have h₁ : mid n ≠ first i := by
      intro he
      have : n + 0 = i.val := congrArg Fin.val he
      omega
    have h₂ : mid n ≠ last i := by simp [mid, last, (Fin.succ_ne_zero i).symm]
    rw [job_mid]
    simp only [h₁, h₂, or_self, iff_false, credit, gain_eq, mul_left_comm (2 * i.val + 1) 2]
    omega
  · intro j
    rw [job_last, or_iff_right (distinct i j).symm]
    have he : last j = last i ↔ i = j := by simp [last, eq_comm]
    rw [he]
    exact item_credit i j (hw j)

private theorem job_bounds {n s} (w : Fin n → ℕ) (hw : ∀ i, w i ≤ s) :
    ∀ j, 2 * base n s ≤ (jobs w s j).1 ∧ (jobs w s j).2 ≤ date n s ∧
      date n s ≤ (jobs w s j).2 + base n s := by
  have h (i : Fin n) (a : ℕ) (ha : a ≤ s) :
      2 * base n s ≤ (item n s i a).1 ∧ (item n s i a).2 ≤ date n s ∧
      date n s ≤ (item n s i a).2 + base n s := by
    have := gap_lt i ha
    simp only [item, q]
    omega
  apply slotCases
  · intro i
    simpa [job_first] using h i 0 (Nat.zero_le s)
  · simp [job_mid]
  · intro i
    simpa [job_last] using h i _ (hw i)

private def exchange {n} (S : Finset (Fin n)) : Equiv.Perm (Slot n) :=
  let f : Slot n → Slot n := Fin.append (fun i => if i ∈ S then first i else last i)
    (Fin.cons (mid n) (fun i => if i ∈ S then last i else first i))
  have hf : Function.Involutive f := by
    apply slotCases
    · intro i
      by_cases hi : i ∈ S <;> simp [f, first, last, hi]
    · simp [f, mid]
    · intro i
      by_cases hi : i ∈ S <;> simp [f, first, last, hi]
  hf.toPerm

private theorem load_eq {n s} (w : Fin n → ℕ) (S : Finset (Fin n)) :
    (∑ i, (jobs w s (if i ∈ S then last i else first i)).1) = side n s ↔
      (∑ i ∈ S, w i) * 2 = s := by
  have h (i : Fin n) : (jobs w s (if i ∈ S then last i else first i)).1 =
      2 * (q n s i + if i ∈ S then w i else 0) := by
    by_cases hi : i ∈ S <;> simp [hi, job_first, job_last, item]
  simp only [h, ← mul_sum, sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
    univ_inter, side]
  omega

private def instanceFor (xs : List ℕ) : RobotFlowShopUnitTotalTardinessInstance :=
  (List.ofFn (jobs xs.get xs.sum), budget xs.length xs.sum + side xs.length xs.sum / 2)

private theorem instance_correct (xs : List ℕ) :
    RobotFlowShopUnitTotalTardinessFeasible (instanceFor xs) ↔ PartitionFeasible xs := by
  let w := xs.get
  let s := xs.sum
  have hsum : ∑ i, w i = s := Fin.sum_univ_getElem xs
  have hw (i) : w i ≤ s :=
    (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum
  have hj := job_bounds w hw
  have hp (i) : 0 < (jobs w s i).1 :=
    lt_of_lt_of_le (by unfold base; omega) (hj i).1
  have part : PartitionFeasible xs ↔ ∃ S : Finset (Fin xs.length), (∑ i ∈ S, w i) * 2 = s := by
    have h := List.exists_sublist_map_sum_eq_iff (List.finRange xs.length) (List.nodup_finRange _)
      (fun i => w i * 2) s
    have he : (List.finRange xs.length).map (fun i => w i * 2) = xs.map (· * 2) := by
      change (List.finRange xs.length).map ((fun x => x * 2) ∘ w) = _
      rw [← List.map_map (f := w) (g := (· * 2)), ← List.ofFn_eq_map]
      simp [w]
    rw [feasible_iff_doubled_sublist, ← he, h]
    simp [sum_mul]
  unfold instanceFor
  rw [ofFn_iff _ _ hp, part]
  have crit (e : Equiv.Perm (Slot xs.length)) := tight (n := xs.length) (s := s)
    (fun j => (jobs w s (e j)).1) (fun j => (jobs w s (e j)).2) (by
      rw [Equiv.sum_comp e (fun j => (jobs w s j).1), splitSum]
      simp only [job_first, job_mid, job_last, item, add_zero, ← mul_sum, sum_add_distrib,
        hsum, date, side]
      ring) (fun j => (hj _).1) (fun j => (hj _).2) (fun i => (job_credit w hw i _).1)
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨hl, -, hc⟩ := (crit e).mp he
    let S := univ.filter fun i : Fin xs.length => e (last i) = last i
    have heq (i : Fin xs.length) : e (last i) = if i ∈ S then last i else first i := by
      have := (job_credit w hw i _).2.mp (hc i)
      simp only [S, mem_filter, mem_univ, true_and]
      split <;> tauto
    refine ⟨S, (load_eq w S).mp ?_⟩
    simpa only [heq] using hl
  · rintro ⟨S, hs⟩
    have he (i) : exchange S (last i) = if i ∈ S then last i else first i := by
      simp [exchange, Function.Involutive.toPerm, last]
    refine ⟨exchange S, (crit _).mpr ⟨?_, ?_, ?_⟩⟩
    · simpa only [he] using (load_eq w S).mpr hs
    · simp [exchange, Function.Involutive.toPerm, mid, jobs]
    · intro i
      apply (job_credit w hw i _).2.mpr
      rw [he]
      split <;> simp

/-! ### Computing the instance on bit strings -/

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop BinaryNatArith
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

private abbrev Bits := List Bool

-- Polynomial time with raw input and canonically encoded output.
private def Encoded {α : Type} [BitstringEncoding α] (f : Bits → α) :=
  IsPolyTime (fun x => bitEncode (f x))

private theorem Encoded.pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : Bits → α} {g : Bits → β} (hf : Encoded f) (hg : Encoded g) :
    Encoded fun x => (f x, g x) :=
  polyPack hf hg

private theorem Encoded.num (k : ℕ) : Encoded fun _ => k := polyConst _

private theorem Encoded.op {f g : Bits → ℕ} (hf : Encoded f) (hg : Encoded g)
    (o : ℕ × ℕ → ℕ)
    (ho : ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ p, F (bitEncode p) = bitEncode (o p)) :
    Encoded fun x => o (f x, g x) := by
  obtain ⟨F, hF, he⟩ := ho
  unfold Encoded
  simp_rw [← he]
  exact IsPolyTime.comp (hf.pair hg) hF

private theorem Encoded.add {f g : Bits → ℕ} (hf : Encoded f) (hg : Encoded g) :
    Encoded fun x => f x + g x :=
  hf.op hg (fun p => p.1 + p.2) natAdd_raw

private theorem Encoded.sub {f g : Bits → ℕ} (hf : Encoded f) (hg : Encoded g) :
    Encoded fun x => f x - g x :=
  hf.op hg (fun p => p.1 - p.2) natSub_raw

private theorem Encoded.mul {f g : Bits → ℕ} (hf : Encoded f) (hg : Encoded g) :
    Encoded fun x => f x * g x :=
  hf.op hg (fun p => p.1 * p.2) natMul_raw

private theorem Encoded.half {f : Bits → ℕ} (hf : Encoded f) :
    Encoded fun x => f x / 2 :=
  hf.op (.num 2) (fun p => p.1 / p.2) natDiv_raw

private theorem Encoded.tab {α : Type} [BitstringEncoding α] {n : Bits → ℕ}
    (hn : PolyCount n) (f : Bits → ℕ → α)
    (hf : Encoded fun x => f (afterFrame x) (firstFrame x).length) :
    Encoded fun x => List.ofFn (fun j : Fin (n x) => f x j) := by
  have h := polyFlatMapRange (f := fun x i => delimit (bitEncode (f x i))) hn
    (IsPolyTime.comp hf polyDelimit)
  unfold Encoded
  convert h using 2 with x
  have he : List.ofFn (fun j : Fin (n x) => f x j) = (List.range (n x)).map (f x) := by
    apply List.ext_getElem <;> simp
  dsimp only
  rw [he]
  change (((List.range (n x)).map (f x)).map bitEncode |>.map delimit |>.flatten) = _
  simp only [List.flatMap_def, List.map_map, Function.comp_def]

private theorem sum_frame {x : Bits} {xs : List ℕ} (hx : bitDecode x = some xs) :
    firstFrame (reduceToSubsetSum x) = bitEncode xs.sum := by
  rw [reduceToSubsetSum, hx]
  simp [Cslib.Complexity.Karp.encodeSS, BinaryNatEncoding.bitEncode_nat]

private theorem Encoded.total {n : Bits → ℕ} (hn : PolyCount n) (f : Bits → ℕ → ℕ)
    (hf : Encoded fun x => f (afterFrame x) (firstFrame x).length) :
    Encoded fun x => ∑ j : Fin (n x), f x j := by
  have h := IsPolyTime.comp (Encoded.tab hn f hf)
    (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame)
  unfold Encoded
  convert h using 2 with x
  simp only [Function.comp_apply]
  rw [sum_frame (by simp : bitDecode _ = some (List.ofFn (fun j : Fin (n x) => f x j)))]
  simp [List.sum_ofFn]

private def countJobs (x : Bits) := (marks [false] x).length
private def mass (x : Bits) := decodeNat (firstFrame (reduceToSubsetSum x))
private def entry (x : Bits) (i : ℕ) := decodeNat (frameAt (bitEncode i) x)

private theorem countPoly : PolyCount countJobs :=
  PolyCount.length (polyBlocks [] (fun _ => []) (fun _ => [false]))

private theorem decodePoly {f : Bits → Bits} (hf : IsPolyTime f) :
    Encoded (fun x => decodeNat (f x)) := by
  unfold Encoded
  simp only [BinaryNatEncoding.bitEncode_nat, ← normalizeNat_eq_encode_decode]
  exact hf.comp NormalizeMachine.isPolyTime_normalizeNat

private theorem massPoly : Encoded mass :=
  decodePoly (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame)

private theorem Encoded.suffix {f : Bits → ℕ} (hf : Encoded f) :
    Encoded fun x => f (afterFrame x) :=
  IsPolyTime.comp (f := afterFrame) (g := fun y => bitEncode (f y)) polyAfterFrame hf

private theorem indexPoly : Encoded fun x => (firstFrame x).length :=
  (PolyCount.length polyFirstFrame).binary

private theorem Encoded.gap {s i a : Bits → ℕ}
    (hs : Encoded s) (hi : Encoded i) (ha : Encoded a) :
    Encoded fun x => gap (s x) (i x) (a x) := by
  have h := (Encoded.num 2).mul hi
  exact ((hs.add (.num 1)).mul ((h.mul (hi.add (.num 1))).add (.num 1))).add
    ((h.add (.num 1)).mul ha)

private theorem Encoded.base {n s : Bits → ℕ} (hn : Encoded n) (hs : Encoded s) :
    Encoded fun x => base (n x) (s x) :=
  (hs.gap hn hs).add (.num 1)

private theorem Encoded.q {n s i : Bits → ℕ}
    (hn : Encoded n) (hs : Encoded s) (hi : Encoded i) :
    Encoded fun x => q (n x) (s x) (i x) :=
  (hn.base hs).add (((Encoded.num 2).mul (hs.add (.num 1))).mul (hi.add (.num 1)))

private theorem sizePoly : Encoded countJobs := countPoly.binary

private theorem sidePoly : Encoded fun x => side (countJobs x) (mass x) := by
  have h := Encoded.total countPoly (fun x => q (countJobs x) (mass x))
    (sizePoly.suffix.q massPoly.suffix indexPoly)
  exact ((Encoded.num 2).mul h).add massPoly

private theorem datePoly : Encoded fun x => date (countJobs x) (mass x) :=
  (sidePoly.add ((Encoded.num 2).mul (sizePoly.base massPoly))).add (.num 2)

private theorem boundPoly : Encoded fun x =>
    budget (countJobs x) (mass x) + side (countJobs x) (mass x) / 2 := by
  have h := Encoded.total countPoly (fun x => gain (countJobs x) (mass x))
    ((((Encoded.num 2).mul indexPoly).add (.num 1) |>.mul
      (sizePoly.suffix.q massPoly.suffix indexPoly)).sub
      (massPoly.suffix.gap indexPoly (.num 0)))
  exact ((sizePoly.mul sidePoly).sub h).add sidePoly.half

private def row (a : Bits → ℕ → ℕ) (x : Bits) :=
  List.ofFn fun i : Fin (countJobs x) => item (countJobs x) (mass x) i (a x i)

private theorem rowPoly (a : Bits → ℕ → ℕ)
    (ha : Encoded fun x => a (afterFrame x) (firstFrame x).length) : Encoded (row a) := by
  apply Encoded.tab countPoly (fun x i => item (countJobs x) (mass x) i (a x i))
  have hq := sizePoly.suffix.q massPoly.suffix indexPoly
  exact ((Encoded.num 2).mul (hq.add ha)).pair
    (datePoly.suffix.sub (massPoly.suffix.gap indexPoly ha))

private def output (x : Bits) : RobotFlowShopUnitTotalTardinessInstance :=
  (row (fun _ _ => 0) x ++
    (2 * base (countJobs x) (mass x), date (countJobs x) (mass x)) :: row entry x,
    budget (countJobs x) (mass x) + side (countJobs x) (mass x) / 2)

private theorem outputPoly : Encoded output := by
  have hl := rowPoly (fun _ _ => 0) (.num 0)
  have hr := rowPoly entry (decodePoly (polyFrameAt indexPoly polyAfterFrame))
  have hc := ((Encoded.num 2).mul (sizePoly.base massPoly)).pair datePoly
  refine Encoded.pair ?_ boundPoly
  have h := polyAppend hl (polyAppend (IsPolyTime.comp hc polyDelimit) hr)
  unfold Encoded
  convert h using 2 with x
  change ((List.map delimit (List.map bitEncode (_ ++ _))).flatten) = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl

private theorem count_eq {x : Bits} {xs : List ℕ} (hx : bitDecode x = some xs) :
    countJobs x = xs.length := by
  rw [decode_list_nat] at hx
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
  rw [countJobs, blocks_decode_sound hp, marks_frames, List.flatten_replicate_singleton,
    List.length_replicate, List.length_map]

private theorem entry_eq {x : Bits} {xs : List ℕ} (hx : bitDecode x = some xs)
    (i : Fin xs.length) : entry x i = xs.get i := by
  have h : decodeNat (bitEncode i.val) < xs.length := by simp
  have he := frameAt_decode hx h
  change some (entry x i) = _ at he
  simpa using he

private theorem output_eq {x : Bits} {xs : List ℕ} (hx : bitDecode x = some xs) :
    output x = instanceFor xs := by
  have hm : mass x = xs.sum := by simp [mass, sum_frame hx]
  unfold output row instanceFor
  rw [count_eq hx, hm, jobs, List.ofFn_fin_append]
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, entry_eq hx]

private theorem partitionRed :
    Cslib.Complexity.PolyManyOneRed partitionDec robotFlowShopUnitTotalTardinessDec := by
  have hid : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have hd := polyDecodable_list polyDecodable_nat _ hid
  refine ⟨_, polyIte hd outputPoly (polyConst []), fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, hx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rfl
  | some xs =>
    classical
    rw [Bool.eq_iff_iff]
    simp only [partitionDec, robotFlowShopUnitTotalTardinessDec, hx, Option.isSome_some,
      ↓reduceIte, output_eq hx, bitDecode_bitEncode]
    rw [decide_eq_true_eq, decide_eq_true_eq, instance_correct]
    exact ⟨fun h => ⟨trivial, h⟩, And.right⟩

/-- **SAT reduces to F2;R1|p_ij=1;t_i|ΣT_i.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification, class `f_1ro`, citing
Knust (1999); robot model of Hurink and Knust (2001). -/
public theorem satDec_polyManyOneRed_robotFlowShopUnitTotalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopUnitTotalTardinessDec
    := by
  exact (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    partitionRed

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitTotalTardiness
