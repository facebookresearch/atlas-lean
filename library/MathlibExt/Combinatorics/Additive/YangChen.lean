/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import MathlibExt.Combinatorics.AP.Basic
public import MathlibExt.Combinatorics.Additive.BoundedSubsetSums

/-!
# The Yang–Chen lower bound for generalized sumsets

For positive multiplicities `r` and `0 < h ≤ ∑ i, r i`, moving one summand to the next index
proves the Yang–Chen lower bound on the cardinality of the generalized `h`-fold sumset of any
strictly increasing tuple of integers. The consecutive tuple starting at zero attains the bound.

For at least five terms and `2 ≤ h ≤ ∑ i, r i - 2`, a sumset of the smallest size forces every sum
to depend only on the index weight of its coefficients. Moving one summand up at either of two
positions at least two apart then gives sums of equal index weight, so those two gaps agree, and
with at least four gaps all of them agree: equality holds exactly for arithmetic progressions.

## References

* Quan-Hui Yang and Yong-Gao Chen, *On the cardinality of general h-fold sumsets*,
  European Journal of Combinatorics 47 (2015), pp. 103–114, Sections 2–3
  (the bound and the three-term inverse theorem).
* Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*,
  INTEGERS 24 (2024), Article A116, pp. 1–35, Theorems 2–4 (Theorem 4 on p. 4).
-/

namespace MetaMathlibExt

namespace YangChen

variable {k : ℕ}

/-- The coefficient vector `s` is feasible for the capacities `r` and the total `h`: each
`s i` is at most `r i`, and the `s i` sum to `h`. -/
@[expose] public def Feasible (r : Fin k → ℕ) (h : ℕ) (s : Fin k → ℕ) : Prop :=
  (∀ i, s i ≤ r i) ∧ ∑ i, s i = h

/-- The weighted sum $\sum_i a_i s_i$ of the coefficients `s` against the values `a`. -/
@[expose] public def weight (a : Fin k → ℤ) (s : Fin k → ℕ) : ℤ := ∑ i, a i * s i

/-- The index `i : Fin k`, read as an integer. -/
public abbrev idx (i : Fin k) : ℤ := i.val

public lemma mem_sumset {a : Fin k → ℤ} {r : Fin k → ℕ} {h : ℕ} {x : ℤ} :
    x ∈ generalizedHFoldSumset a r h ↔ ∃ s, Feasible r h s ∧ weight a s = x := by
  rw [generalizedHFoldSumset_eq_image_coefficients]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, nsmul_eq_mul]
  constructor
  · rintro ⟨s, hsum, hx⟩
    refine ⟨fun i => (s i).val, ⟨fun i => Nat.le_of_lt_succ (s i).isLt, hsum⟩, ?_⟩
    simpa only [weight, mul_comm] using hx
  · rintro ⟨s, hs, hx⟩
    refine ⟨fun i => ⟨s i, Nat.lt_succ_of_le (hs.1 i)⟩, hs.2, ?_⟩
    simpa only [weight, mul_comm] using hx

-- Centering at the cutoff makes the contribution of each coordinate minimal.
private lemma weight_le_of_packed {r s t : Fin k → ℕ} {h : ℕ} {a : Fin k → ℤ} (c : ℤ)
    (hs : Feasible r h s) (ht : Feasible r h t)
    (hfull : ∀ i, a i < c → s i = r i) (hempty : ∀ i, c < a i → s i = 0) :
    weight a s ≤ weight a t := by
  have centered (v : Fin k → ℕ) (hv : Feasible r h v) :
      ∑ i, (a i - c) * v i = weight a v - c * h := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, weight]
    rw [← Nat.cast_sum, hv.2]
  have hle : ∑ i, (a i - c) * s i ≤ ∑ i, (a i - c) * t i := by
    apply Finset.sum_le_sum
    intro i _
    rcases lt_trichotomy (a i) c with hi | hi | hi
    · rw [hfull i hi]
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast ht.1 i) (by omega)
    · simp [hi]
    · rw [hempty i hi]
      simp only [Nat.cast_zero, mul_zero]
      exact mul_nonneg (by omega) (Int.natCast_nonneg _)
  rwa [centered s hs, centered t ht, sub_le_sub_iff_right] at hle

/-- The total capacity $\sum r_i$ over the coordinates `i` whose position `e i` is below `n`. -/
public def capacity (e : Equiv.Perm (Fin k)) (r : Fin k → ℕ) (n : ℕ) : ℕ :=
  ∑ i : Fin k with (e i).val < n, r i

/-- The largest `n ≤ k` such that the capacity of the positions below `n` is at most `h`. -/
public def cutoff (e : Equiv.Perm (Fin k)) (r : Fin k → ℕ) (h : ℕ) : ℕ :=
  Nat.findGreatest (fun n => capacity e r n ≤ h) k

-- Fill the coordinates in the order prescribed by e, with at most one partial coordinate.
public lemma exists_packed (e : Equiv.Perm (Fin k)) (r : Fin k → ℕ) (h : ℕ)
    (hhr : h ≤ ∑ i, r i) (a : Fin k → ℤ) (b : ℤ) (ha : ∀ i, a i = idx (e i) + b) :
    let m := cutoff e r h
    ∃ s, Feasible r h s ∧
      weight a s = (∑ i : Fin k with (e i).val < m, a i * r i) +
        ((h : ℤ) - capacity e r m) * (m + b) ∧
      ∀ t, Feasible r h t → weight a s ≤ weight a t := by
  dsimp only
  let m := cutoff e r h
  have hmk : m ≤ k := Nat.findGreatest_le _
  have hpre : capacity e r m ≤ h :=
    Nat.findGreatest_spec (P := fun n => capacity e r n ≤ h) (Nat.zero_le k)
      (by simp [capacity])
  by_cases hm : m = k
  · have hall (i : Fin k) : (e i).val < m := by simpa only [hm] using (e i).isLt
    have hcap : capacity e r m = ∑ i, r i := by simp [capacity, hall]
    have htot : ∑ i, r i = h := by omega
    have hf : Feasible r h r := ⟨fun _ => le_rfl, htot⟩
    refine ⟨r, hf, ?_, fun t ht => weight_le_of_packed ((m : ℤ) + b) hf ht
      (fun _ _ => rfl) (fun i hi => ?_)⟩
    · change weight a r = (∑ i : Fin k with (e i).val < m, _) + ((h : ℤ) - capacity e r m) * _
      simp [weight, hall, hcap.trans htot]
    · have := hall i
      rw [ha] at hi
      unfold idx at hi
      omega
  · let j := e.symm ⟨m, by omega⟩
    have hj : (e j).val = m := by simp [j]
    have heq (i : Fin k) : (e i).val = m ↔ i = j := by
      rw [← hj, Fin.val_inj, e.injective.eq_iff]
    let base := fun i => if (e i).val < m then r i else 0
    have hbase : ∑ i, base i = capacity e r m := by simp [base, capacity, Finset.sum_filter]
    have hnext : capacity e r (m + 1) = capacity e r m + r j := by
      have split_at (i : Fin k) : (if (e i).val < m + 1 then r i else 0) =
          base i + (if i = j then r i else 0) := by
        by_cases hij : i = j
        · subst i
          simp [hj, base]
        · have := (heq i).not.mpr hij
          simp [base, hij, show (e i).val < m + 1 ↔ (e i).val < m by omega]
      simp only [capacity, Finset.sum_filter, split_at, Finset.sum_add_distrib]
      simp [base]
    have hmax : ¬ capacity e r (m + 1) ≤ h :=
      Nat.findGreatest_is_greatest (P := fun n => capacity e r n ≤ h)
        (show m < m + 1 by omega) (by omega)
    let d := h - capacity e r m
    let s := fun i => base i + if i = j then d else 0
    have hs : Feasible r h s := by
      constructor
      · intro i
        by_cases hij : i = j
        · subst i
          simp [s, base, hj, d]
          omega
        · simp [s, base, hij]
          split <;> omega
      · simp [s, Finset.sum_add_distrib, hbase, d, hpre]
    refine ⟨s, hs, ?_, fun t ht => weight_le_of_packed ((m : ℤ) + b) hs ht ?_ ?_⟩
    · change weight a s = (∑ i : Fin k with (e i).val < m, _) + _
      have haj : a j = (m : ℤ) + b := by simp [ha, idx, hj]
      simp [weight, s, base, Finset.sum_filter, mul_add, mul_ite, Finset.sum_add_distrib,
        apply_ite Nat.cast, d, Nat.cast_sub hpre, haj, mul_comm, m]
    · intro i hi
      rw [ha] at hi
      have hlt : (e i).val < m := by simpa [idx] using hi
      have hij := (heq i).not.mp hlt.ne
      simp [s, base, hlt, hij]
    · intro i hi
      rw [ha] at hi
      have hgt : m < (e i).val := by simpa [idx] using hi
      have hij := (heq i).not.mp hgt.ne'
      simp [s, base, hgt.not_gt, hij]

public lemma weight_neg (a : Fin k → ℤ) (s : Fin k → ℕ) :
    weight (-a) s = -weight a s := by simp [weight]

-- Unless the rightmost packing has been reached, one occupied coordinate has room to its right.
private lemma exists_adjacent {r s t : Fin k → ℕ} {h : ℕ} (hr : ∀ i, 0 < r i)
    (hh : 0 < h) (hs : Feasible r h s) (ht : Feasible r h t)
    (hlt : weight idx s < weight idx t) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ 0 < s i ∧ s j < r j := by
  by_contra! hstop
  let occupied := Finset.univ.filter fun i => 0 < s i
  have hne : occupied.Nonempty :=
    Finset.filter_nonempty_iff.mpr (Finset.sum_pos_iff.mp (hs.2.symm ▸ hh))
  let m := occupied.min' hne
  have hmpos : 0 < s m := (Finset.mem_filter.mp (occupied.min'_mem hne)).2
  have hright (n : ℕ) (hn : m.val ≤ n) (hnk : n < k) :
      0 < s ⟨n, hnk⟩ ∧ (m.val < n → s ⟨n, hnk⟩ = r ⟨n, hnk⟩) := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨hmpos, fun hlt => (lt_irrefl _ hlt).elim⟩
    | succ n hn ih =>
      let i : Fin k := ⟨n, by omega⟩
      let j : Fin k := ⟨n + 1, hnk⟩
      have hfull : s j = r j := le_antisymm (hs.1 j) (hstop i j rfl (ih i.isLt).1)
      exact ⟨hfull ▸ hr j, fun _ => hfull⟩
  have hle := weight_le_of_packed (a := -idx) (-idx m) hs ht (by
    intro i hi
    exact (hright i.val (by simpa [idx] using hi.le) i.isLt).2 (by simpa [idx] using hi)) (by
    intro i hi
    by_contra! hn
    have hmi : m ≤ i := occupied.min'_le i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hn⟩)
    have : i < m := by simpa [idx] using hi
    omega)
  rw [weight_neg, weight_neg] at hle
  omega

private lemma move_one {r s : Fin k → ℕ} {h : ℕ} (hs : Feasible r h s)
    {i j : Fin k} (hij : i ≠ j) (hi : 0 < s i) (hj : s j < r j) :
    ∃ u, Feasible r h u ∧ ∀ a, weight a u + a i = weight a s + a j := by
  let u := fun l => (s l - if l = i then 1 else 0) + if l = j then 1 else 0
  have balance (l : Fin k) :
      u l + (if l = i then 1 else 0) = s l + (if l = j then 1 else 0) := by
    by_cases hli : l = i
    · subst l
      simp [u, hij]
      omega
    · simp [u, hli]
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · intro l
    by_cases hlj : l = j
    · subst l
      simpa [u, Ne.symm hij] using Nat.succ_le_of_lt hj
    · simpa [u, hlj] using (Nat.sub_le (s l) (if l = i then 1 else 0)).trans (hs.1 l)
  · have heq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => balance l)
    simpa [Finset.sum_add_distrib, hs.2] using heq
  · intro a
    have heq (l : Fin k) := congrArg (fun n : ℕ => a l * (n : ℤ)) (balance l)
    have := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => heq l)
    simpa [weight, Nat.cast_add, mul_add, mul_ite, apply_ite Nat.cast, Finset.sum_add_distrib]
      using this

public lemma count_steps {r t : Fin k → ℕ} {h : ℕ} {a : Fin k → ℤ}
    (hr : ∀ i, 0 < r i) (hh : 0 < h) (ha : StrictMono a) (ht : Feasible r h t)
    (n : ℕ) (s : Fin k → ℕ) (hs : Feasible r h s) (hn : weight idx s + n ≤ weight idx t) :
    n + 1 ≤ ((generalizedHFoldSumset a r h).filter fun x => weight a s ≤ x).card := by
  have mem (v : Fin k → ℕ) (hv : Feasible r h v) : weight a v ∈ generalizedHFoldSumset a r h :=
    mem_sumset.mpr ⟨v, hv, rfl⟩
  induction n generalizing s with
  | zero => exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨mem s hs, le_rfl⟩⟩
  | succ n ih =>
    obtain ⟨i, j, hij, hi, hj⟩ := exists_adjacent hr hh hs ht (by omega)
    have hlt : i < j := Fin.mk_lt_mk.mpr (by omega)
    obtain ⟨u, hu, hmove⟩ := move_one hs hlt.ne hi hj
    have hidx := hmove idx
    change weight idx u + (i.val : ℤ) = weight idx s + (j.val : ℤ) at hidx
    have hinc : weight a s < weight a u := by
      have := hmove a
      have := ha hlt
      omega
    have hcount := ih u hu (by omega)
    refine hcount.trans_lt (Finset.card_lt_card ?_)
    apply (Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _ fun _ _ hx =>
      hinc.le.trans hx)).mpr
    exact ⟨weight a s, Finset.mem_filter.mpr ⟨mem s hs, le_rfl⟩,
      fun hx => hinc.not_ge (Finset.mem_filter.mp hx).2⟩

-- Complementing a coefficient tuple reverses the weight order.
private lemma feasible_compl {r s : Fin k → ℕ} {h : ℕ} (hs : Feasible r h s) :
    Feasible r ((∑ i, r i) - h) (r - s) :=
  ⟨fun i => Nat.sub_le .., by
    change ∑ i, (r i - s i) = _
    rw [Finset.sum_tsub_distrib _ (fun i _ => hs.1 i), hs.2]⟩

private lemma weight_compl {r s : Fin k → ℕ} {h : ℕ} (hs : Feasible r h s) (a : Fin k → ℤ) :
    weight a (r - s) = weight a r - weight a s := by
  simp only [weight, Pi.sub_apply, Nat.cast_sub (hs.1 _), mul_sub, Finset.sum_sub_distrib]

public lemma count_steps_below {r s t : Fin k → ℕ} {h : ℕ} {a : Fin k → ℤ}
    (hr : ∀ i, 0 < r i) (hh : h < ∑ i, r i) (ha : StrictMono a)
    (hs : Feasible r h s) (ht : Feasible r h t)
    (n : ℕ) (hn : weight idx t + n ≤ weight idx s) :
    n + 1 ≤ ((generalizedHFoldSumset a r h).filter fun x => x ≤ weight a s).card := by
  let h' := (∑ i, r i) - h
  have hsteps := count_steps hr (show 0 < h' by dsimp [h']; omega) ha (feasible_compl ht)
    n (r - s) (feasible_compl hs) (by
      rw [weight_compl ht, weight_compl hs]
      omega)
  refine hsteps.trans (Finset.card_le_card_of_injOn (fun x => weight a r - x) ?_
    sub_right_injective.injOn)
  intro x hx
  obtain ⟨hx, hxorder⟩ := Finset.mem_filter.mp hx
  obtain ⟨u, hu, rfl⟩ := mem_sumset.mp hx
  have htotal : (∑ i, r i) - h' = h := by dsimp [h']; omega
  rw [weight_compl hs] at hxorder
  exact Finset.mem_filter.mpr ⟨mem_sumset.mpr ⟨r - u, htotal ▸ feasible_compl hu,
    weight_compl hu a⟩, by change weight a r - weight a u ≤ weight a s; omega⟩

private lemma feasible_three_iff {r s : Fin 3 → ℕ} {h : ℕ} :
    Feasible r h s ↔ (∀ i, s i ≤ r i) ∧ s 0 + s 1 + s 2 = h := by
  rw [Feasible, Fin.sum_univ_three]

private lemma weight_three (a : Fin 3 → ℤ) (s : Fin 3 → ℕ) :
    weight a s = a 0 * s 0 + a 1 * s 1 + a 2 * s 2 := by
  simp only [weight, Fin.sum_univ_three]

private lemma weight_three_centered {a : Fin 3 → ℤ} {r s : Fin 3 → ℕ} {h : ℕ}
    (hs : Feasible r h s) :
    weight a s = a 0 * h + (a 1 - a 0) * s 1 + (a 2 - a 0) * s 2 := by
  have hsum : (s 0 : ℤ) + s 1 + s 2 = h := by exact_mod_cast (feasible_three_iff.mp hs).2
  rw [weight_three, ← hsum]
  ring

-- With at most one middle term, increasing the last coefficient dominates any middle change.
private lemma weight_inj_of_middle_one {a : Fin 3 → ℤ} {r s t : Fin 3 → ℕ} {h : ℕ}
    (ha : StrictMono a) (hr : r 1 = 1) (hs : Feasible r h s) (ht : Feasible r h t)
    (he : weight a s = weight a t) : s = t := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have lt_of_last_lt {u v : Fin 3 → ℕ} (hu : Feasible r h u) (hv : Feasible r h v)
      (hlt : u 2 < v 2) : weight a u < weight a v := by
    have hu1 : (u 1 : ℤ) ≤ 1 := by exact_mod_cast (hu.1 1).trans_eq hr
    have h2 : (u 2 : ℤ) + 1 ≤ v 2 := by exact_mod_cast hlt
    rw [weight_three_centered hu, weight_three_centered hv]
    have hb := mul_le_mul_of_nonneg_left h2 (show 0 ≤ a 2 - a 0 by omega)
    have hc := mul_le_mul_of_nonneg_left hu1 (show 0 ≤ a 1 - a 0 by omega)
    have hd := mul_nonneg (show 0 ≤ a 1 - a 0 by omega) (Int.natCast_nonneg (v 1))
    linarith
  have he2 : s 2 = t 2 := by
    rcases lt_trichotomy (s 2) (t 2) with hl | he | hl
    · exact ((lt_of_last_lt hs ht hl).ne he).elim
    · exact he
    · exact ((lt_of_last_lt ht hs hl).ne he.symm).elim
  rw [weight_three_centered hs, weight_three_centered ht, he2] at he
  have he1 : s 1 = t 1 := by
    have hmul : (a 1 - a 0) * s 1 = (a 1 - a 0) * t 1 := by omega
    exact_mod_cast mul_left_cancel₀ (show a 1 - a 0 ≠ 0 by omega) hmul
  have he0 : s 0 = t 0 := by
    have hs := (feasible_three_iff.mp hs).2
    have ht := (feasible_three_iff.mp ht).2
    omega
  funext i
  fin_cases i <;> assumption

private lemma card_sumset_eq_indices_of_middle_one (a : Fin 3 → ℤ) (ha : StrictMono a)
    (r : Fin 3 → ℕ) (h : ℕ) (hr : r 1 = 1) :
    (generalizedHFoldSumset a r h).card = (generalizedHFoldSumset idx r h).card := by
  let S := Finset.univ.filter fun s : (i : Fin 3) → Fin (r i + 1) => ∑ i, (s i).val = h
  have hS {s} (hs : s ∈ S) : Feasible r h (fun i => (s i).val) :=
    ⟨fun i => Nat.le_of_lt_succ (s i).isLt, (Finset.mem_filter.mp hs).2⟩
  have hcard (b : Fin 3 → ℤ) (hb : StrictMono b) :
      (generalizedHFoldSumset b r h).card = S.card := by
    rw [generalizedHFoldSumset_eq_image_coefficients, Finset.card_image_iff]
    intro s hs t ht he
    have he' := weight_inj_of_middle_one hb hr (hS hs) (hS ht) (by
      simpa only [weight, nsmul_eq_mul, mul_comm] using he)
    exact funext fun i => Fin.ext (congrFun he' i)
  exact (hcard a ha).trans (hcard idx (fun _ _ hij => by exact_mod_cast hij)).symm

private lemma card_sumset_eq_indices_of_gaps_eq {a : Fin 3 → ℤ} (ha : StrictMono a)
    (r : Fin 3 → ℕ) (h : ℕ) (hgap : a 1 - a 0 = a 2 - a 1) :
    (generalizedHFoldSumset a r h).card = (generalizedHFoldSumset idx r h).card := by
  let g (x : ℤ) := a 0 * h + (a 1 - a 0) * x
  have hg {s : Fin 3 → ℕ} (hs : Feasible r h s) : weight a s = g (weight idx s) := by
    rw [weight_three_centered hs, weight_three]
    have ha2 : a 2 - a 0 = 2 * (a 1 - a 0) := by omega
    rw [ha2]
    change _ = a 0 * h + (a 1 - a 0) * (0 * s 0 + 1 * s 1 + 2 * s 2)
    ring
  have himage : generalizedHFoldSumset a r h = (generalizedHFoldSumset idx r h).image g := by
    ext x
    simp only [mem_sumset, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨weight idx s, ⟨s, hs, rfl⟩, (hg hs).symm⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, hg hs⟩
  rw [himage, Finset.card_image_of_injective]
  apply (add_right_injective (a 0 * h)).comp
  have h : a 0 < a 1 := ha (by decide)
  exact mul_right_injective₀ (show a 1 - a 0 ≠ 0 by omega)

section
open Finset

private lemma equal_rank {n h : ℕ} (a : Fin n → ℤ) (ha : StrictMono a) (r : Fin n → ℕ)
    (hr : ∀ i, 0 < r i) (hh : 0 < h) (ht : h < ∑ i, r i)
    (eqn : (generalizedHFoldSumset a r h).card = (generalizedHFoldSumset idx r h).card)
    {s t} (hs : Feasible r h s) (hv : Feasible r h t) (rank : weight idx s = weight idx t) :
    weight a s = weight a t := by
  obtain ⟨lo, flo, _, bot⟩ := exists_packed (Equiv.refl _) r h ht.le idx 0 (by simp)
  obtain ⟨hi, fhi, _, top⟩ := exists_packed Fin.revPerm r h ht.le (-idx) (1 - n) (by
    intro i; simp only [Pi.neg_apply, idx, Fin.revPerm_apply, Fin.val_rev]; omega)
  simp only [weight_neg, neg_le_neg_iff] at top
  let S := generalizedHFoldSumset a r h
  have rangeSub : generalizedHFoldSumset idx r h ⊆ Icc (weight idx lo) (weight idx hi) := by
    intro x hx; obtain ⟨v, fv, rfl⟩ := mem_sumset.mp hx
    exact mem_Icc.mpr ⟨bot v fv, top v fv⟩
  have lim := card_le_card rangeSub; rw [Int.card_Icc] at lim
  have stop {u v} (fu : Feasible r h u) (fv : Feasible r h v) (rk : weight idx u = weight idx v)
      (lt : weight a u < weight a v) : False := by
    let L := S.filter fun x => x ≤ weight a u
    let U := S.filter fun x => weight a v ≤ x
    have dis : Disjoint L U := disjoint_left.mpr fun x hx hy =>
      lt.not_ge ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2)
    have both := card_le_card (union_subset (filter_subset (fun x => x ≤ weight a u) S)
      (filter_subset (fun x => weight a v ≤ x) S))
    rw [card_union_of_disjoint dis] at both
    have bu := bot u fu; have tv := top v fv
    have low := count_steps_below hr ht ha fu flo (weight idx u - weight idx lo).toNat (by omega)
    have high := count_steps hr hh ha fhi (weight idx hi - weight idx v).toNat v fv (by omega)
    change L.card + U.card ≤ (generalizedHFoldSumset a r h).card at both
    change _ ≤ L.card at low; change _ ≤ U.card at high; omega
  exact le_antisymm (le_of_not_gt (stop hv hs rank.symm)) (le_of_not_gt (stop hs hv rank))

-- Reserve one slot at each of the four endpoints. The outer and inner pairs
-- have equal index sums and fit on top of the same packing of the other h − 2 slots.
/-- **Disjoint adjacent gaps at the minimum generalized sumset size.** Suppose a strictly
increasing integer tuple with positive multiplicities has the same number of bounded $h$-term
sums as its index tuple. If at least two terms are chosen and two slots remain unfilled, any
two nonoverlapping consecutive pairs have equal differences.

Source: R. K. Mistri, [*Subset and Subsequence Sums with Bounded Numbers of Terms*, Theorem 9, pp. 15–17](https://math.colgate.edu/~integers/y116/y116.pdf#page=15),
for the inverse problem; the equal-gap condition follows by comparing feasible coefficients. -/
public theorem disjoint_gaps_of_min_card {n h : ℕ} (a : Fin n → ℤ) (ha : StrictMono a)
    (r : Fin n → ℕ)
    (hr : ∀ i, 0 < r i) (hh : 2 ≤ h) (ht : h + 2 ≤ ∑ i, r i)
    (eqn : (generalizedHFoldSumset a r h).card =
      (generalizedHFoldSumset (fun i => (i.val : ℤ)) r h).card)
    (i j k l : Fin n) (ij : j.val = i.val + 1) (jk : j < k) (kl : l.val = k.val + 1) :
    a j - a i = a l - a k := by
  let C : Finset (Fin n) := {i, j, k, l}
  have hij : i < j := Fin.mk_lt_mk.mpr (by omega)
  have hkl : k < l := Fin.mk_lt_mk.mpr (by omega)
  have h₁ := (hij.trans jk).ne
  have h₂ := (hij.trans (jk.trans hkl)).ne
  have h₃ := (jk.trans hkl).ne
  have size : C.card = 4 := by simp [C, hij.ne, jk.ne, hkl.ne, h₁, h₂, h₃]
  let rem (x : Fin n) := r x - (if x ∈ C then 1 else 0)
  have smaller (x) : (if x ∈ C then 1 else 0) ≤ r x := by split <;> have := hr x <;> omega
  have room : h - 2 ≤ ∑ x, rem x := by
    have sum : ∑ x : Fin n, (if x ∈ C then 1 else 0 : ℕ) = C.card := by simp
    simp only [rem, sum_tsub_distrib _ (fun x _ => smaller x), sum, size]; omega
  obtain ⟨t, ft, _, _⟩ := exists_packed (Equiv.refl _) rem (h - 2) room idx 0 (by simp)
  let put (p q x : Fin n) := t x + (if x = p then 1 else 0) + (if x = q then 1 else 0)
  have ok (p q) (hp : p ∈ C) (hq : q ∈ C) (ne : p ≠ q) : Feasible r h (put p q) := by
    constructor
    · intro x; have lim := ft.1 x
      by_cases xp : x = p
      · subst x; simp only [put, ite_true, ite_eq_right ne, add_zero]
        simp only [rem, ite_eq_left hp] at lim; have := hr p; omega
      · by_cases xq : x = q
        · subst x; simp only [put, ite_eq_right xp, ite_true, add_zero]
          simp only [rem, ite_eq_left hq] at lim; have := hr q; omega
        · simp only [put, ite_eq_right xp, ite_eq_right xq, add_zero]
          exact lim.trans (Nat.sub_le ..)
    · simp only [put, sum_add_distrib]; simp [ft.2]; omega
  have w (b : Fin n → ℤ) (p q) : weight b (put p q) = weight b t + b p + b q := by
    simp [weight, put, Nat.cast_add, mul_add, mul_ite, apply_ite Nat.cast, sum_add_distrib]
  have eq := equal_rank a ha r hr (by omega) (by omega) eqn
    (ok i l (by simp [C]) (by simp [C]) h₂) (ok j k (by simp [C]) (by simp [C]) jk.ne) (by
      rw [w, w]; unfold idx; omega)
  rw [w, w] at eq; omega

end

end YangChen

open YangChen

private lemma exists_extremal_weights {k : ℕ} (r : Fin k → ℕ) (h : ℕ) (hhr : h ≤ ∑ i, r i) :
    ∃ lo hi, Feasible r h lo ∧ Feasible r h hi ∧
      (∀ s, Feasible r h s → weight idx lo ≤ weight idx s) ∧
      (∀ s, Feasible r h s → weight idx s ≤ weight idx hi) ∧
      yangChenBound r h = weight idx hi - weight idx lo + 1 := by
  let m := cutoff (Equiv.refl _) r h
  let n := cutoff Fin.revPerm r h
  obtain ⟨lo, hlo, hlo_val, hlo_min⟩ := exists_packed (Equiv.refl _) r h hhr idx 0 (by simp)
  obtain ⟨hi, hhi, hhi_val, hhi_min⟩ := exists_packed Fin.revPerm r h hhr (-idx) (1 - k) (by
    intro i
    simp only [Pi.neg_apply, idx, Fin.revPerm_apply, Fin.val_rev]
    omega)
  simp only [weight_neg, neg_le_neg_iff] at hhi_min
  have suffix (v : ℕ) : (Finset.univ.filter fun i : Fin k => (Fin.revPerm i).val < v) =
      Finset.univ.filter fun i : Fin k => k - v ≤ i.val := by
    apply Finset.filter_congr
    intro i _
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hcap (v : ℕ) : capacity Fin.revPerm r v = ∑ i : Fin k with k - v ≤ i.val, r i := by
    rw [capacity, suffix]
  have hcut : n = Nat.findGreatest (fun v => (∑ i : Fin k with k - v ≤ i.val, r i) ≤ h) k := by
    simp only [n, cutoff, hcap]
  have hn : n ≤ k := Nat.findGreatest_le _
  have hedge : ((k - n : ℕ) : ℤ) - 1 = -((n : ℤ) + (1 - k)) := by omega
  have hbound : yangChenBound r h = weight idx hi - weight idx lo + 1 := by
    change weight idx lo = _ + ((h : ℤ) - capacity _ r m) * ((m : ℤ) + 0) at hlo_val
    change weight (-idx) hi = (∑ i : Fin k with (Fin.revPerm i).val < n, _) +
      ((h : ℤ) - capacity _ r n) * ((n : ℤ) + (1 - k)) at hhi_val
    simp only [weight_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, suffix, hcap] at hhi_val
    simp only [Equiv.refl_apply, add_zero] at hlo_val
    dsimp only [yangChenBound]
    rw [← hcut, hedge, mul_neg]
    let leftSum := ∑ i : Fin k with i.val < m, idx i * r i
    let rightSum := ∑ i : Fin k with k - n ≤ i.val, idx i * r i
    change weight idx lo = leftSum + ((h : ℤ) - capacity (Equiv.refl _) r m) * m at hlo_val
    change -weight idx hi = -rightSum + _ at hhi_val
    change rightSum - leftSum + _ - (((h : ℤ) - capacity (Equiv.refl _) r m) * m) + 1 = _
    omega
  exact ⟨lo, hi, hlo, hhi, hlo_min, hhi_min, hbound⟩

/-- **Sharp Yang–Chen bound with a consecutive extremizer.** For positive multiplicities `r` and
`0 < h ≤ ∑ i, r i`, the generalized `h`-fold sumset of any strictly increasing integer tuple
has at least `yangChenBound r h` elements. The tuple `a i = i.val` attains equality, including in
the one-term case `h = 1`. -/
public theorem yangChen_card_generalizedHFoldSumset_ge_and_eq_indices {k : ℕ} (r : Fin k → ℕ)
    (hr : ∀ i, 0 < r i) (h : ℕ) (hh : 0 < h) (hhr : h ≤ ∑ i, r i) :
    (∀ a : Fin k → ℤ, StrictMono a →
      yangChenBound r h ≤ (generalizedHFoldSumset a r h).card) ∧
    ((generalizedHFoldSumset (fun i => (i.val : ℤ)) r h).card : ℤ) = yangChenBound r h := by
  obtain ⟨lo, hi, hlo, hhi, hlo_min, hhi_min, hbound⟩ := exists_extremal_weights r h hhr
  have lower (a : Fin k → ℤ) (ha : StrictMono a) :
      yangChenBound r h ≤ (generalizedHFoldSumset a r h).card := by
    have hle := hlo_min hi hhi
    have hsteps := count_steps hr hh ha hhi (weight idx hi - weight idx lo).toNat lo hlo
      (by omega)
    have hcard := Finset.card_filter_le (generalizedHFoldSumset a r h) (fun x => weight a lo ≤ x)
    omega
  have hmono : StrictMono (idx (k := k)) := fun _ _ hij => by exact_mod_cast hij
  refine ⟨lower, le_antisymm ?_ (lower idx hmono)⟩
  change ((generalizedHFoldSumset idx r h).card : ℤ) ≤ yangChenBound r h
  have hsub : generalizedHFoldSumset idx r h ⊆ Finset.Icc (weight idx lo) (weight idx hi) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_sumset.mp hx
    exact Finset.mem_Icc.mpr ⟨hlo_min s hs, hhi_min s hs⟩
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  have := hlo_min hi hhi
  omega

-- At equality, two coefficient vectors of the same index weight cannot give different sums:
-- counting up from the larger sum and down from the smaller would count that rank twice.
private lemma weight_eq_of_card_eq {k h : ℕ} {a : Fin k → ℤ} {r s t : Fin k → ℕ}
    (ha : StrictMono a) (hr : ∀ i, 0 < r i) (hh : 0 < h) (hhr : h < ∑ i, r i)
    (hc : ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h)
    (hs : Feasible r h s) (ht : Feasible r h t) (he : weight idx s = weight idx t) :
    weight a s = weight a t := by
  obtain ⟨lo, hi, hlo, hhi, hmin, hmax, hb⟩ := exists_extremal_weights r h hhr.le
  let S := generalizedHFoldSumset a r h
  have compare {u v} (hu : Feasible r h u) (hv : Feasible r h v)
      (heq : weight idx u = weight idx v) : weight a v ≤ weight a u := by
    by_contra! hlt
    have := hmin u hu
    have := hmax v hv
    have hL := count_steps_below hr hhr ha hu hlo (weight idx u - weight idx lo).toNat
      (by omega)
    have hU := count_steps hr hh ha hhi (weight idx hi - weight idx v).toNat v hv (by omega)
    have hsub : (S.filter fun x => weight a v ≤ x) ⊆ S.filter fun x => ¬ x ≤ weight a u :=
      Finset.monotone_filter_right _ fun _ _ hx => not_le.mpr (hlt.trans_le hx)
    have hcount := hU.trans (Finset.card_le_card hsub)
    have htotal := Finset.card_filter_add_card_filter_not (s := S) (p := (· ≤ weight a u))
    change (S.card : ℤ) = _ at hc
    change _ ≤ (S.filter fun x => x ≤ weight a u).card at hL
    omega
  exact le_antisymm (compare ht hs he.symm) (compare hs ht he)

/-- **Equal gaps at the Yang–Chen bound.** Suppose a strictly increasing integer tuple with
positive capacities attains the bound at length `h`, where `2 ≤ h` and at least two slots are
unused. Consider two nonoverlapping stretches of the same index length, assuming capacity
at least two at their common endpoint if they touch. Their increments are equal. -/
public theorem YangChen.sub_eq_sub_of_card_eq {k h : ℕ} {a : Fin k → ℤ} {r : Fin k → ℕ}
    (ha : StrictMono a) (hr : ∀ i, 0 < r i) (hh : 2 ≤ h) (hhr : h + 2 ≤ ∑ i, r i)
    (hc : ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h)
    {i j l m : Fin k} (hij : i < j) (hjl : j ≤ l) (hlm : l < m)
    (hmid : j = l → 2 ≤ r j) (hlen : i.val + m.val = j.val + l.val) :
    a j - a i = a m - a l := by
  -- Reserve the outer and inner pairs, then fill the remaining h - 2 slots identically.
  let pair (u v x : Fin k) : ℕ := (if x = u then 1 else 0) + if x = v then 1 else 0
  have two (u v : Fin k) : ∑ x, pair u v x = 2 := by simp [pair, Finset.sum_add_distrib]
  have room (x : Fin k) : pair i m x + pair j l x ≤ r x := by
    have := hr x
    by_cases hx : x = j
    · subst x
      simp only [pair, ite_eq_right hij.ne', ite_eq_right (hjl.trans_lt hlm).ne, ite_true]
      split <;> omega
    · simp only [pair, ite_eq_right hx]
      split_ifs <;> omega
  let rest (x : Fin k) := r x - (pair i m x + pair j l x)
  have hrest : h - 2 ≤ ∑ x, rest x := by
    unfold rest
    rw [Finset.sum_tsub_distrib _ (fun x _ => room x), Finset.sum_add_distrib, two, two]
    omega
  obtain ⟨s, hs, _, _⟩ := exists_packed (Equiv.refl _) rest (h - 2) hrest idx 0 (by simp)
  have fill (u v : Fin k) (huv : ∀ x, pair u v x ≤ pair i m x + pair j l x) :
      Feasible r h (s + pair u v) := by
    constructor
    · intro x
      have hx := hs.1 x
      unfold rest at hx
      have := room x
      have := huv x
      rw [Pi.add_apply]
      omega
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hs.2, two]
      omega
  have eval (b : Fin k → ℤ) (u v : Fin k) :
      weight b (s + pair u v) = weight b s + (b u + b v) := by
    simp [weight, pair, mul_add, mul_ite, apply_ite Nat.cast, Finset.sum_add_distrib]
  have he := weight_eq_of_card_eq ha hr (by omega) (by omega) hc
    (fill i m fun _ => Nat.le_add_right ..) (fill j l fun _ => Nat.le_add_left ..) (by
      rw [eval, eval]
      simp only [idx]
      omega)
  rw [eval, eval] at he
  omega

/-- **Yang–Chen lower bound for generalized $h$-fold sumsets.** Let $k, h \in \mathbb{N}$ and let
$\bar r = (r_0, \dots, r_{k-1})$ be positive integers with $2 \le h \le r_0 + \dots + r_{k-1}$, and
let $L(\bar r, h)$ be the Yang–Chen bound. For all integers $a_0 < a_1 < \dots < a_{k-1}$, the
generalized $h$-fold sumset $h^{(\bar r)}A$ of $A = (a_0, \dots, a_{k-1})$ has at least
$L(\bar r, h)$ elements; and there exist integers $a_0 < a_1 < \dots < a_{k-1}$ for which
$h^{(\bar r)}A$ has exactly $L(\bar r, h)$ elements.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 2 (Yang and Chen) (`integers-2024-A116-thm-2`). -/
public theorem yangChen_card_generalizedHFoldSumset_ge {k : ℕ} (r : Fin k → ℕ)
    (hr : ∀ i, 0 < r i) (h : ℕ) (hh : 2 ≤ h) (hhr : h ≤ ∑ i, r i) :
    (∀ a : Fin k → ℤ, StrictMono a →
      yangChenBound r h ≤ (generalizedHFoldSumset a r h).card) ∧
    ∃ a : Fin k → ℤ, StrictMono a ∧
      ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h := by
  obtain ⟨hlower, heq⟩ :=
    yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r hr h (by omega) hhr
  have hmono : StrictMono (idx (k := k)) := fun _ _ hij => by exact_mod_cast hij
  exact ⟨hlower, idx, hmono, heq⟩

/-- **Yang–Chen inverse theorem for three terms.** Let $a_0 < a_1 < a_2$ be integers,
$A = \{a_0, a_1, a_2\}$, $\bar r = (r_0, r_1, r_2)$ positive integers and $h \ge 2$ an integer
with $h \le r_0 + r_1 + r_2 - 2$, and let $L(\bar r, h)$ be the Yang–Chen bound. If $r_1 = 1$,
then the generalized $h$-fold sumset $h^{(\bar r)}A$ has exactly $L(\bar r, h)$ elements. If
$r_1 \ge 2$, then $h^{(\bar r)}A$ has exactly $L(\bar r, h)$ elements if and only if $A$ is an
arithmetic progression of length $3$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 4 (Yang and Chen) (`integers-2024-A116-thm-4`). -/
public theorem yangChen_card_generalizedHFoldSumset_eq_three (a : Fin 3 → ℤ)
    (ha : StrictMono a) (r : Fin 3 → ℕ) (hr : ∀ i, 0 < r i) (h : ℕ) (hh : 2 ≤ h)
    (hhr : h + 2 ≤ r 0 + r 1 + r 2) :
    (r 1 = 1 → ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h) ∧
    (2 ≤ r 1 → (((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h ↔
      (Set.range a).IsAPOfLength 3)) := by
  have htotal : h ≤ ∑ i, r i := by rw [Fin.sum_univ_three]; omega
  have heq := (yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r hr h
    (by omega) htotal).2
  constructor
  · intro hr1
    rw [card_sumset_eq_indices_of_middle_one a ha r h hr1]
    exact heq
  · intro hr1
    rw [Set.IsAPOfLength.range_fin_three_iff ha]
    constructor
    · intro hcard
      exact YangChen.sub_eq_sub_of_card_eq ha hr hh (by rwa [Fin.sum_univ_three]) hcard
        (i := 0) (j := 1) (l := 1) (m := 2) (by decide) le_rfl (by decide) (fun _ => hr1) rfl
    · intro hgap
      rw [card_sumset_eq_indices_of_gaps_eq ha r h hgap]
      exact heq

namespace YangChen

variable {k h : ℕ} {r : Fin k → ℕ} {a : Fin k → ℤ}

/-- For positive capacities and a strictly increasing integer tuple, when at least one term
is chosen and at least one is left out, equality in the Yang–Chen bound is equivalent to the
sum depending only on the sum of the indices (both counted with multiplicity). -/
public theorem card_eq_iff_weight_eq (ha : StrictMono a) (hr : ∀ i, 0 < r i)
    (hh : 0 < h) (hcap : h < ∑ i, r i) :
    ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h ↔
      ∀ s t : Fin k → ℕ, s ≤ r → t ≤ r → ∑ i, s i = h → ∑ i, t i = h →
        ∑ i, (i.val : ℤ) * s i = ∑ i, (i.val : ℤ) * t i → ∑ i, a i * s i = ∑ i, a i * t i := by
  let S := generalizedHFoldSumset a r h
  let I := generalizedHFoldSumset idx r h
  obtain ⟨lower, bound⟩ :=
    yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r hr h hh hcap.le
  change (I.card : ℤ) = _ at bound
  change (S.card : ℤ) = _ ↔ ∀ s t : Fin k → ℕ, s ≤ r → t ≤ r → ∑ i, s i = h →
    ∑ i, t i = h → weight idx s = weight idx t → weight a s = weight a t
  constructor
  · intro heq
    -- At equal index sums the two chains below and above would together be too long
    -- if their endpoints had different values.
    have le {s t : Fin k → ℕ} (hs : Feasible r h s) (ht : Feasible r h t)
        (hst : weight idx s = weight idx t) : weight a s ≤ weight a t := by
      by_contra! hlt
      have hm : weight idx s ∈ I := mem_sumset.mpr ⟨s, hs, rfl⟩
      have hne : I.Nonempty := ⟨_, hm⟩
      obtain ⟨l, hl, el⟩ := mem_sumset.mp (I.min'_mem hne)
      obtain ⟨u, hu, eu⟩ := mem_sumset.mp (I.max'_mem hne)
      have hI := Finset.card_le_card (show I ⊆ Finset.Icc (I.min' hne) (I.max' hne) from
        fun x hx => Finset.mem_Icc.mpr ⟨I.min'_le x hx, I.le_max' x hx⟩)
      rw [Int.card_Icc] at hI
      have hmin := I.min'_le _ hm
      have hmax := I.le_max' _ hm
      let L := S.filter fun x => x ≤ weight a t
      let U := S.filter fun x => weight a s ≤ x
      have hL := count_steps_below hr hcap ha ht hl (weight idx t - I.min' hne).toNat (by omega)
      have hU := count_steps hr hh ha hu (I.max' hne - weight idx s).toNat s hs (by omega)
      change _ ≤ L.card at hL
      change _ ≤ U.card at hU
      have disj : Disjoint L U := Finset.disjoint_left.mpr fun _ hx hy =>
        hlt.not_ge ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2)
      have total := Finset.card_le_card (show L ∪ U ⊆ S from
        Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..))
      rw [Finset.card_union_of_disjoint disj] at total
      omega
    intro s t hs ht es et e
    exact le_antisymm (le ⟨hs, es⟩ ⟨ht, et⟩ e) (le ⟨ht, et⟩ ⟨hs, es⟩ e.symm)
  · intro hw
    have choose (x : S) : ∃ s, Feasible r h s ∧ weight a s = x.val := mem_sumset.mp x.property
    let f (x : S) : I := ⟨weight idx (choose x).choose,
      mem_sumset.mpr ⟨_, (choose x).choose_spec.1, rfl⟩⟩
    have inj : Function.Injective f := by
      intro x y he
      obtain ⟨hx, ex⟩ := (choose x).choose_spec
      obtain ⟨hy, ey⟩ := (choose y).choose_spec
      exact Subtype.ext (ex.symm.trans
        ((hw _ _ hx.1 hy.1 hx.2 hy.2 (congrArg Subtype.val he)).trans ey))
    have ub : S.card ≤ I.card := Finset.card_le_card_of_injective inj
    exact le_antisymm ((Int.ofNat_le.mpr ub).trans_eq bound) (lower a ha)

/-- If an increasing integer tuple attains the Yang–Chen bound, two gaps between consecutive
entries are equal provided their four endpoints are available, counting a common endpoint twice.
The capacities must be positive, with at least two terms chosen and at least two left out. -/
public theorem gap_eq_of_card_eq (ha : StrictMono a) (hr : ∀ i, 0 < r i)
    (hh : 2 ≤ h) (hcap : h + 2 ≤ ∑ i, r i)
    (heq : ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h)
    {i i' j j' : Fin k} (hi : i'.val = i.val + 1) (hj : j'.val = j.val + 1)
    (hij : i' ≤ j) (hover : i' = j → 2 ≤ r j) : a i' - a i = a j' - a j := by
  -- Reserve both pairs, then use the same filler for each of the two sums.
  let pair (x y z : Fin k) : ℕ := (if z = x then 1 else 0) + if z = y then 1 else 0
  have size (x y : Fin k) : ∑ z, pair x y z = 2 := by simp [pair, Finset.sum_add_distrib]
  let b := pair i j' + pair i' j
  have hb (z : Fin k) : b z ≤ r z := by
    have := hr z
    have : i < i' := by omega
    have : j < j' := by omega
    simp only [b, Pi.add_apply, pair]
    split_ifs <;> grind
  have room : h - 2 ≤ ∑ z, (r - b) z := by
    have tot : ∑ z, b z = 4 := by simp [b, Finset.sum_add_distrib, size]
    simp only [Pi.sub_apply, Finset.sum_tsub_distrib _ (fun z _ => hb z)]
    omega
  obtain ⟨v, hv, _, _⟩ := exists_packed (Equiv.refl _) (r - b) (h - 2) room idx 0 (by simp)
  have fill {x y : Fin k} (hp : pair x y ≤ b) : Feasible r h (v + pair x y) := by
    constructor
    · intro z
      have hz : v z ≤ r z - b z := hv.1 z
      rw [Pi.add_apply]
      exact (Nat.add_le_add_left (hp z) _).trans ((Nat.le_sub_iff_add_le (hb z)).mp hz)
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hv.2, size]
      omega
  have wt (c : Fin k → ℤ) (x y : Fin k) :
      weight c (v + pair x y) = weight c v + (c x + c y) := by
    simp [weight, pair, mul_add, Finset.sum_add_distrib, mul_ite, apply_ite Nat.cast]
  have hs := fill (show pair i j' ≤ b from fun _ => Nat.le_add_right ..)
  have ht := fill (show pair i' j ≤ b from fun _ => Nat.le_add_left ..)
  have same : weight idx (v + pair i j') = weight idx (v + pair i' j) := by
    rw [wt, wt]
    simp only [idx]
    omega
  have e : weight a (v + pair i j') = weight a (v + pair i' j) :=
    (card_eq_iff_weight_eq ha hr (by omega) (by omega)).mp heq _ _ hs.1 ht.1 hs.2 ht.2 same
  rw [wt, wt] at e
  omega

-- With at least five terms, equality makes every gap equal to the first one.
private lemma gap_eq_first_of_card_eq (hk : 5 ≤ k) (ha : StrictMono a) (hr : ∀ i, 0 < r i)
    (hh : 2 ≤ h) (hcap : h + 2 ≤ ∑ i, r i)
    (heq : ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h)
    (n : ℕ) (hn : n + 1 < k) :
    a ⟨n + 1, hn⟩ - a ⟨n, by omega⟩ = a ⟨1, by omega⟩ - a ⟨0, by omega⟩ := by
  have gap (m n : ℕ) (hmn : m + 2 ≤ n) (hn : n + 1 < k) :
      a ⟨m + 1, by omega⟩ - a ⟨m, by omega⟩ = a ⟨n + 1, hn⟩ - a ⟨n, by omega⟩ :=
    gap_eq_of_card_eq ha hr hh hcap heq rfl rfl (Fin.mk_le_mk.mpr (by omega))
      fun e => absurd (Fin.mk.inj e) (by omega)
  rcases n with _ | _ | n
  · rfl
  · exact (gap 1 3 le_rfl (by omega)).trans (gap 0 3 (by omega) (by omega)).symm
  · exact (gap 0 (n + 2) (by omega) hn).symm

-- With at least five terms, equality makes the terms an arithmetic progression.
private lemma isAPOfLength_of_card_eq (hk : 5 ≤ k) (ha : StrictMono a) (hr : ∀ i, 0 < r i)
    (hh : 2 ≤ h) (hcap : h + 2 ≤ ∑ i, r i)
    (heq : ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h) :
    (Set.range a).IsAPOfLength k := by
  have hterm (n : ℕ) (hn : n < k) :
      a ⟨n, hn⟩ = a ⟨0, by omega⟩ + n * (a ⟨1, by omega⟩ - a ⟨0, by omega⟩) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hgap := gap_eq_first_of_card_eq hk ha hr hh hcap heq n hn
      have := ih (by omega)
      push_cast
      linarith
  refine ⟨a ⟨0, by omega⟩, a ⟨1, by omega⟩ - a ⟨0, by omega⟩, ?_, ?_⟩
  · rw [ENat.card_congr (Equiv.ofInjective _ ha.injective).symm,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i.val, by exact_mod_cast i.isLt, ?_⟩
      rw [nsmul_eq_mul]
      exact (hterm i.val i.isLt).symm
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < k := by exact_mod_cast hn
      exact ⟨⟨n, hn'⟩, by rw [hterm n hn', nsmul_eq_mul]⟩

-- An increasing arithmetic progression indexed by `Fin k` is an affine image of the indices.
private lemma exists_affine_of_isAPOfLength {a : Fin k → ℤ} (ha : StrictMono a) (hk : 2 ≤ k)
    (hap : (Set.range a).IsAPOfLength k) : ∃ c e : ℤ, ∀ i, a i = c + e * i.val := by
  obtain ⟨b, d, hb⟩ := hap.eq
  have hrange : Set.range a = Set.range (fun n : Fin k => b + d * idx n) := by
    rw [hb]
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, by exact_mod_cast hn⟩, by simp [idx, mul_comm]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n.val, by exact_mod_cast n.isLt, by simp [idx, mul_comm]⟩
  have h01 : a ⟨0, by omega⟩ < a ⟨1, by omega⟩ := ha (Fin.mk_lt_mk.mpr (by omega))
  rcases lt_trichotomy d 0 with hd | hd | hd
  · let c := b + d * ((k : ℤ) - 1)
    have hg : StrictMono (fun n : Fin k => c + -d * idx n) := fun x y hxy => by
      have : (x.val : ℤ) < y.val := by exact_mod_cast hxy
      simp only [idx]
      nlinarith
    have hrev (n : Fin k) : b + d * idx n = c + -d * idx (Fin.rev n) := by
      simp only [c, idx, Fin.val_rev]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hrange' : Set.range a = Set.range (fun n : Fin k => c + -d * idx n) := by
      rw [hrange]
      ext x
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨Fin.rev n, (hrev n).symm⟩
      · rintro ⟨n, rfl⟩
        refine ⟨Fin.rev n, ?_⟩
        change b + d * idx (Fin.rev n) = c + -d * idx n
        rw [hrev (Fin.rev n), Fin.rev_rev]
    exact ⟨c, -d, fun i =>
      congrFun ((StrictMono.range_inj_of_wellFoundedLT ha hg).mp hrange') i⟩
  · exfalso
    have hconst (i : Fin k) : a i = b := by
      obtain ⟨n, hn⟩ : a i ∈ Set.range (fun n : Fin k => b + d * idx n) :=
        hrange ▸ Set.mem_range_self i
      simpa [hd] using hn.symm
    have := hconst ⟨0, by omega⟩
    have := hconst ⟨1, by omega⟩
    omega
  · have hg : StrictMono (fun n : Fin k => b + d * idx n) := fun x y hxy => by
      have : (x.val : ℤ) < y.val := by exact_mod_cast hxy
      simp only [idx]
      nlinarith
    exact ⟨b, d, fun i =>
      congrFun ((StrictMono.range_inj_of_wellFoundedLT ha hg).mp hrange) i⟩

end YangChen

/-- **Yang–Chen inverse theorem for at least five terms.** Let $k \ge 5$ and $h \ge 2$ be integers,
let $\bar r = (r_0, \dots, r_{k-1})$ be positive integers with $h \le r_0 + \dots + r_{k-1} - 2$,
and let $L(\bar r, h)$ be the Yang–Chen bound. For all integers $a_0 < a_1 < \dots < a_{k-1}$,
with $A = \{a_0, \dots, a_{k-1}\}$, the generalized $h$-fold sumset $h^{(\bar r)}A$ has exactly
$L(\bar r, h)$ elements if and only if $A$ is an arithmetic progression of length $k$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 3 (Yang and Chen) (`integers-2024-A116-thm-3`). -/
public theorem yangChen_card_generalizedHFoldSumset_eq_iff_isAP {k : ℕ} (hk : 5 ≤ k)
    (r : Fin k → ℕ) (hr : ∀ i, 0 < r i) (h : ℕ) (hh : 2 ≤ h) (hhr : h + 2 ≤ ∑ i, r i)
    (a : Fin k → ℤ) (ha : StrictMono a) :
    ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h ↔
      (Set.range a).IsAPOfLength k := by
  constructor
  · exact isAPOfLength_of_card_eq hk ha hr hh hhr
  · intro hap
    -- The terms are affine in their indices, so each sum is affine in its index sum.
    obtain ⟨c, e, hae⟩ := exists_affine_of_isAPOfLength ha (by omega) hap
    refine (card_eq_iff_weight_eq ha hr (by omega) (by omega)).mpr fun s t _ _ hs ht hw => ?_
    simp only [hae, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Nat.cast_sum, hs, ht, hw]

end MetaMathlibExt
