/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SlowANimGeneralReduction
import MathlibExt.GameTheory.SlowANimReductionCap
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Reduced options in slow exact Nim

When a legal move on all but one stack needs reduction, the omitted stack is maximal.
The surplus above the reducedness bound determines whether to chop at one or two below
that maximum.
-/

namespace MetaMathlibExt

private abbrev oddCount {n : ℕ} (p : Fin n → ℕ) :=
  (Finset.univ.filter fun i => Odd (p i)).card

private abbrev tops {n : ℕ} (p : Fin n → ℕ) (M : ℕ) :=
  Finset.univ.filter fun i => p i = M

private abbrev lower {n : ℕ} (p : Fin n → ℕ) (i : Fin n) := p i - 1

private abbrev lowerTops {n : ℕ} (p : Fin n → ℕ) (M : ℕ) (i : Fin n) :=
  if p i = M then p i - 2 else p i - 1

private theorem lower_sum {n : ℕ} {p : Fin n → ℕ} (pos : ∀ i, 0 < p i) :
    (∑ i, lower p i) + n = ∑ i, p i := by
  calc
    _ = ∑ i, (lower p i + 1) := by simp [Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (pos i)

private theorem lower_odds {n : ℕ} {p : Fin n → ℕ} (pos : ∀ i, 0 < p i) :
    oddCount (lower p) = n - oddCount p := by
  have hf : (Finset.univ.filter fun i => Odd (lower p i)) =
      Finset.univ.filter fun i => ¬ Odd (p i) := by
    apply Finset.filter_congr
    intro i _
    have := pos i
    simp only [lower, Nat.odd_iff]
    omega
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => Odd (p i))
  rw [Finset.card_univ, Fintype.card_fin] at hc
  unfold oddCount
  rw [hf]
  omega

private theorem tight_bounds {n k M : ℕ} {p : Fin n → ℕ} (hn : n = k + 1)
    (pos : ∀ i, 0 < p i) (hM : 0 < M) (total : (∑ i, p i) = k * M) :
    2 ≤ M ∧ (tops p M).card < k := by
  have hlo : n + (tops p M).card * (M - 1) ≤ ∑ i, p i := by
    calc
      _ = ∑ i, (1 + if p i = M then M - 1 else 0) := by
        simp [Finset.sum_add_distrib, ← Finset.sum_filter, tops]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by split_ifs <;> have := pos i <;> omega
  have hprod : k * M = k * (M - 1) + k := by
    calc
      k * M = k * ((M - 1) + 1) := congrArg (k * ·) (Nat.sub_add_cancel hM).symm
      _ = _ := Nat.mul_succ ..
  constructor
  · by_contra! h
    have : M = 1 := by omega
    simp_all
  · by_contra! h
    have := Nat.mul_le_mul_right (M - 1) h
    omega

private theorem lowerTops_sum {n M : ℕ} {p : Fin n → ℕ} (pos : ∀ i, 0 < p i) (hM : 2 ≤ M) :
    (∑ i, lowerTops p M i) + (tops p M).card + n = ∑ i, p i := by
  rw [← lower_sum pos]
  congr 1
  calc
    _ = ∑ i, (lowerTops p M i + if p i = M then 1 else 0) := by
      simp [Finset.sum_add_distrib, ← Finset.sum_filter, tops]
    _ = _ := Finset.sum_congr rfl fun i _ => by
      simp only [lowerTops, lower]; split_ifs <;> omega

private theorem lowerTops_odds {n M : ℕ} {p : Fin n → ℕ} (pos : ∀ i, 0 < p i) (hM : 2 ≤ M) :
    (Even M → (tops p M).card ≤ n - oddCount p ∧
      oddCount (lowerTops p M) = n - oddCount p - (tops p M).card) ∧
    (Odd M → (tops p M).card ≤ oddCount p ∧
      oddCount (lowerTops p M) = n - oddCount p + (tops p M).card) := by
  classical
  let E := Finset.univ.filter fun i => ¬ Odd (p i)
  let O := Finset.univ.filter fun i => Odd (p i)
  let T := tops p M
  have hE : E.card = n - oddCount p := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => Odd (p i))
    rw [Finset.card_univ, Fintype.card_fin] at h
    change O.card + E.card = n at h
    change E.card = n - O.card
    omega
  constructor
  · intro he
    have hsub : T ⊆ E := by
      intro i hi
      have ht := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht ▸ (Nat.not_odd_iff_even.mpr he)⟩
    have H : (Finset.univ.filter fun i => Odd (lowerTops p M i)) = E \ T := by
      ext i
      have := pos i
      simp only [E, T, tops, lowerTops, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and, Nat.odd_iff]
      rw [Nat.even_iff] at he
      split_ifs <;> omega
    exact ⟨hE ▸ Finset.card_le_card hsub, by
      change (Finset.univ.filter _).card = _
      rw [H, Finset.card_sdiff_of_subset hsub, hE]⟩
  · intro ho
    have hsub : T ⊆ O := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2 ▸ ho⟩
    have hd : Disjoint E T := Finset.disjoint_left.mpr fun i hi ht =>
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (hsub ht)).2
    have H : (Finset.univ.filter fun i => Odd (lowerTops p M i)) = E ∪ T := by
      ext i
      have := pos i
      simp only [E, T, tops, lowerTops, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Nat.odd_iff]
      rw [Nat.odd_iff] at ho
      split_ifs <;> omega
    exact ⟨Finset.card_le_card hsub, by
      change (Finset.univ.filter _).card = _
      rw [H, Finset.card_union_of_disjoint hd, hE]⟩

private theorem total_residue {k M t : ℕ} (ht : t < k) :
    (Even M ∧ (k * M + t) % (2 * k) = t) ∨
    (Odd M ∧ (k * M + t) % (2 * k) = k + t) := by
  rcases Nat.even_or_odd M with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine Or.inl ⟨⟨m, hm⟩, ?_⟩
    rw [show k * M + t = t + (2 * k) * m by rw [hm]; ring]
    simp [Nat.mod_eq_of_lt (show t < 2 * k by omega)]
  · refine Or.inr ⟨⟨m, hm⟩, ?_⟩
    rw [show k * M + t = (k + t) + (2 * k) * m by rw [hm]; ring]
    simp [Nat.mod_eq_of_lt (show k + t < 2 * k by omega)]

-- Identify the new residue by adding the loss back on both sides modulo B.
private theorem residue_after_loss {x d s B z : ℕ} (h : (x + d) % B = s) (hz : z < B)
    (hs : z + d = s ∨ z + d = s + B) : x % B = z := by
  have hsmall : s < B := h ▸ Nat.mod_lt _ (by omega)
  have hmod : Nat.ModEq B (x + d) (z + d) := by
    change (x + d) % B = (z + d) % B
    rcases hs with hs | hs <;> rw [hs, h] <;> simp [Nat.mod_eq_of_lt hsmall]
  have hcancel := Nat.ModEq.add_right_cancel' d hmod
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hz] using hcancel

-- The only possible unreduced cap above the first chop is the unchopped option;
-- in the tight case the first chop fails by exactly one token as well.
private theorem option_caps {n k M t : ℕ} {p q : Fin n → ℕ} (hn : n = k + 1)
    (hA : ({k} : Finset ℕ) ⊆ Finset.Icc 1 n) (pos : ∀ i, 0 < p i) (hM : 0 < M)
    (hpM : ∀ i, p i ≤ M) (hqM : Finset.univ.sup q = M)
    (hmiss : ∃ j, p j = M) (total : (∑ i, p i) = k * M + t)
    (hfirst : (fun i => min (q i) (M - 1)) = lower p)
    (hsecond : (fun i => min (q i) (M - 2)) = lowerTops p M)
    (hnot : ¬ SlowANimReduced {k} q) :
    (0 < t → slowANimReduction {k} q = lower p) ∧
    (t = 0 → slowANimReduction {k} q = lowerTops p M) := by
  have crit (v : Fin n → ℕ) : SlowANimReduced {k} v ↔ k * Finset.univ.sup v ≤ ∑ i, v i := by
    simpa using slowANimReduced_iff_nirb n {k} hA (Finset.singleton_nonempty k) v
  have capM : (fun i => min (q i) M) = q :=
    funext fun i => min_eq_left (hqM ▸ Finset.le_sup (Finset.mem_univ i))
  have sup1 : Finset.univ.sup (lower p) = M - 1 := by
    obtain ⟨j, hj⟩ := hmiss
    have h : lower p j ≤ Finset.univ.sup (lower p) := Finset.le_sup (Finset.mem_univ j)
    exact le_antisymm (Finset.sup_le fun i _ => Nat.sub_le_sub_right (hpM i) 1)
      (by simpa only [lower, hj] using h)
  have prod1 : k * (M - 1) + k = k * M := by
    simpa only [Nat.mul_add, Nat.mul_one] using congrArg (k * ·) (Nat.sub_add_cancel hM)
  have sum1 := lower_sum pos
  constructor
  · intro ht
    rw [← hfirst]
    apply slowANimReduction_eq_min n {k} hA q _ (hqM ▸ Nat.sub_le ..)
    · rw [hfirst, crit, sup1]; omega
    · intro m hm hle
      rw [hqM] at hle
      have : m = M := by omega
      simpa only [this, capM] using hnot
  · intro ht
    subst t
    rw [Nat.add_zero] at total
    obtain ⟨hM2, ha⟩ := tight_bounds hn pos hM total
    have sum2 := lowerTops_sum pos hM2
    have prod2 : k * (M - 2) + 2 * k = k * M := by
      simpa only [Nat.mul_add, Nat.mul_comm k 2] using congrArg (k * ·) (Nat.sub_add_cancel hM2)
    rw [← hsecond]
    apply slowANimReduction_eq_min n {k} hA q _ (hqM ▸ Nat.sub_le ..)
    · rw [hsecond, crit]
      have hsup : Finset.univ.sup (lowerTops p M) ≤ M - 2 := by
        apply Finset.sup_le
        intro i _
        have := hpM i
        unfold lowerTops; split_ifs <;> omega
      exact (Nat.mul_le_mul_left k hsup).trans (by omega)
    · intro m hm hle
      rw [hqM] at hle
      rcases (show m = M ∨ m = M - 1 by omega) with rfl | rfl
      · simpa only [capM] using hnot
      · rw [hfirst, crit, sup1]; omega

/-- **Options with reduction in Slow {n - 1}-Nim.** Let $n \ge 2$, $k = n - 1$ and $A = \{k\}$.
Let $p$ be a reduced position of Slow$A$-Nim on $n$ stacks, with $s = (p_1 + \dots + p_n) \bmod 2k$,
$o$ odd stacks, and maximum $M = \max_i p_i$ attained by $\alpha$ stacks. Let $p'$ be obtained
from $p$ by playing on a set $S$ of $k$ stacks, each holding at least one token in $p$, and
suppose that $p'$ is not reduced. Write $r = r(p')$ for its reduction,
$s' = (r_1 + \dots + r_n) \bmod 2k$ and $o'$ for the number of odd stacks of $r$. Then $M$ is
even if $s < k$ and odd if $s \ge k$. If $s \not\equiv 0 \pmod k$, then $r_i = \max(p_i - 1, 0)$
for every stack $i$, $o' = n - o$, and $s' = s + k - 1$ if $s < k$, $s' = s - (k + 1)$ if
$s > k$. If $s \equiv 0 \pmod k$, then $r_i = \max(p_i - 2, 0)$ for the stacks with $p_i = M$
and $r_i = \max(p_i - 1, 0)$ for the others; moreover, if $s = 0$ then
$\alpha \le \min(n - o, n - 2)$, $s' = k - 1 - \alpha$ and $o' = n - o - \alpha$, and if $s = k$
then $\alpha \le \min(o, n - 2)$, $s' = 2k - 1 - \alpha$ and $o' = n - o + \alpha$.

Stacks are labelled, so the paper's canonical-form display of $r(p')$ is written stackwise.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Lemma 6. -/
public theorem slowANim_n_sub_one_option_of_not_reduced (n : ℕ)
    (p : Fin n → ℕ) (hp : SlowANimReduced {n - 1} p) (S : Finset (Fin n))
    (hS : S.card = n - 1) (hSp : ∀ i ∈ S, 1 ≤ p i)
    (hred : ¬ SlowANimReduced {n - 1} (slowANimAfter p S)) :
    let k := n - 1
    let s := (∑ i, p i) % (2 * k)
    let o := (Finset.univ.filter fun i => Odd (p i)).card
    let M := Finset.univ.sup p
    let α := (Finset.univ.filter fun i => p i = M).card
    let r := slowANimReduction {n - 1} (slowANimAfter p S)
    let s' := (∑ i, r i) % (2 * k)
    let o' := (Finset.univ.filter fun i => Odd (r i)).card
    (s < k → Even M) ∧ (k ≤ s → Odd M) ∧
      (s % k ≠ 0 → r = (fun i => p i - 1) ∧ o' = n - o ∧
        s' = if s < k then s + k - 1 else s - (k + 1)) ∧
      (s % k = 0 → r = (fun i => if p i = M then p i - 2 else p i - 1) ∧
        (s = 0 → α ≤ n - o ∧ α ≤ n - 2 ∧ s' = k - 1 - α ∧ o' = n - o - α) ∧
        (s = k → α ≤ o ∧ α ≤ n - 2 ∧ s' = 2 * k - 1 - α ∧ o' = n - o + α)) := by
  -- With fewer than two stacks the move is empty, so `p'` would be `p`, which is reduced.
  have hn : 2 ≤ n := by
    by_contra h
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    apply hred
    have hempty : slowANimAfter p ∅ = p := by
      funext i
      simp [slowANimAfter]
    rwa [hempty]
  let k := n - 1
  let M := Finset.univ.sup p
  let q := slowANimAfter p S
  let N := ∑ i, p i
  let s := N % (2 * k)
  let t := N - k * M
  let r := slowANimReduction {k} q
  let a := (tops p M).card
  change (s < k → Even M) ∧ (k ≤ s → Odd M) ∧
    (s % k ≠ 0 → r = lower p ∧ oddCount r = n - oddCount p ∧
      (∑ i, r i) % (2 * k) = if s < k then s + k - 1 else s - (k + 1)) ∧
    (s % k = 0 → r = lowerTops p M ∧
      (s = 0 → a ≤ n - oddCount p ∧ a ≤ n - 2 ∧
        (∑ i, r i) % (2 * k) = k - 1 - a ∧ oddCount r = n - oddCount p - a) ∧
      (s = k → a ≤ oddCount p ∧ a ≤ n - 2 ∧
        (∑ i, r i) % (2 * k) = 2 * k - 1 - a ∧ oddCount r = n - oddCount p + a))
  have hnk : n = k + 1 := by dsimp [k]; omega
  have hk : 0 < k := by omega
  have hA : ({k} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    simpa only [Finset.singleton_subset_iff, Finset.mem_Icc] using
      And.intro (show 1 ≤ k by omega) (show k ≤ n by omega)
  have hsize : S.card ∈ ({k} : Finset ℕ) := Finset.mem_singleton.mpr hS
  have hgen := slowANim_generalReduction n {k} hA (Finset.singleton_nonempty k)
    p hp S hsize hSp hred
  simp only [Finset.min'_singleton] at hgen
  obtain ⟨⟨j, hjM, hj⟩, hbase, hlim⟩ := hgen.resolve_left (fun h => (hS ▸ h.1).false)
  change p j = M at hjM
  change k * M ≤ N at hbase
  change N < k * M + S.card at hlim
  have total : N = k * M + t := by dsimp [t]; omega
  have ht : t < k := by omega
  have full : insert j S = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp only [Finset.card_insert_of_notMem hj, Finset.card_univ, Fintype.card_fin, hS]
    omega
  have hle (i : Fin n) : p i ≤ M := Finset.le_sup (Finset.mem_univ i)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hM : 0 < M := (hSp i hi).trans (hle i)
  have pos (i : Fin n) : 0 < p i := by
    rcases Finset.mem_insert.mp (full ▸ Finset.mem_univ i) with rfl | h
    · simpa only [hjM] using hM
    · exact hSp i h
  have hother (i : Fin n) (h : i ∉ S) : p i = M := by
    have := (Finset.mem_insert.mp (full ▸ Finset.mem_univ i)).resolve_right h
    simpa only [this] using hjM
  have hqM : Finset.univ.sup q = M := by
    apply le_antisymm
    · apply Finset.sup_le
      intro x _
      have := hle x
      simp only [q, slowANimAfter]; split_ifs <;> omega
    · have h : q j ≤ Finset.univ.sup q := Finset.le_sup (Finset.mem_univ j)
      simpa only [q, slowANimAfter, ite_eq_right hj, hjM] using h
  have hc1 : (fun i => min (q i) (M - 1)) = lower p := by
    funext i
    have := hle i
    simp only [q, slowANimAfter, lower]
    split_ifs with hi
    · omega
    · rw [hother i hi]; omega
  have hc2 : (fun i => min (q i) (M - 2)) = lowerTops p M := by
    funext i
    have := hle i
    simp only [q, slowANimAfter, lowerTops]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]; split_ifs <;> omega
    · simp only [ite_eq_right hi, hother i hi, ite_true]; omega
  have caps := option_caps hnk hA pos hM hle hqM ⟨j, hjM⟩ total hc1 hc2 hred
  have split : (Even M ∧ s = t) ∨ (Odd M ∧ s = k + t) := by
    simpa only [s, total] using total_residue (M := M) ht
  have smod : s % k = t := by
    rcases split with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h, Nat.mod_eq_of_lt ht]
  have he (h : s < k) : Even M := (split.resolve_right (by rintro ⟨_, hs⟩; omega)).1
  have ho (h : k ≤ s) : Odd M := (split.resolve_left (by rintro ⟨_, hs⟩; omega)).1
  refine ⟨he, ho, ?_, ?_⟩
  · intro hs
    have htpos : 0 < t := by omega
    have hr : r = lower p := caps.1 htpos
    rw [hr]
    refine ⟨rfl, lower_odds pos, ?_⟩
    have loss : ((∑ i, lower p i) + n) % (2 * k) = s := by rw [lower_sum pos]
    split_ifs with h
    · apply residue_after_loss loss (by omega)
      exact Or.inr (by omega)
    · have hgt : k < s := by rcases split with ⟨_, hx⟩ | ⟨_, hx⟩ <;> omega
      have hlt : s < 2 * k := Nat.mod_lt _ (by omega)
      apply residue_after_loss loss (by omega)
      exact Or.inl (by omega)
  · intro hs
    have ht0 : t = 0 := by omega
    have htight : N = k * M := by simpa only [ht0, Nat.add_zero] using total
    obtain ⟨hM2, ha⟩ := tight_bounds hnk pos hM htight
    change a < k at ha
    have hr : r = lowerTops p M := caps.2 ht0
    rw [hr]
    have loss : ((∑ i, lowerTops p M i) + (a + n)) % (2 * k) = s := by
      rw [← Nat.add_assoc, lowerTops_sum pos hM2]
    have odds := lowerTops_odds pos hM2
    refine ⟨rfl, ?_, ?_⟩
    · intro h0
      obtain ⟨hb, hc⟩ := odds.1 (he (by omega))
      exact ⟨hb, by omega, residue_after_loss loss (by omega) (Or.inr (by omega)), hc⟩
    · intro h1
      obtain ⟨hb, hc⟩ := odds.2 (ho (by omega))
      exact ⟨hb, by omega, residue_after_loss loss (by omega) (Or.inr (by omega)), hc⟩

end MetaMathlibExt
