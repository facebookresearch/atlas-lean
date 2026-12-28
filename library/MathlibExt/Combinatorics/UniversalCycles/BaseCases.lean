/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
import MathlibExt.Combinatorics.UniversalCycles.Cover

/-!
# Cyclic covers in small uniformity

For pairs, enlarge an odd alphabet two letters at a time. Append a closed segment which
visits precisely the pairs containing a new letter.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

-- The two letters not present in the old cycle are numbered n and n + 1.
private def segment (n t : ℕ) : ℕ :=
  if t = 2 * n then n + 1 else if t = 2 * n + 1 then 0 else
    if t % 2 = 0 then t / 2 else n + t / 2 % 2

private theorem segment_lt {n t : ℕ} (ht : t ≤ 2 * n + 1) : segment n t < n + 2 := by
  unfold segment
  split_ifs <;> omega

private def crosses (w : ℕ → ℕ) (i a b : ℕ) : Prop :=
  (w i = a ∧ w (i + 1) = b) ∨ (w i = b ∧ w (i + 1) = a)

private theorem segment_crosses {n a b : ℕ} (hn : n % 2 = 1) (hab : a < b)
    (hb : n ≤ b) (hb' : b < n + 2) : ∃ i < 2 * n + 1, crosses (segment n) i a b := by
  by_cases ha : a = n
  · refine ⟨2 * n - 1, by omega, Or.inl ?_⟩
    simp only [segment]
    split_ifs <;> omega
  by_cases hz : a = 0
  · by_cases h : b = n
    · refine ⟨0, by omega, Or.inl ?_⟩
      have h0 : 0 ≠ 2 * n := by omega
      have h1 : 1 ≠ 2 * n := by omega
      constructor <;> simp +arith [segment, hz, h, h0, h1]
      omega
    · refine ⟨2 * n, by omega, Or.inr ?_⟩
      simp [segment, hz]
      omega
  by_cases hp : b = n + a % 2
  · refine ⟨2 * a, by omega, Or.inl ?_⟩
    simp only [segment]
    split_ifs <;> omega
  · refine ⟨2 * a - 1, by omega, Or.inr ?_⟩
    simp only [segment]
    split_ifs <;> omega

private def tour (n : ℕ) (w : ℕ → ℕ) : Prop :=
  w 0 = 0 ∧ w (n.choose 2) = 0 ∧ (∀ i ≤ n.choose 2, w i < n) ∧
    ∀ a b, a < b → b < n → ∃ i < n.choose 2, crosses w i a b

private theorem tour_step {n : ℕ} (hn : n % 2 = 1) {w : ℕ → ℕ} (hw : tour n w) :
    ∃ v, tour (n + 2) v := by
  obtain ⟨h0, hend, hlt, hcov⟩ := hw
  let L := n.choose 2
  have hlen : (n + 2).choose 2 = L + (2 * n + 1) := by
    simp [Nat.choose_succ_succ, L]
    omega
  let v := fun t ↦ if t ≤ L then w t else segment n (t - L)
  have hleft (i : ℕ) (hi : i ≤ L) : v i = w i := by simp [v, hi]
  have hright (j : ℕ) : v (L + j) = segment n j := by
    by_cases hj : j = 0
    · subst j
      simp [v, hend, segment, L, show 0 ≠ 2 * n by omega]
    · simp [v, show ¬L + j ≤ L by omega]
  refine ⟨v, (hleft 0 (Nat.zero_le _)).trans h0, ?_, ?_, ?_⟩
  · rw [hlen, hright]
    simp [segment]
  · intro i hi
    rw [hlen] at hi
    by_cases h : i ≤ L
    · exact (hleft i h).symm ▸ (show w i < n + 2 from (hlt i h).trans (by omega))
    · rw [show i = L + (i - L) by omega, hright]
      exact segment_lt (by omega)
  · intro a b hab hb
    rw [hlen]
    by_cases h : b < n
    · obtain ⟨i, hi, hc⟩ := hcov a b hab h
      refine ⟨i, by dsimp [L]; omega, ?_⟩
      simpa only [crosses, hleft i hi.le, hleft (i + 1) hi] using hc
    · obtain ⟨i, hi, hc⟩ := segment_crosses hn hab (by omega) hb
      refine ⟨L + i, by omega, ?_⟩
      simpa only [crosses, Nat.add_assoc, hright] using hc

private theorem tour_exists {n : ℕ} (hn : n % 2 = 1) : ∃ w, tour n w := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one =>
    refine ⟨fun _ ↦ 0, ?_⟩
    simp [tour]
    omega
  | more n ih _ =>
    obtain ⟨w, hw⟩ := ih (by omega)
    exact tour_step (by omega) hw

private def window {n k : ℕ} (c : Fin (n.choose k) → Fin n) (hp : 0 < n.choose k)
    (i : Fin (n.choose k)) : Finset (Fin n) :=
  Finset.univ.image fun j : Fin k ↦ c ⟨(i.val + j.val) % n.choose k, Nat.mod_lt _ hp⟩

private theorem pairs_cover (n : ℕ) (hn : n % 2 = 1) :
    ∃ c : Fin (n.choose 2) → Fin n, ∀ hp S, S.card = 2 → ∃ i, window c hp i = S := by
  obtain ⟨w, h0, hend, hlt, hcov⟩ := tour_exists hn
  let c (i : Fin (n.choose 2)) : Fin n := ⟨w i, hlt _ i.isLt.le⟩
  refine ⟨c, ?_⟩
  intro hp S hS
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS
  have pair (a b : Fin n) (hab : a < b) : ∃ i, window c hp i = {a, b} := by
    obtain ⟨i, hi, hc⟩ := hcov a b hab b.isLt
    have hlast : w ((i + 1) % n.choose 2) = w (i + 1) := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
      · rw [Nat.mod_eq_of_lt h]
      · rw [show i + 1 = n.choose 2 from h, Nat.mod_self, h0, hend]
    let u : Fin n := c ⟨i, hi⟩
    let v : Fin n := c ⟨(i + 1) % n.choose 2, Nat.mod_lt _ hp⟩
    have huv : window c hp ⟨i, hi⟩ = {u, v} := by
      simp [window, Finset.univ_fin2, Nat.mod_eq_of_lt hi, u, v]
    refine ⟨⟨i, hi⟩, huv.trans ?_⟩
    rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [show u = a from Fin.ext h₁, show v = b from Fin.ext (hlast.trans h₂)]
    · rw [show u = b from Fin.ext h₁, show v = a from Fin.ext (hlast.trans h₂), Finset.pair_comm]
  rcases lt_or_gt_of_ne hxy with h | h
  · exact pair x y h
  · simpa only [Finset.pair_comm y x] using pair y x h

private theorem singletons_cover (n : ℕ) :
    ∃ c : Fin (n.choose 1) → Fin n, ∀ hp S, S.card = 1 → ∃ i, window c hp i = S := by
  let c := Fin.cast (Nat.choose_one_right n)
  refine ⟨c, ?_⟩
  intro hp S hS
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS
  let i := Fin.cast (Nat.choose_one_right n).symm x
  refine ⟨i, ?_⟩
  simp [window, i, c, Nat.mod_eq_of_lt x.isLt]

/-- **Universal cycles for subsets of size at most two.** Suppose $k\le2$, $n\ge1$, and
$k\mid\binom{n-1}{k-1}$, with truncated natural subtraction. There is a cyclic word of length
$\binom nk$ on $n$ letters. When that length is positive, its cyclic $k$-windows have size $k$
and give each $k$-subset exactly once. The case $k=0$ would require $0\mid1$, which is false. The
pair $(n,k)=(1,2)$ satisfies divisibility but has no starting positions; the positive-length
premise is then false.

Source: [F. Chung, P. Diaconis and R. Graham, *Universal cycles for combinatorial structures*
(original work)][chungDiaconisGraham1992], as cited in [S. Glock, F. Joos, D. Kühn and D. Osthus,
*Euler tours in hypergraphs* (arXiv:1808.07720v2, §1.1, Conjecture 1 and reference 6; this
formulation is derived here)][glockJoosKuhnOsthus2020]. -/
public theorem exists_cycle_of_le_two (n k : ℕ) (hk : k ≤ 2) (hn : 1 ≤ n)
    (hd : k ∣ (n - 1).choose (k - 1)) : ∃ c : Fin (n.choose k) → Fin n,
    ∀ hp : 0 < n.choose k,
      let W := fun i : Fin (n.choose k) ↦ Finset.univ.image fun j : Fin k ↦
        c ⟨(i.val + j.val) % n.choose k, Nat.mod_lt _ hp⟩
      (∀ i, (W i).card = k) ∧ ∀ S : Finset (Fin n), S.card = k → ∃! i, W i = S := by
  have hc : ∃ c : Fin (n.choose k) → Fin n, ∀ hp S, S.card = k → ∃ i, window c hp i = S := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · simp at hd
    · exact singletons_cover n
    · simp at hd
      exact pairs_cover n (by omega)
  obtain ⟨c, hc⟩ := hc
  refine ⟨c, ?_⟩
  intro hp
  exact exact_enumeration_of_cover (window c hp) (hc hp)

end MathlibExt.Combinatorics.UniversalCycles
