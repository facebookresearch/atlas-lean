/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.OpenAddressing
public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Open addressing: a counting bound on probe prefixes

Under uniform hashing, the probe sequence of a key in an `m`-slot (`m > 0`) open-addressing
table is a permutation of the slots, each of the `m!` permutations equally likely.
`first_k_probes_bound` bounds the number of permutations whose first `k` probes all
land in a set `S` of occupied slots by `m! * (|S| / m) ^ k`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.OpenAddressing

private theorem step_count {m : ℕ} (S : Finset (Fin m)) (k : ℕ) (hk : k < m) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k + 1 → π i ∈ S)).card * m ≤
    (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k → π i ∈ S)).card * S.card := by
  classical
  let j : Fin m := ⟨k, hk⟩
  have hjval : (j : ℕ) = k := rfl
  let A := Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k + 1 → π i ∈ S)
  let B := Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k → π i ∈ S)
  let f : Equiv.Perm (Fin m) × Fin m → Equiv.Perm (Fin m) × Fin m :=
    fun p => (p.1.trans (Equiv.swap (p.1 j) p.2), p.1 j)
  let g : Equiv.Perm (Fin m) × Fin m → Equiv.Perm (Fin m) × Fin m :=
    fun q => (q.1.trans (Equiv.swap q.2 (q.1 j)), q.1 j)
  have hgf : ∀ p : Equiv.Perm (Fin m) × Fin m, g (f p) = p := by
    intro p
    dsimp only [f, g]
    have h1 : (p.1.trans (Equiv.swap (p.1 j) p.2)) j = p.2 := by
      simp [Equiv.swap_apply_left]
    have h2 : (p.1.trans (Equiv.swap (p.1 j) p.2)).trans (Equiv.swap (p.1 j) ((p.1.trans (Equiv.swap (p.1 j) p.2)) j)) = p.1 := by
      rw [h1]
      rw [Equiv.trans_assoc, Equiv.swap_swap, Equiv.trans_refl]
    show ((p.1.trans (Equiv.swap (p.1 j) p.2)).trans (Equiv.swap (p.1 j) ((p.1.trans (Equiv.swap (p.1 j) p.2)) j)), (p.1.trans (Equiv.swap (p.1 j) p.2)) j) = p
    rw [h2, h1]
  have hf_inj : Function.Injective f := by
    have hli : Function.HasLeftInverse f := ⟨g, fun x => hgf x⟩
    exact hli.injective
  have hmaps : Set.MapsTo f ↑(A ×ˢ (Finset.univ : Finset (Fin m))) ↑(B ×ˢ S) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    rw [Finset.mem_coe, Finset.mem_product]
    obtain ⟨hpA, -⟩ := hp
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hpA
    dsimp only [f]
    constructor
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      show (Equiv.swap (p.1 j) p.2) (p.1 i) ∈ S
      have hi1 : (i : ℕ) < k + 1 := Nat.lt_add_right 1 hi
      have hpiS : p.1 i ∈ S := hpA i hi1
      have hne : p.1 i ≠ p.1 j := by
        intro hcon
        have hinj := p.1.injective
        have hij : i = j := hinj hcon
        have hval : (i : ℕ) = (j : ℕ) := congrArg (fun x : Fin m => (x : ℕ)) hij
        rw [hjval] at hval
        omega
      by_cases hxb : p.1 i = p.2
      · rw [hxb, Equiv.swap_apply_right]
        have hjS : p.1 j ∈ S := hpA j (by rw [hjval]; omega)
        exact hjS
      · rw [Equiv.swap_apply_of_ne_of_ne hne hxb]
        exact hpiS
    · have hjS : p.1 j ∈ S := hpA j (by rw [hjval]; omega)
      exact hjS
  have hinj : Set.InjOn f ↑(A ×ˢ (Finset.univ : Finset (Fin m))) := hf_inj.injOn
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_product, Finset.card_product] at hcard
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

private theorem card_filter_zero {m : ℕ} (S : Finset (Fin m)) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < 0 → π i ∈ S)).card = Nat.factorial m := by
  classical
  have hfil : Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < 0 → π i ∈ S) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro π
    rw [Finset.mem_filter]
    constructor
    · exact Finset.mem_univ π
    · intro i hi
      omega
  rw [hfil, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private theorem bound_le_aux {m : ℕ} (S : Finset (Fin m)) (hm : 0 < m) (k : ℕ) (hkm : k ≤ m) :
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k → π i ∈ S)).card : ℝ) ≤
    (Nat.factorial m : ℝ) * ((S.card : ℝ) / m) ^ k := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hratio_nonneg : (0 : ℝ) ≤ (S.card : ℝ) / (m : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos)
  have hall : ∀ k : ℕ, k ≤ m →
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k → π i ∈ S)).card : ℝ) ≤
      (Nat.factorial m : ℝ) * ((S.card : ℝ) / m) ^ k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [card_filter_zero]
      simp
    | succ k ih =>
      intro hkm
      have hkle : k ≤ m := Nat.le_of_succ_le hkm
      have hklt : k < m := by omega
      have hrec := step_count S k hklt
      have ihk := ih hkle
      have hcast : (((Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k + 1 → π i ∈ S)).card : ℕ) : ℝ) * (m : ℝ) ≤
          (((Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k → π i ∈ S)).card : ℕ) : ℝ) * (S.card : ℝ) := by
        have hnat : (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k + 1 → π i ∈ S)).card * m ≤
            (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k → π i ∈ S)).card * S.card := hrec
        have hle : ((((Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k + 1 → π i ∈ S)).card * m : ℕ)) : ℝ) ≤
            ((((Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k → π i ∈ S)).card * S.card : ℕ)) : ℝ) :=
          Nat.cast_le.mpr hnat
        push_cast at hle
        exact hle
      have hdiv : (((Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k + 1 → π i ∈ S)).card : ℕ) : ℝ) ≤
          ((((Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k → π i ∈ S)).card : ℕ) : ℝ) * (S.card : ℝ)) / (m : ℝ) :=
        (le_div_iff₀ hm_pos).mpr hcast
      have heq : ((((Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k → π i ∈ S)).card : ℕ) : ℝ) * (S.card : ℝ)) / (m : ℝ) =
          ((((Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k → π i ∈ S)).card : ℕ) : ℝ) * (((S.card : ℝ) / (m : ℝ)))) :=
        mul_div_assoc _ _ _
      rw [heq] at hdiv
      have hstep : (((Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k + 1 → π i ∈ S)).card : ℕ) : ℝ) ≤
          ((Nat.factorial m : ℝ) * ((S.card : ℝ) / m) ^ k) * ((S.card : ℝ) / (m : ℝ)) :=
        le_trans hdiv (mul_le_mul_of_nonneg_right ihk hratio_nonneg)
      have hpow : (Nat.factorial m : ℝ) * ((S.card : ℝ) / m) ^ (k + 1) =
          ((Nat.factorial m : ℝ) * ((S.card : ℝ) / m) ^ k) * ((S.card : ℝ) / (m : ℝ)) := by
        rw [pow_succ]
        ring
      rw [hpow]
      exact hstep
  exact hall k hkm

private theorem bound_gt_aux {m : ℕ} (S : Finset (Fin m)) (hm : 0 < m) (k : ℕ) (hkm : m < k) :
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k → π i ∈ S)).card : ℝ) ≤
    (Nat.factorial m : ℝ) * ((S.card : ℝ) / m) ^ k := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrhs_nonneg : (0 : ℝ) ≤ (Nat.factorial m : ℝ) * ((S.card : ℝ) / m) ^ k := by
    apply mul_nonneg (Nat.cast_nonneg _)
    apply pow_nonneg
    apply div_nonneg (Nat.cast_nonneg _)
    exact le_of_lt hm_pos
  by_cases hS : S = Finset.univ
  · have hfil : Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k → π i ∈ S) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro π
      rw [Finset.mem_filter]
      constructor
      · exact Finset.mem_univ π
      · intro i _
        rw [hS]
        exact Finset.mem_univ _
    have hcardS : S.card = m := by
      rw [hS, Finset.card_univ, Fintype.card_fin]
    rw [hfil, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hratio : (S.card : ℝ) / (m : ℝ) = 1 := by
      rw [hcardS]
      exact div_self (ne_of_gt hm_pos)
    rw [hratio, one_pow, mul_one]
  · have hsub : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hS
    obtain ⟨j, -, hjS⟩ := Finset.exists_of_ssubset hsub
    have hempty : Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i : Fin m, (i : ℕ) < k → π i ∈ S) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro π hmem
      rw [Finset.mem_filter] at hmem
      obtain ⟨-, hpred⟩ := hmem
      have hlt : ((π.symm j : Fin m) : ℕ) < k := by
        have hltm : ((π.symm j : Fin m) : ℕ) < m := Fin.is_lt _
        omega
      have hmemS : π (π.symm j) ∈ S := hpred (π.symm j) hlt
      have happly : π (π.symm j) = j := Equiv.apply_symm_apply π j
      rw [happly] at hmemS
      exact hjS hmemS
    rw [hempty, Finset.card_empty]
    simp only [Nat.cast_zero]
    exact hrhs_nonneg

/-- Open addressing under uniform hashing: a counting bound on probe prefixes.
Assume `m > 0`. Slots are `Fin m`, and `S` is the set of occupied slots, of size `n = S.card`.
A probe sequence is a permutation `π` of the slots (`π i` is the `i`-th probed
slot).

For `k ≤ m`, the permutations whose first `k` probes all land in `S` number
exactly `n (n - 1) ⋯ (n - k + 1) * (m - k)!`: the falling factorial `(n)_k` times
the orderings of the remaining `m - k` slots. When `S` is a proper subset of the
slots, an unsuccessful search stops at the first free slot, so these are exactly
the probe sequences on which it makes more than `k` probes. For `k > m`, every
slot is among the first `k` probes, so the count is `m!` when `S` is the whole
table and `0` otherwise; a full table has no free slot.

The theorem states the real-valued upper bound `m! * (n / m) ^ k` on this count,
for every `k`. -/
theorem first_k_probes_bound {m : ℕ} (S : Finset (Fin m))
    (hm : 0 < m) (k : ℕ) :
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin m) =>
      ∀ i : Fin m, (i : ℕ) < k → π i ∈ S)).card : ℝ) ≤
      (Nat.factorial m : ℝ) * ((S.card : ℝ) / m) ^ k := by
  classical
  by_cases hkm : k ≤ m
  · exact bound_le_aux S hm k hkm
  · push Not at hkm
    exact bound_gt_aux S hm k hkm

/-- Lookup with the query's probe order replaced by `order`, charging one unit per inspected
slot, including the stopping slot, with the canonical budget of `m` probes. The cost is the
prefix of probes holding other keys plus one, capped at `m`. Slot zero extends short lists;
this extension is never used on a permutation of all `m` slots. -/
def lookupWithProbeOrder {K V : Type*} [DecidableEq K] {m : ℕ}
    {probe : K → ℕ → Fin m} (table : OpenAddressing K V m probe) (key : K)
    (hm : 0 < m) (order : List (Fin m)) : TimeM ℕ (Option V) :=
  let probe' : K → ℕ → Fin m := fun k i =>
    if k = key then order[i]?.getD ⟨0, hm⟩ else probe k i
  let table' : OpenAddressing K V m probe' := ⟨table.slots⟩
  ⟨lookup table' key,
    min m (((List.range m).takeWhile (fun i =>
      match table'.slots.get (probe' key i) with
      | none => false
      | some (k, _) => decide (k ≠ key))).length + 1)⟩


open Finset

private theorem takeWhile_prefix_test (m k : ℕ) (hk : k ≤ m) (P : ℕ → Bool) :
    k ≤ ((List.range m).takeWhile P).length ↔ ∀ i < k, P i = true := by
  have eq : ((List.range m).takeWhile P).take k = (List.range k).takeWhile P := by
    rw [List.take_takeWhile, List.take_range, min_eq_left hk]
  have len := congrArg List.length eq
  simp only [List.length_take] at len
  have pref := List.takeWhile_prefix (l := List.range k) P
  constructor
  · intro h
    have hlen : ((List.range k).takeWhile P).length = (List.range k).length := by
      simpa [min_eq_left h] using len.symm
    have all := List.takeWhile_eq_self_iff.mp (pref.eq_of_length hlen)
    exact fun i hi ↦ all i (List.mem_range.mpr hi)
  · intro h
    rw [List.takeWhile_eq_self_iff.mpr (fun i hi ↦ h i (List.mem_range.mp hi)),
      List.length_range] at len
    omega

/-- **Probe-count tails are exactly the occupied-prefix events.**
Fix a nonempty open-addressing table and an absent key. On any permutation of its slots,
lookup uses more than $k$ probes exactly when $k$ is below the probe budget and each of the
first $k$ slots is occupied. The stopping probe is included, even when it is the first probe.

Source: Northeastern CS5800, [*Open Addressing*, §2.4, Theorem 1, p. 3](https://www.ccs.neu.edu/home/vip/teach/Algorithms/7_hash_RBtree_simpleDS/open_addressing/open_addressing_notes.pdf#page=3),
for the occupied-prefix argument. The capped pointwise identity is verified here. -/
theorem lookupWithProbeOrder_time_gt_iff {K V : Type*} [DecidableEq K] {m : ℕ}
    {probe : K → ℕ → Fin m} (table : OpenAddressing K V m probe) (key : K) (hm : 0 < m)
    (absent : ∀ v, ¬ Stored table key v) (π : Equiv.Perm (Fin m)) (k : ℕ) :
    k < (lookupWithProbeOrder table key hm (List.ofFn π)).time ↔
      k < m ∧ ∀ i : Fin m, i.val < k → (table.slots.get (π i)).isSome := by
  let test (i : ℕ) := match table.slots.get ((List.ofFn π)[i]?.getD ⟨0, hm⟩) with
    | none => false
    | some (a, _) => decide (a ≠ key)
  have htest (i : Fin m) : test i.val = (table.slots.get (π i)).isSome := by
    simp only [test, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
    cases h : table.slots.get (π i) with
    | none => rfl
    | some pair =>
      obtain ⟨a, v⟩ := pair
      have ne : a ≠ key := by rintro rfl; exact absent v ⟨π i, h⟩
      simp [ne]
  change k < min m (((List.range m).takeWhile _).length + 1) ↔ _
  simp only [ite_true, lt_min_iff, Nat.lt_succ_iff]
  apply and_congr_right; intro hk
  change k ≤ ((List.range m).takeWhile test).length ↔ _
  rw [takeWhile_prefix_test _ _ hk.le]
  exact ⟨fun h i hi ↦ (htest i) ▸ h i hi, fun h i hi ↦ (htest ⟨i, hi.trans hk⟩).trans (h _ hi)⟩

-- Transfer the existing finite-permutation average to slots indexed by `Fin m`.
private theorem average_finRange {m : ℕ} {β : Type*} (A : List (Fin m) → TimeM ℕ β) :
    (TimeM.expectedTime A (TimeM.uniformPermutation (List.finRange m))).toReal =
      (m.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin m), ((A (List.ofFn π)).time : ℝ) := by
  rw [TimeM.expectedTime_uniformPermutation_toReal,
    congrArg Nat.factorial (List.length_finRange (n := m))]
  congr 1
  let e := finCongr (List.length_finRange (n := m))
  apply Fintype.sum_equiv e.permCongr
  intro π
  have orders : List.ofFn (fun i ↦ (List.finRange m).get (π i)) = List.ofFn (e.permCongr π) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [e, Equiv.permCongr_apply, List.get_eq_getElem]
  rw [orders]

private theorem cast_time_sum {m : ℕ} (T : Equiv.Perm (Fin m) → ℕ) (bounded : ∀ π, T π ≤ m) :
    (∑ π, (T π : ℝ)) = ∑ k ∈ range m,
      ((univ.filter (fun π : Equiv.Perm (Fin m) ↦ k < T π)).card : ℝ) := by
  classical
  have one (π : Equiv.Perm (Fin m)) : (T π : ℝ) = ∑ k ∈ range m, if k < T π then 1 else 0 := by
    rw [sum_boole, show (range m).filter (· < T π) = range (T π) by
      ext j; simp; have := bounded π; omega, card_range]
  simp_rw [one, sum_comm (s := univ) (t := range m), sum_boole]

/-- **Exact finite tail sum for the mean number of probes.**
For a fixed table of $m>0$ slots and an absent key, the real mean over a uniform probe order is
the sum, for $0\le k<m$, of the proportions of permutations whose first $k$ slots are all
occupied. This includes the initial probe and the budget cap, even when all slots are full.

Source: Northeastern CS5800, [*Open Addressing*, §2.4, Theorem 1, p. 3](https://www.ccs.neu.edu/home/vip/teach/Algorithms/7_hash_RBtree_simpleDS/open_addressing/open_addressing_notes.pdf#page=3),
for the prefix argument when the load is below one. The finite capped form is derived here. -/
theorem expected_probes_tail_sum {K V : Type*} [DecidableEq K] {m : ℕ}
    {probe : K → ℕ → Fin m} (table : OpenAddressing K V m probe) (key : K) (hm : 0 < m)
    (absent : ∀ v, ¬ Stored table key v) :
    (TimeM.expectedTime (lookupWithProbeOrder table key hm)
      (TimeM.uniformPermutation (List.finRange m))).toReal =
    ∑ k ∈ range m, ((univ.filter (fun π : Equiv.Perm (Fin m) ↦
      ∀ i : Fin m, i.val < k → (table.slots.get (π i)).isSome)).card : ℝ) / m.factorial := by
  classical
  let T (π : Equiv.Perm (Fin m)) := (lookupWithProbeOrder table key hm (List.ofFn π)).time
  have ht (π) : T π ≤ m := min_le_left ..
  rw [average_finRange, cast_time_sum T ht, mul_sum]
  apply sum_congr rfl; intro k hk
  have eq : univ.filter (fun π : Equiv.Perm (Fin m) ↦ k < T π) =
      univ.filter (fun π : Equiv.Perm (Fin m) ↦ ∀ i : Fin m, i.val < k →
        (table.slots.get (π i)).isSome) := by
    apply filter_congr; intro π _
    simp only [T, lookupWithProbeOrder_time_gt_iff table key hm absent, mem_range.mp hk, true_and]
  rw [eq, div_eq_inv_mul]

/-- **A finite geometric bound for the unsuccessful probe count.**
Let $m>0$ be the number of slots and $\alpha$ the occupied fraction. Even for a full table,
the mean number of probes for an absent key in uniform random order is at most
$1+\alpha+\dots+\alpha^{m-1}$. At full load this bound is the probe budget $m$, not infinity.

Source: Northeastern CS5800, [*Open Addressing*, §2.4, Theorem 1, p. 3](https://www.ccs.neu.edu/home/vip/teach/Algorithms/7_hash_RBtree_simpleDS/open_addressing/open_addressing_notes.pdf#page=3),
for the per-prefix geometric majorant below full load. Keeping the budget cap gives this
finite bound, including full load. -/
theorem expected_probes_le_finite_geometric {K V : Type*} [DecidableEq K] {m : ℕ}
    {probe : K → ℕ → Fin m} (table : OpenAddressing K V m probe) (key : K) (hm : 0 < m)
    (absent : ∀ v, ¬ Stored table key v) :
    let S := univ.filter (fun j : Fin m ↦ (table.slots.get j).isSome)
    (TimeM.expectedTime (lookupWithProbeOrder table key hm)
      (TimeM.uniformPermutation (List.finRange m))).toReal ≤
        ∑ k ∈ range m, (S.card / (m : ℝ)) ^ k := by
  intro S
  rw [expected_probes_tail_sum table key hm absent]
  apply sum_le_sum; intro k _
  apply (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m)).2
  simpa only [S, mem_filter, mem_univ, true_and, mul_comm (m.factorial : ℝ)] using
    first_k_probes_bound S hm k

/-- **Expected probes in an unsuccessful open-addressing search.** For a fixed table with
`m > 0` slots, exactly `n < m` occupied slots, and an absent query key, choose the query's probe
order uniformly from all permutations of the slots, independently of the fixed contents.
Counting every inspected slot, including the first empty slot, the expected probe count is
at most `1 / (1 - α)`, where `α = n / m`. When `n = 0`, every sampled lookup takes one probe.
The expectation is valued in `ℝ≥0∞`; the finite real upper bound is embedded by `ENNReal.ofReal`.

Sources: Northeastern CS5800, *Open Addressing (CLRS 4th ed., §11.4)*, §2.4, Theorem 1,
<https://www.ccs.neu.edu/home/vip/teach/Algorithms/7_hash_RBtree_simpleDS/open_addressing/open_addressing_notes.pdf>;
MIT 6.006, Fall 2011, Lecture 10, *Open Addressing*, uniform hashing assumption and proof,
<https://ocw.mit.edu/courses/6-006-introduction-to-algorithms-fall-2011/resources/mit6_006f11_lec10/>.
The probe-prefix estimate is `first_k_probes_bound`; the geometric-series identity is
`hasSum_geometric_of_abs_lt_one`. -/
theorem expected_probes_unsuccessful_search_le {K V : Type*} [DecidableEq K]
    {m : ℕ} {probe : K → ℕ → Fin m} (table : OpenAddressing K V m probe)
    (key : K) (n : ℕ) (hm : 0 < m)
    (hn : (Finset.univ.filter (fun j : Fin m => (table.slots.get j).isSome)).card = n)
    (hnm : n < m) (habsent : ∀ value : V, ¬Stored table key value) :
    TimeM.expectedTime (lookupWithProbeOrder table key hm)
        (TimeM.uniformPermutation (List.finRange m)) ≤
      ENNReal.ofReal (1 / (1 - (n : ℝ) / (m : ℝ))) ∧
    (n = 0 → ∀ order ∈ (TimeM.uniformPermutation (List.finRange m)).support,
      (lookupWithProbeOrder table key hm order).time = 1) := by
  classical
  let S := univ.filter (fun j : Fin m ↦ (table.slots.get j).isSome)
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let α := (n : ℝ) / m
  have ha : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hm'.le
  have ha' : α < 1 := (div_lt_one hm').2 (by exact_mod_cast hnm)
  constructor
  · have finiteTime : TimeM.expectedTime (lookupWithProbeOrder table key hm)
        (TimeM.uniformPermutation (List.finRange m)) ≠ ⊤ := by
      rw [TimeM.expectedTime_uniformPermutation]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero _))
        (ENNReal.sum_ne_top.mpr (fun _ _ ↦ ENNReal.natCast_ne_top _))
    apply (ENNReal.toReal_le_toReal finiteTime ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (div_nonneg zero_le_one (sub_nonneg.mpr ha'.le))]
    have geom := hasSum_geometric_of_abs_lt_one (by rwa [abs_of_nonneg ha] : |α| < 1)
    calc
      _ ≤ ∑ k ∈ range m, α ^ k := by
        simpa only [hn, α] using expected_probes_le_finite_geometric table key hm habsent
      _ ≤ ∑' k : ℕ, α ^ k := geom.summable.sum_le_tsum _ (fun k _ ↦ pow_nonneg ha k)
      _ = _ := by rw [geom.tsum_eq, one_div]
  · intro zero order ho
    have empty : S = ∅ := card_eq_zero.mp (hn.trans zero)
    have free (j : Fin m) : table.slots.get j = none := by
      have out : j ∉ S := by simp [empty]
      simpa [S, Option.isSome_iff_ne_none] using out
    have stop (l : List ℕ) : l.takeWhile (fun _ ↦ false) = [] := by cases l <;> rfl
    simp [lookupWithProbeOrder, free, stop, Nat.min_eq_right hm]

end Cslib.Algorithms.Lean.OpenAddressing
