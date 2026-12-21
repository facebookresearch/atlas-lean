/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletionDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# SAT reduces to two-machine multipurpose scheduling with chains and total completion time

We reduce from binary PARTITION. For each weight `w`, offer two jobs of lengths `b` and `b + w`.
The bases separate the pairs strictly in decreasing order of length. Charge a job its length
once for its own completion and once for every job following it on its machine. There are only
two slots at each reverse rank. A price on slots shows that the minimum charge forces both jobs
of pair `i` to have exactly `i` followers, hence to run on different machines, with no idle time
at the cost bound. Two extra pairs, fixed to the machines and linked by crossed arcs, force the
loads of all the other pairs to be equal. Their bases cancel, leaving precisely PARTITION.

Source: derived here; this reduction does not require strong NP-hardness.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion

open MultipurposeParallelTwoMachinesChainsMakespan
  (MultipurposeParallelTwoMachinesChainsMakespanInstance WellFormed)
open MultipurposeParallelPrecedenceTotalCompletion
  (MultipurposeParallelPrecedenceTotalCompletionFeasible)
open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible)
open UnitFlowShopPrecedenceMakespan (Prec)
open Partition (PartitionFeasible)

/-! ### The cost of assigning two jobs to each reverse rank

Number pairs from zero, longest first. If a job of length `p` has `r` followers on its machine,
its contribution to waiting time is `p * r`. We add a price to this charge so that each job of
pair `i` strictly prefers rank `i`. The total price can never exceed the price of filling the
first `n` ranks on both machines, since every higher rank has price zero.
-/

private abbrev Slot (n : ℕ) := Fin n × Bool

section Slots

variable {n : ℕ}

-- A threshold `u i` lies strictly below the two lengths at `i` and above all later lengths.
private def price (u : Fin n → ℕ) (r : ℕ) : ℕ :=
  ∑ j, if r ≤ j.val then u j else 0

-- Up to rank `n`, moving to the next slot costs `p` but saves the threshold at this slot.
private theorem charge_step (u : Fin n → ℕ) (p k : ℕ) :
    p * (k + 1) + price u (k + 1) + (if h : k < n then u ⟨k, h⟩ else 0) =
      p * k + price u k + p := by
  have h : price u k = price u (k + 1) + (if h : k < n then u ⟨k, h⟩ else 0) := by
    by_cases hk : k < n
    · rw [dite_eq_left hk, ← Finset.sum_ite_eq' Finset.univ (⟨k, hk⟩ : Fin n) u |>.trans
        (ite_eq_left (Finset.mem_univ _))]
      unfold price
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp_all only [Fin.ext_iff] <;> omega
    · simp [price, hk, show ∀ j : Fin n, ¬k ≤ j.val by intro j; omega,
        show ∀ j : Fin n, ¬k + 1 ≤ j.val by intro j; omega]
  rw [h, Nat.mul_succ]
  omega

private theorem charge_min (u : Fin n → ℕ) (p : ℕ) (i : Fin n)
    (h : ∀ j : Fin n, (j < i → p < u j) ∧ (i ≤ j → u j < p)) (r : ℕ) :
    p * i.val + price u i.val ≤ p * r + price u r ∧
    (p * i.val + price u i.val = p * r + price u r → r = i.val) := by
  let c := fun k => p * k + price u k
  have up (k : ℕ) (hk : i.val ≤ k) : c k < c (k + 1) := by
    have hs := charge_step u p k
    unfold c
    split at hs
    · rename_i hkn
      have := (h ⟨k, hkn⟩).2 hk
      omega
    · have := (h i).2 le_rfl
      omega
  have down (k : ℕ) (hk : k < i.val) : c (k + 1) < c k := by
    have hs := charge_step u p k
    rw [dite_eq_left (hk.trans i.isLt)] at hs
    have := (h ⟨k, hk.trans i.isLt⟩).1 hk
    unfold c
    omega
  change c i.val ≤ c r ∧ (c i.val = c r → r = i.val)
  rcases lt_trichotomy r i.val with hr | hr | hr
  · have hd : ∀ k, r < k → k ≤ i.val → c k < c r := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact fun _ => down r hr
      | succ k hk ih => exact fun hl => (down k hl).trans (ih (by omega))
    exact ⟨(hd _ hr le_rfl).le, fun he => ((hd _ hr le_rfl).ne he).elim⟩
  · subst r; simp
  · have hu : c i.val < c r := by
      induction r, hr using Nat.le_induction with
      | base => exact up _ le_rfl
      | succ k hk ih => exact ih.trans (up k (by omega))
    exact ⟨hu.le, fun he => (hu.ne he).elim⟩

private theorem price_bound (u : Fin n → ℕ) (a : Slot n → Bool) (r : Slot n → ℕ)
    (hinj : Function.Injective (fun t => (r t, a t))) :
    ∑ t, price u (r t) ≤ ∑ t : Slot n, price u t.1.val := by
  let e := fun t => (if h : r t < n then (⟨r t, h⟩ : Fin n) else t.1, a t)
  let s := Finset.univ.filter fun t => r t < n
  have he (t : Slot n) (ht : t ∈ s) : (e t).1.val = r t := by
    simp [e, (Finset.mem_filter.mp ht).2]
  rw [← Finset.sum_subset (s₁ := s) (Finset.filter_subset _ _) (f := fun t => price u (r t))
    (by
      intro t _ ht
      have h : n ≤ r t := by simpa [s] using ht
      simp [price, show ∀ j : Fin n, ¬r t ≤ j.val by intro j; omega])]
  apply Finset.sum_le_sum_of_injOn e _ (Finset.subset_univ _)
    (fun t ht => by rw [he t ht]) (fun _ _ _ => Nat.zero_le _)
  intro t ht s hs hts
  apply hinj
  exact Prod.ext ((he _ ht).symm.trans ((congrArg (fun z : Slot n => z.1.val) hts).trans
    (he _ hs))) (congrArg (fun z : Slot n => z.2) hts)

end Slots

/-! ### A schedule meeting the cost bound is compact and splits every pair

`front p a k t` counts the processing that comes before job `t` according to the ordering key
`k` on its machine. With actual start times as keys, this is at most the start time. With the
reverse pair order as keys and a split assignment, these sums give start times without gaps.
-/

section Schedule

variable {n : ℕ}

private def Separated (p : Slot n → ℕ) (a : Slot n → Bool) (σ : Slot n → ℕ) : Prop :=
  ∀ s t, s ≠ t → a s = a t → σ s + p s ≤ σ t ∨ σ t + p t ≤ σ s

private def front (p : Slot n → ℕ) (a : Slot n → Bool) (k : Slot n → ℕ) (t : Slot n) : ℕ :=
  ∑ s ∈ Finset.univ.filter (fun s => a s = a t ∧ k s < k t), p s

private def followers (a : Slot n → Bool) (k : Slot n → ℕ) (t : Slot n) : ℕ :=
  (Finset.univ.filter fun s => a t = a s ∧ k t < k s).card

private def cost (p : Slot n → ℕ) : ℕ := ∑ t, p t * (t.1.val + 1)

private def orderKey (t : Slot n) : ℕ := n - t.1.val

private def Split (a : Slot n → Bool) : Prop := ∀ i, a (i, true) ≠ a (i, false)

private theorem front_sum (p : Slot n → ℕ) (a : Slot n → Bool) (k : Slot n → ℕ) :
    ∑ t, front p a k t = ∑ t, p t * followers a k t := by
  simp only [front, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

private theorem front_le {p : Slot n → ℕ} {a : Slot n → Bool} {σ : Slot n → ℕ}
    (hp : ∀ s, 0 < p s) (hs : Separated p a σ) (t : Slot n) : front p a σ t ≤ σ t := by
  have bound (S : Finset (Slot n)) : ∀ j, (∀ s ∈ S, a s = a j ∧ σ s < σ j) →
      ∑ s ∈ S, p s ≤ σ j := by
    induction S using Finset.induction_on_max_value σ with
    | empty => simp
    | insert b S hb hmax ih =>
      intro j h
      obtain ⟨he, hl⟩ := h b (Finset.mem_insert_self _ _)
      have hb' := (hs b j (ne_of_apply_ne σ hl.ne) he).resolve_right (by omega)
      have prev := ih b fun s hmem => by
        have he' := (h s (Finset.mem_insert_of_mem hmem)).1.trans he.symm
        have ht := hs s b (ne_of_mem_of_not_mem hmem hb) he'
        have := hmax s hmem
        have := hp b
        have := hp s
        exact ⟨he', by omega⟩
      rw [Finset.sum_insert hb]
      omega
  exact bound _ t fun s hs => (Finset.mem_filter.mp hs).2

private theorem followers_strict {a : Slot n → Bool} {σ : Slot n → ℕ} {s t : Slot n}
    (ha : a s = a t) (h : σ s < σ t) : followers a σ t < followers a σ s := by
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun sub => ?_⟩
  · obtain ⟨hm, he, hl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hm, ha.trans he, h.trans hl⟩
  · have ht := sub (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ha, h⟩)
    exact (lt_irrefl _) (Finset.mem_filter.mp ht).2.2

private theorem compact_of_cost {p : Slot n → ℕ} {a : Slot n → Bool} {σ : Slot n → ℕ}
    (u : Fin n → ℕ) (hu : ∀ t j, (j < t.1 → p t < u j) ∧ (t.1 ≤ j → u j < p t))
    (hs : Separated p a σ) (hc : ∑ t, (σ t + p t) ≤ cost p) :
    Split a ∧ σ = front p a orderKey := by
  have hp (t) : 0 < p t := Nat.zero_lt_of_lt ((hu t t.1).2 le_rfl)
  let r := followers a σ
  have inj : Function.Injective (fun t => (r t, a t)) := by
    intro s t h
    obtain ⟨he, ha⟩ := Prod.mk.inj h
    by_contra hne
    rcases hs s t hne ha with h | h
    · exact (followers_strict ha (by have := hp s; omega)).ne he.symm
    · exact (followers_strict ha.symm (by have := hp t; omega)).ne he
  have low (t : Slot n) := charge_min u (p t) t.1 (hu t) (r t)
  have hlow := Finset.sum_le_sum (s := Finset.univ) fun t _ => (low t).1
  have hprice := price_bound u a r inj
  have ht := Finset.sum_le_sum (s := Finset.univ) fun t _ => front_le hp hs t
  have hsum : ∑ t, front p a σ t = ∑ t, p t * r t := front_sum p a σ
  simp only [cost, Nat.mul_succ, Finset.sum_add_distrib] at hc hlow
  have ranks (t : Slot n) : r t = t.1.val := by
    apply (low t).2
    apply (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun t _ => (low t).1)).mp _ t
      (Finset.mem_univ _)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    omega
  have tight : front p a σ = σ := by
    funext t
    exact (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun t _ => front_le hp hs t)).mp
      (by omega) t (Finset.mem_univ _)
  constructor
  · intro i h
    have e : (i, true) = (i, false) := inj (Prod.ext
      ((ranks (i, true)).trans (ranks (i, false)).symm) h)
    simp at e
  · refine tight.symm.trans ?_
    funext t
    unfold front
    congr 1
    ext s
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, orderKey]
    refine and_congr_right fun ha => ?_
    have f : σ s < σ t → r t < r s := fun h => followers_strict ha h
    have g : σ t < σ s → r s < r t := fun h => followers_strict ha.symm h
    rw [ranks, ranks] at f g
    by_cases hne : s = t
    · subst s; simp
    · have := hs s t hne ha
      have := hp s
      have := hp t
      omega

private theorem split_schedule {p : Slot n → ℕ} {a : Slot n → Bool} (ha : Split a) :
    Separated p a (front p a orderKey) ∧
      ∑ t, (front p a orderKey t + p t) = cost p := by
  have before (s t : Slot n) (he : a s = a t) (hl : orderKey s < orderKey t) :
      front p a orderKey s + p s ≤ front p a orderKey t := by
    let earlier := Finset.univ.filter fun x => a x = a t ∧ orderKey x < orderKey t
    have hmem : s ∈ earlier := Finset.mem_filter.mpr ⟨Finset.mem_univ s, he, hl⟩
    change front p a orderKey s + p s ≤ ∑ x ∈ earlier, p x
    rw [← Finset.sum_erase_add earlier p hmem]
    apply Nat.add_le_add_right
    apply Finset.sum_le_sum_of_subset
    intro x hx
    obtain ⟨hx, ha, hk⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨ne_of_apply_ne orderKey hk.ne,
      Finset.mem_filter.mpr ⟨hx, ha.trans he, hk.trans hl⟩⟩
  constructor
  · intro s t hne he
    rcases lt_trichotomy (orderKey s) (orderKey t) with h | h | h
    · exact Or.inl (before _ _ he h)
    · obtain ⟨i, b⟩ := s
      obtain ⟨j, c⟩ := t
      have hij : i = j := by simp only [orderKey] at h; omega
      subst j
      cases b <;> cases c <;> first | exact (hne rfl).elim | exact (ha i he).elim |
        exact (ha i he.symm).elim
    · exact Or.inr (before _ _ he.symm h)
  · have hcount (t : Slot n) : followers a orderKey t = t.1.val := by
      have hi : Finset.Iio t.1 = Finset.univ.filter (fun j => j < t.1) := by ext; simp
      rw [followers, Finset.card_filter, Fintype.sum_prod_type, ← Fin.card_Iio t.1,
        hi, Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool]
      have hlt : orderKey t < orderKey (j, true) ↔ j < t.1 := by
        simp only [orderKey]; omega
      have hlf : orderKey t < orderKey (j, false) ↔ j < t.1 := hlt
      simp only [hlt, hlf]
      have hj := ha j
      cases h : a t <;> cases h' : a (j, true) <;> cases h'' : a (j, false) <;>
        simp [h', h''] at hj ⊢
    simp only [cost, Nat.mul_succ, Finset.sum_add_distrib, front_sum, hcount]

end Schedule

/-! ### Pairs of processing times and the two crossed arcs -/

private structure Row where
  base : ℕ
  weight : ℕ
  fixed : Bool

private def duration (q : Row) (b : Bool) := q.base + if b then q.weight else 0

private def machine (b : Bool) : ℕ := if b then 2 else 1

private def machines (q : Row) (b : Bool) := if q.fixed then [machine b] else [1, 2]

private def job (q : Row) (b : Bool) := [(duration q b, machines q b)]

private def jobs (qs : List Row) := qs.flatMap fun q => [job q false, job q true]

private def times (qs : List Row) (t : Slot qs.length) := duration (qs.get t.1) t.2

-- Using the suffix after each weight leaves an integer threshold between consecutive pairs:
-- `gap (x :: xs) = gap xs + x + 2`.
private def gap (xs : List ℕ) := xs.sum + 2 * xs.length + 2

private def rows : List ℕ → List Row
  | [] => []
  | x :: xs => ⟨gap xs, x, false⟩ :: rows xs

private abbrev paired (xs : List ℕ) : List Row :=
  ⟨gap xs + 2, 0, true⟩ :: ⟨gap xs, 0, true⟩ :: rows xs

private def arcs : List (ℕ × ℕ) := [(2, 1), (3, 0)]

private abbrev shop (qs : List Row) : MPMJobShopInstance := (2, jobs qs, cost (times qs))

private def gadget (xs : List ℕ) : MultipurposeParallelTwoMachinesChainsMakespanInstance :=
  (shop (paired xs), arcs)

private theorem row_bounds (xs : List ℕ) :
    (∀ q ∈ rows xs, 0 < q.base ∧ q.base + q.weight + 1 < gap xs) ∧
    (rows xs).Pairwise (fun q r => r.base + r.weight + 1 < q.base) := by
  induction xs with
  | nil => simp [rows]
  | cons x xs ih =>
    rw [rows, List.pairwise_cons]
    have eq : gap (x :: xs) = gap xs + x + 2 := by simp [gap]; omega
    refine ⟨?_, fun q h => (ih.1 q h).2, ih.2⟩
    intro q h
    rcases List.mem_cons.mp h with rfl | h
    · change 0 < gap xs ∧ gap xs + x + 1 < gap (x :: xs)
      exact ⟨by unfold gap; omega, by omega⟩
    · have := ih.1 q h
      omega

private theorem paired_bounds (xs : List ℕ) :
    (∀ q ∈ paired xs, 0 < q.base) ∧
    (paired xs).Pairwise (fun q r => r.base + r.weight + 1 < q.base) := by
  obtain ⟨hb, hp⟩ := row_bounds xs
  simp only [paired, List.pairwise_cons, List.forall_mem_cons, hp, and_true]
  have : 0 < gap xs := by unfold gap; omega
  exact ⟨⟨by omega, this, fun q h => (hb q h).1⟩, ⟨by omega,
    fun q h => by have := (hb q h).2; omega⟩, fun q h => (hb q h).2⟩

private theorem prices (xs : List ℕ) :
    ∃ u : Fin (paired xs).length → ℕ, ∀ t : Slot (paired xs).length, ∀ j,
      (j < t.1 → times (paired xs) t < u j) ∧ (t.1 ≤ j → u j < times (paired xs) t) := by
  obtain ⟨hb, hp⟩ := paired_bounds xs
  have pair := List.pairwise_iff_get.mp hp
  refine ⟨fun i => ((paired xs).get i).base - 1, fun t j => ?_⟩
  have h := hb _ ((paired xs).get_mem t.1)
  simp only [times, duration]
  constructor
  · intro hj
    have := pair j t.1 hj
    split <;> omega
  · intro hj
    rcases hj.eq_or_lt with he | hl
    · subst j; omega
    · have := pair t.1 j hl
      omega

private theorem reach {n : ℕ} {i j : Fin n} (h : Relation.TransGen (Prec arcs) i j) :
    (i.val = 2 ∧ j.val = 1) ∨ (i.val = 3 ∧ j.val = 0) := by
  induction h with
  | single h => simpa [Prec, arcs] using h
  | tail _ h ih => simp [Prec, arcs] at h; omega

private theorem jobs_length (qs : List Row) : (jobs qs).length = 2 * qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [jobs] at ih ⊢; omega

private theorem mem_jobs {qs : List Row} {l} (h : l ∈ jobs qs) :
    ∃ q ∈ qs, ∃ b, l = job q b := by
  obtain ⟨q, hq, h⟩ := List.mem_flatMap.mp h
  refine ⟨q, hq, ?_⟩
  rcases List.mem_cons.mp h with he | he
  · exact ⟨false, he⟩
  · exact ⟨true, List.mem_singleton.mp he⟩

private theorem formed (xs : List ℕ) : WellFormed (gadget xs) := by
  have hn : 4 ≤ (gadget xs).1.2.1.length := by
    change 4 ≤ (jobs (paired xs)).length
    rw [jobs_length]; simp only [paired, List.length_cons]; omega
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro l hl
    obtain ⟨q, _, b, rfl⟩ := mem_jobs (qs := paired xs) hl
    simp [job]
  · intro l hl o ho
    obtain ⟨q, _, b, rfl⟩ := mem_jobs (qs := paired xs) hl
    obtain rfl := List.mem_singleton.mp ho
    simp [machines]; split <;> simp
  · intro l hl o ho m h
    obtain ⟨q, _, b, rfl⟩ := mem_jobs (qs := paired xs) hl
    obtain rfl := List.mem_singleton.mp ho
    change 1 ≤ m ∧ m ≤ 2
    cases b <;> cases hq : q.fixed <;> simp [machines, hq, machine] at h <;> omega
  · intro l hl
    obtain ⟨q, hq, b, rfl⟩ := mem_jobs (qs := paired xs) hl
    refine ⟨rfl, fun o ho => ?_⟩
    obtain rfl := List.mem_singleton.mp ho
    exact Nat.add_pos_left ((paired_bounds xs).1 q hq) _
  · change ∀ a ∈ arcs, a.1 < (gadget xs).1.2.1.length ∧ a.2 < (gadget xs).1.2.1.length
    simp only [arcs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    omega
  · intro i h
    have := reach h
    omega
  · intro j a b ha hb
    have := reach ha.1
    have := reach hb.1
    omega
  · intro j a b ha hb
    have := reach ha.1
    have := reach hb.1
    omega

/-! ### Relating slots to the operations of the encoded instance -/

private def number {n : ℕ} (t : Slot n) : ℕ := 2 * t.1.val + t.2.toNat

private def idx (qs : List Row) (t : Slot qs.length) : Fin (jobs qs).length :=
  ⟨number t, by rw [jobs_length]; unfold number; cases t.2 <;> simp; omega⟩

private theorem job_at (qs : List Row) (t : Slot qs.length) :
    (jobs qs).get (idx qs t) = job (qs.get t.1) t.2 := by
  induction qs with
  | nil => exact Fin.elim0 t.1
  | cons q qs ih =>
    obtain ⟨i, b⟩ := t
    cases i using Fin.cases with
    | zero => cases b <;> rfl
    | succ i =>
      have eq : number (i.succ, b) = number (i, b) + 2 := by simp [number]; omega
      simpa only [jobs, List.flatMap_cons, List.cons_append, List.nil_append, idx,
        List.get_eq_getElem, eq, List.getElem_cons_succ, Fin.val_succ] using ih (i, b)

private theorem one_job (qs : List Row) (j : Fin (jobs qs).length) :
    ((jobs qs).get j).length = 1 := by
  obtain ⟨q, _, b, h⟩ := mem_jobs ((jobs qs).get_mem j)
  rw [h]; rfl

private theorem operation_slots (qs : List Row) :
    ∃ e : Slot qs.length ≃ Operation (shop qs), ∀ t,
      (e t).1.val = number t ∧ opLength (shop qs) (e t) = times qs t ∧
      eligible (shop qs) (e t) = machines (qs.get t.1) t.2 := by
  let f : Slot qs.length → Operation (shop qs) := fun t =>
    ⟨idx qs t, ⟨0, by rw [one_job]; decide⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hn : number (i, b) = number (j, c) := congrArg
      (fun t : Operation (shop qs) => t.1.val) h
    cases b <;> cases c <;> simp [number] at hn ⊢ <;> omega
  have hc : Fintype.card (Slot qs.length) = Fintype.card (Operation (shop qs)) := by
    simp only [Operation, shop, Slot, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
      one_job, Fintype.card_bool]
    simp [jobs_length, mul_comm]
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hc⟩),
    fun t => ⟨rfl, ?_⟩⟩
  have get : ∀ k : Fin ((jobs qs).get (idx qs t)).length,
      ((jobs qs).get (idx qs t)).get k = (times qs t, machines (qs.get t.1) t.2) := by
    rw [job_at]
    intro k
    have hk : k.val < 1 := k.isLt
    have : k = ⟨0, by simp [job]⟩ := Fin.ext (Nat.lt_one_iff.mp hk)
    subst k; rfl
  exact ⟨congrArg Prod.fst (get (f t).2), congrArg Prod.snd (get (f t).2)⟩

private def last {n : ℕ} (b : Bool) : Slot (n + 2) := (0, b)
private def penult {n : ℕ} (b : Bool) : Slot (n + 2) := (Fin.succ 0, b)

private theorem crossed {n : ℕ} (s t : Slot (n + 2)) :
    (number s, number t) ∈ arcs ↔ ∃ b, s = penult b ∧ t = last (!b) := by
  obtain ⟨i, b⟩ := s
  obtain ⟨j, c⟩ := t
  simp only [arcs, number, penult, last, Bool.exists_bool, List.mem_cons, Prod.mk.injEq,
    Fin.ext_iff, Fin.val_succ, Fin.val_zero]
  cases b <;> cases c <;> simp; omega

private def AtHome (qs : List Row) (a : Slot qs.length → Bool) : Prop :=
  ∀ t, (qs.get t.1).fixed = true → a t = t.2

private def Synced {n : ℕ} (p : Slot (n + 2) → ℕ) (a : Slot (n + 2) → Bool) : Prop :=
  ∀ b, front p a orderKey (penult b) + p (penult b) ≤ front p a orderKey (last (!b))

private theorem machine_inj : Function.Injective machine := by
  intro b c; cases b <;> cases c <;> simp [machine]

private theorem feasible_iff (xs : List ℕ) :
    MultipurposeParallelPrecedenceTotalCompletionFeasible (gadget xs) ↔
      ∃ a, AtHome (paired xs) a ∧ Split a ∧ Synced (times (paired xs)) a := by
  let qs := paired xs
  let p := times qs
  obtain ⟨e, he⟩ := operation_slots qs
  obtain ⟨u, hu⟩ := prices xs
  have pos (t : Slot qs.length) : 0 < p t := Nat.zero_lt_of_lt ((hu t t.1).2 le_rfl)
  have hprec (s t : Slot qs.length) : Prec arcs (e s).1 (e t).1 ↔
      ∃ b, s = penult b ∧ t = last (!b) := by
    rw [Prec, (he s).1, (he t).1]
    exact crossed s t
  change MultipurposeParallelPrecedenceTotalCompletionFeasible (shop qs, arcs) ↔ _
  constructor
  · rintro ⟨m, σ, ⟨hm, hs, _⟩, hA, hc⟩
    let a := fun t => decide (m (e t) = 2)
    have eligible_at (t) : m (e t) ∈ machines (qs.get t.1) t.2 := (he t).2.2 ▸ hm (e t)
    have home : AtHome qs a := by
      intro t ht
      have h := eligible_at t
      simp only [machines, ht, ↓reduceIte, List.mem_singleton] at h
      unfold a
      rw [h]
      cases t.2 <;> rfl
    have assign (t) : m (e t) = machine (a t) := by
      have h := eligible_at t
      by_cases ht : (qs.get t.1).fixed = true
      · rw [home t ht]; simpa only [machines, ht, ↓reduceIte, List.mem_singleton] using h
      · simp only [machines, ite_eq_right ht, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h <;> simp [a, h, machine]
    have sep : Separated p a (σ ∘ e) := by
      intro s t hne ha
      have h := hs (e s) (e t) (e.injective.ne hne) (by rw [assign, assign, ha])
      rw [(he s).2.1, (he t).2.1] at h
      exact h (pos s) (pos t)
    have hcost : ∑ t, ((σ ∘ e) t + p t) ≤ cost p := by
      refine le_trans (le_of_eq (Fintype.sum_equiv e _
        (fun t => σ t + opLength (shop qs) t) (fun t => ?_))) hc
      rw [(he t).2.1]; rfl
    obtain ⟨hsp, hcompact⟩ := compact_of_cost u hu sep hcost
    refine ⟨a, home, hsp, fun b => ?_⟩
    have h := hA (e (penult b)) (e (last (!b))) ((hprec _ _).mpr ⟨b, rfl, rfl⟩)
    change σ (e (penult b)) + opLength (shop qs) (e (penult b)) ≤ σ (e (last (!b))) at h
    rw [(he _).2.1] at h
    change front p a orderKey (penult b) + p (penult b) ≤ front p a orderKey (last (!b))
    rw [← hcompact]; exact h
  · rintro ⟨a, home, hsp, hsync⟩
    let σ := front p a orderKey
    obtain ⟨hs, hc⟩ := split_schedule (p := p) hsp
    refine ⟨machine ∘ a ∘ e.symm, σ ∘ e.symm, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro t
      obtain ⟨t, rfl⟩ := e.surjective t
      change machine (a (e.symm (e t))) ∈ eligible (shop qs) (e t)
      rw [e.symm_apply_apply, (he t).2.2, machines]
      split
      · rename_i h; simp [home t h]
      · cases h : a t <;> simp [machine]
    · intro s t hne hm _ _
      obtain ⟨s, rfl⟩ := e.surjective s
      obtain ⟨t, rfl⟩ := e.surjective t
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at hm
      have h := hs s t (fun h => hne (congrArg e h)) (machine_inj hm)
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, (he s).2.1, (he t).2.1,
        gadget, p, σ, qs] using h
    · intro j k k' h
      have hk' : k'.val < 1 := lt_of_lt_of_eq k'.isLt (one_job qs j)
      omega
    · intro s t h
      obtain ⟨s, rfl⟩ := e.surjective s
      obtain ⟨t, rfl⟩ := e.surjective t
      obtain ⟨b, rfl, rfl⟩ := (hprec s t).mp h
      change σ (e.symm (e _)) + opLength (shop qs) (e _) ≤ σ (e.symm (e _))
      rw [e.symm_apply_apply, e.symm_apply_apply, (he _).2.1]
      exact hsync b
    · change ∑ t, (σ (e.symm t) + opLength (shop qs) t) ≤ cost p
      rw [← e.sum_comp (fun t => σ (e.symm t) + opLength (shop qs) t)]
      refine le_of_eq (Eq.trans (Finset.sum_congr rfl fun t _ => ?_) hc)
      rw [e.symm_apply_apply, (he t).2.1]

/-! ### Reading a split assignment as a sublist -/

-- `c` is the machine getting the extra weight of the leading pair.
private def extend {n : ℕ} (c : Bool) (a : Slot n → Bool) (t : Slot (n + 1)) : Bool :=
  Fin.cases (if t.2 then c else !c) (fun i => a (i, t.2)) t.1

private theorem split_cons {n : ℕ} (P : (Slot (n + 1) → Bool) → Prop) :
    (∃ a, Split a ∧ P a) ↔ ∃ c a, Split a ∧ P (extend c a) := by
  constructor
  · rintro ⟨a, ha, h⟩
    let f := fun t : Slot n => a (t.1.succ, t.2)
    refine ⟨a (0, true), f, fun i => ha i.succ, ?_⟩
    have eq : extend (a (0, true)) f = a := by
      funext ⟨i, b⟩
      cases i using Fin.cases with
      | zero =>
        have h0 := ha 0
        cases b <;> simp [extend]
        cases h1 : a (0, true) <;> cases h2 : a (0, false) <;> simp_all
      | succ i => rfl
    rwa [eq]
  · rintro ⟨c, a, ha, h⟩
    refine ⟨extend c a, ?_, h⟩
    intro i
    cases i using Fin.cases with
    | zero => cases c <;> simp [extend]
    | succ i => exact ha i

private def load (qs : List Row) (a : Slot qs.length → Bool) (b : Bool) :=
  ∑ t, if a t = b then times qs t else 0

private theorem load_cons (q : Row) (qs : List Row) (a : Slot qs.length → Bool) (b c : Bool) :
    load (q :: qs) (extend c a) b = duration q (c == b) + load qs a b := by
  unfold load
  erw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_bool]
  congr 1
  cases b <;> cases c <;> simp [extend, times]

private theorem balanced (xs : List ℕ) (l r : ℕ) :
    (∃ a, Split a ∧ load (rows xs) a true + l = load (rows xs) a false + r) ↔
      ∃ s : List ℕ, s.Sublist xs ∧ s.sum * 2 + l = xs.sum + r := by
  induction xs generalizing l r with
  | nil =>
    have empty (a : Slot 0 → Bool) (b) : load [] a b = 0 :=
      Finset.sum_eq_zero fun t _ => Fin.elim0 t.1
    simp [rows, empty, Split]
  | cons x xs ih =>
    erw [rows, split_cons]
    simp only [load_cons, add_right_comm (duration _ _) _ l, add_right_comm (duration _ _) _ r]
    simp_rw [add_comm (duration _ _ + l), add_comm (duration _ _ + r), ih]
    simp only [Bool.exists_bool, List.sublist_cons_iff, List.sum_cons, duration]
    constructor
    · rintro (⟨s, h, he⟩ | ⟨s, h, he⟩)
      · exact ⟨s, Or.inl h, by simp at he; omega⟩
      · exact ⟨x :: s, Or.inr ⟨s, rfl, h⟩, by simp at he; rw [List.sum_cons]; omega⟩
    · rintro ⟨s, h | ⟨t, rfl, h⟩, he⟩
      · exact Or.inl ⟨s, h, by simp; omega⟩
      · exact Or.inr ⟨t, h, by rw [List.sum_cons] at he; simp; omega⟩

private theorem home_cons (q : Row) (qs : List Row) (c : Bool) (a : Slot qs.length → Bool) :
    AtHome (q :: qs) (extend c a) ↔ (q.fixed = true → c = true) ∧ AtHome qs a := by
  constructor
  · intro h
    exact ⟨h (0, true), fun t => h (t.1.succ, t.2)⟩
  · rintro ⟨hc, ha⟩ ⟨i, b⟩
    cases i using Fin.cases with
    | zero => intro h; rw [hc h]; cases b <;> rfl
    | succ i => exact ha (i, b)

private theorem home_rows (xs : List ℕ) (a : Slot (rows xs).length → Bool) :
    AtHome (rows xs) a := by
  have free : ∀ q ∈ rows xs, q.fixed = false := by
    induction xs with
    | nil => simp [rows]
    | cons x xs ih => simpa [rows] using ih
  intro t h
  exact (Bool.false_ne_true ((free _ ((rows xs).get_mem t.1)).symm.trans h)).elim

-- On machine `b`, the penultimate job finishes at its own load plus the common gap. Each
-- crossed arc requires this to be no later than the same quantity on the other machine.
private theorem sync_iff (xs : List ℕ) (a : Slot (rows xs).length → Bool) :
    Synced (times (paired xs)) (extend true (extend true a)) ↔
      load (rows xs) a true = load (rows xs) a false := by
  let f := extend true (extend true a)
  let p := times (paired xs)
  have one (b : Bool) : Fin.cases b (fun i => Fin.cases b (fun i => a (i, b)) i)
      (1 : Fin ((rows xs).length + 2)) = b := rfl
  have hp (b) : front p f orderKey (penult b) = load (rows xs) a b := by
    unfold front load
    erw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [f, p, orderKey, extend, times, paired, penult, one]
  have hl (b) : front p f orderKey (last b) = gap xs + load (rows xs) a b := by
    unfold front load
    erw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    have le (i : ℕ) : (rows xs).length ≤ (rows xs).length + 1 + i := by omega
    cases b <;> simp [f, p, orderKey, extend, times, paired, last, duration, le,
      one]
  have hd (b) : p (penult b) = gap xs := by simp [p, penult, times, paired, duration]
  change (∀ b, front p f orderKey (penult b) + p (penult b) ≤ front p f orderKey (last (!b))) ↔ _
  simp only [hp, hl, hd, Bool.forall_bool, Bool.not_true, Bool.not_false]
  omega

private theorem gadget_correct (xs : List ℕ) :
    MultipurposeParallelPrecedenceTotalCompletionFeasible (gadget xs) ↔ PartitionFeasible xs := by
  rw [feasible_iff]
  rw [exists_congr (fun _ => and_left_comm)]
  unfold paired
  erw [split_cons, exists_congr (fun _ => split_cons _)]
  simp only [home_cons, home_rows, and_true, true_implies]
  have h := balanced xs 0 0
  simp only [Nat.add_zero] at h
  rw [← show (∃ a, Split a ∧ load (rows xs) a true = load (rows xs) a false) ↔
    PartitionFeasible xs from h]
  constructor
  · rintro ⟨_, _, a, hs, ⟨rfl, rfl⟩, hsync⟩
    exact ⟨a, hs, (sync_iff xs a).mp hsync⟩
  · rintro ⟨a, hs, h⟩
    exact ⟨true, true, a, hs, ⟨rfl, rfl⟩, (sync_iff xs a).mpr h⟩

/-! ### Writing the output in polynomial time

The reduction into PARTITION supplies canonical list encodings even on malformed input. We
only specify our raw bit-string functions on these encodings. To emit a list of chunks, one per
nonempty suffix, we iterate a length-guarded step. If `p` bounds one chunk, reserving `2 n p(n)`
zero bits for `n` bits of unconsumed input pays for all the framed output. The guard only
matters off the intended states.
-/

open MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyLengthLe polySize)
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private def Writes {α : Type} [BitstringEncoding α] (f : List ℕ → α) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ xs, g (bitEncode xs) = bitEncode (f xs)

private theorem polySelf : IsPolyTime (id : Bits → Bits) :=
  isPolyTime_dup.comp isPolyTime_fst

private def buffer (p : Polynomial ℕ) (x y : Bits) :=
  delimit x ++ (delimit y ++ List.replicate (2 * x.length * p.eval x.length) false)

private theorem polyBuffer (p : Polynomial ℕ) {f g : Bits → Bits}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun z => buffer p (f z) (g z)) := by
  have h := hf.comp (polySize (Polynomial.C 2 * Polynomial.X * p))
  simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h
  exact polyPack hf (polyPack hg h)

private def advance (p : Polynomial ℕ) (g : Bits → Bits) (z : Bits) : Bits :=
  let x := firstFrame z
  let y := firstFrame (afterFrame z)
  let w := buffer p (afterFrame x) (y ++ g x)
  if x.isEmpty then z else if decide (w.length ≤ z.length) then w else z

private theorem advance_poly (p : Polynomial ℕ) (g : Bits → Bits) (hg : IsPolyTime g) :
    IsPolyTime (advance p g) := by
  have hw := polyBuffer p (polyFirstFrame.comp polyAfterFrame)
    (polyAppend (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp hg))
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polySelf
    (polyIte ((polyPair polySelf hw).comp polyLengthLe) hw polySelf)

private theorem advance_cons (p : Polynomial ℕ) (g : Bits → Bits)
    (hg : ∀ x, (g x).length ≤ p.eval x.length) (b x y : Bits) :
    advance p g (buffer p (delimit b ++ x) y) =
      buffer p x (y ++ g (delimit b ++ x)) := by
  have h : (buffer p x (y ++ g (delimit b ++ x))).length ≤
      (buffer p (delimit b ++ x) y).length := by
    have hlt : x.length + 1 ≤ (delimit b ++ x).length := by
      rw [List.length_append, length_delimit]; omega
    have hmul := Nat.mul_le_mul_right (p.eval (delimit b ++ x).length)
      (Nat.mul_le_mul_left 2 hlt)
    rw [Nat.mul_succ, Nat.add_mul] at hmul
    have hmono := Nat.mul_le_mul_left (2 * x.length)
      (TM2Composition.eval_mono p (Nat.le_of_succ_le hlt))
    have := hg (delimit b ++ x)
    simp only [buffer, List.length_append, length_delimit, List.length_replicate] at *
    omega
  have hn : (delimit b ++ x).isEmpty = false := by
    cases b <;> rfl
  unfold advance
  simp only [buffer, firstFrame_delimit, afterFrame_delimit, hn, Bool.false_eq_true,
    ↓reduceIte, decide_eq_true_eq]
  exact ite_eq_left h

private theorem Writes.chunks {α : Type} [BitstringEncoding α]
    {f : List ℕ → List α} (hf : Writes f) {l : List ℕ → List α} (hnil : l [] = [])
    (hcons : ∀ x xs, l (x :: xs) = f (x :: xs) ++ l xs) : Writes l := by
  obtain ⟨g, hg, he⟩ := hf
  obtain ⟨p, hp⟩ := hg.length_bound
  have hit := (advance_poly p g hg).iterate 0 (fun z => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold advance
    dsimp only
    split
    · omega
    · split
      · rename_i h; rw [decide_eq_true_eq] at h; omega
      · omega)
  have run (xs : List ℕ) (k : ℕ) (y : Bits) (hk : (bitEncode xs).length ≤ k) :
      (advance p g)^[k] (buffer p (bitEncode xs) y) =
        buffer p [] (y ++ bitEncode (l xs)) := by
    induction xs generalizing k y with
    | nil =>
      rw [hnil]
      change (advance p g)^[k] (buffer p [] y) = buffer p [] (y ++ [])
      rw [List.append_nil]
      exact Function.iterate_fixed (by simp [advance, buffer]) k
    | cons x xs ih =>
      rw [bitEncode_cons, List.length_append, length_delimit] at hk
      cases k with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ_apply, bitEncode_cons, advance_cons p g hp,
          ← bitEncode_cons, he, ih k _ (by omega), hcons]
        simp only [bitEncode_eq_flatMap, List.flatMap_append, List.append_assoc]
  refine ⟨_, ((polyBuffer p polySelf (polyConst [])).comp hit).comp
    (polyAfterFrame.comp polyFirstFrame), fun xs => ?_⟩
  simp only [Function.comp_apply, id_eq, length_bitEncode_bits]
  rw [run xs _ _ (by simp only [buffer, List.length_append, length_delimit]; omega)]
  simp only [buffer, afterFrame_delimit, firstFrame_delimit, List.nil_append]

section Output

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem Writes.const (x : α) : Writes (fun _ => x) :=
  ⟨_, polyConst (bitEncode x), fun _ => rfl⟩

private theorem Writes.pair {f : List ℕ → α} {h : List ℕ → β} (hf : Writes f) (hh : Writes h) :
    Writes (fun xs => (f xs, h xs)) := by
  obtain ⟨g, hg, eg⟩ := hf
  obtain ⟨k, hk, ek⟩ := hh
  exact ⟨_, polyPack hg hk, fun xs => by rw [eg, ek]; rfl⟩

private theorem Writes.cons {f : List ℕ → α} {h : List ℕ → List α} (hf : Writes f)
    (hh : Writes h) : Writes (fun xs => f xs :: h xs) := by
  obtain ⟨g, hg, eg⟩ := hf
  obtain ⟨k, hk, ek⟩ := hh
  exact ⟨_, polyPack hg hk, fun xs => by rw [eg, ek, bitEncode_cons]⟩

private theorem Writes.comp {f : List ℕ → α} {h : List ℕ → List ℕ} (hf : Writes f)
    (hh : Writes h) : Writes (fun xs => f (h xs)) := by
  obtain ⟨g, hg, eg⟩ := hf
  obtain ⟨k, hk, ek⟩ := hh
  exact ⟨_, hk.comp hg, fun xs => by rw [Function.comp_apply, ek, eg]⟩

-- The PARTITION membership map puts the sum in the first field of the SUBSET SUM input.
private theorem writesSum : Writes (fun xs => xs.sum) := by
  refine ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame, ?_⟩
  intro xs
  simp [Partition.reduceToSubsetSum, Karp.encodeSS, firstFrame_delimit]

private theorem Writes.add {f h : List ℕ → ℕ} (hf : Writes f) (hh : Writes h) :
    Writes (fun xs => f xs + h xs) := by
  simpa using writesSum.comp (hf.cons (hh.cons (.const [])))

private theorem writesGap : Writes gap := by
  have two : Writes (fun xs => List.replicate xs.length 2 : List ℕ → List ℕ) := by
    apply (Writes.const ([2] : List ℕ)).chunks rfl
    intro x xs
    rw [List.length_cons, List.replicate_succ]; rfl
  have h := (writesSum.add (writesSum.comp two)).add (.const 2)
  unfold gap
  simpa [List.sum_replicate, mul_comm] using h

private theorem writesBase : Writes (fun xs => gap xs.tail) := by
  apply writesGap.comp
  refine ⟨_, polyAfterFrame, ?_⟩
  rintro (_ | ⟨x, xs⟩)
  · rfl
  · rw [bitEncode_cons, afterFrame_delimit, List.tail_cons]

private theorem writesLong : Writes (fun xs => gap xs.tail + xs.headD 0) := by
  apply writesBase.add
  refine ⟨_, polyFirstFrame, ?_⟩
  rintro (_ | ⟨x, xs⟩)
  · rfl
  · rw [bitEncode_cons, firstFrame_delimit]; rfl

private theorem writesJob {f : List ℕ → ℕ} (hf : Writes f) (m : List ℕ) :
    Writes (fun xs => [(f xs, m)]) := (hf.pair (.const m)).cons (.const [])

private theorem writesJobs : Writes (fun xs => jobs (paired xs)) := by
  have tail : Writes (fun xs => jobs (rows xs)) := by
    apply ((writesJob writesBase [1, 2]).cons
      ((writesJob writesLong [1, 2]).cons (.const []))).chunks rfl
    intro x xs
    simp [jobs, rows, job, machines, duration]
  have big := writesGap.add (.const 2)
  have h := (writesJob big [1]).cons ((writesJob big [2]).cons
    ((writesJob writesGap [1]).cons ((writesJob writesGap [2]).cons tail)))
  simpa [paired, jobs, job, machines, machine, duration] using h

-- Every pair contributes to the sum of the suffixes beginning at or before its position.
private def suffixSums : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x :: xs).sum :: suffixSums xs

private def total (q : Row) := duration q true + duration q false

private theorem cost_eq (qs : List Row) : cost (times qs) = (suffixSums (qs.map total)).sum := by
  induction qs with
  | nil => exact Finset.sum_eq_zero fun t _ => Fin.elim0 t.1
  | cons q qs ih =>
    have hsum : (qs.map total).sum = ∑ i : Fin qs.length, total (qs.get i) := by
      rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]; rfl
    rw [List.map_cons, suffixSums, List.sum_cons, List.sum_cons, ← ih, hsum]
    unfold cost
    erw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp only [Fintype.sum_bool, times, Fin.val_zero, Fin.val_succ, List.get_eq_getElem,
      List.getElem_cons_zero, List.getElem_cons_succ, zero_add, mul_one, total]
    rw [add_assoc (duration q true + duration q false), ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

private theorem writesCost : Writes (fun xs => cost (times (paired xs))) := by
  have tail : Writes (fun xs => (rows xs).map total) := by
    apply ((writesLong.add writesBase).cons (.const [])).chunks rfl
    intro x xs
    simp [rows, total, duration]
  have big := writesGap.add (.const 2)
  have sums : Writes (fun xs => (paired xs).map total) := by
    simpa [paired, total, duration] using
      (big.add big).cons ((writesGap.add writesGap).cons tail)
  have h : Writes suffixSums := (writesSum.cons (.const [])).chunks rfl (fun _ _ => rfl)
  simp_rw [cost_eq]
  exact writesSum.comp (h.comp sums)

private theorem writesGadget : Writes gadget :=
  ((Writes.const 2).pair (writesJobs.pair writesCost)).pair (.const arcs)

end Output

/-- **SAT reduces to `PMPM2|chains|ΣC_i`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Du, Leung and Young (1991), via the case `μᵢ = {M₁, M₂}`;
Brucker and Knust's classification; Brucker (2007), Chapter 10. -/
public theorem satDec_polyManyOneRed_multipurposeParallelTwoMachinesChainsTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeParallelTwoMachinesChainsTotalCompletionDec := by
  apply (Karp.subsetSumDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
  obtain ⟨g, hg, he⟩ := writesGadget
  refine ⟨g ∘ Partition.reduceFromSubsetSum,
    Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp hg, fun x => ?_⟩
  rw [Partition.reduceFromSubsetSum_correct, Function.comp_apply]
  have h : ∃ xs : List ℕ, Partition.reduceFromSubsetSum x = bitEncode xs := by
    unfold Partition.reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  obtain ⟨xs, hx⟩ := h
  rw [hx, he, Bool.eq_iff_iff, Partition.partitionDec_bitEncode]
  simp [multipurposeParallelTwoMachinesChainsTotalCompletionDec, formed, gadget_correct]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion
