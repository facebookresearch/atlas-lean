/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletionDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.Karp.PartitionHardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to bounded parallel batching with release dates and total completion time

The reduction goes through binary PARTITION. It uses batches of capacity one and creates a pair
of jobs for each weight. A block of unit jobs and a final job mark the two processing windows.
A lower bound on the total completion time forces the two jobs in every pair into different
windows and makes each window fill exactly. The reduction constructs the resulting bitstring
with binary arithmetic and a polynomially bounded iteration over the weights and the unit jobs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion

open Finset

private def Serial {J : Type*} (p s : J → ℕ) : Prop :=
  Pairwise fun a b => s a + p a ≤ s b ∨ s b + p b ≤ s a

private theorem singleton_batch {J : Type*} [Fintype J] (p B : J → ℕ)
    (hB : Function.Injective B) (a : J) :
    (univ.filter fun b => B b = B a).sup p = p a := by
  classical
  have h : univ.filter (fun b => B b = B a) = {a} := by
    ext b
    simp [hB.eq_iff]
  rw [h, sup_singleton]

private theorem capacity_one (i : BoundedParallelBatchingReleaseCompletionInstance)
    (hb : i.1 = 1) (hp : ∀ a, 0 < proc i a) :
    BoundedParallelBatchingReleaseCompletionFeasible i ↔
      ∃ s : Fin (numJobs i) → ℕ, Serial (proc i) s ∧
        (∀ a, release i a ≤ s a) ∧ ∑ a, (s a + proc i a) ≤ i.2.2 := by
  constructor
  · rintro ⟨B, S, hseq, hcap, hrel, hcost⟩
    have hinj : Function.Injective B := by
      intro a b hab
      have h := Finset.card_le_one.mp (hb ▸ hcap (B a))
      exact h a (by simp) b (by simp [hab])
    have hlen (a) : batchLength (proc i) B (B a) = proc i a :=
      singleton_batch _ _ hinj a
    refine ⟨S ∘ B, ?_, hrel, ?_⟩
    · intro a b hab
      rcases lt_or_gt_of_ne (fun e => hab (hinj e)) with h | h
      · exact Or.inl (by simpa [hlen] using hseq a b h)
      · exact Or.inr (by simpa [hlen] using hseq b a h)
    · simpa [completion, hlen] using hcost
  · rintro ⟨s, hseq, hrel, hcost⟩
    have hinj : Function.Injective s := by
      intro a b e
      by_contra h
      have ha := hp a
      have hb' := hp b
      rcases hseq h with h' | h' <;> omega
    have hlen (a) : batchLength (proc i) s (s a) = proc i a :=
      singleton_batch _ _ hinj a
    refine ⟨s, id, ?_, ?_, hrel, ?_⟩
    · intro a b hab
      rw [hlen]
      rcases hseq (ne_of_apply_ne _ (ne_of_lt hab)) with h | h
      · exact h
      · omega
    · intro k
      rw [hb, card_le_one]
      intro a ha b hb'
      exact hinj ((mem_filter.mp ha).2.trans (mem_filter.mp hb').2.symm)
    · simpa [completion, hlen] using hcost

private def work {J : Type*} (p : J → ℕ) (jobs : List J) : ℕ :=
  (jobs.map p).sum

private def cost {J : Type*} (p : J → ℕ) : List J → ℕ
  | [] => 0
  | a :: jobs => (jobs.length + 1) * p a + cost p jobs

private theorem cost_append {J : Type*} (p : J → ℕ) (a b : List J) :
    cost p (a ++ b) = cost p a + b.length * work p a + cost p b := by
  induction a with
  | nil => simp [cost, work]
  | cons a l ih =>
      simp only [List.cons_append, cost, List.length_append, work, List.map_cons, List.sum_cons]
      rw [ih]
      unfold work
      ring

private theorem packed_bound {J : Type*} (p s : J → ℕ) {l : List J} (t u : ℕ)
    (ho : l.Pairwise (fun a b => s a + p a ≤ s b))
    (ht : ∀ a ∈ l, t ≤ s a) (hu : ∀ a ∈ l, s a + p a ≤ u) (htu : t ≤ u) :
    t + work p l ≤ u ∧
      l.length * t + cost p l ≤ work (fun j => s j + p j) l := by
  induction l generalizing t with
  | nil => simpa [work, cost] using htu
  | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.pairwise_cons.mp ho
      have he := ht a (by simp)
      have hf := hu a (by simp)
      obtain ⟨hwork, hcost⟩ :=
        ih (s a + p a) hl ha (fun b hb => hu b (by simp [hb])) hf
      constructor
      · simp [work] at hwork ⊢
        omega
      · simp only [List.length_cons, cost, work, List.map_cons, List.sum_cons] at hcost ⊢
        have hscale := Nat.mul_le_mul_left (l.length + 1) he
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at hscale hcost ⊢
        omega

private theorem ranked_cost {J : Type*} (p i : J → ℕ) (potential : ℕ → ℤ)
    (l : List J) (partialSum : ℕ → ℤ) (hzero : partialSum 0 = 0)
    (hstep : ∀ r, partialSum (r + 1) = partialSum r + potential r)
    (hjob : ∀ a ∈ l, ∀ r : ℕ, (i a + 1 : ℤ) * p a - potential (i a) ≤
      (r + 1 : ℤ) * p a - potential r)
    (hstrict : ∀ a ∈ l, ∀ r : ℕ, r ≠ i a →
      (i a + 1 : ℤ) * p a - potential (i a) < (r + 1 : ℤ) * p a - potential r) :
    let charges := (l.map fun a => (i a + 1 : ℤ) * p a - potential (i a)).sum
    charges + partialSum l.length ≤ (cost p l : ℤ) ∧
      (charges + partialSum l.length = (cost p l : ℤ) →
        l.map i = (List.range l.length).reverse) := by
  induction l with
  | nil => simp [cost, hzero]
  | cons a l ih =>
      obtain ⟨hl, he⟩ := ih
        (fun b hb => hjob b (List.mem_cons_of_mem _ hb))
        (fun b hb => hstrict b (List.mem_cons_of_mem _ hb))
      have ha := hjob a (by simp) l.length
      simp only [List.map_cons, List.sum_cons, List.length_cons, hstep, cost, Nat.cast_add,
        Nat.cast_succ, Nat.cast_mul]
      constructor
      · omega
      · intro hc
        have hr : l.length = i a := by
          by_contra hn
          have := hstrict a (by simp) l.length hn
          omega
        have ht := he (by omega)
        simp [List.range_succ, ht, hr]

private def prefixSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => prefixSum f n + f n

private theorem balanced_prefixSum (f : ℕ → ℤ) (m : ℕ)
    (hf : ∀ i j, i ≤ j → j < 2 * m → f i ≤ f j)
    (a b : ℕ) (hab : a + b = 2 * m) :
    prefixSum f m + prefixSum f m ≤ prefixSum f a + prefixSum f b := by
  suffices aux : ∀ d k, k + d = m →
      prefixSum f m + prefixSum f m ≤ prefixSum f k + prefixSum f (k + 2 * d) by
    rcases le_total a b with h | h
    · have h₁ := aux (m - a) a (by omega)
      rwa [show a + 2 * (m - a) = b by omega] at h₁
    · have h₁ := aux (m - b) b (by omega)
      rw [add_comm (prefixSum f a)]
      rwa [show b + 2 * (m - b) = a by omega] at h₁
  intro d
  induction d with
  | zero =>
      intro k hk
      simp at hk
      subst k
      simp
  | succ d ih =>
      intro k hk
      have h₁ := ih (k + 1) (by omega)
      have h₂ := hf k (k + 2 * d + 1) (by omega) (by omega)
      rw [show k + 2 * (d + 1) = (k + 1 + 2 * d) + 1 by omega, prefixSum]
      rw [prefixSum] at h₁
      have he : k + 2 * d + 1 = k + 1 + 2 * d := by omega
      rw [he] at h₂
      omega

private def rankPotential (a d : ℤ) (r : ℕ) : ℤ :=
  (r : ℤ) * a - d * (r : ℤ) ^ 2

-- The charge of a job is minimized at its designated rank.
private theorem rankPotential_min (a d k x : ℤ) (i r : ℕ)
    (hd : 0 < d) (hx : 0 ≤ x) (hxd : x < d) (hk : k = a - 2 * d * i + x) :
    ((i + 1 : ℤ) * k - rankPotential a d i ≤ (r + 1 : ℤ) * k - rankPotential a d r) ∧
    (r ≠ i → (i + 1 : ℤ) * k - rankPotential a d i <
      (r + 1 : ℤ) * k - rankPotential a d r) := by
  have he : (r + 1 : ℤ) * k - rankPotential a d r -
      ((i + 1 : ℤ) * k - rankPotential a d i) =
        ((r : ℤ) - i) * (d * ((r : ℤ) - i) + x) := by
    rw [hk]
    unfold rankPotential
    ring
  have hpos (hne : r ≠ i) : 0 < ((r : ℤ) - i) * (d * ((r : ℤ) - i) + x) := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hr : (r : ℤ) - i ≤ -1 := by omega
      have hm := mul_le_mul_of_nonneg_left hr hd.le
      simp only [mul_neg, mul_one] at hm
      exact mul_pos_of_neg_of_neg (by omega) (by omega)
    · have hr : 0 < (r : ℤ) - i := by omega
      exact mul_pos hr (add_pos_of_pos_of_nonneg (mul_pos hd hr) hx)
  refine ⟨?_, fun hne => by have := hpos hne; omega⟩
  by_cases h : r = i
  · subst r
    exact le_rfl
  · exact le_of_lt (by have := hpos h; omega)

private theorem ordered_list {J : Type*} (p s : J → ℕ) (l : List J) (hn : l.Nodup)
    (hp : ∀ a, 0 < p a) (hs : Serial p s) :
    ∃ q : List J, q.Perm l ∧ q.Pairwise (fun a b => s a + p a ≤ s b) := by
  let le (a b : J) := decide (s a ≤ s b)
  have hperm := List.mergeSort_perm l le
  refine ⟨_, hperm, ?_⟩
  have ho := List.pairwise_mergeSort (le := le)
    (fun a b c h₁ h₂ => by
      simp only [le, decide_eq_true_eq] at h₁ h₂ ⊢
      omega)
    (fun a b => by simp [le, le_total]) l
  have hn' := hperm.nodup_iff.mpr hn
  apply List.pairwise_iff_getElem.mpr
  intro a b ha hb hab
  have hne : (l.mergeSort le)[a] ≠ (l.mergeSort le)[b] :=
    fun h => (ne_of_lt hab) (hn'.getElem_inj_iff.mp h)
  have hle := List.pairwise_iff_getElem.mp ho a b ha hb hab
  have hle' : s (l.mergeSort le)[a] ≤ s (l.mergeSort le)[b] := of_decide_eq_true hle
  have hpos := hp (l.mergeSort le)[b]
  rcases hs hne with h | h
  · exact h
  · omega

private theorem constant_work {J : Type*} (l : List J) (p : J → ℕ) (k : ℕ)
    (h : ∀ j ∈ l, p j = k) : work p l = l.length * k := by
  induction l with
  | nil => simp [work]
  | cons a l ih =>
      change p a + work p l = (l.length + 1) * k
      rw [h _ (by simp), ih (fun j hj => h j (by simp [hj])), Nat.add_mul, Nat.one_mul,
        Nat.add_comm]

private theorem pull_unit_jobs {J : Type*} (p : J → ℕ) (q : J → Bool) (l : List J)
    (hp : ∀ a ∈ l, 1 ≤ p a) (hq : ∀ a ∈ l, q a = true → p a = 1) :
    cost p (l.filter q ++ l.filter fun j => !q j) ≤ cost p l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      let u := l.filter q
      let v := l.filter fun j => !q j
      have h := ih (fun b hb => hp b (by simp [hb])) (fun b hb => hq b (by simp [hb]))
      change cost p (u ++ v) ≤ _ at h
      have hlen : u.length + v.length = l.length := by
        simpa only [u, v, List.length_append] using (List.filter_append_perm q l).length_eq
      cases ha : q a with
      | true =>
          simp only [List.filter_cons, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change cost p (a :: (u ++ v)) ≤ cost p (a :: l)
          rw [cost, cost, List.length_append, hlen]
          exact Nat.add_le_add_left h _
      | false =>
          simp only [List.filter_cons, ha, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          change cost p (u ++ a :: v) ≤ cost p (a :: l)
          have hw : work p u = u.length := by
            rw [constant_work u p 1 (fun j hj => hq j
              (List.mem_cons_of_mem _ (List.mem_filter.mp hj).1) (List.mem_filter.mp hj).2),
              Nat.mul_one]
          rw [cost_append, hw] at h
          rw [cost_append, cost, cost, List.length_cons, hw, ← hlen]
          have hh := Nat.mul_le_mul_left u.length (hp a (by simp))
          simp only [Nat.add_mul, Nat.one_mul, Nat.mul_one] at h hh ⊢
          omega

private theorem schedule_cost_lower {J : Type*} (p s : J → ℕ)
    {a b : List J} {last : J} (R : ℕ)
    (ho : ((a ++ b) ++ [last]).Pairwise (fun j k => s j + p j ≤ s k))
    (hR : ∀ j ∈ b, R ≤ s j) (hRl : R ≤ s last) :
    let t := max R (work p a)
    t + work p b ≤ s last ∧
      cost p a + b.length * t + cost p b + (s last + p last) ≤
        work (fun j => s j + p j) ((a ++ b) ++ [last]) := by
  have hsplit := List.pairwise_append.mp ho
  obtain ⟨ha, hb, hab⟩ := List.pairwise_append.mp hsplit.1
  have hfirst (j : J) (hj : j ∈ b) : work p a ≤ s j :=
    (packed_bound p s 0 (s j) ha (by simp) (fun k hk => hab k hk j hj)
      (Nat.zero_le _)).1.trans_eq' (Nat.zero_add _)
  have hend : work p a ≤ s last :=
    (packed_bound p s 0 (s last) ha (by simp)
      (fun k hk => hsplit.2.2 k (by simp [hk]) last (by simp))
      (Nat.zero_le _)).1.trans_eq' (Nat.zero_add _)
  have h₁ := packed_bound p s 0 (s last) ha (by simp)
    (fun k hk => hsplit.2.2 k (by simp [hk]) last (by simp)) (Nat.zero_le _)
  have h₂ := packed_bound p s (max R (work p a)) (s last) hb
    (fun k hk => max_le (hR k hk) (hfirst k hk))
    (fun k hk => hsplit.2.2 k (by simp [hk]) last (by simp)) (max_le hRl hend)
  refine ⟨h₂.1, ?_⟩
  simp only [work, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Nat.mul_zero, zero_add] at h₁ h₂ ⊢
  omega

private theorem work_append {J : Type*} (p : J → ℕ) (a b : List J) :
    work p (a ++ b) = work p a + work p b := by
  simp [work]

private theorem final_job_last {J : Type*} (p s : J → ℕ) (l : List J) (z : J) (L C : ℕ)
    (hz : z ∈ l) (hrel : L ≤ s z) (hlarge : C < p z)
    (ho : l.Pairwise (fun j k => s j + p j ≤ s k))
    (hc : work (fun j => s j + p j) l ≤ L + p z + C) :
    ∃ a, l = a ++ [z] := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hz
  cases b with
  | nil => exact ⟨a, rfl⟩
  | cons j b =>
      have h := (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 j (by simp)
      rw [work_append] at hc
      simp only [work, List.map_cons, List.sum_cons] at hc
      omega

private theorem split_at_release {J : Type*} (p s : J → ℕ) (l : List J) (R : ℕ)
    (ho : l.Pairwise (fun j k => s j + p j ≤ s k)) :
    ∃ a b, l = a ++ b ∧ (∀ j ∈ a, s j < R) ∧ (∀ j ∈ b, R ≤ s j) := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons j l ih =>
      rcases List.pairwise_cons.mp ho with ⟨hhead, htail⟩
      by_cases hj : s j < R
      · obtain ⟨a, b, rfl, ha, hb⟩ := ih htail
        refine ⟨j :: a, b, rfl, ?_, hb⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hj
        · exact ha k hk
      · refine ⟨[], j :: l, rfl, by simp, ?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · omega
        · have := hhead k hk
          omega

private theorem packed_plan {J : Type*} (p : J → ℕ) (l : List J) (t : ℕ)
    (hn : l.Nodup) :
    ∃ s : J → ℕ, (∀ j ∈ l, t ≤ s j ∧ s j + p j ≤ t + work p l) ∧
      l.Pairwise (fun j k => s j + p j ≤ s k) ∧
      work (fun j => s j + p j) l = l.length * t + cost p l := by
  classical
  induction l generalizing t with
  | nil => exact ⟨fun _ => t, by simp, by simp, by simp [work, cost]⟩
  | cons a l ih =>
      obtain ⟨hn₁, hn₂⟩ := List.nodup_cons.mp hn
      obtain ⟨s, hs, hs', hc⟩ := ih (t + p a) hn₂
      let s' (j : J) := if j = a then t else s j
      have he (j : J) (hj : j ∈ l) : s' j = s j := by
        have hne : j ≠ a := fun e => hn₁ (e ▸ hj)
        exact ite_eq_right hne
      refine ⟨s', ?_, ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · simp [s', work]
        · rw [he j hj]
          have := hs j hj
          simp [work] at this ⊢
          omega
      · rw [List.pairwise_cons]
        exact ⟨fun j hj => by simpa [s', he j hj] using (hs j hj).1,
          (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
            rw [he _ (List.getElem_mem hi), he _ (List.getElem_mem hj)]
            exact List.pairwise_iff_getElem.mp hs' _ _ _ _ hij)⟩
      · have hh : work (fun j => s' j + p j) l = work (fun j => s j + p j) l := by
          unfold work
          congr 1
          exact List.map_congr_left (fun j hj => by rw [he j hj])
        change s' a + p a + work (fun j => s' j + p j) l = _
        rw [hh, hc]
        simp only [s', ite_eq_left rfl, List.length_cons, cost]
        ring

private theorem lower_bound_arithmetic (n m D R k l w t v c c₀ H K : ℕ)
    (hm : m = 2 * (n + 1)) (hk : k + l = 2 * n)
    (hM : R + m < n * (2 * D) + D) (hw : k * (2 * D) ≤ w)
    (ht : t = max R w) (hv : 2 * R + m ≤ v)
    (hc : c₀ ≤ c)
    (hcost : c + (l + m) * t + l * m + v + H ≤ K)
    (hK : K = c₀ + (n + m) * R + n * m + (2 * R + m) + H) :
    k = n ∧ t = R ∧ v = 2 * R + m ∧ c = c₀ := by
  have hRt : R ≤ t := ht ▸ le_max_left _ _
  have hwt : w ≤ t := ht ▸ le_max_right _ _
  have hle : k ≤ n := by
    by_contra! h
    let d := k - n
    have hd : 1 ≤ d := by unfold d; omega
    have he : k = n + d := by unfold d; omega
    have hf : l + d = n := by omega
    have h₁ : d * (2 * D) ≤ (t - R) + D := by
      rw [he, Nat.add_mul] at hw
      omega
    have h₂ : d * D ≤ t - R := by
      have hh := Nat.mul_le_mul_right D hd
      rw [← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc] at h₁
      simp only [Nat.one_mul, Nat.two_mul] at hh h₁
      omega
    have h₃ : d * (R + m) < m * (t - R) := by
      have ha : R + m < m * D := by
        rw [hm, show 2 * (n + 1) * D = n * (2 * D) + D + D by ring]
        omega
      exact (Nat.mul_lt_mul_of_pos_left ha (by omega : 0 < d)).trans_le (by
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ h₂)
    have h₄ : (l + m) * R + d * R = (n + m) * R := by rw [← Nat.add_mul]; congr 1; omega
    have h₅ : l * m + d * m = n * m := by rw [← Nat.add_mul, hf]
    have h₆ : (l + m) * R + m * (t - R) ≤ (l + m) * t := by
      have h₇ := Nat.mul_le_mul_right (t - R) (show m ≤ l + m by omega)
      have he' : (l + m) * R + (l + m) * (t - R) = (l + m) * t := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hRt]
      omega
    rw [Nat.mul_add] at h₃
    omega
  have hnl : n ≤ l := by omega
  have hEq : k = n := by
    by_contra h
    have hlt : n < l := by omega
    have h₁ := Nat.mul_le_mul (show n + m ≤ l + m by omega) hRt
    have h₂ := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < m)
    omega
  have hl : l = n := by omega
  subst l
  have h₁ := Nat.mul_le_mul_left (n + m) hRt
  have h₂ : t = R := by
    by_contra h
    have := Nat.mul_lt_mul_of_pos_left (show R < t by omega) (by omega : 0 < n + m)
    omega
  exact ⟨hEq, h₂, by rw [h₂] at hcost; omega, by rw [h₂] at hcost; omega⟩

private abbrev Item (xs : List ℕ) := Fin xs.length × Bool

private def gap (xs : List ℕ) : ℕ := 2 * xs.sum + 1

private def blockSize (xs : List ℕ) : ℕ := 2 * (xs.length + 1)

private def baseHalf (xs : List ℕ) : ℕ :=
  4 * xs.length * xs.length * gap xs + xs.sum + blockSize xs + 1

private def itemBase (xs : List ℕ) (i : ℕ) : ℕ :=
  2 * baseHalf xs + 2 * gap xs * (2 * xs.length - i)

private def itemTime (xs : List ℕ) (j : Item xs) : ℕ :=
  itemBase xs j.1 + if j.2 then 2 * xs.get j.1 else 0

private def side (xs : List ℕ) (c : Fin xs.length → Bool) : List (Item xs) :=
  (List.finRange xs.length).reverse.map fun i => (i, c i)

private def barrier (xs : List ℕ) : ℕ :=
  work (itemTime xs) (side xs fun _ => false) + xs.sum

private def ideal (xs : List ℕ) : ℕ :=
  cost (itemTime xs) (side xs fun _ => false) + cost (itemTime xs) (side xs fun _ => true)

private def allowance (xs : List ℕ) : ℕ :=
  ideal xs + (xs.length + blockSize xs) * barrier xs + xs.length * blockSize xs +
    (xs.length + 1) * (blockSize xs + 1)

private abbrev Job (xs : List ℕ) := Item xs ⊕ (Fin (blockSize xs) ⊕ Unit)

private def terminal {xs : List ℕ} : Job xs := .inr (.inr ())

private def unitJobs (xs : List ℕ) : List (Job xs) :=
  (List.finRange (blockSize xs)).map fun j => .inr (.inl j)

private def catalog (xs : List ℕ) : List (Job xs) :=
  (((side xs (fun _ => false) ++ side xs (fun _ => true)).map Sum.inl) ++
    unitJobs xs) ++ [terminal]

private def duration (xs : List ℕ) : Job xs → ℕ
  | .inl j => itemTime xs j
  | .inr (.inl _) => 1
  | .inr (.inr _) => allowance xs + 1

private def ready (xs : List ℕ) : Job xs → ℕ
  | .inl _ => 0
  | .inr (.inl _) => barrier xs
  | .inr (.inr _) => 2 * barrier xs + blockSize xs

private def makeInstance (xs : List ℕ) : BoundedParallelBatchingReleaseCompletionInstance :=
  (1, (catalog xs).map fun j => (duration xs j, ready xs j),
    ready xs terminal + duration xs terminal + allowance xs)

private theorem side_length (xs : List ℕ) (c : Fin xs.length → Bool) :
    (side xs c).length = xs.length := by simp [side]

private theorem side_mem {xs : List ℕ} (c : Fin xs.length → Bool) (j : Item xs) :
    j ∈ side xs c ↔ j.2 = c j.1 := by
  rcases j with ⟨i, b⟩
  simp [side, eq_comm]

private theorem side_nodup (xs : List ℕ) (c : Fin xs.length → Bool) :
    (side xs c).Nodup := by
  apply List.Nodup.map (f := fun i => (i, c i)) _ (List.nodup_reverse.mpr (List.nodup_finRange _))
  intro a b h
  exact congrArg Prod.fst h

private theorem sides_perm (xs : List ℕ) (c : Fin xs.length → Bool) :
    (side xs c ++ side xs (!c ·)).Perm (side xs (fun _ => false) ++ side xs fun _ => true) := by
  have hn (c : Fin xs.length → Bool) : (side xs c ++ side xs (!c ·)).Nodup := by
    rw [List.nodup_append]
    refine ⟨side_nodup _ _, side_nodup _ _, ?_⟩
    intro a ha b hb e
    subst b
    rw [side_mem] at ha hb
    rw [ha] at hb
    exact (show ∀ b : Bool, b ≠ !b by decide) _ hb
  refine (List.perm_ext_iff_of_nodup (hn c) (hn fun _ => false)).mpr ?_
  intro a
  simp only [List.mem_append, side_mem]
  cases a.2 <;> cases c a.1 <;> simp

private theorem itemTime_bounds (xs : List ℕ) (j : Item xs) :
    2 * baseHalf xs ≤ itemTime xs j ∧
      itemTime xs j = itemBase xs j.1 + (if j.2 then 2 * xs.get j.1 else 0) := by
  exact ⟨by unfold itemTime itemBase; omega, rfl⟩

private theorem rankPotential_mono_on (xs : List ℕ) {r s : ℕ}
    (hrs : r ≤ s) (hs : s < 2 * xs.length) :
    rankPotential (2 * baseHalf xs + 4 * xs.length * gap xs) (gap xs) r ≤
      rankPotential (2 * baseHalf xs + 4 * xs.length * gap xs) (gap xs) s := by
  let d : ℤ := gap xs
  let a : ℤ := 2 * baseHalf xs + 4 * xs.length * d
  have he : rankPotential a d s - rankPotential a d r =
      ((s : ℤ) - r) * (2 * baseHalf xs + (4 * xs.length - s - r) * d) := by
    dsimp [a, rankPotential]
    ring
  change rankPotential a d r ≤ rankPotential a d s
  have hD : 0 ≤ d := by dsimp [d]; positivity
  have h₁ : 0 ≤ (s : ℤ) - r := by omega
  have h₂ : 0 ≤ (4 * xs.length : ℤ) - s - r := by omega
  have h₃ := mul_nonneg h₂ hD
  have h₄ := mul_nonneg h₁ (show 0 ≤ (2 * baseHalf xs : ℤ) +
    (4 * xs.length - s - r) * d by omega)
  omega

private theorem item_rank (xs : List ℕ) (j : Item xs) (r : ℕ) :
    let p := rankPotential (2 * baseHalf xs + 4 * xs.length * gap xs) (gap xs)
    ((j.1.val + 1 : ℤ) * itemTime xs j - p j.1 ≤ (r + 1 : ℤ) * itemTime xs j - p r) ∧
    (r ≠ j.1.val →
      (j.1.val + 1 : ℤ) * itemTime xs j - p j.1 < (r + 1 : ℤ) * itemTime xs j - p r) := by
  have hi := j.1.isLt
  have hw := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.get_mem xs j.1)
  let x : ℕ := if j.2 then 2 * xs.get j.1 else 0
  have hx : x < gap xs := by
    unfold x gap
    split <;> omega
  refine rankPotential_min _ _ _ (x : ℤ) _ _ (by unfold gap; positivity)
    (Int.natCast_nonneg _) (by exact_mod_cast hx) ?_
  simp only [itemTime, itemBase, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  change (2 : ℤ) * baseHalf xs + 2 * gap xs * ((2 * xs.length - j.1.val : ℕ) : ℤ) + x =
    2 * baseHalf xs + 4 * xs.length * gap xs - 2 * gap xs * j.1.val + x
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

private theorem exact_rank_cost {J : Type*} (p i : J → ℕ) (potential : ℕ → ℤ)
    (l : List J) (hl : l.map i = (List.range l.length).reverse) :
    (cost p l : ℤ) =
      (l.map fun a => (i a + 1 : ℤ) * p a - potential (i a)).sum +
        prefixSum potential l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.length_cons, List.range_succ, List.reverse_append] at hl
      injection hl with ha hl
      simp only [List.length_cons, cost, Nat.cast_add, Nat.cast_mul, Nat.cast_one, List.map_cons,
        List.sum_cons, prefixSum]
      rw [ih hl, ha]
      linarith

private theorem side_ranks (xs : List ℕ) (c : Fin xs.length → Bool) :
    (side xs c).map (fun j => j.1.val) = (List.range xs.length).reverse := by
  simp only [side, List.map_map, Function.comp_def]
  rw [List.map_reverse]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

private theorem item_cost_lower (xs : List ℕ) (a b : List (Item xs))
    (hperm : (a ++ b).Perm (side xs (fun _ => false) ++ side xs (fun _ => true))) :
    ideal xs ≤ cost (itemTime xs) a + cost (itemTime xs) b ∧
      (a.length = xs.length → cost (itemTime xs) a + cost (itemTime xs) b = ideal xs →
        a.map (·.1.val) = (List.range xs.length).reverse) := by
  let p := itemTime xs
  let f := rankPotential (2 * baseHalf xs + 4 * xs.length * gap xs) (gap xs)
  let idx (j : Item xs) := j.1.val
  let ch (j : Item xs) : ℤ := (idx j + 1 : ℤ) * p j - f (idx j)
  have bounds (l : List (Item xs)) :=
    ranked_cost p idx f l (prefixSum f) rfl (fun _ => rfl)
      (fun j _ r => (item_rank xs j r).1) (fun j _ r => (item_rank xs j r).2)
  have hsum : (a.map ch).sum + (b.map ch).sum =
      ((side xs fun _ => false).map ch).sum + ((side xs fun _ => true).map ch).sum := by
    simpa only [List.map_append, List.sum_append] using (hperm.map ch).sum_eq
  have hlen : a.length + b.length = 2 * xs.length := by
    simpa [side, Nat.two_mul] using hperm.length_eq
  have hbal := balanced_prefixSum f xs.length (fun _ _ => rankPotential_mono_on xs) _ _ hlen
  have h₁ := exact_rank_cost p idx f (side xs fun _ => false)
    (by simpa only [side_length, idx] using side_ranks xs fun _ => false)
  have h₂ := exact_rank_cost p idx f (side xs fun _ => true)
    (by simpa only [side_length, idx] using side_ranks xs fun _ => true)
  rw [side_length] at h₁ h₂
  have hid : (ideal xs : ℤ) = (cost p (side xs fun _ => false) : ℤ) +
      (cost p (side xs fun _ => true) : ℤ) := by simp [ideal, p]
  obtain ⟨ha, hae⟩ := bounds a
  obtain ⟨hb, _⟩ := bounds b
  change (a.map ch).sum + prefixSum f a.length ≤ _ at ha
  change (b.map ch).sum + prefixSum f b.length ≤ _ at hb
  change (cost p (side xs fun _ => false) : ℤ) = _ + _ at h₁
  change (cost p (side xs fun _ => true) : ℤ) = _ + _ at h₂
  change (cost p (side xs fun _ => false) : ℤ) =
    ((side xs fun _ => false).map ch).sum + prefixSum f xs.length at h₁
  change (cost p (side xs fun _ => true) : ℤ) =
    ((side xs fun _ => true).map ch).sum + prefixSum f xs.length at h₂
  constructor
  · exact_mod_cast (show (ideal xs : ℤ) ≤ (cost p a : ℤ) + cost p b by omega)
  · intro hal hcost
    have hbl : b.length = xs.length := by omega
    rw [hal] at ha
    rw [hbl] at hb
    have hc : (cost p a : ℤ) + cost p b = ideal xs := by exact_mod_cast hcost
    change ((a.map ch).sum + prefixSum f a.length = (cost p a : ℤ) → _) at hae
    simpa only [hal, idx] using hae (by rw [hal]; omega)

private theorem work_map {J K : Type*} (p : K → ℕ) (f : J → K) (l : List J) :
    work p (l.map f) = work (p ∘ f) l := by simp [work]

private theorem cost_map {J K : Type*} (p : K → ℕ) (f : J → K) (l : List J) :
    cost p (l.map f) = cost (p ∘ f) l := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [cost, ih]

private theorem work_le_work {J : Type*} (l : List J) (p q : J → ℕ)
    (h : ∀ j ∈ l, p j ≤ q j) : work p l ≤ work q l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
      exact Nat.add_le_add (h j (by simp)) (ih fun a ha => h a (by simp [ha]))

private theorem unit_cost {J : Type*} (l : List J) (p : J → ℕ)
    (h : ∀ j ∈ l, p j = 1) : 2 * cost p l = l.length * (l.length + 1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have h' := ih (fun j hj => h j (by simp [hj]))
      simp only [cost, h a (by simp), Nat.mul_one, List.length_cons, Nat.mul_add]
      nlinarith only [h']

private theorem catalog_mem (xs : List ℕ) (j : Job xs) : j ∈ catalog xs := by
  rcases j with (j | (j | j))
  · cases e : j.2 <;> simp [catalog, side_mem, e]
  · simp [catalog, unitJobs, terminal]
  · cases j
    simp [catalog, terminal]

private theorem catalog_nodup (xs : List ℕ) : (catalog xs).Nodup := by
  have hn : (side xs (fun _ => false) ++ side xs fun _ => true).Nodup := by
    rw [List.nodup_append]
    refine ⟨side_nodup _ _, side_nodup _ _, ?_⟩
    simp [side_mem]
  have hu : (unitJobs xs).Nodup :=
    (List.nodup_finRange _).map (fun _ _ e => Sum.inl.inj (Sum.inr.inj e))
  have hj : (((side xs (fun _ => false) ++ side xs (fun _ => true)).map
      (Sum.inl : Item xs → Job xs)) ++ unitJobs xs).Nodup := by
    rw [List.nodup_append]
    exact ⟨hn.map (fun _ _ e => Sum.inl.inj e), hu, by simp [unitJobs]⟩
  rw [catalog, List.nodup_append]
  exact ⟨hj, by simp, by simp [unitJobs, terminal]⟩

private theorem duration_pos (xs : List ℕ) (j : Job xs) : 0 < duration xs j := by
  rcases j with (j | (j | j))
  · have := (itemTime_bounds xs j).1
    unfold baseHalf at this
    exact Nat.lt_of_lt_of_le (by omega : 0 < 2 *
      (4 * xs.length * xs.length * gap xs + xs.sum + blockSize xs + 1)) this
  · exact Nat.one_pos
  · exact Nat.succ_pos _

private theorem makeInstance_wellFormed (xs : List ℕ) : WellFormed (makeInstance xs) := by
  refine ⟨Nat.one_pos, ?_, ?_, ?_⟩
  · change 1 < ((catalog xs).map fun j => (duration xs j, ready xs j)).length
    rw [List.length_map]
    unfold catalog
    rw [List.length_append, List.length_append, List.length_map, List.length_append]
    have hunits : (unitJobs xs).length = blockSize xs := by
      rw [unitJobs, List.length_map, List.length_finRange]
    simp only [side_length, hunits, blockSize,
      List.length_cons, List.length_nil]
    omega
  · intro j hj
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hj
    exact duration_pos xs k
  · simp [makeInstance, terminal, duration]

private theorem makeInstance_serial (xs : List ℕ) :
    BoundedParallelBatchingReleaseCompletionFeasible (makeInstance xs) ↔
      ∃ s : Job xs → ℕ, Serial (duration xs) s ∧ (∀ j, ready xs j ≤ s j) ∧
        work (fun j => s j + duration xs j) (catalog xs) ≤ (makeInstance xs).2.2 := by
  let e : Fin (numJobs (makeInstance xs)) → Job xs := fun j =>
    (catalog xs)[j.val]'(by simpa [makeInstance, numJobs] using j.isLt)
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      apply Fin.ext
      exact (catalog_nodup xs).getElem_inj_iff.mp h
    · intro j
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (catalog_mem xs j)
      exact ⟨⟨i, by simpa [makeInstance, numJobs] using hi⟩, he⟩
  let E := Equiv.ofBijective e he
  have hjob (j : Fin (numJobs (makeInstance xs))) :
      (proc (makeInstance xs) j, release (makeInstance xs) j) =
        (duration xs (E j), ready xs (E j)) :=
    List.getElem_map (fun a => (duration xs a, ready xs a)) (l := catalog xs) (i := j.val)
      (h := j.isLt)
  have hp (j) : proc (makeInstance xs) j = duration xs (E j) := congrArg Prod.fst (hjob j)
  have hr (j) : release (makeInstance xs) j = ready xs (E j) := congrArg Prod.snd (hjob j)
  have hsum (p : Job xs → ℕ) : ∑ j, p (E j) = work p (catalog xs) := by
    unfold work
    rw [← Fin.sum_univ_fun_getElem]
    refine Fintype.sum_equiv (finCongr (by simp [makeInstance, numJobs])) _ _ ?_
    intro j
    rfl
  rw [capacity_one _ rfl (fun j => hp j ▸ duration_pos _ _)]
  constructor
  · rintro ⟨s, hs, hd, hc⟩
    refine ⟨s ∘ E.symm, ?_, ?_, ?_⟩
    · intro a b hab
      simpa [Function.comp_apply, hp] using hs (E.symm.injective.ne hab)
    · intro a
      simpa [Function.comp_apply, hr] using hd (E.symm a)
    · rw [← hsum]
      simpa [hp] using hc
  · rintro ⟨s, hs, hd, hc⟩
    refine ⟨s ∘ E, ?_, fun j => hr j ▸ hd (E j), ?_⟩
    · intro a b hab
      simpa [Function.comp_apply, hp] using hs (E.injective.ne hab)
    · simp only [Function.comp_apply, hp]
      exact (hsum (fun j => s j + duration xs j)).trans_le hc

private def itemOf {xs : List ℕ} : Job xs → Option (Item xs)
  | .inl j => some j
  | .inr _ => none

private def isUnitJob {xs : List ℕ} : Job xs → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr _) => false

private theorem items_filter {xs : List ℕ} (l : List (Job xs)) (hl : terminal ∉ l) :
    (l.filterMap itemOf).map Sum.inl = l.filter (!isUnitJob ·) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have h := ih (fun h => hl (List.mem_cons_of_mem _ h))
      rcases a with (a | (a | ⟨⟩))
      · simp [itemOf, isUnitJob, h]
      · simp [List.filterMap_cons, itemOf, isUnitJob, h]
      · exact (hl (by simp [terminal])).elim

private theorem side_work (xs : List ℕ) (c : Fin xs.length → Bool) :
    work (itemTime xs) (side xs c) =
      work (itemTime xs) (side xs fun _ => false) + 2 * ∑ i with c i, xs.get i := by
  simp only [work, side, List.map_map, List.map_reverse, List.sum_reverse,
    ← Fin.sum_univ_def]
  simp only [Function.comp_def, itemTime, Bool.false_eq_true, ite_false, add_zero,
    Finset.sum_add_distrib, Finset.sum_filter, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases c i <;> simp

private theorem item_total (xs : List ℕ) (a b : List (Item xs))
    (hperm : (a ++ b).Perm (side xs (fun _ => false) ++ side xs fun _ => true)) :
    work (itemTime xs) a + work (itemTime xs) b = 2 * barrier xs := by
  have h := (hperm.map (itemTime xs)).sum_eq
  change work (itemTime xs) (a ++ b) =
    work (itemTime xs) (side xs (fun _ => false) ++ side xs fun _ => true) at h
  rw [work_append, work_append, side_work xs (fun _ => true)] at h
  simp [barrier, Fin.sum_univ_getElem] at h ⊢
  omega

private theorem barrier_lt (xs : List ℕ) :
    barrier xs + blockSize xs < xs.length * (2 * baseHalf xs) + baseHalf xs := by
  have h := work_le_work (side xs fun _ => false) (itemTime xs)
    (fun _ => 2 * baseHalf xs + 4 * xs.length * gap xs) (by
      intro j hj
      have h₁ := (side_mem _ _).mp hj
      have h₂ := Nat.mul_le_mul_left (2 * gap xs) (Nat.sub_le (2 * xs.length) j.1.val)
      simp only [itemTime, itemBase, h₁, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        Nat.add_le_add_iff_left]
      have he : 2 * gap xs * (2 * xs.length) = 4 * xs.length * gap xs := by ring
      rw [← he]
      exact h₂)
  rw [constant_work _ (fun _ => 2 * baseHalf xs + 4 * xs.length * gap xs) _ (fun _ _ => rfl),
    side_length] at h
  simp only [barrier, baseHalf] at *
  nlinarith only [h]

private theorem partition_iff_finset (xs : List ℕ) :
    Partition.PartitionFeasible xs ↔
      ∃ A : Finset (Fin xs.length), 2 * (∑ i ∈ A, xs.get i) = xs.sum := by
  have h (z : ℕ) := List.exists_sublist_map_sum_eq_iff (List.finRange xs.length)
    (List.nodup_finRange xs.length) xs.get z
  simp only [List.map_get_finRange, List.mem_finRange] at h
  constructor
  · rintro ⟨ys, hys, he⟩
    obtain ⟨A, hA⟩ := (h _).mp ⟨ys, hys, rfl⟩
    exact ⟨A, by omega⟩
  · rintro ⟨A, hA⟩
    obtain ⟨ys, hi, hs⟩ := (h (∑ i ∈ A, xs.get i)).mpr ⟨A, fun _ _ => trivial, rfl⟩
    exact ⟨ys, hi, by omega⟩

private theorem side_of_ranks (xs : List ℕ) (a : List (Item xs))
    (h : a.map (·.1.val) = (List.range xs.length).reverse) :
    ∃ c, a = side xs c := by
  have hlen : a.length = xs.length := by simpa using congrArg List.length h
  have hnodup : (a.map (·.1.val)).Nodup := h ▸ (List.nodup_reverse.mpr List.nodup_range)
  let c (i : Fin xs.length) : Bool := decide ((i, true) ∈ a)
  have hside := side_ranks xs c
  refine ⟨c, List.ext_getElem (by simp [hlen, side_length]) ?_⟩
  intro i hi hj
  have hval := congrArg (fun l : List ℕ => l[i]?) (h.trans hside.symm)
  have he : a[i].1 = (side xs c)[i].1 := by
    apply Fin.ext
    simpa [List.getElem?_eq_getElem, hi, hj] using hval
  have hc := (side_mem c (side xs c)[i]).mp (List.getElem_mem hj)
  apply Prod.ext he
  rw [hc, ← he]
  change a[i].2 = decide ((a[i].1, true) ∈ a)
  cases e : a[i].2 with
  | true =>
      simp only [Bool.true_eq, decide_eq_true_eq]
      have he : a[i] = (a[i].1, true) := Prod.ext rfl e
      exact he ▸ List.getElem_mem hi
  | false =>
      simp only [Bool.false_eq, decide_eq_false_iff_not]
      intro hm
      obtain ⟨j, hj, hij⟩ := List.mem_iff_getElem.mp hm
      have hh : (a.map (·.1.val))[i]'(by simpa using hi) =
          (a.map (·.1.val))[j]'(by simpa using hj) := by
        simp only [List.getElem_map, hij]
      have he' := hnodup.getElem_inj_iff.mp hh
      subst j
      exact Bool.noConfusion (e.symm.trans (congrArg Prod.snd hij))

private theorem early_work_exact (xs : List ℕ) (p : Job xs → ℕ) (s : Job xs → ℕ)
    (hp : p = duration xs) (hrel : ∀ j, ready xs j ≤ s j)
    (hc : work (fun j => s j + p j) (catalog xs) ≤ (makeInstance xs).2.2)
    (hseq : Serial p s) :
    Partition.PartitionFeasible xs := by
  subst p
  let p := duration xs
  let R := barrier xs
  let m := blockSize xs
  let n := xs.length
  let z : Job xs := terminal
  let L := 2 * R + m
  obtain ⟨order, hperm, hordered⟩ :=
    ordered_list p s (catalog xs) (catalog_nodup xs) (duration_pos xs) hseq
  have hc' : work (fun j => s j + p j) order ≤ L + p z + allowance xs := by
    have he := (hperm.map (fun j => s j + p j)).sum_eq
    change work (fun j => s j + p j) order = work (fun j => s j + p j) (catalog xs) at he
    rw [he]
    exact hc
  have hz : z ∈ order := hperm.mem_iff.mpr (catalog_mem xs z)
  have hL : L ≤ s z := hrel z
  have hbig : allowance xs < p z := Nat.lt_succ_self _
  obtain ⟨rest, rfl⟩ := final_job_last p s order z L (allowance xs) hz hL hbig hordered hc'
  obtain ⟨a, b, rfl, ha, hb⟩ := split_at_release p s rest R
    (List.pairwise_append.mp hordered).1
  have hsep := schedule_cost_lower p s R hordered hb (by omega : R ≤ s z)
  have hrest := (List.perm_append_right_iff [z]).mp hperm
  have hn : z ∉ a ++ b := by
    have hnd := hperm.nodup_iff.mpr (catalog_nodup xs)
    exact fun h => (List.nodup_append.mp hnd).2.2 z h z (by simp) rfl
  let a' := a.filterMap itemOf
  let b' := b.filterMap itemOf
  let units := b.filter isUnitJob
  have ha' : a'.map Sum.inl = a := by
    rw [items_filter a (fun h => hn (List.mem_append_left _ h))]
    apply List.filter_eq_self.mpr
    intro j hj
    rcases j with (j | (j | ⟨⟩))
    · rfl
    · have h₁ := ha _ hj
      have h₂ := hrel (Sum.inr (Sum.inl j))
      change R ≤ s (Sum.inr (Sum.inl j)) at h₂
      omega
    · exact (hn (List.mem_append_left _ hj)).elim
  have hb' : b'.map Sum.inl = b.filter (!isUnitJob ·) :=
    items_filter b (fun h => hn (List.mem_append_right _ h))
  have hitems : (a' ++ b').Perm (side xs (fun _ => false) ++ side xs fun _ => true) := by
    have h := hrest.filterMap (itemOf (xs := xs))
    simpa [a', b', catalog, unitJobs, itemOf, List.filterMap_append,
      List.filterMap_map, Function.comp_def] using h
  have hunits : units.Perm (unitJobs xs) := by
    have h := hrest.filter (isUnitJob (xs := xs))
    rw [← ha'] at h
    simpa [units, catalog, unitJobs, isUnitJob, List.filter_append, List.filter_map,
      Function.comp_def] using h
  have hlenU : units.length = m := by simpa [unitJobs, m] using hunits.length_eq
  have hpU (j : Job xs) (hj : j ∈ units) : p j = 1 := by
    rcases j with (j | (j | ⟨⟩))
    · simp [units, isUnitJob] at hj
    · rfl
    · simp [units, isUnitJob] at hj
  have hwU : work p units = m := by rw [constant_work _ _ _ hpU, hlenU, Nat.mul_one]
  have hcU : cost p units = (n + 1) * (m + 1) := by
    have h := unit_cost units p hpU
    rw [hlenU] at h
    have hm : m = 2 * (n + 1) := rfl
    rw [show m * (m + 1) = 2 * ((n + 1) * (m + 1)) by
      nth_rw 1 [hm]
      ring] at h
    omega
  have hpermB : (units ++ b'.map Sum.inl).Perm b := by
    rw [hb']
    exact List.filter_append_perm isUnitJob b
  have hlenB : b.length = b'.length + m := by
    have h := hpermB.length_eq
    simpa [hlenU, add_comm] using h.symm
  have hworkB : work p b = m + work (itemTime xs) b' := by
    have h := (hpermB.map p).sum_eq
    change work p (units ++ b'.map Sum.inl) = work p b at h
    rw [work_append, hwU, work_map] at h
    exact h.symm
  have hworkA : work p a = work (itemTime xs) a' := by rw [← ha', work_map]; rfl
  have hcostA : cost p a = cost (itemTime xs) a' := by rw [← ha', cost_map]; rfl
  have hcostB : cost (itemTime xs) b' + b'.length * m + (n + 1) * (m + 1) ≤ cost p b := by
    have h := pull_unit_jobs p isUnitJob b
      (fun j _ => duration_pos xs j) (fun j hj hq => hpU j (List.mem_filter.mpr ⟨hj, hq⟩))
    change cost p (units ++ b.filter (!isUnitJob ·)) ≤ _ at h
    rw [← hb', cost_append, List.length_map, hwU, cost_map, hcU] at h
    change (n + 1) * (m + 1) + b'.length * m + cost (itemTime xs) b' ≤ _ at h
    omega
  have hlen : a'.length + b'.length = 2 * n := by
    simpa [side_length, n, Nat.two_mul] using hitems.length_eq
  let w := work (itemTime xs) a'
  let t := max R w
  have hw : a'.length * (2 * baseHalf xs) ≤ w := by
    have h := work_le_work a' (fun _ => 2 * baseHalf xs) (itemTime xs)
      (fun j _ => (itemTime_bounds xs j).1)
    rw [constant_work a' (fun _ => 2 * baseHalf xs) _ (fun _ _ => rfl)] at h
    exact h
  have hcost : cost (itemTime xs) a' + cost (itemTime xs) b' +
      (b'.length + m) * t + b'.length * m + s z + p z ≤
        ideal xs + (n + m) * R + n * m + L + p z := by
    have h₁ := hsep.2
    rw [hlenB, hworkA, hcostA] at h₁
    have h₂ : L + p z + allowance xs =
        ideal xs + (n + m) * R + n * m + L + p z + (n + 1) * (m + 1) := by
      change L + p z + (ideal xs + (n + m) * R + n * m + (n + 1) * (m + 1)) = _
      ac_rfl
    rw [h₂] at hc'
    change _ + (b'.length + m) * t + _ + _ ≤ _ at h₁
    omega
  obtain ⟨hc₀, heq⟩ := item_cost_lower xs a' b' hitems
  obtain ⟨han, htR, hv, hopt⟩ := lower_bound_arithmetic n m (baseHalf xs) R
    a'.length b'.length w t (s z) _ (ideal xs) (p z) _ rfl hlen
    (barrier_lt xs) hw rfl hL hc₀ hcost rfl
  have hworks := item_total xs a' b' hitems
  have haR : w = R := by
    have ht' : t + m + work (itemTime xs) b' ≤ s z := by
      have h := hsep.1
      rw [hworkA, hworkB] at h
      exact (Nat.add_assoc ..).symm ▸ h
    have hwr : w ≤ t := le_max_right _ _
    change w + work (itemTime xs) b' = 2 * R at hworks
    omega
  obtain ⟨c, he⟩ := side_of_ranks xs a' (heq han hopt)
  rw [partition_iff_finset]
  refine ⟨univ.filter (fun i => c i = true), ?_⟩
  change work (itemTime xs) a' = _ at haR
  rw [he, side_work] at haR
  unfold R barrier at haR
  omega

private theorem split_schedule (xs : List ℕ) (c : Fin xs.length → Bool)
    (hc : work (itemTime xs) (side xs c) = barrier xs) :
    BoundedParallelBatchingReleaseCompletionFeasible (makeInstance xs) := by
  rw [makeInstance_serial]
  let p := duration xs
  let R := barrier xs
  let m := blockSize xs
  let z : Job xs := terminal
  let L := 2 * R + m
  let A := (side xs c).map (Sum.inl : Item xs → Job xs)
  let B := unitJobs xs ++ (side xs (!c ·)).map (Sum.inl : Item xs → Job xs)
  have hi := sides_perm xs c
  have hp : ((A ++ B) ++ [z]).Perm (catalog xs) := by
    have hun : (unitJobs xs ++ (side xs (!c ·)).map (Sum.inl : Item xs → Job xs)).Perm
        ((side xs (!c ·)).map Sum.inl ++ unitJobs xs) := List.perm_append_comm
    have h := hun.append_left A
    have h' : (A ++ ((side xs (!c ·)).map Sum.inl ++ unitJobs xs)).Perm
        (((side xs (fun _ => false) ++ side xs (fun _ => true)).map Sum.inl) ++ unitJobs xs) := by
      simpa only [A, List.map_append, List.append_assoc] using
        (hi.map (Sum.inl : Item xs → Job xs)).append_right (unitJobs xs)
    exact (h.trans h').append_right [z]
  have hn := hp.nodup_iff.mpr (catalog_nodup xs)
  have hab := List.nodup_append.mp hn
  have hdis := (List.nodup_append.mp hab.1).2.2
  have hA : work p A = R := by
    change work p ((side xs c).map Sum.inl) = R
    rw [work_map]
    exact hc
  have hunit (j : Job xs) (hj : j ∈ unitJobs xs) : p j = 1 := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    rfl
  have hlenU : (unitJobs xs).length = m := by simp [unitJobs, m]
  have hworkU : work p (unitJobs xs) = m := by
    rw [constant_work _ _ _ hunit, hlenU, Nat.mul_one]
  have hcostU : cost p (unitJobs xs) = (xs.length + 1) * (m + 1) := by
    have h := unit_cost _ _ hunit
    rw [hlenU, show m * (m + 1) = 2 * ((xs.length + 1) * (m + 1)) by
      change 2 * (xs.length + 1) * (m + 1) = _
      ring] at h
    omega
  have hB : work p B = R + m := by
    have he := item_total xs _ _ hi
    rw [hc] at he
    dsimp only [B]
    rw [work_append, hworkU, work_map]
    change m + work (itemTime xs) (side xs (!c ·)) = R + m
    change R + _ = 2 * R at he
    omega
  obtain ⟨sA, ha, hao, hca⟩ := packed_plan p A 0 (List.nodup_append.mp hab.1).1
  obtain ⟨sB, hb, hbo, hcb⟩ := packed_plan p B R (List.nodup_append.mp hab.1).2.1
  let s (j : Job xs) : ℕ := if j ∈ A then sA j else if j ∈ B then sB j else L
  have eA (j : Job xs) (hj : j ∈ A) : s j = sA j := ite_eq_left hj
  have eB (j : Job xs) (hj : j ∈ B) : s j = sB j :=
    (ite_eq_right (fun h => hdis j h j hj rfl)).trans (ite_eq_left hj)
  have ez : s z = L := by
    have hh := hab.2.2
    have hnA : z ∉ A := fun h => hh z (List.mem_append_left _ h) z (by simp) rfl
    have hnB : z ∉ B := fun h => hh z (List.mem_append_right _ h) z (by simp) rfl
    simp [s, hnA, hnB]
  have hpair : ((A ++ B) ++ [z]).Pairwise (fun a b => s a + p a ≤ s b) := by
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨?_, ?_, ?_⟩, by simp, ?_⟩
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij
      rw [eA _ (List.getElem_mem hi), eA _ (List.getElem_mem hj)]
      exact List.pairwise_iff_getElem.mp hao _ _ _ _ hij
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij
      rw [eB _ (List.getElem_mem hi), eB _ (List.getElem_mem hj)]
      exact List.pairwise_iff_getElem.mp hbo _ _ _ _ hij
    · intro a ha' b hb'
      rw [eA _ ha', eB _ hb']
      have h₁ := (ha _ ha').2
      rw [hA, zero_add] at h₁
      exact h₁.trans (hb _ hb').1
    · intro a ha' b hb'
      have he : b = z := by simpa using hb'
      subst b
      rw [ez]
      rcases List.mem_append.mp ha' with ha' | hb'
      · rw [eA _ ha']
        have h := (ha _ ha').2
        rw [hA] at h
        omega
      · rw [eB _ hb']
        have h := (hb _ hb').2
        rw [hB] at h
        unfold L
        omega
  have hmem (j : Job xs) : j ∈ (A ++ B) ++ [z] := hp.mem_iff.mpr (catalog_mem xs j)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro a b hne
    obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp (hmem a)
    obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp (hmem b)
    have hh : i ≠ j := fun h => hne (by subst j; exact ei.symm.trans ej)
    rcases lt_or_gt_of_ne hh with h | h
    · have he := List.pairwise_iff_getElem.mp hpair i j hi hj h
      rw [ei, ej] at he
      exact Or.inl he
    · have he := List.pairwise_iff_getElem.mp hpair j i hj hi h
      rw [ei, ej] at he
      exact Or.inr he
  · intro j
    rcases List.mem_append.mp (hmem j) with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
        exact Nat.zero_le _
      · rw [eB _ hj]
        apply le_trans _ (hb _ hj).1
        rcases List.mem_append.mp hj with hj | hj
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
          exact le_rfl
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
          exact Nat.zero_le _
    · have he : j = z := by simpa using hj
      subst j
      exact ez.ge
  · have he := (hp.map (fun j => s j + p j)).sum_eq
    change work (fun j => s j + p j) ((A ++ B) ++ [z]) =
      work (fun j => s j + p j) (catalog xs) at he
    change work (fun j => s j + p j) (catalog xs) ≤ _
    rw [← he, work_append, work_append]
    have hcA : work (fun j => s j + p j) A = cost p A := by
      have h := List.map_congr_left (fun j hj => congrArg (· + p j) (eA j hj))
      simpa only [work, h, Nat.mul_zero, zero_add] using hca
    have hcB : work (fun j => s j + p j) B = B.length * R + cost p B := by
      have h := List.map_congr_left (fun j hj => congrArg (· + p j) (eB j hj))
      simpa only [work, h] using hcb
    rw [hcA, hcB]
    have hsum : cost (itemTime xs) (side xs c) +
        cost (itemTime xs) (side xs (!c ·)) = ideal xs := by
      let f := rankPotential (2 * baseHalf xs + 4 * xs.length * gap xs) (gap xs)
      let charge (j : Item xs) : ℤ := (j.1.val + 1 : ℤ) * itemTime xs j - f j.1
      have ee (c' : Fin xs.length → Bool) : (cost (itemTime xs) (side xs c') : ℤ) =
          ((side xs c').map charge).sum + prefixSum f xs.length := by
        simpa only [side_length] using exact_rank_cost (itemTime xs) (fun j => j.1.val) f
          (side xs c') (by simpa only [side_length] using side_ranks xs c')
      have eq := (hi.map charge).sum_eq
      simp only [List.map_append, List.sum_append] at eq
      unfold ideal
      exact_mod_cast (show (cost (itemTime xs) (side xs c) : ℤ) +
        cost (itemTime xs) (side xs (!c ·)) =
          (cost (itemTime xs) (side xs fun _ => false) : ℤ) +
            cost (itemTime xs) (side xs fun _ => true) by rw [ee, ee, ee, ee]; omega)
    dsimp only [A, B]
    rw [cost_map, cost_append, List.length_append, List.length_map, side_length,
      hlenU, hworkU, hcostU, cost_map]
    simp only [work, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ez]
    change cost (itemTime xs) (side xs c) +
      ((m + xs.length) * R +
        ((xs.length + 1) * (m + 1) + xs.length * m +
          cost (itemTime xs) (side xs (!c ·)))) + (L + p z) ≤ L + p z + allowance xs
    change _ ≤ L + p z + (ideal xs + (xs.length + m) * R + xs.length * m +
      (xs.length + 1) * (m + 1))
    rw [add_comm m xs.length]
    omega

private theorem makeInstance_correct (xs : List ℕ) :
    BoundedParallelBatchingReleaseCompletionFeasible (makeInstance xs) ↔
      Partition.PartitionFeasible xs := by
  constructor
  · intro h
    obtain ⟨s, hs, hr, hc⟩ := (makeInstance_serial xs).mp h
    exact early_work_exact xs _ s rfl hr hc hs
  · rw [partition_iff_finset]
    rintro ⟨A, hA⟩
    refine split_schedule xs (fun i => decide (i ∈ A)) ?_
    rw [side_work]
    have hfilter : univ.filter (fun i => decide (i ∈ A) = true) = A := by
      ext i
      simp
    rw [hfilter, hA]
    rfl

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

-- Keeping the time proof with each map also certifies the composite register updates.
private structure WordMap where
  run : List Bool → List Bool
  poly : IsPolyTime run

private def WordMap.constNat (n : ℕ) : WordMap := ⟨fun _ => encodeNat n, polyConst _⟩

private def WordMap.add (a b : WordMap) : WordMap := ⟨_, polyEncodeAdd a.poly b.poly⟩

private def WordMap.mul (a b : WordMap) : WordMap := ⟨_, polyEncodeMul a.poly b.poly⟩

private def WordMap.follow (a : WordMap) (f : List Bool → List Bool) (hf : IsPolyTime f) :
    WordMap := ⟨f ∘ a.run, a.poly.comp hf⟩

private def WordMap.frame (a rest : WordMap) : WordMap := ⟨_, polyPack a.poly rest.poly⟩

private def WordMap.append (a b : WordMap) : WordMap := ⟨_, polyAppend a.poly b.poly⟩

private def WordMap.pack : List WordMap → WordMap
  | [] => ⟨fun _ => [], polyConst []⟩
  | a :: fields => a.frame (WordMap.pack fields)

private def WordMap.input : WordMap := ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩⟩

private def register : ℕ → List Bool → List Bool
  | 0 => firstFrame
  | n + 1 => fun s => register n (afterFrame s)

private theorem poly_register (n : ℕ) : IsPolyTime (register n) := by
  induction n with
  | zero => exact polyFirstFrame
  | succ n ih => exact polyAfterFrame.comp ih

private def packWords : List (List Bool) → List Bool
  | [] => []
  | w :: ws => delimit w ++ packWords ws

private def fieldAt (n : ℕ) : WordMap := ⟨register n, poly_register n⟩

private theorem packWords_length (ws : List (List Bool)) :
    (packWords ws).length = 2 * (ws.map List.length).sum + ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [packWords, List.length_append, length_delimit, ih, List.map_cons,
        List.sum_cons, List.length_cons]
      omega

private theorem sumBits_encode (xs : List ℕ) :
    firstFrame (Partition.reduceToSubsetSum (bitEncode xs)) = encodeNat xs.sum := by
  simp [Partition.reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]

private theorem frame_count_encoding (xs : List ℕ) :
    frameMarks (bitEncode xs) = List.replicate xs.length true := by
  rw [bitEncode_eq_flatMap, List.flatMap_def]
  simpa only [List.map_map, Function.comp_def, List.length_map,
    BinaryNatEncoding.bitEncode_nat] using frameMarks_frames (xs.map encodeNat)

private def countBits (encodedWeights : List Bool) : List Bool :=
  let ones := scan (fun _ _ => ((), delimit (encodeNat 1))) (fun _ => []) ()
    (frameMarks encodedWeights)
  firstFrame (Partition.reduceToSubsetSum ones)

private theorem poly_countBits : IsPolyTime countBits :=
  (polyScan marksStep (fun _ => []) false).comp
    ((polyScan _ _ _).comp
      (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame))

private theorem countBits_encode (xs : List ℕ) :
    countBits (bitEncode xs) = encodeNat xs.length := by
  have hscan (n : ℕ) :
      scan (fun _ _ => ((), delimit (encodeNat 1))) (fun _ => []) ()
        (List.replicate n true) = bitEncode (List.replicate n (1 : ℕ)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [List.replicate_succ, scan]
        rw [bitEncode_cons, ih]
        rfl
  simp [countBits, frame_count_encoding, hscan, sumBits_encode]

private def markerFuel (s : List Bool) : List Bool :=
  scan (fun _ _ => ((), [true, true])) (fun _ => [true, true]) () (frameMarks s)

private theorem poly_markerFuel : IsPolyTime markerFuel :=
  (polyScan marksStep (fun _ => []) false).comp (polyScan _ _ _)

private theorem markerFuel_encode (xs : List ℕ) :
    markerFuel (bitEncode xs) = List.replicate (blockSize xs) true := by
  rw [markerFuel, frame_count_encoding, blockSize]
  generalize xs.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
      have h : 2 * (n + 1 + 1) = 2 * (n + 1) + 1 + 1 := by omega
      simp only [List.replicate_succ, scan, h, ih]
      rfl

private def prependJob (p r tail : WordMap) : WordMap := (p.frame r).frame tail

private def applyAdvance (step : List Bool → List Bool) (s : List Bool) : List Bool :=
  (delimit (step (firstFrame s)) ++ List.replicate s.length false).take s.length

private theorem poly_applyAdvance {step : List Bool → List Bool}
    (h : IsPolyTime step) : IsPolyTime (applyAdvance step) := by
  have hp := polySize Polynomial.X
  simp only [Polynomial.eval_X] at hp
  have hn := polyAppend ((polyFirstFrame.comp h).comp polyDelimit) hp
  have hz := (polyPair hn hp).comp ZipXor.isPolyTime_zipWith_xor
  convert hz using 1
  funext s
  apply List.ext_getElem
  · simp [applyAdvance, List.length_zipWith]
  · intro i hi hz'
    simp [applyAdvance, List.getElem_zipWith, List.getElem_replicate]

private theorem applyAdvance_length (f : List Bool → List Bool) (s : List Bool) :
    (applyAdvance f s).length = s.length := by simp [applyAdvance]

private theorem advance_keeps_frame (f : List Bool → List Bool) (s : List Bool)
    (h : (delimit (f (firstFrame s))).length ≤ s.length) :
    firstFrame (applyAdvance f s) = f (firstFrame s) := by
  simp [applyAdvance, List.take_append, List.take_of_length_le h]

private theorem run_fixed_width (f : List Bool → List Bool) (s : List Bool) (k : ℕ)
    (h : ∀ i ≤ k, (delimit (f^[i] (firstFrame s))).length ≤ s.length) :
    firstFrame ((applyAdvance f)^[k] s) = f^[k] (firstFrame s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have he := ih (fun i hi => h i (by omega))
      have hw : ((applyAdvance f)^[k] s).length = s.length := by
        clear h he ih
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', applyAdvance_length, ih]
      rw [Function.iterate_succ_apply', advance_keeps_frame _ _ (by
        rw [he, hw, ← Function.iterate_succ_apply' f k (firstFrame s)]
        exact h _ le_rfl), he, Function.iterate_succ_apply']

private def packedAdvance (f : List Bool → List Bool) (s : List Bool) : List Bool :=
  firstFrame ((applyAdvance f)^[((bitEncode s).length + 1)] s)

private theorem poly_packedAdvance {f : List Bool → List Bool} (h : IsPolyTime f) :
    IsPolyTime (packedAdvance f) := by
  apply ((poly_applyAdvance h).iterate 0 (fun s => ?_)).comp polyFirstFrame
  simp [length_bitEncode_bits, applyAdvance_length]

private def weightSum : WordMap :=
  ⟨firstFrame ∘ Partition.reduceToSubsetSum,
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame⟩

private def initialData : WordMap :=
  WordMap.pack ([WordMap.input, ⟨countBits, poly_countBits⟩, weightSum,
    ⟨markerFuel, poly_markerFuel⟩] ++ List.replicate 6 (WordMap.constNat 0))

private def encodedGap (weight : WordMap) : WordMap :=
  ((WordMap.constNat 2).mul weight).add (WordMap.constNat 1)

private def encodedBlockSize (n : WordMap) : WordMap :=
  (WordMap.constNat 2).mul (n.add (WordMap.constNat 1))

private def encodedBaseHalf (n weight : WordMap) : WordMap :=
  let leading := (((WordMap.constNat 4).mul n).mul n).mul (encodedGap weight)
  ((leading.add weight).add (encodedBlockSize n)).add (WordMap.constNat 1)

-- The first four registers hold the remaining weights, count, sum and unit-job counter.
-- The next three accumulate the rank, workload and cost. The last three collect the jobs.
private def nextItem : WordMap :=
  let weights := fieldAt 0
  let n := fieldAt 1
  let weight := fieldAt 2
  let two := WordMap.constNat 2
  let remaining := weights.follow countBits poly_countBits
  let base := (two.mul (encodedBaseHalf n weight)).add
    ((two.mul (encodedGap weight)).mul (n.add remaining))
  let high := base.add (two.mul (weights.follow firstFrame polyFirstFrame))
  let rank := (fieldAt 4).add (WordMap.constNat 1)
  let zero := WordMap.constNat 0
  WordMap.pack [weights.follow afterFrame polyAfterFrame, n, weight, fieldAt 3, rank,
    (fieldAt 5).add base, (fieldAt 6).add (rank.mul (base.add high)),
    prependJob base zero (fieldAt 7), prependJob high zero (fieldAt 8), fieldAt 9]

private def nextMarker : WordMap :=
  let remaining := (fieldAt 3).follow List.tail polyTail
  let releaseTime := (fieldAt 5).add (fieldAt 2)
  let jobs := prependJob (WordMap.constNat 1) releaseTime (fieldAt 9)
  WordMap.pack [fieldAt 0, fieldAt 1, fieldAt 2, remaining, fieldAt 4,
    fieldAt 5, fieldAt 6, fieldAt 7, fieldAt 8, jobs]

private def onEmpty (field : ℕ) (empty nonempty : WordMap) : WordMap :=
  ⟨_, polyIte ((poly_register field).comp polyIsEmpty) empty.poly nonempty.poly⟩

private def advanceBatching : WordMap :=
  onEmpty 0 (onEmpty 3 WordMap.input nextMarker) nextItem

private def makeOutput : WordMap :=
  let r := (fieldAt 5).add (fieldAt 2)
  let n := fieldAt 1
  let m := encodedBlockSize n
  let finalRelease := ((WordMap.constNat 2).mul r).add m
  let windowCost := ((fieldAt 6).add ((n.add m).mul r)).add (n.mul m)
  let c := windowCost.add ((n.add (WordMap.constNat 1)).mul (m.add (WordMap.constNat 1)))
  let lastJob := (c.add (WordMap.constNat 1)).frame finalRelease
  let finish := finalRelease.add (c.add (WordMap.constNat 1))
  let jobs := (fieldAt 7).append ((fieldAt 8).append
    ((fieldAt 9).append (lastJob.frame ⟨fun _ => [], polyConst []⟩)))
  (WordMap.constNat 1).frame (jobs.frame (finish.add c))

private theorem encode_pair {α β : Type*} [BitstringEncoding α] [BitstringEncoding β]
    (pair : α × β) :
    bitEncode pair = delimit (bitEncode pair.1) ++ bitEncode pair.2 := rfl

private theorem encode_list_append {J : Type*} [BitstringEncoding J] (a b : List J) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

private def prefixSide (xs : List ℕ) (i : ℕ) (b : Bool) : List (Item xs) :=
  ((List.finRange xs.length).take i).reverse.map fun j => (j, b)

private theorem prefixSide_next (xs : List ℕ) (i : ℕ) (hi : i < xs.length) (b : Bool) :
    prefixSide xs (i + 1) b = (⟨i, hi⟩, b) :: prefixSide xs i b := by
  rw [prefixSide, List.take_succ_eq_append_getElem (by simpa using hi),
    List.reverse_append, List.map_append]
  simp [prefixSide]

private theorem prefixSide_length (xs : List ℕ) (i : ℕ) (hi : i ≤ xs.length) (b : Bool) :
    (prefixSide xs i b).length = i := by simp [prefixSide, Nat.min_eq_left hi]

private theorem prefixSide_full (xs : List ℕ) (b : Bool) :
    prefixSide xs xs.length b = side xs (fun _ => b) := by simp [prefixSide, side]

private def emitItems (xs : List ℕ) (l : List (Item xs)) : List (ℕ × ℕ) :=
  l.map fun j => (itemTime xs j, 0)

private def stateWords (xs : List ℕ) (i j : ℕ) : List (List Bool) :=
  let a := prefixSide xs i false
  let b := prefixSide xs i true
  [bitEncode (xs.drop i), encodeNat xs.length, encodeNat xs.sum,
    List.replicate (blockSize xs - j) true, encodeNat i,
    encodeNat (work (itemTime xs) a),
    encodeNat (cost (itemTime xs) a + cost (itemTime xs) b),
    bitEncode (emitItems xs a), bitEncode (emitItems xs b),
    bitEncode (List.replicate j (1, barrier xs))]

private def traceState (xs : List ℕ) (i j : ℕ) : List Bool := packWords (stateWords xs i j)

private theorem state_start (xs : List ℕ) : initialData.run (bitEncode xs) = traceState xs 0 0 := by
  simp [initialData, WordMap.pack, WordMap.frame, WordMap.input, WordMap.constNat,
    weightSum, traceState, stateWords, countBits_encode, markerFuel_encode,
    sumBits_encode, Function.comp_apply, prefixSide, work, cost, emitItems]
  rfl

private theorem state_nextItem (xs : List ℕ) (i j : ℕ) (hi : i < xs.length) :
    advanceBatching.run (traceState xs i j) = traceState xs (i + 1) j := by
  have hx := List.drop_eq_getElem_cons hi
  have hleft : xs.length + (xs.drop i).length = 2 * xs.length - i := by
    rw [List.length_drop]
    omega
  have hne : (bitEncode (xs.drop i)).isEmpty = false := by
    rw [hx, bitEncode_cons]
    exact List.isEmpty_eq_false_iff.mpr (by
      intro h
      have hlen := congrArg List.length h
      simp [length_delimit] at hlen)
  have hlen (b : Bool) := prefixSide_length xs i hi.le b
  have hnext (b : Bool) := prefixSide_next xs i hi b
  simp only [advanceBatching, onEmpty, Function.comp_apply, WordMap.input, id_eq,
    traceState, stateWords, packWords, register,
    firstFrame_delimit, afterFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte,
    nextItem, WordMap.pack, WordMap.frame, WordMap.follow, fieldAt,
    encodedBaseHalf, encodedGap, encodedBlockSize, prependJob,
    WordMap.constNat, WordMap.add, WordMap.mul, countBits_encode, decode_encodeNat, hleft,
    hnext, itemTime, itemBase, gap, baseHalf, blockSize, ↓reduceIte,
    Bool.false_eq_true, Nat.add_zero, emitItems, List.map_cons, bitEncode_cons,
    work, cost, List.map_cons, List.sum_cons, hlen]
  have hf : firstFrame (bitEncode (xs.drop i)) = encodeNat xs[i] := by
    rw [hx, bitEncode_cons, firstFrame_delimit, BinaryNatEncoding.bitEncode_nat]
  have ha : afterFrame (bitEncode (xs.drop i)) = bitEncode (xs.drop (i + 1)) := by
    rw [hx, bitEncode_cons, afterFrame_delimit]
  simp only [hf, ha, decode_encodeNat, List.get_eq_getElem, encode_pair,
    BinaryNatEncoding.bitEncode_nat]
  repeat' first
    | rfl
    | apply congrArg₂ List.append
    | apply congrArg delimit
    | apply congrArg encodeNat
  all_goals ring

private theorem state_nextMarker (xs : List ℕ) (j : ℕ) (hj : j < blockSize xs) :
    advanceBatching.run (traceState xs xs.length j) = traceState xs xs.length (j + 1) := by
  have h : blockSize xs - j = (blockSize xs - (j + 1)) + 1 := by omega
  have hne : (List.replicate (blockSize xs - j) true).isEmpty = false := by
    rw [h, List.replicate_succ]
    rfl
  have hl : (List.replicate (blockSize xs - j) true).tail =
      List.replicate (blockSize xs - (j + 1)) true := by rw [h, List.replicate_succ]; rfl
  simp only [advanceBatching, onEmpty, Function.comp_apply, WordMap.input, id_eq,
    traceState, stateWords, packWords, register,
    firstFrame_delimit, afterFrame_delimit, List.drop_length, hne, Bool.false_eq_true,
    ↓reduceIte, nextMarker, WordMap.pack, WordMap.frame, WordMap.follow, fieldAt,
    show bitEncode ([] : List ℕ) = [] from rfl, List.isEmpty_nil,
    prependJob, WordMap.constNat, WordMap.add, decode_encodeNat, hl, prefixSide_full, barrier]
  simp only [List.replicate_succ, bitEncode_cons, encode_pair,
    BinaryNatEncoding.bitEncode_nat]

private theorem state_finished (xs : List ℕ) :
    advanceBatching.run (traceState xs xs.length (blockSize xs)) =
      traceState xs xs.length (blockSize xs) := by
  simp [advanceBatching, onEmpty, Function.comp_apply, WordMap.input, id_eq,
    traceState, stateWords, register, packWords, List.drop_length,
    show bitEncode ([] : List ℕ) = [] from rfl]

private theorem state_iterate (xs : List ℕ) (k : ℕ) :
    advanceBatching.run^[k] (initialData.run (bitEncode xs)) =
      traceState xs (min k xs.length) (min (k - xs.length) (blockSize xs)) := by
  induction k with
  | zero => simpa using state_start xs
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases h : k < xs.length
      · simp only [Nat.min_eq_left h.le, Nat.min_eq_left (by omega : k + 1 ≤ xs.length),
          Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le (by omega : k + 1 ≤ xs.length),
          Nat.zero_min]
        exact state_nextItem xs k 0 h
      · have hn : xs.length ≤ k := by omega
        simp only [Nat.min_eq_right hn, Nat.min_eq_right (by omega : xs.length ≤ k + 1)]
        by_cases hb : k - xs.length < blockSize xs
        · have he : k + 1 - xs.length = (k - xs.length) + 1 := by omega
          rw [he, Nat.min_eq_left hb.le, Nat.min_eq_left (by omega :
            k - xs.length + 1 ≤ blockSize xs)]
          exact state_nextMarker xs _ hb
        · rw [Nat.min_eq_right (by omega : blockSize xs ≤ k - xs.length),
            Nat.min_eq_right (by omega : blockSize xs ≤ k + 1 - xs.length)]
          exact state_finished xs

private theorem makeOutput_correct (xs : List ℕ) :
    makeOutput.run (traceState xs xs.length (blockSize xs)) = bitEncode (makeInstance xs) := by
  have hu : (unitJobs xs).map (fun j => (duration xs j, ready xs j)) =
      List.replicate (blockSize xs) (1, barrier xs) := by
    rw [unitJobs, List.map_map]
    simp [Function.comp_def, duration, ready]
  have hlast (w : List Bool) : firstFrame (delimit w) = w := by
    simpa only [List.append_nil] using firstFrame_delimit w []
  simp only [makeOutput, hlast, traceState, stateWords, register, packWords,
    firstFrame_delimit, afterFrame_delimit, prefixSide_full, fieldAt, WordMap.add, WordMap.mul,
    WordMap.constNat, WordMap.frame, WordMap.append, encodedBlockSize, List.append_nil,
    decode_encodeNat, show work (itemTime xs) (side xs (fun _ => false)) + xs.sum =
      barrier xs from rfl, show cost (itemTime xs) (side xs (fun _ => false)) +
      cost (itemTime xs) (side xs (fun _ => true)) = ideal xs from rfl,
    show 2 * (xs.length + 1) = blockSize xs from rfl]
  rw [show bitEncode (makeInstance xs) = delimit (encodeNat 1) ++
    (delimit (bitEncode ((catalog xs).map fun j => (duration xs j, ready xs j))) ++
      encodeNat (ready xs terminal + duration xs terminal + allowance xs)) by
    simp only [makeInstance, encode_pair, BinaryNatEncoding.bitEncode_nat]]
  rw [catalog, List.map_append, List.map_append, hu, List.map_map, List.map_append]
  simp only [encode_list_append, Function.comp_def, duration, ready, List.map_cons, List.map_nil,
    emitItems, List.append_assoc, terminal, bitEncode_cons, encode_pair,
    BinaryNatEncoding.bitEncode_nat, show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl,
    List.append_nil, allowance]

private def maxDuration (xs : List ℕ) : ℕ :=
  2 * baseHalf xs + 4 * xs.length * gap xs + 2 * xs.sum + xs.length + 1

private def ceiling (xs : List ℕ) : ℕ :=
  2 * (xs.length + 1) * (xs.length + 1) * maxDuration xs

private def ceilingBits : WordMap :=
  let n : WordMap := ⟨countBits, poly_countBits⟩
  let d := encodedGap weightSum
  let h := encodedBaseHalf n weightSum
  let q := n.add (WordMap.constNat 1)
  let longest := ((WordMap.constNat 2).mul h).add (((WordMap.constNat 4).mul n).mul d)
  let bound := (longest.add ((WordMap.constNat 2).mul weightSum)).add q
  ((encodedBlockSize n).mul q).mul bound

private theorem ceilingBits_correct (xs : List ℕ) :
    ceilingBits.run (bitEncode xs) = encodeNat (ceiling xs) := by
  simp only [ceilingBits, ceiling, maxDuration, baseHalf, blockSize, gap, weightSum,
    encodedGap, encodedBlockSize, encodedBaseHalf,
    WordMap.constNat, WordMap.add, WordMap.mul,
    countBits_encode, Function.comp_apply, sumBits_encode, decode_encodeNat]
  congr 1

private theorem job_width_bound
    (jobs : List (ℕ × ℕ)) (W : ℕ)
    (h : ∀ j ∈ jobs, j.1.size ≤ W ∧ j.2.size ≤ W) :
    (bitEncode jobs).length ≤ jobs.length * (6 * W + 3) := by
  induction jobs with
  | nil => simp [show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl]
  | cons j jobs ih =>
      obtain ⟨hp, hr⟩ := h j (by simp)
      have h' := ih (fun j hj => h j (by simp [hj]))
      rw [bitEncode_cons]
      change (delimit (delimit (encodeNat j.1) ++ encodeNat j.2) ++ bitEncode jobs).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem work_le_bound {J : Type*} (p : J → ℕ) (l : List J) (N : ℕ)
    (h : ∀ a ∈ l, p a ≤ N) : work p l ≤ l.length * N :=
  (work_le_work l p (fun _ => N) h).trans_eq (constant_work l _ _ (by simp))

private theorem cost_le_bound {J : Type*} (p : J → ℕ) (l : List J) (N : ℕ)
    (h : ∀ a ∈ l, p a ≤ N) : cost p l ≤ l.length * l.length * N := by
  induction l with
  | nil => simp [cost]
  | cons a l ih =>
      have h₁ := Nat.mul_le_mul_left (l.length + 1) (h a (by simp))
      have h₂ := ih (fun j hj => h j (by simp [hj]))
      simp only [cost, List.length_cons, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        at h₁ ⊢
      omega

private theorem state_width (xs : List ℕ) (i j W : ℕ)
    (hi : i ≤ xs.length) (hj : j ≤ blockSize xs) (hW : (ceiling xs).size ≤ W) :
    (delimit (traceState xs i j)).length ≤ (100 * (1 + (bitEncode xs).length)) * (W + 1) := by
  let n := xs.length
  let N := (bitEncode xs).length
  let b := maxDuration xs
  let C := ceiling xs
  have hb : 1 ≤ b := by unfold b maxDuration; omega
  have hn : n ≤ N := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le
    (bitDecode_bitEncode xs)
  have hnm : n + 1 ≤ 2 * (n + 1) * (n + 1) := by
    have h := Nat.mul_le_mul_right (n + 1) (by omega : 1 ≤ 2 * (n + 1))
    simpa using h
  have hbC : b ≤ C := by
    change b ≤ 2 * (n + 1) * (n + 1) * b
    simpa using Nat.mul_le_mul_right b (show 1 ≤ 2 * (n + 1) * (n + 1) by omega)
  have hnC : n ≤ C := (by unfold b maxDuration n; omega : n ≤ b).trans hbC
  have hsC : xs.sum ≤ C := (by unfold b maxDuration; omega : xs.sum ≤ b).trans hbC
  have hzero : (0 : ℕ).size ≤ W := by simp
  have hOne : (1 : ℕ).size ≤ W := (Nat.size_le_size (hb.trans hbC)).trans hW
  have hduration (k : Item xs) : itemTime xs k ≤ b := by
    have hv : xs.get k.1 ≤ xs.sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.get_mem xs k.1)
    have h₂ := Nat.mul_le_mul_left (2 * gap xs) (Nat.sub_le (2 * n) k.1.val)
    have he : 2 * gap xs * (2 * n) = 4 * n * gap xs := by ring
    rw [he] at h₂
    change 2 * gap xs * (2 * xs.length - k.1.val) ≤ 4 * n * gap xs at h₂
    unfold b maxDuration itemTime itemBase
    change _ ≤ 2 * baseHalf xs + 4 * n * gap xs + 2 * xs.sum + n + 1
    split <;> omega
  have encode_le (x : ℕ) (hx : x ≤ C) : (encodeNat x).length ≤ W := by
    rw [BinaryNatEncoding.length_encodeNat]
    exact (Nat.size_le_size hx).trans hW
  have hwork (l : List (Item xs)) (hl : l.length ≤ n) : work (itemTime xs) l ≤ n * b :=
    (work_le_bound _ _ _ (fun j _ => hduration j)).trans (Nat.mul_le_mul_right b hl)
  have hcost (l : List (Item xs)) (hl : l.length ≤ n) :
      cost (itemTime xs) l ≤ n * n * b :=
    (cost_le_bound _ _ _ (fun j _ => hduration j)).trans
      (Nat.mul_le_mul_right b (Nat.mul_le_mul hl hl))
  have hr : barrier xs ≤ C := by
    have hh := hwork (side xs fun _ => false) (by simp [side_length, n])
    have hv : xs.sum ≤ b := by unfold b maxDuration; omega
    have hc := Nat.mul_le_mul_right b hnm
    change _ ≤ 2 * (n + 1) * (n + 1) * b
    simp only [barrier, Nat.add_mul, Nat.one_mul] at hc ⊢
    omega
  have hw : work (itemTime xs) (prefixSide xs i false) ≤ C := by
    apply (hwork _ (by rw [prefixSide_length _ _ hi]; exact hi)).trans
    change _ ≤ 2 * (n + 1) * (n + 1) * b
    exact Nat.mul_le_mul_right b (by omega)
  have hc : cost (itemTime xs) (prefixSide xs i false) +
      cost (itemTime xs) (prefixSide xs i true) ≤ C := by
    have ha := hcost (prefixSide xs i false) (by rw [prefixSide_length _ _ hi]; exact hi)
    have hb' := hcost (prefixSide xs i true) (by rw [prefixSide_length _ _ hi]; exact hi)
    change _ ≤ 2 * (n + 1) * (n + 1) * b
    rw [show 2 * (n + 1) * (n + 1) * b =
      n * n * b + n * n * b + (4 * n + 2) * b by ring]
    omega
  have htail : (bitEncode (xs.drop i)).length ≤ N := by
    have he := congrArg (fun l : List ℕ => (bitEncode l).length) (List.take_append_drop i xs)
    simp only [encode_list_append, List.length_append] at he
    change (bitEncode (xs.drop i)).length ≤ (bitEncode xs).length
    omega
  have hJobs (c : Bool) :
      (bitEncode (emitItems xs (prefixSide xs i c))).length ≤ n * (6 * W + 3) := by
    have he := job_width_bound (emitItems xs (prefixSide xs i c)) W (by
      intro a ha
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨(Nat.size_le_size ((hduration a).trans hbC)).trans hW, hzero⟩)
    rw [emitItems, List.length_map, prefixSide_length _ _ hi] at he
    exact he.trans (Nat.mul_le_mul_right _ hi)
  have hUnits : (bitEncode (List.replicate j (1, barrier xs))).length ≤
      blockSize xs * (6 * W + 3) := by
    have he := job_width_bound (List.replicate j (1, barrier xs)) W (by
      intro a ha
      obtain rfl := (List.mem_replicate.mp ha).2
      exact ⟨hOne, (Nat.size_le_size hr).trans hW⟩)
    rw [List.length_replicate] at he
    exact he.trans (Nat.mul_le_mul_right _ hj)
  have hmax : blockSize xs ≤ 2 * (N + 1) := by unfold blockSize; omega
  have hx' : blockSize xs - j ≤ 2 * (N + 1) := (Nat.sub_le ..).trans hmax
  have hjob (c : Bool) :
      (bitEncode (emitItems xs (prefixSide xs i c))).length ≤ N * (6 * W + 3) :=
    (hJobs c).trans (Nat.mul_le_mul_right _ hn)
  have hu := hUnits.trans (Nat.mul_le_mul_right (6 * W + 3) hmax)
  simp only [traceState, length_delimit, packWords_length, stateWords, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
    List.length_replicate]
  have h₁ : (encodeNat xs.length).length ≤ W := encode_le _ hnC
  have h₂ := encode_le _ hsC
  have h₃ := encode_le _ (hi.trans hnC)
  have h₄ := encode_le _ hw
  have h₅ := encode_le _ hc
  have h₆ := hjob false
  have h₇ := hjob true
  change _ ≤ 100 * (1 + N) * (W + 1)
  nlinarith only [htail, hx', h₁, h₂, h₃, h₄, h₅, h₆, h₇, hu, Nat.zero_le N,
    Nat.zero_le W, Nat.zero_le (N * W)]

private def paddedInput (pad : Polynomial ℕ) (x : List Bool) : List Bool :=
  delimit (initialData.run x) ++ List.replicate (pad.eval x.length) false

private theorem poly_initialize (pad : Polynomial ℕ) : IsPolyTime (paddedInput pad) :=
  polyPack initialData.poly (polySize pad)

private theorem polynomial_encoding :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ xs : List ℕ, f (bitEncode xs) =
      bitEncode (makeInstance xs) := by
  obtain ⟨q, hq⟩ := ceilingBits.poly.length_bound
  let pad := Polynomial.C 100 * (1 + Polynomial.X) * (q + 1)
  refine ⟨makeOutput.run ∘ packedAdvance advanceBatching.run ∘ paddedInput pad,
    ((poly_initialize pad).comp (poly_packedAdvance advanceBatching.poly)).comp makeOutput.poly, ?_⟩
  intro xs
  let s := paddedInput pad (bitEncode xs)
  let k := (bitEncode s).length + 1
  have hq' := hq (bitEncode xs)
  rw [ceilingBits_correct, BinaryNatEncoding.length_encodeNat] at hq'
  have hpad : s.length ≥ 100 * (1 + (bitEncode xs).length) *
      (q.eval (bitEncode xs).length + 1) := by
    simp [s, paddedInput, pad]
  have hstart : firstFrame s = initialData.run (bitEncode xs) := by simp [s, paddedInput]
  have hlen : xs.length ≤ (bitEncode xs).length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le (bitDecode_bitEncode xs)
  have hk : xs.length + blockSize xs ≤ k := by
    have hslots : 100 * (1 + (bitEncode xs).length) ≤ s.length :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hpad
    unfold k blockSize
    rw [length_bitEncode_bits]
    omega
  change makeOutput.run (firstFrame ((applyAdvance advanceBatching.run)^[k] s)) = _
  rw [run_fixed_width advanceBatching.run s k (by
    intro i _
    rw [hstart, state_iterate]
    exact (state_width xs _ _ _ (min_le_right ..) (min_le_right ..) hq').trans hpad)]
  rw [hstart, state_iterate, Nat.min_eq_right (by omega : xs.length ≤ k),
    Nat.min_eq_right (by omega : blockSize xs ≤ k - xs.length)]
  exact makeOutput_correct xs

private theorem dec_makeInstance (xs : List ℕ) :
    boundedParallelBatchingReleaseCompletionDec (bitEncode (makeInstance xs)) = true ↔
      Partition.PartitionFeasible xs := by
  simp [boundedParallelBatchingReleaseCompletionDec, makeInstance_wellFormed,
    makeInstance_correct]

/-- **SAT reduces to BOUNDED PARALLEL-BATCHING TOTAL COMPLETION TIME WITH RELEASE DATES
(`1|p-batch;r_i;b<n|ΣC_i`).** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: Brucker and Knust, class bat_p; Lenstra, Rinnooy Kan and
Brucker (1977). -/
public theorem satDec_polyManyOneRed_boundedParallelBatchingReleaseCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec boundedParallelBatchingReleaseCompletionDec := by
  obtain ⟨f, hf, he⟩ := polynomial_encoding
  let g := Partition.reduceFromSubsetSum
  have hg := Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum
  refine (Cslib.Complexity.Karp.subsetSumDec_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans ⟨f ∘ g, hg.comp hf, ?_⟩
  intro x
  obtain ⟨xs, hxs⟩ : ∃ xs : List ℕ, g x = bitEncode xs := by
    unfold g Partition.reduceFromSubsetSum
    split
    · rename_i as t _
      exact ⟨Partition.fromSubsetSum as t, rfl⟩
    · exact ⟨[1], rfl⟩
  rw [Partition.reduceFromSubsetSum_correct, Function.comp_apply]
  change Partition.partitionDec (g x) = boundedParallelBatchingReleaseCompletionDec (f (g x))
  rw [hxs, he, Bool.eq_iff_iff, Partition.partitionDec_bitEncode, dec_makeInstance]

end MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion
