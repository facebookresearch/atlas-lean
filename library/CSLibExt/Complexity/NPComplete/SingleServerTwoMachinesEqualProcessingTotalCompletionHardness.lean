/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Hardness of single-server scheduling with equal processing times and total completion time

Reduce SAT via PARTITION, using only positive setups. In server order, job `i + 2` cannot
start before job `i` finishes. Attaining the resulting sum bound leaves no idle time
after the initial starts and fixes the setup order up to swaps within pairs. The differences
within those pairs encode the weights. A final pair of long setups forces the accumulated
signed difference to vanish.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open Partition (PartitionFeasible partitionDec)

/-! ### The minimum weighted sum over server orders -/

-- A job contributes to its own completion and to every second completion after it.
private def price (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.length / 2 + 1) * (x + p) + price p xs

variable {p a b x y : ℕ} {xs ys : List ℕ}

private lemma raise_price (p x d : ℕ) (l r : List ℕ) :
    price p (l ++ (x + d) :: r) = price p (l ++ x :: r) + (r.length / 2 + 1) * d := by
  induction l with
  | nil => simp only [List.nil_append, price]; ring
  | cons z l ih =>
    simp only [List.cons_append, price, List.length_append, List.length_cons, ih]
    omega

-- Exchange the smallest setup with the first. A strict inversion can cost nothing only when
-- the two positions are adjacent and have the same coefficient.
private lemma improve (p : ℕ) (hs : (x :: xs).Pairwise (· ≤ ·))
    (h : (y :: ys).Perm (x :: xs)) :
    ∃ zs, zs.Perm xs ∧ price p (x :: zs) ≤ price p (y :: ys) ∧
      (price p (y :: ys) ≤ price p (x :: zs) →
        y = x ∨ xs.length % 2 = 1 ∧ ∃ r, ys = x :: r) := by
  by_cases e : y = x
  · subst y
    exact ⟨ys, h.cons_inv, le_rfl, fun _ => Or.inl rfl⟩
  have hxy := (List.pairwise_cons.mp hs).1 y
    ((List.mem_cons.mp (h.mem_iff.mp List.mem_cons_self)).resolve_left e)
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp
    ((List.mem_cons.mp (h.mem_iff.mpr List.mem_cons_self)).resolve_left (Ne.symm e))
  have hperm : (l ++ y :: r).Perm xs := by
    apply List.Perm.cons_inv (a := x)
    exact ((List.perm_middle.cons x).trans <| (List.Perm.swap _ _ _).trans <|
      List.perm_middle.symm.cons y).trans h
  refine ⟨_, hperm, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  have hlen := hperm.length_eq
  simp only [List.length_append, List.length_cons] at hlen
  simp only [price, raise_price, List.length_append, List.length_cons, add_right_comm x d p,
    Nat.mul_add _ (x + p) d]
  have hle : r.length / 2 + 1 ≤ (l.length + (r.length + 1)) / 2 + 1 := by omega
  constructor
  · have := Nat.mul_le_mul_right d hle
    omega
  · intro hcost
    have heq : (l.length + (r.length + 1)) / 2 + 1 ≤ r.length / 2 + 1 := by
      by_contra! hn
      have := Nat.mul_lt_mul_of_pos_right hn (show 0 < d by omega)
      omega
    have hl := List.eq_nil_of_length_eq_zero (show l.length = 0 by omega)
    exact Or.inr ⟨by omega, r, by rw [hl]; rfl⟩

private lemma price_min (p : ℕ) (hs : xs.Pairwise (· ≤ ·)) (h : ys.Perm xs) :
    price p xs ≤ price p ys := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨zs, hz, hle, _⟩ := improve p hs h
      apply le_trans _ hle
      simpa only [price, hz.length_eq, Nat.add_le_add_iff_left] using
        ih (List.pairwise_cons.mp hs).2 hz

private lemma first_setup (hs : (x :: xs).Pairwise (· ≤ ·)) (h : (y :: ys).Perm (x :: xs))
    (hc : price p (y :: ys) ≤ price p (x :: xs)) :
    y = x ∨ xs.length % 2 = 1 ∧ ∃ r, ys = x :: r := by
  obtain ⟨zs, hz, _, he⟩ := improve p hs h
  exact he (hc.trans (price_min p hs (hz.cons x)))

/-! ### Schedules in server order -/

private structure Job where
  setup : ℕ
  start : ℕ
  machine : Fin 2

private def finish (p : ℕ) (j : Job) := j.start + j.setup + p

private def Apart (p : ℕ) (i j : Job) : Prop :=
  min (i.start + i.setup) (j.start + j.setup) ≤ max i.start j.start ∧
    (i.machine = j.machine → min (finish p i) (finish p j) ≤ max i.start j.start)

private lemma apart_symm {i j : Job} (h : Apart p i j) : Apart p j i := by
  rwa [Apart, min_comm, max_comm, min_comm (finish p j), eq_comm (a := j.machine)]

private lemma feasible_list (p k : ℕ) (xs : List ℕ) :
    SingleServerTwoMachinesEqualProcessingTotalCompletionFeasible (p, xs, k) ↔
      ∃ l : List Job, l.map Job.setup = xs ∧ l.Pairwise (Apart p) ∧
        (l.map (finish p)).sum ≤ k := by
  simp only [SingleServerTwoMachinesEqualProcessingTotalCompletionFeasible,
    SingleServerTwoMachinesEqualSetupMakespan.IsSingleServerSchedule, ← Finset.disjoint_coe,
    Finset.coe_Ico, Set.Ico_disjoint_Ico]
  constructor
  · rintro ⟨μ, t, ⟨hs, hm⟩, hc⟩
    let f (i : Fin xs.length) : Job := ⟨xs.get i, t i, μ i⟩
    refine ⟨List.ofFn f, ?_, List.pairwise_iff_get.mpr ?_, ?_⟩
    · rw [List.map_ofFn]
      exact List.ofFn_get xs
    · intro i j hij
      rw [List.get_ofFn, List.get_ofFn]
      exact ⟨hs _ _ (by simpa using hij.ne), hm _ _ (by simpa using hij.ne)⟩
    · rw [List.map_ofFn, List.sum_ofFn]
      exact hc
  · rintro ⟨l, rfl, h, hc⟩
    let f (i : Fin (l.map Job.setup).length) := l.get (i.cast (List.length_map ..))
    have he (i) : (l.map Job.setup).get i = (f i).setup := by simp [f, List.get_eq_getElem]
    have ha (i j) (hne : i ≠ j) : Apart p (f i) (f j) := by
      rcases lt_or_gt_of_ne hne with hij | hij
      · exact List.pairwise_iff_get.mp h _ _ (by simpa using hij)
      · exact apart_symm (List.pairwise_iff_get.mp h _ _ (by simpa using hij))
    refine ⟨fun i => (f i).machine, fun i => (f i).start, ⟨?_, ?_⟩, ?_⟩
    · intro i j hne
      rw [he, he]
      exact (ha i j hne).1
    · intro i j hne
      rw [he, he]
      exact (ha i j hne).2
    · simp_rw [he]
      rw [← List.sum_ofFn]
      have eq : List.ofFn f = l := by
        apply List.ext_getElem (by simp)
        intros
        simp [f, List.get_eq_getElem]
      change (List.ofFn (finish p ∘ f)).sum ≤ k
      rwa [← List.map_ofFn, eq]

-- Alternate the machines, with next starts a and b. Each setup must finish before the next.
private def Fits (p : ℕ) : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | a, b, x :: xs => (xs ≠ [] → a + x ≤ b) ∧ Fits p b (a + x + p) xs

private def cost (p a b : ℕ) (xs : List ℕ) :=
  price p xs + (xs.length + 1) / 2 * a + xs.length / 2 * b

private lemma cost_cons (p a b x : ℕ) (xs : List ℕ) :
    cost p a b (x :: xs) = a + x + p + cost p b (a + x + p) xs := by
  simp only [cost, price, List.length_cons,
    show (xs.length + 1 + 1) / 2 = xs.length / 2 + 1 by omega]
  ring

private def Before (p : ℕ) (i j : Job) : Prop :=
  i.start + i.setup ≤ j.start ∧ (i.machine = j.machine → finish p i ≤ j.start)

-- Of three jobs, two use the same machine. Completion order agrees with setup order.
private lemma third_start {i j k : Job} (hij : Before p i j) (hik : Before p i k)
    (hjk : Before p j k) : finish p i ≤ k.start := by
  by_cases e : i.machine = k.machine
  · exact hik.2 e
  by_cases f : i.machine = j.machine
  · exact (hij.2 f).trans (le_trans (Nat.le_add_right ..) hjk.1)
  have he := hjk.2 (by omega)
  have := hij.1
  unfold finish at *
  omega

private lemma tight {l : List Job} (ho : l.Pairwise (Before p))
    (ha : ∀ i ∈ l, a ≤ i.start) (hb : ∀ i ∈ l.tail, b ≤ i.start)
    (hc : (l.map (finish p)).sum ≤ cost p a b (l.map Job.setup)) :
    (l.map (finish p)).sum = cost p a b (l.map Job.setup) ∧
      Fits p a b (l.map Job.setup) ∧ ∀ i r, l = i :: r → i.start = a := by
  induction l generalizing a b with
  | nil => simp [cost, price, Fits]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.pairwise_cons.mp ho
    have h₀ := ha i List.mem_cons_self
    have h₁ : ∀ k ∈ l.tail, a + i.setup + p ≤ k.start := by
      cases l with
      | nil => simp
      | cons j r =>
        intro k hk
        have h := third_start (hi j List.mem_cons_self) (hi k (List.mem_cons_of_mem _ hk))
          ((List.pairwise_cons.mp hl).1 k hk)
        unfold finish at h
        omega
    simp only [List.map_cons, List.sum_cons, cost_cons] at hc ⊢
    have hle : a + i.setup + p ≤ finish p i := by unfold finish; omega
    obtain ⟨he, hf, ht⟩ := ih hl hb h₁ (by omega)
    have hi' : i.start = a := by
      have : finish p i ≤ a + i.setup + p := by omega
      unfold finish at this
      omega
    refine ⟨by omega, ⟨?_, hf⟩, ?_⟩
    · intro hn
      cases l with
      | nil => simp at hn
      | cons j r =>
        have := (hi j List.mem_cons_self).1
        have := ht j r rfl
        omega
    · rintro _ _ heq
      exact (List.cons.inj heq).1 ▸ hi'

private lemma build_order (m : Fin 2) (hf : Fits p a b xs) :
    ∃ l : List Job, l.map Job.setup = xs ∧ l.Pairwise (Apart p) ∧
      (l.map (finish p)).sum = cost p a b xs ∧
      ∀ j ∈ l, a ≤ j.start ∧ (m ≠ j.machine → b ≤ j.start) := by
  induction xs generalizing a b m with
  | nil => exact ⟨[], by simp [cost, price]⟩
  | cons x xs ih =>
    rw [Fits] at hf
    obtain ⟨l, hl, ho, he, hj⟩ := ih m.rev hf.2
    have hs (j) (h : j ∈ l) : a + x ≤ j.start := by
      apply le_trans _ (hj j h).1
      apply hf.1
      rintro rfl
      simp at hl
      subst l
      simp at h
    refine ⟨⟨x, a, m⟩ :: l, by simp [hl], List.pairwise_cons.mpr ⟨?_, ho⟩, ?_, ?_⟩
    · intro j h
      have := hs j h
      simp only [Apart, finish]
      refine ⟨by omega, fun e => ?_⟩
      have := (hj j h).2 (by rw [← e]; exact (by decide : ∀ n : Fin 2, n.rev ≠ n) m)
      omega
    · rw [List.map_cons, List.sum_cons, he, cost_cons]
      rfl
    · intro j h
      rcases List.mem_cons.mp h with rfl | hj'
      · simp
      · exact ⟨le_trans (Nat.le_add_right ..) (hs j hj'), fun _ => (hj j hj').1⟩

private def Optimal (p a b : ℕ) (xs : List ℕ) : Prop :=
  ∃ ys, ys.Perm xs ∧ price p ys ≤ price p xs ∧ Fits p a b ys

private lemma feasible_iff (p : ℕ) (hs : xs.Pairwise (· ≤ ·)) (hp : ∀ x ∈ xs, 0 < x) :
    SingleServerTwoMachinesEqualProcessingTotalCompletionFeasible (p, xs, cost p 0 1 xs) ↔
      Optimal p 0 1 xs := by
  rw [feasible_list]
  constructor
  · rintro ⟨l, rfl, h, hc⟩
    let cmp := fun i j : Job => decide (i.start ≤ j.start)
    let r := l.mergeSort cmp
    have hr : r.Perm l := List.mergeSort_perm _ _
    have hpos (i : Job) (hi : i ∈ r) : 0 < i.setup :=
      hp _ (List.mem_map_of_mem (hr.mem_iff.mp hi))
    have hsort : r.Pairwise (fun i j => i.start ≤ j.start) := by
      simpa only [cmp, decide_eq_true_eq] using List.pairwise_mergeSort (le := cmp)
        (by simp only [cmp, decide_eq_true_eq]; intros; omega)
        (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; intros; omega) l
    have ho : r.Pairwise (Before p) := by
      have ha := (hr.pairwise_iff apart_symm).mpr h
      rw [List.pairwise_iff_get] at hsort ha ⊢
      intro i j hij
      obtain ⟨h₁, h₂⟩ := ha i j hij
      have := hsort i j hij
      have := hpos _ (List.get_mem r j)
      refine ⟨by omega, fun e => ?_⟩
      have := h₂ e
      unfold finish at *
      omega
    have hb : ∀ j ∈ r.tail, 1 ≤ j.start := by
      generalize r = u at hpos ho ⊢
      cases u with
      | nil => simp
      | cons i r =>
        intro j hj
        have := hpos i List.mem_cons_self
        have := ((List.pairwise_cons.mp ho).1 j hj).1
        omega
    rw [← (hr.map (finish p)).sum_eq] at hc
    have hmin := price_min p hs (hr.map Job.setup)
    have hlen := (hr.map Job.setup).length_eq
    obtain ⟨he, hf, _⟩ := tight ho (a := 0) (fun _ _ => Nat.zero_le _) hb (by
      unfold cost at *
      rw [hlen]
      omega)
    refine ⟨_, hr.map Job.setup, ?_, hf⟩
    unfold cost at he hc
    rw [hlen] at he
    omega
  · rintro ⟨ys, h, hc, hf⟩
    obtain ⟨l, rfl, ho, he, _⟩ := build_order 0 hf
    have hmap : Relation.Comp (fun x y => x = List.map Job.setup y) List.Perm xs l := by
      rw [List.eq_map_comp_perm]
      exact h.symm
    obtain ⟨r, rfl, hr⟩ := hmap
    refine ⟨r, rfl, (hr.pairwise_iff apart_symm).mpr ho, ?_⟩
    rw [(hr.map (finish p)).sum_eq, he]
    unfold cost
    rw [h.length_eq]
    omega

/-! ### The choices left at the minimum -/

private lemma price_cons_iff (h : ys.Perm xs) :
    price p (x :: ys) ≤ price p (x :: xs) ↔ price p ys ≤ price p xs := by
  simp only [price, h.length_eq, Nat.add_le_add_iff_left]

private lemma price_swap (p x y : ℕ) (he : xs.length % 2 = 0) :
    price p (x :: y :: xs) = price p (y :: x :: xs) := by
  simp only [price, List.length_cons, show (xs.length + 1) / 2 = xs.length / 2 by omega]
  omega

private lemma leading_pair {u v : ℕ} (hs : (x :: y :: xs).Pairwise (· ≤ ·))
    (he : xs.length % 2 = 0) (h : (u :: v :: ys).Perm (x :: y :: xs))
    (hc : price p (u :: v :: ys) ≤ price p (x :: y :: xs)) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have next {z} (hz : (x :: z :: ys).Perm (x :: y :: xs))
      (hc' : price p (x :: z :: ys) ≤ price p (x :: y :: xs)) : z = y := by
    exact (first_setup (List.pairwise_cons.mp hs).2 hz.cons_inv
      ((price_cons_iff hz.cons_inv).mp hc')).resolve_right (by simp [he])
  rcases first_setup hs h hc with rfl | ⟨_, r, hr⟩
  · exact Or.inl ⟨rfl, next h hc⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
    have hl := h.length_eq
    simp only [List.length_cons] at hl
    rw [price_swap p u _ (show ys.length % 2 = 0 by omega)] at hc
    exact Or.inr ⟨next ((List.Perm.swap _ _ _).trans h) hc, rfl⟩

private def Step (p a b x y : ℕ) (xs : List ℕ) : Prop :=
  a + x ≤ b ∧ b + y ≤ a + x + p ∧ Optimal p (a + x + p) (b + y + p) xs

private lemma optimal_pair (hs : (x :: y :: xs).Pairwise (· ≤ ·))
    (he : xs.length % 2 = 0) (hn : xs ≠ []) :
    Optimal p a b (x :: y :: xs) ↔ Step p a b x y xs ∨ Step p a b y x xs := by
  constructor
  · rintro ⟨l, hl, hc, hf⟩
    obtain _ | ⟨u, _ | ⟨v, ys⟩⟩ := l <;> try simp at hl
    have hy : ys ≠ [] := by
      have := hl.length_eq
      simp only [List.length_cons] at this
      have := List.length_pos_iff.mpr hn
      exact List.ne_nil_of_length_pos (by omega)
    simp only [Fits, ne_eq, List.cons_ne_nil, hy, not_false_eq_true, forall_const] at hf
    rcases leading_pair hs he hl hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := hl.cons_inv
      exact Or.inl ⟨hf.1, hf.2.1, ys, h.cons_inv,
        (price_cons_iff h.cons_inv).mp ((price_cons_iff h).mp hc), hf.2.2⟩
    · have h := (hl.trans (List.Perm.swap _ _ _)).cons_inv
      rw [price_swap p _ _ he] at hc
      exact Or.inr ⟨hf.1, hf.2.1, ys, h.cons_inv,
        (price_cons_iff h.cons_inv).mp ((price_cons_iff h).mp hc), hf.2.2⟩
  · rintro (⟨h₁, h₂, ys, hy, hc, hf⟩ | ⟨h₁, h₂, ys, hy, hc, hf⟩)
    · exact ⟨_, (hy.cons y).cons x,
        (price_cons_iff (hy.cons y)).mpr ((price_cons_iff hy).mpr hc),
        fun _ => h₁, fun _ => h₂, hf⟩
    · refine ⟨_, ((hy.cons x).cons y).trans (List.Perm.swap _ _ _), ?_,
        fun _ => h₁, fun _ => h₂, hf⟩
      rw [price_swap p x y he]
      exact (price_cons_iff (hy.cons x)).mpr ((price_cons_iff hy).mpr hc)

/-! ### A pair for each input weight -/

-- Successive bases differ by u, an upper bound for every gap. The last two rows are a
-- compensating gap u and a test that the difference of the two clocks is exactly p.
private def rows (p u : ℕ) : ℕ → List ℕ → List ℕ
  | c, [] => [c, c + u, p, p]
  | c, x :: xs => c :: (c + x) :: rows p u (c + u) xs

variable {c u : ℕ}

private lemma rows_length (p u c : ℕ) (xs : List ℕ) :
    (rows p u c xs).length = 2 * xs.length + 4 := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp only [rows, List.length_cons, ih]; omega

private lemma rows_sorted (hg : ∀ x ∈ xs, x ≤ u) (hp : c + (xs.length + 1) * u ≤ p) :
    (rows p u c xs).Pairwise (· ≤ ·) ∧ ∀ z ∈ rows p u c xs, c ≤ z := by
  induction xs generalizing c with
  | nil =>
    simp at hp
    simp [rows, hp, show c ≤ p by omega]
  | cons x xs ih =>
    have hx := hg x List.mem_cons_self
    simp only [List.length_cons, Nat.succ_mul] at hp
    obtain ⟨hs, hl⟩ := ih (c := c + u) (fun _ h => hg _ (List.mem_cons_of_mem _ h)) (by
      rw [Nat.succ_mul]; omega)
    simp only [rows, List.pairwise_cons, List.forall_mem_cons, hs, and_true]
    exact ⟨⟨⟨by omega, fun z hz => by have := hl z hz; omega⟩,
      fun z hz => by have := hl z hz; omega⟩, le_rfl, by omega, fun z hz => by
        have := hl z hz; omega⟩

private lemma last_pair : Optimal p a b [p, p] ↔ a + p ≤ b := by
  constructor
  · rintro ⟨l, hl, _, hf⟩
    have hlen := hl.length_eq
    obtain _ | ⟨x, _ | ⟨y, l⟩⟩ := l <;> simp at hlen
    have hx : x = p := by simpa using hl.mem_iff.mp List.mem_cons_self
    subst x
    exact hf.1 (by simp)
  · intro h
    exact ⟨_, List.Perm.refl _, le_rfl, by simp [Fits, h]⟩

-- The deficit a + p - b changes by ±x. Both choices stay in range while there are input
-- weights left. At the compensating row the deficit must be exactly u.
private lemma balance (hs : xs.sum ≤ u) (hp : c + (xs.length + 3) * u ≤ p)
    (h₁ : b + xs.sum ≤ a + p) (h₂ : a + p + xs.sum ≤ b + 2 * u) :
    Optimal p a b (rows p u c xs) ↔
      ∃ s : List ℕ, s.Sublist xs ∧ a + p + 2 * s.sum = b + u + xs.sum := by
  induction xs generalizing a b c with
  | nil =>
    simp only [List.length_nil, List.sum_nil, Nat.zero_add] at hp h₁ h₂
    rw [rows, optimal_pair (by simp [show c + u ≤ p by omega, show c ≤ p by omega])
      (by simp) (by simp)]
    simp [Step, last_pair]
    omega
  | cons x xs ih =>
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hp
    simp only [List.sum_cons] at hs h₁ h₂
    have hp' : c + u + (xs.length + 3) * u ≤ p := by rw [Nat.add_mul]; omega
    have hsort := rows_sorted (p := p) (c := c) (xs := x :: xs) (u := u)
      (fun z hz => by
        have := (List.singleton_sublist.mpr hz).sum_le_sum (fun _ _ => Nat.zero_le _)
        simp only [List.sum_cons] at this
        omega) (by simp only [List.length_cons, Nat.succ_mul]; omega)
    rw [rows] at hsort ⊢
    rw [optimal_pair hsort.1 (by rw [rows_length]; omega) (by
      have := rows_length p u (c + u) xs
      exact List.ne_nil_of_length_pos (by omega))]
    unfold Step
    rw [ih (by omega) hp' (by omega) (by omega), ih (by omega) hp' (by omega) (by omega)]
    constructor
    · rintro (⟨_, _, s, h, he⟩ | ⟨_, _, s, h, he⟩)
      · exact ⟨s, h.cons x, by rw [List.sum_cons]; omega⟩
      · exact ⟨x :: s, h.cons_cons x, by simp only [List.sum_cons]; omega⟩
    · rintro ⟨s, h, he⟩
      rw [List.sum_cons] at he
      rcases List.sublist_cons_iff.mp h with h' | ⟨r, rfl, h'⟩
      · exact Or.inl ⟨by omega, by omega, s, h', by omega⟩
      · rw [List.sum_cons] at he
        exact Or.inr ⟨by omega, by omega, r, h', by omega⟩

private lemma start (hs : (1 :: xs).Pairwise (· ≤ ·)) (he : xs.length % 2 = 0) :
    Optimal p 0 1 (1 :: xs) ↔ Optimal p 1 (1 + p) xs := by
  constructor
  · rintro ⟨_ | ⟨y, ys⟩, h, hc, hf⟩
    · simp at h
    have e := (first_setup hs h hc).resolve_right (by simp [he])
    subst y
    exact ⟨ys, h.cons_inv, (price_cons_iff h.cons_inv).mp hc, hf.2⟩
  · rintro ⟨ys, h, hc, hf⟩
    exact ⟨_, h.cons 1, (price_cons_iff h).mpr hc, fun _ => le_rfl, hf⟩

private def padding (xs : List ℕ) := xs.sum + 1

private def processing (xs : List ℕ) := 2 + (xs.length + 4) * padding xs

private def setups (xs : List ℕ) := 1 :: rows (processing xs) (padding xs) 2 (padding xs :: xs)

private def gadget (xs : List ℕ) : SingleServerTwoMachinesEqualProcessingTotalCompletionInstance :=
  (processing xs, setups xs, cost (processing xs) 0 1 (setups xs))

-- At the initial clock difference p the first gap can only decrease it. This makes room for
-- every signed partial sum before the compensating gap restores the initial difference.
private lemma gadget_correct (xs : List ℕ) :
    WellFormed (gadget xs) ∧ SingleServerTwoMachinesEqualProcessingTotalCompletionFeasible
      (gadget xs) ↔ PartitionFeasible xs := by
  let u := padding xs
  let p := processing xs
  have hu : xs.sum < u := Nat.lt_succ_self _
  have hp : p = 2 + (xs.length + 4) * u := rfl
  rw [Nat.add_mul] at hp
  have hg : ∀ z ∈ u :: xs, z ≤ u := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact le_rfl
    · have := (List.singleton_sublist.mpr hz).sum_le_sum (fun _ _ => Nat.zero_le _)
      simpa using this.trans hu.le
  obtain ⟨hs, hl⟩ := rows_sorted (c := 2) (p := p) hg (by
    simp only [List.length_cons, Nat.succ_mul]; omega)
  have hsort : (1 :: rows p u 2 (u :: xs)).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨fun z hz => le_trans (by decide : 1 ≤ 2) (hl z hz), hs⟩
  have hpos : ∀ z ∈ 1 :: rows p u 2 (u :: xs), 0 < z := by
    simp only [List.forall_mem_cons]
    exact ⟨by decide, fun z hz => by have := hl z hz; omega⟩
  have hw : WellFormed (gadget xs) := show 0 < p by omega
  rw [and_iff_right hw]
  change SingleServerTwoMachinesEqualProcessingTotalCompletionFeasible
    (p, 1 :: rows p u 2 (u :: xs), cost p 0 1 (1 :: rows p u 2 (u :: xs))) ↔ _
  rw [feasible_iff p hsort hpos, start hsort (by rw [rows_length]; omega)]
  rw [rows] at hs ⊢
  rw [optimal_pair hs (by rw [rows_length]; omega) (List.ne_nil_of_length_pos (by
    rw [rows_length]; omega))]
  unfold Step
  rw [or_iff_right (by rintro ⟨_, h, _⟩; omega), and_iff_right (by omega),
    and_iff_right (by omega), balance hu.le (by rw [Nat.add_mul]; omega) (by omega) (by omega)]
  unfold PartitionFeasible
  exact exists_congr fun s => and_congr_right fun _ => by omega

/-! ### Writing the instance in polynomial time -/

private lemma rows_eq (p u i : ℕ) (xs : List ℕ) :
    rows p u (2 + i * u) xs = ((xs ++ [u]).zipIdx i).flatMap
      (fun q => [2 + q.2 * u, 2 + q.2 * u + q.1]) ++ [p, p] := by
  induction xs generalizing i with
  | nil => simp [rows]
  | cons x xs ih =>
    simp only [rows, List.cons_append, List.zipIdx_cons, List.flatMap_cons, List.nil_append]
    rw [show 2 + i * u + u = 2 + (i + 1) * u by ring, ih]

private lemma price_eq (p i : ℕ) (xs : List ℕ) :
    price p xs = ((xs.zipIdx i).map fun q =>
      ((i + xs.length - q.2 - 1) / 2 + 1) * (q.1 + p)).sum := by
  induction xs generalizing i with
  | nil => simp [price]
  | cons x xs ih =>
    simp only [price, List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
    rw [ih (i + 1), show i + (xs.length + 1) - i - 1 = xs.length by omega,
      show i + (xs.length + 1) = i + 1 + xs.length by omega]

-- The PARTITION membership reduction already outputs the sum as its first frame.
private lemma poly_sum : PolyRaw (fun xs : List ℕ => xs.sum) := by
  refine ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    FrameLoop.polyFirstFrame, fun xs => ?_⟩
  simp [Partition.reduceToSubsetSum, bitDecode_bitEncode, Cslib.Complexity.Karp.encodeSS]

private lemma poly_gadget : PolyRaw gadget := by
  have hu : PolyRaw padding := poly_sum.natAdd (PolyRaw.const 1)
  have hp : PolyRaw processing := (PolyRaw.const 2).natAdd
    ((PolyRaw.length.natAdd (PolyRaw.const 4)).natMul hu)
  have hs : PolyRaw setups := by
    have hg := (hu.cons PolyRaw.id).append hu.singleton
    have hb : PolyRaw (fun q : List ℕ × ℕ × ℕ => 2 + q.2.2 * padding q.1) :=
      (PolyRaw.const 2).natAdd (PolyRaw.snd_snd.natMul (PolyRaw.fst.comp hu))
    have h := PolyRaw.listFlatMapIdx (f := fun xs q =>
      [2 + q.2 * padding xs, 2 + q.2 * padding xs + q.1]) hg
      (hb.cons (hb.natAdd PolyRaw.snd_fst).singleton)
    refine ((PolyRaw.const 1).cons (h.append (hp.cons hp.singleton))).congr fun xs => ?_
    simpa [setups] using congrArg (1 :: ·) (rows_eq (processing xs) (padding xs) 0
      (padding xs :: xs)).symm
  have hn := hs.comp PolyRaw.length
  have hw : PolyRaw (fun q : List ℕ × ℕ × ℕ =>
      ((setups q.1).length - q.2.2 - 1) / 2 + 1) :=
    ((((PolyRaw.fst.comp hn).natSub PolyRaw.snd_snd).natSub (PolyRaw.const 1)).natDiv
      (PolyRaw.const 2)).natAdd (PolyRaw.const 1)
  have hprice : PolyRaw (fun xs => price (processing xs) (setups xs)) := by
    have h := PolyRaw.listMapIdx (f := fun xs q =>
      (((setups xs).length - q.2 - 1) / 2 + 1) * (q.1 + processing xs)) hs
      (hw.natMul (PolyRaw.snd_fst.natAdd (PolyRaw.fst.comp hp)))
    exact (h.comp poly_sum).congr fun xs => by simpa using (price_eq (processing xs) 0
      (setups xs)).symm
  refine hp.pair (hs.pair ((hprice.natAdd (hn.natDiv (PolyRaw.const 2))).congr ?_))
  intro xs
  simp [cost]

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := List ℕ) x).elim (0, [], 0) gadget)

private lemma poly_reduce : IsPolyTime reduce :=
  (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
    (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat) poly_gadget (0, [], 0)).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal processing times, total
completion time (`P2;S1|p_i=p|ΣC_i`).** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Brucker, Dhaenens-Flipo, Knust, Kravchenko and Werner
(2002), as recorded in the Brucker-Knust classification. -/
public theorem satDec_polyManyOneRed_singleServerTwoMachinesEqualProcessingTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec singleServerTwoMachinesEqualProcessingTotalCompletionDec := by
  apply Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
  refine ⟨reduce, poly_reduce, fun x => ?_⟩
  unfold reduce partitionDec singleServerTwoMachinesEqualProcessingTotalCompletionDec
  cases hx : bitDecode (α := List ℕ) x with
  | none => simp [bitDecode_bitEncode, WellFormed]
  | some xs => simp [bitDecode_bitEncode, gadget_correct]

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion
