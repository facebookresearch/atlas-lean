/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimesDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to SEQUENCING WITH DEADLINES AND SET-UP TIMES with equal set-up times

The restriction of SEQUENCING WITH DEADLINES AND SET-UP TIMES to instances in which all set-up
times `l(c)`, `c ∈ C`, are equal. Binary encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module proves the polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from
SAT (`Cslib.CookLevin.satDec`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimes

open Finset
open SequencingWithDeadlinesAndSetUpTimes (setUpTime)

/-! ### Schedules with a set-up time of two -/

-- The time needed between consecutive tasks of compilers `a` and `b`.
private def gap (a b : ℕ) : ℕ := if a = b then 0 else 2

-- A schedule of the tasks `T x = (length, deadline, compiler)`, with a set-up between any two
-- tasks of different compilers.
private def Schedulable {κ : Type*} (T : κ → ℕ × ℕ × ℕ) : Prop :=
  ∃ σ : κ → ℕ, Function.Injective σ ∧
    (∀ x y, σ x < σ y → σ x + (T x).1 + gap (T x).2.2 (T y).2.2 ≤ σ y) ∧
    ∀ x, σ x + (T x).1 ≤ (T x).2.1

-- When all set-up times are two, the constraint on consecutive tasks extends to all pairs of tasks.
private theorem feasible_iff {n : ℕ} {ts : List (ℕ × ℕ × ℕ)} (hk : ∀ x ∈ ts, x.2.2 < n) :
    SequencingWithDeadlinesAndEqualSetUpTimesFeasible (List.replicate n 2, ts) ↔
      Schedulable ts.get := by
  have hs (t : Fin ts.length) : setUpTime (List.replicate n 2, ts) (ts.get t).2.2 = 2 := by
    have := hk _ (ts.get_mem t)
    simp_all [setUpTime]
  constructor
  · rintro ⟨σ, hσ, hd, hc⟩
    refine ⟨σ, hσ.1, fun x y => ?_, hd⟩
    -- Between two tasks of different compilers there is a set-up, before or after any third task
    -- that runs between them.
    induction h : σ y - σ x using Nat.strong_induction_on generalizing x y with
    | _ d ih =>
      intro hlt
      have hxy : σ x + (ts.get x).1 ≤ σ y := hσ.2 y x hlt
      unfold gap at ih ⊢
      split_ifs with he
      · exact hxy
      by_cases hb : ∃ z, σ x < σ z ∧ σ z < σ y
      · obtain ⟨z, h₁, h₂⟩ := hb
        have hxz := ih _ (by omega) x z rfl h₁
        have hzy := ih _ (by omega) z y rfl h₂
        split_ifs at hxz hzy <;> omega
      · have : σ x + (ts.get x).1 + setUpTime (List.replicate n 2, ts) (ts.get y).2.2 ≤ σ y :=
          hc x y hlt (fun z hz => hb ⟨z, hz⟩) he
        rwa [hs] at this
  · rintro ⟨σ, hi, hg, hd⟩
    refine ⟨σ, ⟨hi, fun x y h => (Nat.le_add_right _ _).trans (hg y x h)⟩, hd,
      fun x y h _ hne => ?_⟩
    have hxy : σ x + (ts.get x).1 + gap (ts.get x).2.2 (ts.get y).2.2 ≤ σ y := hg x y h
    rwa [gap, ite_eq_right (show (ts.get x).2.2 ≠ (ts.get y).2.2 from hne), ← hs y] at hxy

private theorem Schedulable.comp {κ κ' : Type*} {T : κ' → ℕ × ℕ × ℕ} (h : Schedulable T)
    (φ : κ → κ') (hφ : Function.Injective φ) : Schedulable (T ∘ φ) := by
  obtain ⟨σ, hi, hg, hd⟩ := h
  exact ⟨σ ∘ φ, hi.comp hφ, fun x y => hg _ _, fun x => hd _⟩

private theorem schedulable_map_iff {κ : Type*} (T : κ → ℕ × ℕ × ℕ) (L : List κ) (hL : L.Nodup)
    (hc : ∀ x, x ∈ L) : Schedulable (L.map T).get ↔ Schedulable T := by
  classical
  let e := (finCongr (List.length_map T)).trans (hL.getEquivOfForallMemList L hc)
  have he : (L.map T).get = T ∘ e := by
    funext t
    simp [e]
  rw [he]
  refine ⟨fun h => ?_, fun h => h.comp e e.injective⟩
  simpa [Function.comp_def] using h.comp e.symm e.symm.injective

-- The tasks in `P`, if all start at time `a` or later, take their total length and a set-up for
-- each of their compilers but one.
private theorem load_le {κ : Type*} {T : κ → ℕ × ℕ × ℕ} {σ : κ → ℕ} (hi : Function.Injective σ)
    (hg : ∀ x y, σ x < σ y → σ x + (T x).1 + gap (T x).2.2 (T y).2.2 ≤ σ y) (a : ℕ)
    (P : Finset κ) (hP : P.Nonempty) (ha : ∀ x ∈ P, a ≤ σ x) :
    ∃ u ∈ P, a + ∑ x ∈ P, (T x).1 + 2 * #(P.image fun x => (T x).2.2) ≤ σ u + (T u).1 + 2 := by
  classical
  induction P using Finset.induction_on_max_value σ with
  | empty => simp at hP
  | insert z P hz hmax ih =>
    refine ⟨z, mem_insert_self _ _, ?_⟩
    rw [sum_insert hz, image_insert]
    rcases P.eq_empty_or_nonempty with rfl | hP
    · have := ha z (mem_insert_self _ _)
      simp
      omega
    obtain ⟨u, hu, hb⟩ := ih hP fun x hx => ha x (mem_insert_of_mem hx)
    have huz := hg u z (lt_of_le_of_ne (hmax u hu) (hi.ne (ne_of_mem_of_not_mem hu hz)))
    by_cases hk : (T z).2.2 ∈ P.image fun x => (T x).2.2
    · rw [insert_eq_of_mem hk]
      omega
    · have hne : (T u).2.2 ≠ (T z).2.2 := fun h => hk (h ▸ mem_image_of_mem _ hu)
      rw [gap, ite_eq_right hne] at huz
      rw [card_insert_of_notMem hk]
      omega

/-! ### The instance for `m` numbers of sum `s` -/

section Instance

variable (m s : ℕ)

-- The length of the middle job and of the late job of a number `a`.
private def weight (a : ℕ) : ℕ := 2 * (s + m + 1 + a)

-- Half the total length of the middle jobs, which is also half that of the late jobs.
private def half : ℕ := m * (s + m + 1) + s

private def due₁ : ℕ := 1 + s + 2 * m + half m s

private def due₂ : ℕ := due₁ m s + 2 * half m s + m

private def due₃ : ℕ := 2 * due₂ m s + half m s + m

end Instance

-- Compiler `0` has the separator and a unit job. Compiler `i + 1` has an early, a middle and a
-- late job for the number `v i`.
private abbrev Job (m : ℕ) := Bool ⊕ Fin m ⊕ Fin m ⊕ Fin m

private def job {m : ℕ} (v : Fin m → ℕ) (s : ℕ) : Job m → ℕ × ℕ × ℕ
  | .inl true => (due₂ m s, 2 * due₂ m s, 0)
  | .inl false => (1, due₁ m s, 0)
  | .inr (.inl i) => (v i, due₁ m s, i + 1)
  | .inr (.inr (.inl i)) => (weight m s (v i), due₂ m s, i + 1)
  | .inr (.inr (.inr i)) => (weight m s (v i), due₃ m s, i + 1)

/-! ### From a schedule to a partition -/

private theorem sum_weight {m : ℕ} (s : ℕ) (v : Fin m → ℕ) (S : Finset (Fin m)) :
    ∑ i ∈ S, weight m s (v i) = 2 * ((s + m + 1) * #S + ∑ i ∈ S, v i) := by
  simp only [weight, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul]
  ring

-- Let `F` and `G₁` be the numbers whose middle and late jobs end by the first deadline, and `G`
-- those whose late jobs run before the separator. The loads up to the first deadline, up to the
-- separator and after it leave no slack: `G` is the complement of `F`.
private theorem halves_of_loads {m s : ℕ} {v : Fin m → ℕ} (hs : ∑ i, v i = s)
    {F G₁ G : Finset (Fin m)}
    (h₁ : ∑ i ∈ F, weight m s (v i) + ∑ i ∈ G₁, weight m s (v i) ≤ half m s)
    (h₂ : ∑ i ∈ G, weight m s (v i) + 2 * #(Fᶜ ∪ G \ G₁) ≤ half m s + m)
    (h₃ : #(Fᶜ ∪ G \ G₁) + #Gᶜ ≤ m) : 2 * #F = m ∧ 2 * ∑ i ∈ F, v i = s := by
  simp only [sum_weight, half] at h₁ h₂
  have hF := card_add_card_compl F
  have hG := card_add_card_compl G
  rw [Fintype.card_fin] at hF hG
  have hK := card_le_card (subset_union_left : Fᶜ ⊆ Fᶜ ∪ G \ G₁)
  have h₄ : 2 * (#F + #G₁) ≤ m := by
    by_contra! h
    have : (s + m + 1) * (m + 1) ≤ (s + m + 1) * (2 * (#F + #G₁)) := Nat.mul_le_mul_left _ h
    linarith [Nat.zero_le (∑ i ∈ F, v i), Nat.zero_le (∑ i ∈ G₁, v i)]
  have h₅ : 2 * #G ≤ m := by
    by_contra! h
    have : (s + m + 1) * (m + 1) ≤ (s + m + 1) * (2 * #G) := Nat.mul_le_mul_left _ h
    linarith [Nat.zero_le (∑ i ∈ G, v i)]
  have hF' : 2 * #F = m := by omega
  have hG' : 2 * #G = m := by omega
  have hG₁ : G₁ = ∅ := card_eq_zero.mp (by omega)
  have hGF : G = Fᶜ := by
    refine eq_of_subset_of_card_le ?_ (by omega)
    rw [eq_of_subset_of_card_le (subset_union_left : Fᶜ ⊆ Fᶜ ∪ G \ G₁) (by omega), hG₁, sdiff_empty]
    exact subset_union_right
  have hv := sum_add_sum_compl F v
  rw [hs, ← hGF] at hv
  refine ⟨hF', ?_⟩
  have e₁ : (s + m + 1) * (2 * #F) = (s + m + 1) * m := by rw [hF']
  have e₂ : (s + m + 1) * (2 * #G) = (s + m + 1) * m := by rw [hG']
  have e₃ : 2 * #(Fᶜ ∪ G \ G₁) = m := by omega
  simp only [hG₁, card_empty, sum_empty, mul_zero, add_zero] at h₁
  linarith

-- `load_le` for at most one job of compiler `0`, the early jobs of `E`, the middle jobs of `M` and
-- the late jobs of `N`.
private theorem load_jobs {m s : ℕ} {v : Fin m → ℕ} {σ : Job m → ℕ} (hi : Function.Injective σ)
    (hg : ∀ x y, σ x < σ y → σ x + (job v s x).1 + gap (job v s x).2.2 (job v s y).2.2 ≤ σ y)
    (a : ℕ) {A : Finset Bool} (hA : #A ≤ 1) (E M N : Finset (Fin m))
    (hP : (disjSum A (disjSum E (disjSum M N))).Nonempty)
    (ha : ∀ x ∈ disjSum A (disjSum E (disjSum M N)), a ≤ σ x) :
    ∃ u ∈ disjSum A (disjSum E (disjSum M N)),
      a + (∑ b ∈ A, (job v s (.inl b)).1 + (∑ i ∈ E, v i +
        (∑ i ∈ M, weight m s (v i) + ∑ i ∈ N, weight m s (v i)))) + 2 * (#A + #(E ∪ M ∪ N)) ≤
        σ u + (job v s u).1 + 2 := by
  obtain ⟨u, hu, h⟩ := load_le hi hg a _ hP ha
  refine ⟨u, hu, le_trans ?_ h⟩
  simp only [sum_disjSum, job, ← card_disjSum]
  refine Nat.add_le_add_left (Nat.mul_le_mul_left 2 (card_le_card_of_injOn
    (Sum.elim (fun _ => 0) fun i => i.val + 1) ?_ ?_)) _
  · rintro (b | i) h
    · exact mem_image.mpr ⟨.inl b, by simpa using h, by cases b <;> rfl⟩
    · rcases (by simpa using h : i ∈ E ∨ i ∈ M ∨ i ∈ N) with h | h | h
      exacts [mem_image.mpr ⟨.inr (.inl i), by simpa using h, rfl⟩,
        mem_image.mpr ⟨.inr (.inr (.inl i)), by simpa using h, rfl⟩,
        mem_image.mpr ⟨.inr (.inr (.inr i)), by simpa using h, rfl⟩]
  · rintro (b | i) hb (c | j) hc h
    exacts [congrArg _ (card_le_one.mp hA _ (by simpa using hb) _ (by simpa using hc)),
      absurd h (Nat.succ_ne_zero _).symm, absurd h (Nat.succ_ne_zero _),
      congrArg _ (Fin.ext (Nat.succ.inj h))]

private theorem halves_of_schedulable {m : ℕ} {v : Fin m → ℕ} (hv : ∀ i, 0 < v i)
    (h : Schedulable (job v (∑ i, v i))) :
    ∃ F : Finset (Fin m), 2 * #F = m ∧ 2 * ∑ i ∈ F, v i = ∑ i, v i := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨∅, by simp⟩
  obtain ⟨σ, hi, hg, hd⟩ := h
  generalize hs : ∑ i, v i = s at hg hd ⊢
  let len (x : Job m) := (job v s x).1
  let sep : Job m := .inl true
  let mid (i : Fin m) : Job m := .inr (.inr (.inl i))
  let late (i : Fin m) : Job m := .inr (.inr (.inr i))
  have hlt : due₁ m s < due₂ m s := by unfold due₂; omega
  have hsep : σ sep + due₂ m s ≤ 2 * due₂ m s := hd sep
  -- A job that ends by the second deadline runs before the separator.
  have hbefore (x : Job m) (hx : x ≠ sep) (hp : 0 < len x) (h : σ x + len x ≤ due₂ m s) :
      σ x + len x ≤ σ sep := by
    rcases lt_or_gt_of_ne (hi.ne hx) with h' | h'
    · exact (Nat.le_add_right _ _).trans (hg _ _ h')
    · have : σ sep + due₂ m s + _ ≤ σ x := hg _ _ h'
      omega
  let F := univ.filter fun i => σ (mid i) + len (mid i) ≤ due₁ m s
  let G₁ := univ.filter fun i => σ (late i) + len (late i) ≤ due₁ m s
  let G := univ.filter fun i => σ (late i) < σ sep
  have hmid (i : Fin m) : σ (mid i) + len (mid i) ≤ σ sep :=
    hbefore _ (by simp [mid, sep]) (by simp [len, mid, job, weight]) (hd (mid i))
  have hG : G₁ ⊆ G := fun i hi => by
    have h := hbefore (late i) (by simp [late, sep]) (by simp [len, late, job, weight])
      ((mem_filter.mp hi).2.trans hlt.le)
    have : 0 < len (late i) := by simp [len, late, job, weight]
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  -- The first phase: the jobs that end by the first deadline.
  obtain ⟨u₁, hu₁, hb₁⟩ := load_jobs hi hg 0 (A := {false}) (by simp) univ F G₁
    ⟨.inl false, by simp⟩ fun _ _ => Nat.zero_le _
  replace hu₁ : σ u₁ + len u₁ ≤ due₁ m s := by
    rcases u₁ with (_ | _) | i | i | i
    · exact hd (.inl false)
    · simp at hu₁
    · exact hd (.inr (.inl i))
    all_goals simpa [F, G₁] using hu₁
  have hafter (x : Job m) (h : due₁ m s < σ x + len x) : σ u₁ + len u₁ ≤ σ x := by
    rcases lt_trichotomy (σ u₁) (σ x) with h' | h' | h'
    · exact (Nat.le_add_right _ _).trans (hg _ _ h')
    · exact absurd (hi h' ▸ hu₁) (not_le.mpr h)
    · have : σ x + len x + _ ≤ σ u₁ := hg _ _ h'
      omega
  -- The second phase: the other jobs up to the separator.
  have hP₂ : ∀ x ∈ disjSum {true} (disjSum ∅ (disjSum Fᶜ (G \ G₁))),
      due₁ m s < σ x + len x ∧ σ x + len x ≤ σ sep + due₂ m s := by
    rintro ((_ | _) | i | i | i) hx
    · simp at hx
    · exact ⟨hlt.trans_le (Nat.le_add_left _ _), le_rfl⟩
    · simp at hx
    · have h : ¬ σ (mid i) + len (mid i) ≤ due₁ m s := by simpa [F] using hx
      exact ⟨not_le.mp h, (hmid i).trans (Nat.le_add_right _ _)⟩
    · have h : σ (late i) < σ sep ∧ ¬ σ (late i) + len (late i) ≤ due₁ m s := by
        simpa [G, G₁] using hx
      have : σ (late i) + len (late i) + _ ≤ σ sep := hg _ _ h.1
      exact ⟨not_le.mp h.2, by change σ (late i) + len (late i) ≤ _; omega⟩
  obtain ⟨u₂, hu₂, hb₂⟩ := load_jobs hi hg (σ u₁ + len u₁) (A := {true}) (by simp) ∅ Fᶜ (G \ G₁)
    ⟨sep, by simp [sep]⟩ fun x hx => hafter x (hP₂ x hx).1
  replace hu₂ : σ u₂ + len u₂ ≤ σ sep + due₂ m s := (hP₂ u₂ hu₂).2
  -- The third phase: the jobs after the separator.
  have hb₃ : σ sep + due₂ m s + ∑ i ∈ Gᶜ, weight m s (v i) + 2 * #Gᶜ ≤ due₃ m s := by
    rcases Gᶜ.eq_empty_or_nonempty with h | ⟨j, hj⟩
    · simp [h, due₃]
      omega
    obtain ⟨u₃, hu₃, hb₃⟩ := load_jobs hi hg (σ sep + due₂ m s + 2) (A := ∅) (by simp) ∅ ∅ Gᶜ
      ⟨late j, by simpa [late] using hj⟩ (by
        rintro (b | i | i | i) hx <;> simp only [inl_mem_disjSum, inr_mem_disjSum,
          notMem_empty] at hx
        have h : ¬ σ (late i) < σ sep := by simpa [G] using hx
        exact hg sep (late i) (lt_of_le_of_ne (not_lt.mp h) (hi.ne (by simp [sep, late]))))
    have : σ u₃ + (job v s u₃).1 ≤ due₃ m s := by
      rcases u₃ with b | i | i | i <;> simp only [inl_mem_disjSum, inr_mem_disjSum,
        notMem_empty] at hu₃
      exact hd (late i)
    simp at hb₃
    omega
  have hw : ∑ i, weight m s (v i) = 2 * half m s := by
    rw [sum_weight, card_univ, Fintype.card_fin, hs, half]
    ring
  have hFw := sum_add_sum_compl F fun i => weight m s (v i)
  have hGw := sum_add_sum_compl G fun i => weight m s (v i)
  have hG₁w := sum_sdiff (f := fun i => weight m s (v i)) hG
  have h₁ : (job v s (.inl false)).1 = 1 := rfl
  have h₂ : (job v s (.inl true)).1 = due₂ m s := rfl
  have h₃ : #(univ ∪ F ∪ G₁) = m := by simp
  simp only [sum_singleton, card_singleton, hs, h₁, h₂, h₃, sum_empty, empty_union, len]
    at hb₁ hb₂ hu₁ hu₂
  refine ⟨F, halves_of_loads hs (G₁ := G₁) (G := G) ?_ ?_ ?_⟩ <;>
    simp only [due₃, due₂, due₁] at * <;> omega

/-! ### From a partition to a schedule -/

-- Start times of blocks of lengths `φ` that run back to back from time zero in order of rank `r`.
private theorem exists_starts {m : ℕ} (φ r : Fin m → ℕ) :
    ∃ p : Fin m → ℕ, (∀ i, p i + φ i ≤ ∑ j, φ j) ∧ ∀ i j, r i < r j → p i + φ i ≤ p j := by
  have h (i : Fin m) (S : Finset (Fin m)) (hi : i ∈ S) (hS : ∀ j, r j < r i → j ∈ S) :
      ∑ j with r j < r i, φ j + φ i ≤ ∑ j ∈ S, φ j := by
    rw [add_comm, ← sum_insert (by simp)]
    exact sum_le_sum_of_subset (insert_subset hi fun j hj => hS j (mem_filter.mp hj).2)
  exact ⟨fun i => ∑ j with r j < r i, φ j, fun i => h i _ (mem_univ _) fun _ _ => mem_univ _,
    fun i j hij => h i _ (by simpa using hij) fun k hk => by simpa using hk.trans hij⟩

private theorem schedulable_of_halves {m : ℕ} {v : Fin m → ℕ} (hv : ∀ i, 0 < v i)
    (F : Finset (Fin m)) (hF : 2 * #F = m) (hs : 2 * ∑ i ∈ F, v i = ∑ i, v i) :
    Schedulable (job v (∑ i, v i)) := by
  have hF' : 2 * #Fᶜ = m := by
    have := card_add_card_compl F
    rw [Fintype.card_fin] at this
    omega
  wlog hlast : ∀ i ∈ F, i.val + 1 ≠ m generalizing F
  · push Not at hlast
    obtain ⟨l, hl, hlm⟩ := hlast
    have hsum := sum_add_sum_compl F v
    refine this Fᶜ hF' (by omega) (by rwa [compl_compl]) fun i hi h => mem_compl.mp hi ?_
    rwa [show i = l from Fin.ext (by omega)]
  generalize hs' : ∑ i, v i = s at hs ⊢
  have hFw : ∑ i ∈ F, weight m s (v i) = half m s := by
    rw [sum_weight, half]
    linear_combination (s + m + 1) * hF + hs
  have hFw' : ∑ i ∈ Fᶜ, weight m s (v i) = half m s := by
    have h₁ := sum_add_sum_compl F fun i => weight m s (v i)
    have h₂ : ∑ i, weight m s (v i) = 2 * half m s := by
      rw [sum_weight, half, card_univ, Fintype.card_fin, hs']
      ring
    omega
  have hα : ∑ j, (v j + 2 + if j ∈ F then weight m s (v j) else 0) = s + 2 * m + half m s := by
    simp [sum_add_distrib, hs', hFw, mul_comm]
  have hρ : ∑ j, (if j ∈ F then 0 else 2 * weight m s (v j) + 2) = 2 * half m s + m := by
    rw [← sum_add_sum_compl F, sum_congr rfl fun j hj => ite_eq_left hj,
      sum_congr rfl fun j hj => ite_eq_right (mem_compl.mp hj)]
    simp [sum_add_distrib, ← mul_sum, hFw', mul_comm _ 2, hF']
  have hγ : ∑ j, (if j ∈ F then weight m s (v j) + 2 else 0) = half m s + m := by
    simp [sum_add_distrib, hFw, mul_comm _ 2, hF]
  obtain ⟨α, a₁, a₂⟩ := hα ▸ exists_starts _ (fun i => i.val)
  obtain ⟨ρ, r₁, r₂⟩ := hρ ▸ exists_starts _ (fun i => m - i.val)
  obtain ⟨γ, g₁, g₂⟩ := hγ ▸ exists_starts _ (fun i => i.val)
  let σ : Job m → ℕ
    | .inl true => due₂ m s
    | .inl false => 0
    | .inr (.inl i) => 3 + α i
    | .inr (.inr (.inl i)) => if i ∈ F then 3 + α i + v i else due₁ m s + ρ i
    | .inr (.inr (.inr i)) =>
      if i ∈ F then 2 * due₂ m s + 2 + γ i else due₁ m s + ρ i + weight m s (v i)
  have hw (i) : 0 < weight m s (v i) := by simp [weight]
  -- The last compiler is outside `F`: it ends the first phase and starts the second.
  have a₃ (i) (h : i.val + 1 ≠ m) :
      α i + (v i + 2 + if i ∈ F then weight m s (v i) else 0) + 2 ≤ s + 2 * m + half m s := by
    have h₁ := a₂ i ⟨m - 1, by omega⟩ (by simp; omega)
    have h₂ := a₁ ⟨m - 1, by omega⟩
    omega
  have r₃ (i) (h : i.val + 1 ≠ m) : 2 ≤ ρ i := by
    have h₁ := r₂ ⟨m - 1, by omega⟩ i (by simp; omega)
    rw [ite_eq_right fun h => hlast _ h (by simp; omega)] at h₁
    omega
  have hpos (x) : 0 < (job v s x).1 := by
    rcases x with (_ | _) | i | i | i <;> simp [job, weight, due₂, due₁, hv]
  have sep (x y : Job m) (hxy : x ≠ y) :
      σ x + (job v s x).1 + gap (job v s x).2.2 (job v s y).2.2 ≤ σ y ∨
        σ y + (job v s y).1 + gap (job v s x).2.2 (job v s y).2.2 ≤ σ x := by
    have one (i) := And.intro (a₁ i) (And.intro (r₁ i) (And.intro (a₃ i) (And.intro (r₃ i) (hw i))))
    have two (i j) := And.intro (a₂ i j) (And.intro (r₂ j i) (g₂ i j))
    rcases x with (_ | _) | i | i | i <;> rcases y with (_ | _) | j | j | j <;>
      simp only [σ, job, gap, due₂, due₁] <;>
      clear σ hs hs' hF hF' hFw hFw' hα hρ hγ hw a₁ a₂ a₃ r₁ r₂ r₃ g₁ g₂
    all_goals
      try have hi := one i
      try have hj := one j
      try have hij := two i j
      try have hji := two j i
      clear one two
      grind
  refine ⟨σ, fun x y h => ?_, fun x y h => ?_, fun x => ?_⟩
  · by_contra hxy
    have := sep x y hxy
    have := hpos x
    have := hpos y
    omega
  · have := hpos y
    exact (sep x y (by rintro rfl; exact lt_irrefl _ h)).resolve_right (by omega)
  · rcases x with (_ | _) | i | i | i <;> simp only [σ, job, due₃, due₂, due₁] <;>
      clear sep σ <;> grind

/-! ### The reduction from PARTITION into halves of equal cardinality -/

private def tasks (as : List ℕ) : List (ℕ × ℕ × ℕ) :=
  let m := as.length
  let s := as.sum
  (due₂ m s, 2 * due₂ m s, 0) :: (1, due₁ m s, 0) :: as.zipIdx.flatMap fun x =>
    [(x.1, due₁ m s, x.2 + 1), (weight m s x.1, due₂ m s, x.2 + 1),
      (weight m s x.1, due₃ m s, x.2 + 1)]

private def reduce (as : List ℕ) : SequencingWithDeadlinesAndEqualSetUpTimesInstance :=
  (List.replicate (as.length + 1) 2, tasks as)

private theorem halves_iff (as : List ℕ) :
    (∃ F : Finset (Fin as.length), 2 * #F = as.length ∧
      2 * ∑ i ∈ F, as.get i = ∑ i, as.get i) ↔
      EqualCardinalityPartition.EqualCardinalityPartitionFeasible as := by
  have hsum (l : List ℕ) : ∑ i, l.get i = l.sum := by rw [← List.sum_ofFn, List.ofFn_get]
  rw [hsum]
  constructor
  · rintro ⟨F, hF, hs⟩
    let l := (List.finRange as.length).filter (· ∈ F)
    have hn : l.Nodup := (List.nodup_finRange _).filter _
    have hl : l.toFinset = F := by ext; simp [l]
    refine ⟨l.map as.get, ?_, ?_, ?_⟩
    · have := (List.filter_sublist (l := List.finRange as.length) (p := (· ∈ F))).map as.get
      rwa [← List.ofFn_eq_map (f := as.get), List.ofFn_get] at this
    · rw [List.length_map, ← List.toFinset_card_of_nodup hn, hl, hF]
    · rw [← List.sum_toFinset _ hn, hl, mul_comm, hs]
  · rintro ⟨t, ht, hl, hs⟩
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp ht
    refine ⟨univ.map f.toEmbedding, by simpa using hl, ?_⟩
    rw [sum_map, ← hs, mul_comm, ← hsum]
    exact congrArg (· * 2) (sum_congr rfl fun i _ => (hf i).symm)

-- The jobs, in the order of `tasks`.
private def jobs (m : ℕ) : List (Job m) :=
  .inl true :: .inl false :: (List.finRange m).flatMap fun i =>
    [.inr (.inl i), .inr (.inr (.inl i)), .inr (.inr (.inr i))]

private theorem nodup_jobs (m : ℕ) : (jobs m).Nodup := by
  refine List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_flatMap.mpr
    ⟨fun i _ => by simp, (List.nodup_finRange m).imp fun hij => ?_⟩⟩⟩
  simp [Function.onFun, hij.symm]

private theorem mem_jobs {m : ℕ} (x : Job m) : x ∈ jobs m := by
  rcases x with (_ | _) | i | i | i <;> simp [jobs]

private theorem tasks_eq (as : List ℕ) :
    tasks as = (jobs as.length).map (job as.get as.sum) := by
  have hz : as.zipIdx = (List.finRange as.length).map fun i => (as.get i, i.val) :=
    List.ext_getElem (by simp) (by simp)
  simp only [tasks, jobs, List.map_cons, List.map_flatMap, List.map_nil, hz, List.flatMap_map, job]

private theorem reduce_correct (as : List ℕ) :
    WellFormed (reduce as) ∧ SequencingWithDeadlinesAndEqualSetUpTimesFeasible (reduce as) ↔
      EqualCardinalityPartition.WellFormed as ∧
        EqualCardinalityPartition.EqualCardinalityPartitionFeasible as := by
  have hmem (x) : x ∈ tasks as ↔ ∃ j, job as.get as.sum j = x := by
    simp [tasks_eq, mem_jobs]
  have hk : ∀ x ∈ tasks as, x.2.2 < as.length + 1 := by
    intro x hx
    obtain ⟨(_ | _) | i | i | i, rfl⟩ := (hmem x).mp hx <;> simp [job]
  have hwf : WellFormed (reduce as) ↔ EqualCardinalityPartition.WellFormed as := by
    constructor
    · intro h a ha
      obtain ⟨i, rfl⟩ := List.get_of_mem ha
      exact (h.1 _ ((hmem _).mpr ⟨.inr (.inl i), rfl⟩)).1
    · refine fun h => ⟨fun x hx => ?_, fun a ha b hb =>
        (List.eq_of_mem_replicate ha).trans (List.eq_of_mem_replicate hb).symm⟩
      refine ⟨?_, ?_, by simpa [reduce] using hk x hx⟩ <;>
        obtain ⟨(_ | _) | i | i | i, rfl⟩ := (hmem x).mp hx <;>
        first | exact h _ (as.get_mem i) | (simp only [job, weight, due₃, due₂, due₁]; omega)
  rw [hwf]
  refine and_congr_right fun h => ?_
  have hv (i) : 0 < as.get i := h _ (as.get_mem i)
  rw [reduce, feasible_iff hk, tasks_eq, schedulable_map_iff _ _ (nodup_jobs _) mem_jobs,
    ← halves_iff]
  have hsum : as.sum = ∑ i, as.get i := by rw [← List.sum_ofFn, List.ofFn_get]
  rw [hsum]
  exact ⟨halves_of_schedulable hv, fun ⟨F, hF, hs⟩ => schedulable_of_halves hv F hF hs⟩

open BitstringEncoding Cslib.Complexity.PolynomialEncoding in
private theorem poly_reduce : PolyRaw reduce := by
  have add {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun a => f a + g a := .comp (.pair hf hg) BinaryNatArith.natAdd_raw
  have mul {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun a => f a * g a := .comp (.pair hf hg) BinaryNatArith.natMul_raw
  have hs : PolyRaw fun as : List ℕ => as.sum :=
    ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp FrameLoop.polyFirstFrame,
      fun as => by simp [Partition.reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]⟩
  have hm : PolyRaw fun as : List ℕ => as.length := .length
  have hh : PolyRaw fun as : List ℕ => half as.length as.sum :=
    add (mul hm (add (add hs hm) (.const 1))) hs
  have h₁ : PolyRaw fun as : List ℕ => due₁ as.length as.sum :=
    add (add (add (.const 1) hs) (mul (.const 2) hm)) hh
  have h₂ : PolyRaw fun as : List ℕ => due₂ as.length as.sum := add (add h₁ (mul (.const 2) hh)) hm
  have h₃ : PolyRaw fun as : List ℕ => due₃ as.length as.sum := add (add (mul (.const 2) h₂) hh) hm
  have ha : PolyRaw fun p : List ℕ × ℕ × ℕ => p.2.1 := .comp .snd .fst
  have hi : PolyRaw fun p : List ℕ × ℕ × ℕ => p.2.2 + 1 := .comp (.comp .snd .snd) .succ
  have hw : PolyRaw fun p : List ℕ × ℕ × ℕ => weight p.1.length p.1.sum p.2.1 :=
    mul (.const 2) (add (add (add (.comp .fst hs) (.comp .fst hm)) (.const 1)) ha)
  have hset : PolyRaw fun as : List ℕ => List.replicate (as.length + 1) 2 :=
    (PolyRaw.listMap (h := fun as : List ℕ => 0 :: as) (f := fun _ _ => 2) (.cons (.const 0) .id)
      (.const 2)).congr fun as => by simp [List.replicate_succ]
  exact .pair hset (.cons (.pair h₂ (.pair (mul (.const 2) h₂) (.const 0)))
    (.cons (.pair (.const 1) (.pair h₁ (.const 0))) (.listFlatMapIdx .id
      (.cons (.pair ha (.pair (.comp .fst h₁) hi)) (.cons (.pair hw (.pair (.comp .fst h₂) hi))
        (.singleton (.pair hw (.pair (.comp .fst h₃) hi))))))))

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
  Cslib.Complexity.PolynomialEncoding.FrameLoop in
private theorem equalCardinalityPartitionDec_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed EqualCardinalityPartition.equalCardinalityPartitionDec
      sequencingWithDeadlinesAndEqualSetUpTimesDec := by
  classical
  let bad : SequencingWithDeadlinesAndEqualSetUpTimesInstance := ([], [(0, 0, 0)])
  have hbad : ¬ WellFormed bad := fun h => absurd (h.1 (0, 0, 0) (by simp [bad])).1 (by simp)
  refine ⟨fun x => bitEncode ((bitDecode (α := List ℕ) x).elim bad reduce),
    (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
      (polyDecodable_list polyDecodable_nat) poly_reduce bad).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp [EqualCardinalityPartition.equalCardinalityPartitionDec, hx,
      sequencingWithDeadlinesAndEqualSetUpTimesDec, hbad]
  | some as =>
    simp only [EqualCardinalityPartition.equalCardinalityPartitionDec, hx, Option.elim_some,
      sequencingWithDeadlinesAndEqualSetUpTimesDec, bitDecode_bitEncode, reduce_correct]

/-- **SAT reduces to SEQUENCING WITH DEADLINES AND SET-UP TIMES with equal set-up times.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS6]; Bruno and Downey (1978).
-/
public theorem satDec_polyManyOneRed_sequencingWithDeadlinesAndEqualSetUpTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec sequencingWithDeadlinesAndEqualSetUpTimesDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (EqualCardinalityPartition.equalCardinalityPartition_npComplete.2 _
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    equalCardinalityPartitionDec_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimes
