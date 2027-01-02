/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TwoMachineChainTardiness.EqualChains
public import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin

/-!
# Capacity of prefixes

With just one stage requiring both machines, all starts are distinct. Counting starts
below a given time gives a bound even for schedules containing idle periods.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

open Finset

open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopPrecedenceSchedule)

namespace Shop

variable (d : Shop)

/-- Start times indexed by vertex and zero-based position. Positions outside a chain
are ignored. -/
abbrev Starts := Fin d.n → ℕ → ℕ

/-- Distinct jobs have distinct starts, increasing along each chain. -/
structure Valid (s : d.Starts) : Prop where
  unique : ∀ {v w : Fin d.n} {i j : ℕ}, i < d.len → j < d.len →
    s v i = s w j → v = w ∧ i = j
  increasing : ∀ (v : Fin d.n) {i j : ℕ}, i < j → j < d.len → s v i < s v j

/-- Sum of tardiness on a single chain, counting every job. -/
def cost (s : d.Starts) (v : Fin d.n) :=
  ∑ j ∈ range d.len, (s v j + 1 - d.date v j)

private abbrev Index := Fin d.instanceOf.2.2.1.length

private def job : Fin d.n × Fin d.len ≃ d.Index :=
  finProdFinEquiv.trans (finCongr d.job_count.symm)

private theorem coords (v : Fin d.n) (i : Fin d.len) :
    (d.job (v, i)).val / d.len = v ∧ (d.job (v, i)).val % d.len = i :=
  (Nat.div_mod_unique d.len_pos).mpr ⟨rfl, i.isLt⟩

private theorem job_date (v : Fin d.n) (i : Fin d.len) :
    dueDate d.instanceOf (d.job (v, i)) = d.date v i := by
  have h := d.coords v i
  generalize d.job (v, i) = a at *
  unfold dueDate
  rw [List.get_eq_getElem]
  simp only [instanceOf, List.getElem_map, List.getElem_range]
  rw [h.1, h.2]

private theorem arc (v w : Fin d.n) (i j : Fin d.len) :
    ((d.job (v, i)).val, (d.job (w, j)).val) ∈ d.arcs ↔ v = w ∧ i.val + 1 = j.val := by
  rw [mem_arcs, (d.coords v i).2]
  constructor
  · rintro ⟨_, h, e⟩
    have he : d.job (v, ⟨i.val + 1, h⟩) = d.job (w, j) := by
      apply Fin.ext
      change i.val + 1 + d.len * v.val = _
      rw [Nat.add_right_comm]
      exact e
    obtain ⟨hv, hi⟩ := Prod.mk.inj (d.job.injective he)
    exact ⟨hv, congrArg Fin.val hi⟩
  · rintro ⟨rfl, h⟩
    refine ⟨(d.job (v, i)).isLt.trans_eq d.job_count, h.trans_lt j.isLt, ?_⟩
    change i.val + d.len * v.val + 1 = j.val + d.len * v.val
    rw [Nat.add_right_comm, h]

private theorem schedule_iff (σ : d.Index → Fin 1 → ℕ) (s : d.Starts)
    (hs : ∀ v i, σ (d.job (v, i)) 0 = s v i) :
    IsMPTOpenShopPrecedenceSchedule [[0, 1]] d.arcs σ ↔ d.Valid s := by
  simp only [IsMPTOpenShopPrecedenceSchedule,
    MultiprocessorTaskOpenShopPrecedenceMakespan.IsMPTOpenShopSchedule,
    List.length_cons, List.length_nil]
  let _ : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  constructor
  · rintro ⟨⟨_, hdis⟩, hprec⟩
    constructor
    · intro v w i j hi hj he
      let a : Fin d.len := ⟨i, hi⟩
      let b : Fin d.len := ⟨j, hj⟩
      have eq : d.job (v, a) = d.job (w, b) := by
        by_contra hn
        have hd := hdis (d.job (v, a)) 0 (d.job (w, b)) 0 (by simp [hn]) ⟨0, by simp, by simp⟩
        refine disjoint_left.mp hd (show s v i ∈ _ from ?_) ?_
        · simp [hs, a]
        · simp [hs, b, he]
      exact ⟨(Prod.mk.inj (d.job.injective eq)).1,
        congrArg Fin.val (Prod.mk.inj (d.job.injective eq)).2⟩
    · intro v i j hij hj
      have succ (p : ℕ) (hp : p + 1 < d.len) : s v p < s v (p + 1) := by
        have h := hprec _ _ ((d.arc v v ⟨p, by omega⟩ ⟨p + 1, hp⟩).mpr ⟨rfl, rfl⟩) 0
        simpa [completionTime, hs, Nat.succ_le_iff] using h
      induction j, hij using Nat.le_induction with
      | base => exact succ i hj
      | succ j _ ih => exact (ih (by omega)).trans (succ j hj)
  · intro h
    refine ⟨⟨fun _ i j hij => (hij (Subsingleton.elim ..)).elim, ?_⟩, ?_⟩
    · intro a t b u hn _
      obtain ⟨⟨v, i⟩, rfl⟩ := d.job.surjective a
      obtain ⟨⟨w, j⟩, rfl⟩ := d.job.surjective b
      have ht : t = 0 := Subsingleton.elim ..
      have hu : u = 0 := Subsingleton.elim ..
      subst t u
      rw [hs, hs]
      refine disjoint_left.mpr fun x hx hy => ?_
      rw [mem_Ico] at hx hy
      obtain ⟨rfl, he⟩ := h.unique i.isLt j.isLt (show s v i = s w j by omega)
      exact hn (by rw [Fin.ext he])
    · intro a b hab t
      obtain ⟨⟨v, i⟩, rfl⟩ := d.job.surjective a
      obtain ⟨⟨w, j⟩, rfl⟩ := d.job.surjective b
      obtain ⟨rfl, hstep⟩ := (d.arc v w i j).mp hab
      rw [show t = 0 from Subsingleton.elim ..]
      simpa [completionTime, hs, Nat.succ_le_iff] using h.increasing v (Nat.le_of_eq hstep) j.isLt

/-- Feasibility of the encoded shop is equivalent to an injective chain ordering
whose sum of chain costs meets the budget. -/
theorem feasible_iff :
    MultiprocessorTaskOpenShopChainsTardinessFeasible d.instanceOf ↔
      ∃ s : d.Starts, d.Valid s ∧ ∑ v, d.cost s v ≤ d.budget := by
  have eq (σ : d.Index → Fin 1 → ℕ) (s : d.Starts)
      (hs : ∀ v i, σ (d.job (v, i)) 0 = s v i) :
      ∑ j, (completionTime (fun _ _ => 1) σ j - dueDate d.instanceOf j) =
        ∑ v, d.cost s v := by
    rw [← Equiv.sum_comp d.job, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    simpa [completionTime, hs, job_date, cost] using
      Fin.sum_univ_eq_sum_range (fun j => s v j + 1 - d.date v j) d.len
  constructor
  · rintro ⟨σ, h, hb⟩
    change d.Index → Fin 1 → ℕ at σ
    let s : d.Starts := fun v j => if hj : j < d.len then σ (d.job (v, ⟨j, hj⟩)) 0 else 0
    have hs : ∀ v i, σ (d.job (v, i)) 0 = s v i := fun v i => by simp [s]
    exact ⟨s, (d.schedule_iff σ s hs).mp h, (eq σ s hs).symm.trans_le hb⟩
  · rintro ⟨s, h, hb⟩
    let σ : d.Index → Fin 1 → ℕ := fun i _ => s (d.job.symm i).1 (d.job.symm i).2
    have hs : ∀ v i, σ (d.job (v, i)) 0 = s v i := fun v i => by simp [σ]
    exact ⟨σ, (d.schedule_iff σ s hs).mpr h, (eq σ s hs).trans_le hb⟩

variable {d} {s : d.Starts}

/-- In a valid schedule, prefixes of chains in `S` of lengths at most the chain length
and completed by time `T` contain at most `T` jobs in total. -/
theorem Valid.capacity (h : d.Valid s) (S : Finset (Fin d.n)) (q : Fin d.n → ℕ) (T : ℕ)
    (hq : ∀ v ∈ S, q v ≤ d.len)
    (ht : ∀ v ∈ S, ∀ j < q v, s v j < T) : ∑ v ∈ S, q v ≤ T := by
  let A := S.sigma fun v => range (q v)
  have hc : A.card ≤ (range T).card := by
    apply card_le_card_of_injOn (fun a => s a.1 a.2)
    · rintro ⟨v, i⟩ ha
      obtain ⟨hv, hi⟩ := mem_sigma.mp ha
      exact mem_range.mpr (ht v hv i (mem_range.mp hi))
    · rintro ⟨v, i⟩ ha ⟨w, j⟩ hb he
      obtain ⟨hv, hi⟩ := mem_sigma.mp ha
      obtain ⟨hw, hj⟩ := mem_sigma.mp hb
      obtain ⟨rfl, rfl⟩ := h.unique ((mem_range.mp hi).trans_le (hq v hv))
        ((mem_range.mp hj).trans_le (hq w hw)) he
      rfl
  simpa [A, card_sigma] using hc

end Shop

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness
