/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLatenessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLatenessSatDecPolyManyOneRedMultipurposeFlowShopOutTreeLateness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to `PMPM|outtree; pᵢ = 1|L_max`

A multi-purpose flow shop with a single stage is a set of parallel machines: every job has one
unit operation, which any machine of the stage may process. The reduction composes the one-stage
reduction `exists_satDec_reduction_oneStage` of the namespace
`MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLateness` with a polynomial-time
change of format. A one-stage instance with machines `0, …, m - 1` for some `m > 0`, due dates
`(dⱼ, 0)`, arcs `A` and lateness bound `(0, 0)` becomes the instance with machines `1, …, m`, one
single-operation unit job per due date that may use every machine, the same arcs `A`, due dates
`dⱼ` and bound `(0, 0)`. The arcs `A` form a strict order, so reachability along arcs is the
relation of `A` itself, and the out-forest condition carries over. A bit string that decodes to no
flow-shop instance goes to an instance without jobs, which is not well formed.

## Main results

In the namespace `MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness`:

* `satDec_polyManyOneRed_multipurposeParallelOutTreeMaxLateness`: SAT has a polynomial-time
  many-one reduction to `PMPM|outtree; pᵢ = 1|L_max`.

Source:
P. Brucker, M. R. Garey and D. S. Johnson, "Scheduling equal-length tasks under treelike
precedence constraints to minimize maximum lateness", Mathematics of Operations Research 2
(1977), 275-284, doi:10.1287/moor.2.3.275;
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (multi-purpose
machines) and Table 5.3 (`P|pᵢ = 1; outtree|L_max`, NP-hard in
the strong sense, Brucker et al.).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open MultiPurposeJobShopThreeJobs (Operation opLength eligible MPMWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeFlowShopOutTreeLateness (MultipurposeFlowShopOutTreeLatenessInstance
  MultipurposeFlowShopOutTreeLatenessFeasible multipurposeFlowShopOutTreeLatenessDec
  exists_satDec_reduction_oneStage)

/-! ### The change of format -/

-- The machines of all stages, renumbered from `1`.
private def machines (i : MultipurposeFlowShopOutTreeLatenessInstance) : List ℕ :=
  i.2.1.flatten.map (· + 1)

-- One unit job per due date, on every machine; the negative parts of the due dates are dropped.
private def toParallel (i : MultipurposeFlowShopOutTreeLatenessInstance) :
    MultipurposeParallelOutTreeMaxLatenessInstance :=
  ((i.1, i.2.2.1.map (fun _ => [(1, machines i)]), 0), i.2.2.2.1, i.2.2.1.map Prod.fst, (0, 0))

private theorem polyRaw_toParallel : PolyRaw toParallel := by
  have hs : PolyRaw fun i : MultipurposeFlowShopOutTreeLatenessInstance => i.2.2 :=
    PolyRaw.snd.comp PolyRaw.snd
  have hd : PolyRaw fun i : MultipurposeFlowShopOutTreeLatenessInstance => i.2.2.1 :=
    hs.comp PolyRaw.fst
  have hf : PolyRaw fun i : MultipurposeFlowShopOutTreeLatenessInstance => i.2.1.flatten :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.flatten
  have hm : PolyRaw machines :=
    hf.listMap (f := fun _ M => M + 1) (PolyRaw.snd.comp PolyRaw.succ)
  have hj := hd.listMap (f := fun i _ => [((1 : ℕ), machines i)])
    ((PolyRaw.const 1).pair (PolyRaw.fst.comp hm)).singleton
  have hdue := hd.listMap (f := fun _ d => d.1) (PolyRaw.snd.comp PolyRaw.fst)
  exact (PolyRaw.fst.pair (hj.pair (PolyRaw.const 0))).pair
    (((hs.comp PolyRaw.snd).comp PolyRaw.fst).pair (hdue.pair (PolyRaw.const (0, 0))))

-- An instance without jobs, the image of the undecodable strings.
private def noJobs : MultipurposeParallelOutTreeMaxLatenessInstance :=
  ((0, [], 0), [], [], (0, 0))

private theorem not_wellFormed_noJobs : ¬ WellFormed noJobs := fun h => h.2.1 rfl

private noncomputable def convert (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := MultipurposeFlowShopOutTreeLatenessInstance) x).elim noJobs
    toParallel)

private theorem isPolyTime_convert : ComplexityTheory.IsPolyTime convert := by
  have hn := polyCanonical_nat
  have hn' := polyDecodable_nat
  have hl := polyCanonical_list (polyCanonical_prod hn hn)
  have hl' := polyDecodable_list (polyDecodable_prod hn' hn')
  exact (PolyRaw.decodeElim
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list (polyCanonical_list hn))
      (polyCanonical_prod hl (polyCanonical_prod hl (polyCanonical_prod hn hn)))))
    (polyDecodable_prod hn' (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn'))
      (polyDecodable_prod hl' (polyDecodable_prod hl' (polyDecodable_prod hn' hn')))))
    polyRaw_toParallel noJobs).comp polyEncode

/-! ### The operations of the parallel-machine instance -/

section Operations

variable {i : MultipurposeFlowShopOutTreeLatenessInstance}

private theorem job_eq (j : Fin (toParallel i).1.2.1.length) :
    (toParallel i).1.2.1.get j = [(1, machines i)] := by
  obtain ⟨_, -, h⟩ := List.mem_map.mp (List.get_mem (toParallel i).1.2.1 j)
  exact h.symm

private theorem operation_eq (t : Operation (toParallel i).1) :
    ((toParallel i).1.2.1.get t.1).get t.2 = (1, machines i) := by
  have h : ∀ l : List (ℕ × List ℕ), l = [(1, machines i)] → ∀ k : Fin l.length,
      l.get k = (1, machines i) := by
    rintro _ rfl k
    exact List.mem_singleton.mp (List.get_mem _ k)
  exact h _ (job_eq t.1) t.2

private theorem opLength_eq (t : Operation (toParallel i).1) : opLength (toParallel i).1 t = 1 :=
  congrArg Prod.fst (operation_eq t)

private theorem eligible_eq (t : Operation (toParallel i).1) :
    eligible (toParallel i).1 t = machines i :=
  congrArg Prod.snd (operation_eq t)

private theorem position_eq (j : Fin (toParallel i).1.2.1.length)
    (k : Fin ((toParallel i).1.2.1.get j).length) : k.1 = 0 := by
  have h : ((toParallel i).1.2.1.get j).length = 1 := by rw [job_eq]; rfl
  have := k.isLt
  omega

private theorem operation_ext {t t' : Operation (toParallel i).1} (h : t.1.1 = t'.1.1) :
    t = t' := by
  obtain ⟨j, k⟩ := t
  obtain ⟨j', k'⟩ := t'
  obtain rfl : j = j' := Fin.ext h
  obtain rfl : k = k' := Fin.ext ((position_eq j k).trans (position_eq j k').symm)
  rfl

private def index (t : Operation (toParallel i).1) : Fin i.2.2.1.length :=
  t.1.cast (List.length_map _)

private def operation (j : Fin i.2.2.1.length) : Operation (toParallel i).1 :=
  ⟨j.cast (List.length_map _).symm, ⟨0, by rw [job_eq]; exact Nat.one_pos⟩⟩

end Operations

/-! ### Correctness on one-stage instances -/

variable {m : ℕ} {dates arcs : List (ℕ × ℕ)}

private theorem mem_machines {M : ℕ} :
    M ∈ machines (m, [List.range m], dates, arcs, 0, 0) ↔ ∃ k < m, k + 1 = M := by
  simp [machines]

private theorem wellFormed_toParallel (hm : 0 < m)
    (h : MultipurposeFlowShopOutTreeLateness.WellFormed (m, [List.range m], dates, arcs, 0, 0)) :
    WellFormed (toParallel (m, [List.range m], dates, arcs, 0, 0)) := by
  obtain ⟨-, hne, ⟨hp, ho⟩, ht⟩ := h
  have hr : Relation.TransGen (Prec (n := dates.length) arcs) = Prec arcs := by
    have : IsTrans (Fin dates.length) (Prec arcs) := ho.toIsTrans
    exact Relation.transGen_eq_self
  have job {o : List (ℕ × List ℕ)}
      (h : o ∈ (toParallel (m, [List.range m], dates, arcs, 0, 0)).1.2.1) :
      o = [(1, machines (m, [List.range m], dates, arcs, 0, 0))] := by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
    rfl
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro o h
    rw [job h]
    exact List.cons_ne_nil _ _
  · intro o h p hpo
    rw [job h, List.mem_singleton] at hpo
    subst hpo
    exact List.ne_nil_of_mem (mem_machines.mpr ⟨0, hm, rfl⟩)
  · intro o h p hpo M hM
    rw [job h, List.mem_singleton] at hpo
    subst hpo
    obtain ⟨k, hk, rfl⟩ := mem_machines.mp hM
    exact ⟨Nat.succ_pos k, hk⟩
  · exact fun h => hne (List.map_eq_nil_iff.mp h)
  · intro o h
    rw [job h]
    exact ⟨rfl, fun p hpo => congrArg Prod.fst (List.mem_singleton.mp hpo)⟩
  · simp [toParallel]
  · change PrecWellFormed (dates.map _).length arcs
    rw [List.length_map]
    refine ⟨hp, fun j h => ho.irrefl j ?_⟩
    rw [hr] at h
    exact h
  · change ∀ k a b : Fin (dates.map _).length, ImmediatePredecessor arcs a k →
      ImmediatePredecessor arcs b k → a = b
    rw [List.length_map]
    simp only [ImmediatePredecessor, hr]
    exact ht

private theorem feasible_iff (hd : ∀ d ∈ dates, d.2 = 0) :
    MultipurposeFlowShopOutTreeLatenessFeasible (m, [List.range m], dates, arcs, 0, 0) ↔
      MultipurposeParallelOutTreeMaxLatenessFeasible
        (toParallel (m, [List.range m], dates, arcs, 0, 0)) := by
  have due (j : Fin dates.length) : MultipurposeFlowShopOutTreeLateness.dueDate
      (m, [List.range m], dates, arcs, 0, 0) j = ((dates.get j).1 : ℤ) := by
    simp [MultipurposeFlowShopOutTreeLateness.dueDate, hd _ (List.getElem_mem j.isLt)]
  have due' (j : Fin dates.length) : (dates.map Prod.fst).getD j 0 = (dates.get j).1 := by
    simp [List.getD_eq_getElem?_getD]
  have bound : MultipurposeFlowShopOutTreeLateness.bound
      (m, [List.range m], dates, arcs, 0, 0) = 0 := rfl
  let s₀ : Fin [List.range m].length := ⟨0, Nat.one_pos⟩
  constructor
  · rintro ⟨σ, a, ⟨⟨-, -, disj⟩, prec⟩, late⟩
    have finish (j : Fin dates.length) : σ j s₀ + 1 ≤ completionTime (fun _ _ => 1) σ j :=
      Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ s₀)
    refine ⟨fun t => (a (index t) s₀ : ℕ) + 1, fun t => σ (index t) s₀, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro t
      rw [eligible_eq]
      exact mem_machines.mpr ⟨_, (a (index t) s₀).isLt, rfl⟩
    · intro t t' hne ha _ _
      rw [opLength_eq, opLength_eq]
      have h := disj (index t) s₀ (index t') s₀
        (fun h => hne (operation_ext (congrArg (fun p => p.1.val) h)))
        (Fin.ext (Nat.succ.inj ha))
      rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton] at h
      exact Nat.lt_or_gt_of_ne h
    · intro j k k' hk
      have := position_eq j k'
      omega
    · intro t t' h
      rw [opLength_eq]
      exact (finish (index t)).trans (prec (index t) (index t') h s₀)
    · intro t
      rw [opLength_eq]
      have h₁ := late (index t)
      have h₂ := finish (index t)
      have h₃ := due' (index t)
      rw [due, bound] at h₁
      change σ (index t) s₀ + 1 + 0 ≤ (dates.map Prod.fst).getD (index t) 0 + 0
      omega
  · rintro ⟨a, σ, ⟨elig, disj, -⟩, prec, late⟩
    have he (j : Fin dates.length) : ∃ k : Fin m, (k : ℕ) + 1 = a (operation j) := by
      have h := elig (operation j)
      rw [eligible_eq] at h
      obtain ⟨k, hk, h⟩ := mem_machines.mp h
      exact ⟨⟨k, hk⟩, h⟩
    choose b hb using he
    refine ⟨fun j _ => σ (operation j), fun j _ => b j, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro j s
      obtain rfl : s = s₀ := Subsingleton.elim (α := Fin 1) _ _
      exact List.mem_range.mpr (b j).isLt
    · intro j s hs
      exact absurd (Nat.lt_of_succ_lt_succ hs) (Nat.not_lt_zero _)
    · intro j s j' s' hne hbb
      have hj : j ≠ j' := fun h => hne (Prod.ext h (Subsingleton.elim (α := Fin 1) _ _))
      have h := disj (operation j) (operation j')
        (fun h => hj (Fin.ext (congrArg (fun t => t.1.val) h)))
        (by rw [← hb, ← hb, show b j = b j' from hbb])
        (by rw [opLength_eq]; exact Nat.one_pos) (by rw [opLength_eq]; exact Nat.one_pos)
      rw [opLength_eq, opLength_eq] at h
      rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
      change σ (operation j) ≠ σ (operation j')
      omega
    · intro j k h s
      have h' := prec (operation j) (operation k) h
      rw [opLength_eq] at h'
      exact Finset.sup_le fun _ _ => h'
    · intro j
      have h₁ := late (operation j)
      rw [opLength_eq] at h₁
      change σ (operation j) + 1 + 0 ≤ (dates.map Prod.fst).getD j 0 + 0 at h₁
      have h₂ : completionTime (fun _ _ => 1)
          (fun (j : Fin dates.length) (_ : Fin [List.range m].length) => σ (operation j)) j ≤
            (dates.get j).1 :=
        Finset.sup_le fun _ _ => by rw [← due']; exact h₁
      rw [due, bound]
      exact Int.sub_nonpos_of_le (Int.ofNat_le.mpr h₂)

/-- **SAT reduces to `PMPM|outtree; pᵢ = 1|L_max`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker, Garey and Johnson (1977), via the case `μᵢ = {M₁,
…, M_m}`; Brucker (2007), Table 5.3. -/
public theorem satDec_polyManyOneRed_multipurposeParallelOutTreeMaxLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeParallelOutTreeMaxLatenessDec := by
  obtain ⟨f, hf, h⟩ := exists_satDec_reduction_oneStage
  refine ⟨_, hf.comp isPolyTime_convert, fun x => (h x).1.trans ?_⟩
  rw [Function.comp_apply, Bool.eq_iff_iff]
  rcases (h x).2 with hx | ⟨m, dates, arcs, hm, hd, hw, hx⟩
  · have hn : bitDecode (α := MultipurposeFlowShopOutTreeLatenessInstance) [] = none := rfl
    simp [hx, convert, hn, multipurposeFlowShopOutTreeLatenessDec,
      multipurposeParallelOutTreeMaxLatenessDec, bitDecode_bitEncode, not_wellFormed_noJobs]
  · simp only [hx, convert, multipurposeFlowShopOutTreeLatenessDec,
      multipurposeParallelOutTreeMaxLatenessDec, bitDecode_bitEncode, Option.elim_some,
      decide_eq_true_eq, hw, wellFormed_toParallel hm hw, true_and, feasible_iff hd]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness
