/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLatenessDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValuesHardness

/-!
# `F2;R1|p_ij=1;t_i;r_i|L_max`: SAT reduction
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLateness

open Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
  (polyDecodable_list polyDecodable_nat polyDecodable_prod)
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open ReleaseDeadlinesScheduling (ReleaseDeadlinesSchedulingFeasible)
open SequencingWithReleaseTimesAndDeadlinesTwoValues
  (partitionDec_polyManyOneRed_sequencingWithReleaseTimesAndDeadlinesTwoValues
    sequencingWithReleaseTimesAndDeadlinesTwoValuesDec)

private abbrev TaskData := ℕ × ℕ × ℕ

private theorem polyNot {α : Type} [BitstringEncoding α] {p : α → Bool} (hp : PolyRaw p) :
    PolyRaw (fun a => !p a) :=
  PolyRaw.boolOp (fun x _ => !x) hp (PolyRaw.const false)

private theorem polyAny {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun x : α × β => p x.1 x.2)) :
    PolyRaw (fun a => (l a).any (p a)) := by
  have hem : PolyRaw (fun x : α × β => if p x.1 x.2 then [true] else []) :=
    PolyRaw.ite hp (PolyRaw.const [true]) (PolyRaw.const [])
  refine ((PolyRaw.listFlatMap (f := fun a b => if p a b then [true] else []) hl hem).comp
    ((PolyRaw.const 0 |>.pair PolyRaw.length).comp PolyRaw.natLt)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b bs ih => cases h : p a b <;> simp_all

private def hasThree (l : List ℕ) : Bool :=
  l.any fun a => l.any fun b => l.any fun c => (a != b) && (a != c) && (b != c)

private theorem hasThree_eq_false_iff (l : List ℕ) : hasThree l = false ↔ l.toFinset.card ≤ 2 := by
  have h : hasThree l = true ↔ 2 < l.toFinset.card := by
    rw [Finset.two_lt_card]
    simp [hasThree, List.any_eq_true, and_assoc]
  simpa [Bool.not_eq_true, not_lt] using not_congr h

private theorem polyHasThree : PolyRaw hasThree := by
  unfold hasThree
  apply polyAny PolyRaw.id
  apply polyAny PolyRaw.fst
  apply polyAny (PolyRaw.fst.comp PolyRaw.fst)
  have ha : PolyRaw (fun x : ((List ℕ × ℕ) × ℕ) × ℕ => x.1.1.2) :=
    PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)
  have hb : PolyRaw (fun x : ((List ℕ × ℕ) × ℕ) × ℕ => x.1.2) :=
    PolyRaw.fst.comp PolyRaw.snd
  have hc : PolyRaw (fun x : ((List ℕ × ℕ) × ℕ) × ℕ => x.2) := PolyRaw.snd
  have ne {α : Type} [BitstringEncoding α] {f g : α → ℕ}
      (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => f x != g x) :=
    (polyNot ((hf.pair hg).comp PolyRaw.natEq)).congr fun x => by
      apply Bool.eq_iff_iff.mpr
      simp
  exact PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (ne ha hb) (ne ha hc)) (ne hb hc)

private def positive (j : TaskData) : Bool := decide (0 < j.1) && decide (0 < j.2.2)

private def valid (l : List TaskData) : Bool :=
  (!(l.any fun j => !positive j)) && (!hasThree (l.map (·.2.1))) && (!hasThree (l.map (·.2.2)))

private theorem valid_iff (l : List TaskData) : valid l = true ↔
    SequencingWithReleaseTimesAndDeadlinesTwoValues.WellFormed l := by
  simp [valid, positive, hasThree_eq_false_iff, Nat.pos_iff_ne_zero,
    SequencingWithReleaseTimesAndDeadlinesTwoValues.WellFormed, and_assoc]

private theorem polyValid : PolyRaw valid := by
  have hp : PolyRaw positive := PolyRaw.boolOp (· && ·)
    (((PolyRaw.const 0).pair PolyRaw.fst).comp PolyRaw.natLt)
    (((PolyRaw.const 0).pair (PolyRaw.snd.comp PolyRaw.snd)).comp PolyRaw.natLt)
  have hr : PolyRaw (fun l : List TaskData => l.map (·.2.1)) :=
    PolyRaw.listMap PolyRaw.id (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have hd : PolyRaw (fun l : List TaskData => l.map (·.2.2)) :=
    PolyRaw.listMap PolyRaw.id (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd))
  exact PolyRaw.boolOp (· && ·)
    (PolyRaw.boolOp (· && ·) (polyNot (polyAny PolyRaw.id (polyNot (PolyRaw.snd.comp hp))))
      (polyNot (hr.comp polyHasThree)))
    (polyNot (hd.comp polyHasThree))

private def toRobot (l : List TaskData) : RobotFlowShopUnitReleaseLatenessInstance :=
  (l.map (fun j => (j.2.1, j.1, j.2.2)), (2, 0))

private def jobEquiv (l : List TaskData) : Fin l.length ≃ Job (toRobot l) :=
  finCongr (by simp [toRobot])

private theorem get_toRobot (l : List TaskData) (j : Fin l.length) :
    (toRobot l).1.get (jobEquiv l j) = ((l.get j).2.1, (l.get j).1, (l.get j).2.2) := by
  simp only [toRobot, List.get_eq_getElem, List.getElem_map]
  rfl

private theorem feasible_toRobot (l : List TaskData) (hl : ∀ j ∈ l, 0 < j.1) :
    ReleaseDeadlinesSchedulingFeasible l ↔
      RobotFlowShopUnitReleaseLatenessFeasible (toRobot l) := by
  let e := jobEquiv l
  have hdata (j : Fin l.length) : (toRobot l).1.get (e j) =
      ((l.getD j (0, 0, 0)).2.1, (l.getD j (0, 0, 0)).1, (l.getD j (0, 0, 0)).2.2) := by
    rw [List.getD_eq_getElem _ _ j.isLt]
    exact get_toRobot l j
  have hr (j : Fin l.length) : releaseDate (toRobot l) (e j) = (l.getD j (0, 0, 0)).2.1 :=
    congrArg Prod.fst (hdata j)
  have ht (j : Fin l.length) : transportTime (toRobot l) (e j) = (l.getD j (0, 0, 0)).1 :=
    congrArg (·.2.1) (hdata j)
  have hd (j : Fin l.length) : dueDate (toRobot l) (e j) = (l.getD j (0, 0, 0)).2.2 :=
    congrArg (·.2.2) (hdata j)
  change (∃ s : List ℕ, _) ↔ ∃ σ : Fin 2 → Job (toRobot l) → ℕ, _
  constructor
  · rintro ⟨s, _, hwindow, hsep⟩
    let p := transportTime (toRobot l)
    let start (j : Job (toRobot l)) := s.getD (e.symm j) 0
    have hp (j : Job (toRobot l)) : 0 < p j := by
      obtain ⟨a, rfl⟩ := e.surjective j
      unfold p transportTime
      rw [show e a = jobEquiv l a from rfl, get_toRobot]
      exact hl _ (List.get_mem _ _)
    have hdisj {j k : Job (toRobot l)} (hne : j ≠ k) :
        start j + p j ≤ start k ∨ start k + p k ≤ start j := by
      obtain ⟨a, rfl⟩ := e.surjective j
      obtain ⟨b, rfl⟩ := e.surjective k
      have hab : a.val ≠ b.val := fun hab => hne (congrArg e (Fin.ext hab))
      simp only [start, Equiv.symm_apply_apply, p, ht]
      rcases lt_or_gt_of_ne hab with h | h
      · exact hsep a a.isLt b b.isLt h
      · exact (hsep b b.isLt a a.isLt h).symm
    let σ (m : Fin 2) (j : Job (toRobot l)) := if m = 0 then start j else start j + 1 + p j
    have hzero (j : Job (toRobot l)) : σ 0 j = start j := by simp [σ]
    have hone (j : Job (toRobot l)) : σ 1 j = start j + 1 + p j := by
      simp [σ, show (1 : Fin 2) ≠ 0 by decide]
    refine ⟨σ, fun j => start j + 1, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · intro m
      have separated {j k : Job (toRobot l)} (h : start j + p j ≤ start k) :
          σ m j + 1 ≤ σ m k := by
        have hj := hp j
        have hk := hp k
        by_cases hm : m = 0 <;> simp [σ, hm] <;> omega
      constructor
      · intro j k heq
        by_contra hne
        rcases hdisj hne with h | h <;> have := separated h <;> omega
      · intro j k hlt
        have hne : j ≠ k := fun h => (Nat.ne_of_lt hlt) (congrArg (σ m) h.symm)
        rcases hdisj hne with h | h
        · have := separated h
          omega
        · exact separated h
    · intro j
      rw [hzero, hone]
    · intro j
      rw [hzero, hone]
      exact ⟨le_rfl, le_rfl⟩
    · intro j k hne
      change start j + 1 + p j ≤ start k + 1 ∨ start k + 1 + p k ≤ start j + 1
      rcases hdisj hne with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · intro j
      obtain ⟨a, rfl⟩ := e.surjective j
      simpa [hzero, hr, start] using (hwindow a a.isLt).1
    · intro j
      obtain ⟨a, rfl⟩ := e.surjective j
      have h := (hwindow a a.isLt).2
      simp only [hone, start, p, Equiv.symm_apply_apply, ht, hd]
      change s.getD a 0 + 1 + (l.getD a (0, 0, 0)).1 + 1 + 0 ≤
        (l.getD a (0, 0, 0)).2.2 + 2
      omega
  · rintro ⟨σ, ρ, ⟨_, htrans, hsep⟩, hrel, hdue⟩
    let start (j : Fin l.length) := ρ (e j) - 1
    have hstart (j : Fin l.length) : (List.ofFn start).getD j 0 = ρ (e j) - 1 := by
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp [start]
    refine ⟨List.ofFn start, by simp, ?_, ?_⟩
    · intro a ha
      let j : Fin l.length := ⟨a, ha⟩
      change (l.getD j (0, 0, 0)).2.1 ≤ (List.ofFn start).getD j 0 ∧
        (List.ofFn start).getD j 0 + (l.getD j (0, 0, 0)).1 ≤ (l.getD j (0, 0, 0)).2.2
      have h1 := (htrans (e j)).1
      have h2 := (htrans (e j)).2
      have h3 := hrel (e j)
      have h4 := hdue (e j)
      rw [ht] at h2
      rw [hr] at h3
      rw [hd] at h4
      change σ 1 (e j) + 1 + 0 ≤ (l.getD j (0, 0, 0)).2.2 + 2 at h4
      rw [hstart]
      exact ⟨by omega, by omega⟩
    · intro a ha b hb hab
      let j : Fin l.length := ⟨a, ha⟩
      let k : Fin l.length := ⟨b, hb⟩
      have hj := (htrans (e j)).1
      have hk := (htrans (e k)).1
      have hne : e j ≠ e k := fun h => (Nat.ne_of_lt hab) (congrArg Fin.val (e.injective h))
      change (List.ofFn start).getD j 0 + (l.getD j (0, 0, 0)).1 ≤ (List.ofFn start).getD k 0 ∨
        (List.ofFn start).getD k 0 + (l.getD k (0, 0, 0)).1 ≤ (List.ofFn start).getD j 0
      simp only [hstart]
      rcases hsep (e j) (e k) hne with h | h <;> rw [ht] at h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

private def noInstance : RobotFlowShopUnitReleaseLatenessInstance := ([], (0, 0))

private def yesInstance : RobotFlowShopUnitReleaseLatenessInstance := ([(0, 1, 1)], (2, 0))

private def converted (l : List TaskData) : RobotFlowShopUnitReleaseLatenessInstance :=
  if valid l then (if l.isEmpty then yesInstance else toRobot l) else noInstance

private theorem polyConverted : PolyRaw converted := by
  have hnil : PolyRaw (fun l : List TaskData => l.isEmpty) :=
    ((PolyRaw.length.pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr fun l => by cases l <;> rfl
  have hswap : PolyRaw (fun x : List TaskData × TaskData => (x.2.2.1, x.2.1, x.2.2.2)) :=
    PolyRaw.snd.comp ((PolyRaw.snd.comp PolyRaw.fst).pair
      (PolyRaw.fst.pair (PolyRaw.snd.comp PolyRaw.snd)))
  have h : PolyRaw toRobot := (PolyRaw.listMap PolyRaw.id hswap).pair (PolyRaw.const (2, 0))
  exact PolyRaw.ite polyValid (PolyRaw.ite hnil (PolyRaw.const yesInstance) h)
    (PolyRaw.const noInstance)

private theorem encode_reduces (x : List Bool) :
    sequencingWithReleaseTimesAndDeadlinesTwoValuesDec x =
      robotFlowShopUnitReleaseLatenessDec
        (bitEncode ((bitDecode (α := List TaskData) x).elim noInstance converted)) := by
  cases hx : bitDecode (α := List TaskData) x with
  | none =>
    simp [sequencingWithReleaseTimesAndDeadlinesTwoValuesDec, hx,
      robotFlowShopUnitReleaseLatenessDec, bitDecode_bitEncode, WellFormed, noInstance]
  | some l =>
    apply Bool.eq_iff_iff.mpr
    simp only [sequencingWithReleaseTimesAndDeadlinesTwoValuesDec, hx, Option.elim_some,
      robotFlowShopUnitReleaseLatenessDec, bitDecode_bitEncode, decide_eq_true_eq]
    by_cases hv : valid l = true
    · have hw := (valid_iff l).mp hv
      simp only [converted, hv, ite_true, hw, true_and]
      cases l with
      | nil =>
        have hs : ReleaseDeadlinesSchedulingFeasible [(1, 0, 1)] := by
          refine ⟨[0], rfl, ?_, ?_⟩
          · intro a ha
            have : a = 0 := by simpa using ha
            subst a
            decide
          · intro a _ b hb hab
            simp at hb
            omega
        have ht : RobotFlowShopUnitReleaseLatenessFeasible yesInstance :=
          (feasible_toRobot [(1, 0, 1)] (by simp)).mp hs
        simp only [List.isEmpty_nil, ite_true]
        exact ⟨fun _ => ⟨by simp [yesInstance, WellFormed], ht⟩,
          fun _ => ⟨[], rfl, by simp, by simp⟩⟩
      | cons a l =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
        have hn : WellFormed (toRobot (a :: l)) := by simp [WellFormed, toRobot]
        have he := feasible_toRobot (a :: l) (fun j hj => (hw.1 j hj).1)
        exact ⟨fun h => ⟨hn, he.mp h⟩, fun h => he.mpr h.2⟩
    · have hn : ¬ SequencingWithReleaseTimesAndDeadlinesTwoValues.WellFormed l :=
        fun h => hv ((valid_iff l).mpr h)
      simp [converted, hv, hn, noInstance, WellFormed]

/-- **SAT reduces to F2;R1|p_ij=1;t_i;r_i|L_max.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification, class `f_1ro`, citing
Knust (1999); robot model of Hurink and Knust (2001). -/
public theorem satDec_polyManyOneRed_robotFlowShopUnitReleaseLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopUnitReleaseLatenessDec := by
  refine (Partition.partition_npComplete.2 _ SatVerifier.Machine.satDec_mem_NP).trans
    (partitionDec_polyManyOneRed_sequencingWithReleaseTimesAndDeadlinesTwoValues.trans ?_)
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
    polyCanonical_nat)
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  exact ⟨_, (PolyRaw.decodeElim (polyCanonical_list hc) (polyDecodable_list hd)
    polyConverted noInstance).comp polyEncode, encode_reduces⟩

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseLateness
