/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespanDefs
import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingSatDecPolyManyOneRedPrecedenceConstrainedScheduling
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Relation

/-!
# SAT reduces to OPEN SHOP O|p_ij=1;prec|Cmax

`satDec_polyManyOneRed_unitOpenShopPrecedenceMakespan` uses the three-slot reduction to
precedence constrained scheduling. Each of its `3m` tasks becomes a job with one unit operation
per machine. Rotate jobs around the machines for `m` ticks in each slot. Conversely, cut the
schedule at time `m`: at most `m` jobs have finished, and at least `m` jobs span the cut. These
bounds suffice for the particular three-slot instances produced by the reduction.

For membership in NP, the `3m`-job restriction is unnecessary: the certificate lists the start
times of all operations, each below the makespan bound. The verifier is proved polynomial-time
in `UnitOpenShopPrecedenceMakespanMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespan

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance Task taskLength
  Prec running WellFormed PrecedenceConstrainedSchedulingFeasible
  precedenceConstrainedSchedulingDec)
open UnitFlowShopPrecedenceMakespan (UnitFlowShopPrecedenceMakespanInstance)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)

-- Cap the row length even on arbitrary binary inputs, where the processor count may be huge.
private def shop (i : PrecedenceConstrainedSchedulingInstance) :
    UnitFlowShopPrecedenceMakespanInstance :=
  (i.2.1, List.replicate i.1.length (List.replicate (min i.2.1 i.1.length) 1),
    i.2.2.1, i.1.length)

private theorem polyShop : PolyRaw shop := by
  have hl : PolyRaw fun i : PrecedenceConstrainedSchedulingInstance => i.1 := PolyRaw.fst
  have hr : PolyRaw fun i : PrecedenceConstrainedSchedulingInstance => i.2 := PolyRaw.snd
  have hn := hl.comp PolyRaw.length
  have hm := hr.comp PolyRaw.fst
  have hmin : PolyRaw fun i : PrecedenceConstrainedSchedulingInstance => min i.2.1 i.1.length := by
    refine (PolyRaw.ite ((hm.pair hn).comp PolyRaw.natLt) hm hn).congr fun i => ?_
    simp only [decide_eq_true_eq, min_def]
    split_ifs <;> omega
  have hrow := PolyRaw.range hmin Polynomial.X fun i => by
    have := PolyRaw.length_le_encode_list i.1
    rw [Polynomial.eval_X, show bitEncode i = delimit (bitEncode i.1) ++ bitEncode i.2 from rfl,
      List.length_append, length_delimit]
    omega
  have hones := PolyRaw.listMap (f := fun _ _ => (1 : ℕ)) hrow (PolyRaw.const 1)
  have hjobs := PolyRaw.listMap (f := fun i _ =>
    (List.range (min i.2.1 i.1.length)).map fun _ => (1 : ℕ)) hl (PolyRaw.fst.comp hones)
  refine (hm.pair (hjobs.pair (((hr.comp PolyRaw.snd).comp PolyRaw.fst).pair hn))).congr
    fun i => ?_
  simp only [shop, List.map_const', List.length_range]

private theorem wellFormed_shop {i : PrecedenceConstrainedSchedulingInstance} (hw : WellFormed i)
    (hn : i.1.length = 3 * i.2.1) : UnitFlowShopPrecedenceMakespan.WellFormed (shop i) := by
  have := hw.2.2.2.1
  simp only [UnitFlowShopPrecedenceMakespan.WellFormed, shop, List.length_replicate]
  refine ⟨hw.2.1, ?_, hw.2.2.1, ?_⟩
  · intro job hj
    rw [List.eq_of_mem_replicate hj, List.length_replicate]
    exact ⟨min_eq_left (by omega), fun _ h => List.eq_of_mem_replicate h⟩
  · intro j
    change ¬ Relation.TransGen (Prec i) j j
    rw [Relation.transGen_eq_self]
    exact hw.2.2.2.1.irrefl j

private theorem feasible_shop (i : PrecedenceConstrainedSchedulingInstance) :
    UnitOpenShopPrecedenceMakespanFeasible (shop i) ↔
      ∃ σ : Fin i.2.1 → Task i → ℕ, IsUnitOpenShopSchedule i.2.1 i.1.length i.2.2.1 σ ∧
        ∀ k j, σ k j + 1 ≤ i.1.length := by
  unfold UnitOpenShopPrecedenceMakespanFeasible
  rw [show (shop i).2.1.length = i.1.length from List.length_replicate]
  rfl

-- Number the tasks in each slot injectively. Adding the machine index in `Fin m` gives the
-- offset of an operation in its block, injectively both in the task and in the machine.
private theorem rotate {i : PrecedenceConstrainedSchedulingInstance} (hw : WellFormed i)
    (hn : i.1.length = 3 * i.2.1) (hd : i.2.2.2 = 3)
    (hf : PrecedenceConstrainedSchedulingFeasible i) :
    UnitOpenShopPrecedenceMakespanFeasible (shop i) := by
  classical
  obtain ⟨s, hcap, hfin, hprec⟩ := hf
  have hu (j : Task i) : taskLength i j = 1 := hw.1 _ (List.get_mem _ j)
  let e (u : ℕ) : ↥(running i s u) ↪ Fin i.2.1 := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa using hcap u))
  have mem (j : Task i) : j ∈ running i s (s j) := by simp [running, hu]
  let idx (j : Task i) := e (s j) ⟨j, mem j⟩
  have inj (u v : ℕ) (a : ↥(running i s u)) (b : ↥(running i s v))
      (h : u = v) (he : e u a = e v b) : a.val = b.val := by
    subst v
    exact congrArg Subtype.val ((e u).injective he)
  let σ (k : Fin i.2.1) (j : Task i) := s j * i.2.1 + (idx j + k).val
  have before (a b : Task i) (h : s a < s b) (k l : Fin i.2.1) : σ k a < σ l b := by
    have he := Nat.mul_le_mul_right i.2.1 (show s a + 1 ≤ s b from h)
    rw [Nat.succ_mul] at he
    have := (idx a + k).isLt
    unfold σ
    apply lt_of_lt_of_le _ (Nat.le_add_right (s b * i.2.1) _)
    omega
  rw [feasible_shop]
  refine ⟨σ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k a b he
    rcases lt_trichotomy (s a) (s b) with h | h | h
    · exact absurd he (before a b h k k).ne
    · change s a * i.2.1 + (idx a + k).val = s b * i.2.1 + (idx b + k).val at he
      rw [h] at he
      exact inj _ _ ⟨a, mem a⟩ ⟨b, mem b⟩ h (add_right_cancel (Fin.ext (Nat.add_left_cancel he)))
    · exact absurd he.symm (before b a h k k).ne
  · intro j k l he
    exact add_left_cancel (a := idx j) (Fin.ext (Nat.add_left_cancel he))
  · intro a b hab k l
    exact before a b (by simpa only [hu, Nat.succ_le_iff] using hprec a b hab) k l
  · intro k j
    have h := hfin j
    rw [hu, hd] at h
    have he := Nat.mul_le_mul_right i.2.1 h
    rw [Nat.succ_mul] at he
    have := (idx j + k).isLt
    unfold σ
    omega

-- A job needs at least m ticks between its earliest start and its completion.
private theorem span {m : ℕ} (hm : 0 < m) {f : Fin m → ℕ} (hf : Function.Injective f)
    (a b : ℕ) (ha : ∀ k, a ≤ f k) (hb : ∀ k, f k < b) : a + m ≤ b := by
  have h : (Finset.univ : Finset (Fin m)).card ≤ (Finset.Ico a b).card :=
    Finset.card_le_card_of_injOn f (fun k _ => Finset.mem_Ico.mpr ⟨ha k, hb k⟩) hf.injOn
  rw [Finset.card_univ, Fintype.card_fin, Nat.card_Ico] at h
  omega

-- Cut at tick m. Jobs that straddle the cut need not run continuously.
private theorem cut {i : PrecedenceConstrainedSchedulingInstance} (hw : WellFormed i)
    (hn : i.1.length = 3 * i.2.1) (hf : UnitOpenShopPrecedenceMakespanFeasible (shop i)) :
    ∃ s : Task i → ℕ, (running i s 0).card ≤ i.2.1 ∧ i.2.1 ≤ (running i s 1).card ∧
      (∀ t, s t ≤ 2) ∧ ∀ a b, Prec i a b → s a + 1 ≤ s b := by
  classical
  obtain ⟨σ, ⟨hmach, hjob, hprec⟩, hfin⟩ := (feasible_shop i).mp hf
  have hm := hw.2.1
  let s (j : Task i) := if ∀ k, σ k j < i.2.1 then 0 else if ∀ k, i.2.1 < σ k j then 2 else 1
  have run (j : Task i) (u : ℕ) : j ∈ running i s u ↔ s j = u := by
    have hu : taskLength i j = 1 := hw.1 _ (List.get_mem _ j)
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, hu]
    omega
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · -- Every early job uses machine zero before tick m.
    let k : Fin i.2.1 := ⟨0, hm⟩
    rw [← Finset.card_range i.2.1]
    refine Finset.card_le_card_of_injOn (σ k) ?_ (hmach k).injOn
    intro j hj
    have he := (run j 0).mp hj
    apply Finset.mem_range.mpr
    unfold s at he
    split_ifs at he with h
    exact h k
  · -- Each machine fills all 3m ticks. The jobs running at tick m are distinct.
    have hit (k : Fin i.2.1) : ∃ j, σ k j = i.2.1 := by
      let f : Task i → Task i := fun j => ⟨σ k j, hfin k j⟩
      have hi : Function.Injective f := fun _ _ h => hmach k (congrArg Fin.val h)
      obtain ⟨j, hj⟩ := Finite.surjective_of_injective hi ⟨i.2.1, by omega⟩
      exact ⟨j, congrArg Fin.val hj⟩
    choose j hj using hit
    have hi : Function.Injective j := by
      intro k l h
      apply hjob (j l)
      change σ k (j l) = σ l (j l)
      rw [← h, hj, h, hj]
    rw [← Fintype.card_fin i.2.1, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn j ?_ hi.injOn
    intro k _
    apply (run _ _).mpr
    have h₁ : ¬∀ l, σ l (j k) < i.2.1 := fun h => (h k).ne (hj k)
    have h₂ : ¬∀ l, i.2.1 < σ l (j k) := fun h => (h k).ne (hj k).symm
    simp [s, h₁, h₂]
  · intro t
    unfold s
    split_ifs <;> decide
  · intro a b hab
    have hp := hprec a b hab
    have h₁ : ¬∀ k, σ k b < i.2.1 := by
      intro h
      let l : Fin i.2.1 := ⟨0, hm⟩
      have := span hm (hjob a) 0 (σ l b) (fun _ => Nat.zero_le _) (fun k => hp k l)
      exact (h l).not_ge (by omega)
    have h₂ : ¬∀ k, i.2.1 < σ k a := by
      intro h
      have hlo (l) := span hm (hjob a) (i.2.1 + 1) (σ l b) h (fun k => hp k l)
      have := span hm (hjob b) _ i.1.length hlo (fun k => hfin k b)
      omega
    simp only [s, ite_eq_right h₁, ite_eq_right h₂]
    by_cases ha : ∀ k, σ k a < i.2.1
    · rw [ite_eq_left ha]
      split <;> decide
    · rw [ite_eq_right ha]
      obtain ⟨k, hk⟩ := not_forall.mp ha
      have hb (l) : i.2.1 < σ l b := lt_of_le_of_lt (not_lt.mp hk) (hp k l)
      rw [ite_eq_left hb]

/-- **SAT reduces to OPEN SHOP O|p_ij=1;prec|Cmax.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (strongly NP-hard),
citing Timkovsky (2003); membership in NP is the certificate argument in the module docstring. -/
public theorem satDec_polyManyOneRed_unitOpenShopPrecedenceMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitOpenShopPrecedenceMakespanDec := by
  obtain ⟨f, hf, h⟩ := PrecedenceConstrainedScheduling.exists_polyManyOneRed_threeSlots
  have hc : PolyCanonical PrecedenceConstrainedSchedulingInstance :=
    polyCanonical_prod (polyCanonical_list polyCanonical_nat) (polyCanonical_prod
      polyCanonical_nat (polyCanonical_prod (polyCanonical_list (polyCanonical_prod
        polyCanonical_nat polyCanonical_nat)) polyCanonical_nat))
  have hd : PolyDecodable PrecedenceConstrainedSchedulingInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod (polyDecodable_list (polyDecodable_prod
        polyDecodable_nat polyDecodable_nat)) polyDecodable_nat))
  let g := fun y => (bitDecode (α := PrecedenceConstrainedSchedulingInstance) y).elim
    (0, [], [], 0) shop
  refine ⟨fun x => bitEncode (g (f x)), hf.comp ((PolyRaw.decodeElim hc hd polyShop
    (0, [], [], 0)).comp polyEncode), fun x => ?_⟩
  obtain ⟨hsat, i, hi, hshape⟩ := h x
  simp only [hsat, hi, g, unitOpenShopPrecedenceMakespanDec, precedenceConstrainedSchedulingDec,
    bitDecode_bitEncode, Option.elim_some]
  apply decide_eq_decide.mpr
  rcases hshape with hz | ⟨hw, hn, hD, hcut⟩
  · simp [WellFormed, UnitFlowShopPrecedenceMakespan.WellFormed, shop, hz]
  rw [and_iff_right hw, and_iff_right (wellFormed_shop hw hn)]
  refine ⟨rotate hw hn hD, fun hshop => ?_⟩
  obtain ⟨s, h0, h1, h2, hp⟩ := cut hw hn hshop
  exact hcut s h0 h1 h2 hp

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespan
