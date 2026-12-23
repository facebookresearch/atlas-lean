/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PathConstrainedNetworkFlowDefs
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import Mathlib.Algebra.BigOperators.Fin
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Path constrained network flow is NP-complete

The certificate is a list of binary natural numbers, one amount per listed path.
The hardness reduction uses independent sets in graphs encoded by their pair bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathConstrainedNetworkFlow

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity PolynomialEncoding FrameLoop PolyRaw
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow)

private abbrev Input := PathConstrainedNetworkFlowInstance
private abbrev Edge := ℕ × ℕ
private abbrev Bits := List Bool
private abbrev paths (i : Input) := i.2.2.2.2.1
private abbrev source (i : Input) := i.2.2.1
private abbrev sink (i : Input) := i.2.2.2.1
private abbrev need (i : Input) := i.2.2.2.2.2
private abbrev steps (p : List ℕ) := p.zip p.tail

/-! ### Sparse flow conditions -/

private theorem zip_eq (p : List ℕ) : steps p = p.dropLast.zip p.tail := by
  apply List.ext_getElem
  · simp [steps]
  · intro j hj hk
    simp [steps, List.getElem_zip, List.getElem_dropLast]

private theorem chain_iff (p : List ℕ) (E : List Edge) :
    (p.IsChain fun u v => (u, v) ∈ E) ↔ ∀ a ∈ steps p, a ∈ E := by
  rw [List.isChain_iff_forall₂, List.forall₂_iff_zip, zip_eq]
  simp [Prod.forall]

private theorem path_iff (p : List ℕ) (E : List Edge) :
    (∃ a b, DirectedTwoDisjointConnectingPaths.IsDirectedPath E a b p) ↔
      0 < p.length ∧ p.Nodup ∧ ∀ e ∈ steps p, e ∈ E := by
  simp only [DirectedTwoDisjointConnectingPaths.IsDirectedPath, chain_iff]
  cases p with
  | nil => simp
  | cons a p =>
    have h := List.getLast?_eq_some_getLast (l := a :: p) (by simp)
    simp [h]

private theorem path_props {i : Input} (hi : WellFormed i) {j : ℕ} (hj : j < (paths i).length) :
    let p := (paths i).getD j []
    (∀ v ∈ p, v < i.1) ∧ p.Nodup ∧ ∀ e ∈ steps p, e ∈ arcs i := by
  have hp := hi.2.2.2.2.2.1 _ (List.getElem_mem hj)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact ⟨hp.1, ((path_iff _ _).mp hp.2).2⟩

private def total (i : Input) (g : ℕ → ℕ) (f : List ℕ → List ℕ) (v : ℕ) :=
  ∑ j ∈ Finset.range (paths i).length, if v ∈ f ((paths i).getD j []) then g j else 0

private abbrev incoming (i : Input) (g : ℕ → ℕ) := total i g List.tail
private abbrev outgoing (i : Input) (g : ℕ → ℕ) := total i g List.dropLast

private theorem step_sum {n : ℕ} {E : List Edge} (k : Edge → ℕ) (l : Edge → ℕ)
    (pair : ℕ → ℕ → Edge) (hk : ∀ e ∈ E, k e < n)
    (hl : (E.map l).Nodup) (hp : ∀ a b, k (pair a b) = a ∧ l (pair a b) = b)
    (he : ∀ e, pair (k e) (l e) = e) (v w : ℕ) :
    (∑ u : Fin n, if pair u v ∈ E then w else 0) = if v ∈ E.map l then w else 0 := by
  split_ifs with hv
  · obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hv
    let t : Fin n := ⟨k e, hk e hm⟩
    rw [Finset.sum_eq_single t]
    · exact ite_eq_left (by simpa only [t, he] using hm)
    · intro u _ hu
      refine ite_eq_right fun h => hu (Fin.ext ?_)
      have eq := List.inj_on_of_nodup_map hl h hm (hp u (l e)).2
      exact (hp u (l e)).1.symm.trans (congrArg k eq)
    · simp
  · exact Finset.sum_eq_zero fun u _ => ite_eq_right fun h => hv (List.mem_map.mpr
      ⟨_, h, (hp u v).2⟩)

private theorem totals {i : Input} (hi : WellFormed i) (g : ℕ → ℕ) (v : Fin i.1) :
    (∑ u : Fin i.1, pathFlow i g u v) = incoming i g v ∧
    (∑ u : Fin i.1, pathFlow i g v u) = outgoing i g v := by
  simp only [pathFlow, Finset.sum_filter, incoming, outgoing, total]
  constructor <;> rw [Finset.sum_comm] <;> refine Finset.sum_congr rfl fun j hj => ?_
  · obtain ⟨hb, hn, _⟩ := path_props hi (Finset.mem_range.mp hj)
    let p := (paths i).getD j []
    have h : (steps p).map Prod.snd = p.tail := List.map_snd_zip (by simp)
    conv_rhs => rw [← h]
    exact step_sum (E := steps p) Prod.fst Prod.snd Prod.mk
      (fun _ he => hb _ (List.of_mem_zip he).1) (by rw [h]; exact hn.tail)
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) _ _
  · obtain ⟨hb, hn, _⟩ := path_props hi (Finset.mem_range.mp hj)
    let p := (paths i).getD j []
    have h : (steps p).map Prod.fst = p.dropLast := by
      rw [zip_eq, List.map_fst_zip (by simp)]
    conv_rhs => rw [← h]
    exact step_sum (E := steps p) Prod.snd Prod.fst (fun a b => (b, a))
      (fun _ he => hb _ (List.mem_of_mem_tail (List.of_mem_zip he).2))
      (by rw [h]; exact hn.sublist (List.dropLast_sublist _))
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) _ _

private def balanced (i : Input) (g : ℕ → ℕ) (v : ℕ) :=
  v ≠ source i → v ≠ sink i → incoming i g v = outgoing i g v

private def valid (i : Input) (g : ℕ → ℕ) :=
  (∀ a ∈ i.2.1, pathFlow i g a.1 a.2.1 ≤ a.2.2) ∧
  (∀ p ∈ paths i, ∀ v ∈ p, balanced i g v) ∧
  need i + outgoing i g (sink i) ≤ incoming i g (sink i)

private theorem capacities {i : Input} (hi : WellFormed i) (g : ℕ → ℕ) :
    (∀ u v : Fin i.1, pathFlow i g u v ≤ capacity i u v) ↔
      ∀ a ∈ i.2.1, pathFlow i g a.1 a.2.1 ≤ a.2.2 := by
  have read {a : ℕ × ℕ × ℕ} (ha : a ∈ i.2.1) : capacity i a.1 a.2.1 = a.2.2 := by
    unfold capacity
    generalize h : List.find? _ _ = b
    cases b with
    | none => exact ((List.find?_eq_none.mp h a ha) (by simp)).elim
    | some b =>
      have eq := List.find?_some h
      simp only [decide_eq_true_eq] at eq
      have : b = a := List.inj_on_of_nodup_map hi.1.1 (List.mem_of_find?_eq_some h) ha
        (Prod.ext eq.1 eq.2)
      subst b
      rfl
  constructor
  · intro h a ha
    have hv := hi.1.2 (a.1, a.2.1) (List.mem_map_of_mem ha)
    exact (h ⟨_, hv.1⟩ ⟨_, hv.2.1⟩).trans_eq (read ha)
  · intro h u v
    by_cases he : (u.val, v.val) ∈ arcs i
    · obtain ⟨a, ha, eq⟩ := List.mem_map.mp he
      change (a.1, a.2.1) = _ at eq
      rw [← show a.1 = u.val from congrArg Prod.fst eq,
        ← show a.2.1 = v.val from congrArg Prod.snd eq, read ha]
      exact h a ha
    · have : pathFlow i g u v = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
        exact (he ((path_props hi (Finset.mem_range.mp hj)).2.2 _ hj')).elim
      rw [this]
      exact Nat.zero_le _

private theorem balances {i : Input} (hi : WellFormed i) (g : ℕ → ℕ) :
    (∀ v : Fin i.1, balanced i g v) ↔ ∀ p ∈ paths i, ∀ v ∈ p, balanced i g v := by
  constructor
  · exact fun h p hp v hv => h ⟨v, (hi.2.2.2.2.2.1 p hp).1 v hv⟩
  · intro h v
    by_cases hv : ∃ p ∈ paths i, v.val ∈ p
    · obtain ⟨p, hp, hm⟩ := hv
      exact h p hp v hm
    intro _ _
    refine Finset.sum_congr rfl fun j hj => ?_
    have hm : v.val ∉ (paths i).getD j [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Finset.mem_range.mp hj)]
      exact fun he => hv ⟨_, List.getElem_mem _, he⟩
    rw [ite_eq_right (fun he => hm (List.mem_of_mem_tail he)),
      ite_eq_right (fun he => hm (List.dropLast_subset _ he))]

private theorem feasible_iff {i : Input} (hi : WellFormed i) :
    PathConstrainedNetworkFlowFeasible i ↔ ∃ g, valid i g := by
  simp only [PathConstrainedNetworkFlowFeasible, IsFeasibleFlow, le_sub_iff_add_le,
    ← Nat.cast_sum, ← Nat.cast_add, Nat.cast_le, Nat.cast_inj, Nat.cast_nonneg, implies_true,
    true_and, Fin.ext_iff, ne_eq, (totals hi _ _).1, (totals hi _ _).2]
  have h (g : ℕ → ℕ) : valid i g ↔
      ((∀ u v : Fin i.1, pathFlow i g u v ≤ capacity i u v) ∧
        ∀ v : Fin i.1, balanced i g v) ∧
      need i + outgoing i g (sink i) ≤ incoming i g (sink i) := by
    rw [capacities hi, balances hi, and_assoc]
    rfl
  simp only [h, balanced, source, sink, need, exists_prop, and_iff_right hi.2.2.1,
    and_iff_right hi.2.2.2.1]
  apply exists_congr
  intro g
  have ht := totals hi g ⟨_, hi.2.2.2.1⟩
  dsimp only at ht
  rw [ht.1, ht.2]

/-! ### Polynomial-time tests on canonical encodings -/

section
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

private def Check (P : A → Prop) : Prop :=
  ∃ f : A → Bool, PolyRaw f ∧ ∀ a, f a = true ↔ P a

private theorem Check.congr {P Q : A → Prop} (h : Check P) (e : ∀ a, P a ↔ Q a) : Check Q :=
  (funext fun a => propext (e a) : P = Q) ▸ h

private theorem Check.and {P Q : A → Prop} (hp : Check P) (hq : Check Q) :
    Check fun a => P a ∧ Q a := by
  obtain ⟨_, h, e⟩ := hp
  obtain ⟨_, k, d⟩ := hq
  exact ⟨_, boolOp Bool.and h k, fun a => by rw [Bool.and_eq_true, e, d]⟩

private theorem Check.not {P : A → Prop} (hp : Check P) : Check fun a => ¬P a := by
  obtain ⟨_, h, e⟩ := hp
  exact ⟨_, h.ite (const false) (const true), fun a => by simp [← e a]⟩

private theorem Check.imp {P Q : A → Prop} (hp : Check P) (hq : Check Q) :
    Check fun a => P a → Q a :=
  (hp.and hq.not).not.congr fun _ => by tauto

private theorem Check.branch {P : A → Prop} [DecidablePred P] {f g : A → B}
    (hp : Check P) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => if P a then f a else g a := by
  obtain ⟨_, h, e⟩ := hp
  exact (h.ite hf hg).congr fun a => by simp only [e]

private theorem eqTest {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Check fun a => f a = g a :=
  ⟨_, (hf.pair hg).comp natEq, fun _ => by simp⟩

private theorem ltTest {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Check fun a => f a < g a :=
  ⟨_, (hf.pair hg).comp natLt, fun _ => by simp⟩

private theorem leTest {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Check fun a => f a ≤ g a := (ltTest hg hf).not.congr fun _ => not_lt

private theorem addRaw : PolyRaw fun p : ℕ × ℕ => p.1 + p.2 :=
  ⟨_, polyEncodeAdd polyFirstFrame polyAfterFrame, fun p => by simp [encode_prod]⟩

private theorem sumRaw : PolyRaw fun l : List ℕ => l.sum := by
  refine ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame, ?_⟩
  intro l
  simp [Partition.reduceToSubsetSum, Karp.encodeSS]

private theorem allTest {L : A → List B} {P : A → B → Prop} (hl : PolyRaw L)
    (hp : Check fun z : A × B => P z.1 z.2) : Check fun a => ∀ b ∈ L a, P a b := by
  classical
  have h := hl.listFlatMap (f := fun a b => if P a b then [] else [(0 : ℕ)])
    (hp.branch nil (const [0]))
  refine (eqTest (h.comp PolyRaw.length) (const 0)).congr fun a => ?_
  rw [List.length_eq_zero_iff]
  simp [List.flatMap_eq_nil_iff]

private theorem tailRaw : PolyRaw fun l : List B => l.tail := by
  refine ⟨_, polyAfterFrame, fun l => ?_⟩
  cases l <;> simp [encode_cons, encode_nil]

private theorem getRaw (b : B) : PolyRaw fun p : List B × ℕ => p.1.getD p.2 b := by
  have hh : PolyRaw fun l : List B => (l ++ [b]).headD b := by
    obtain ⟨_, h, e⟩ := (PolyRaw.id (α := List B)).append (const [b])
    refine ⟨_, h.comp polyFirstFrame, fun l => ?_⟩
    simp only [Function.comp_apply, e]
    cases l <;> simp [encode_cons]
  refine (dropTakeOne.comp hh).congr fun p => ?_
  have e : (p.1.drop p.2)[0]? = p.1[p.2]? := by simp
  rw [List.getD_eq_getElem?_getD, ← e]
  cases p.1.drop p.2 <;> simp

private theorem stepsRaw : PolyRaw steps := (PolyRaw.id.pair tailRaw).comp zip

private theorem dropLastRaw : PolyRaw (List.dropLast : List ℕ → List ℕ) := by
  refine (stepsRaw.listMap (f := fun _ e => e.1) (snd.comp fst)).congr fun p => ?_
  rw [zip_eq, List.map_fst_zip (by simp)]

private def EqCheck (B : Type) [BitstringEncoding B] := Check fun z : B × B => z.1 = z.2

private theorem natCheck : EqCheck ℕ := eqTest fst snd

private theorem edgeCheck : EqCheck Edge :=
  ((eqTest (fst.comp fst) (snd.comp fst)).and
    (eqTest (fst.comp snd) (snd.comp snd))).congr fun _ => Prod.ext_iff.symm

private theorem EqCheck.test (h : EqCheck B) {f g : A → B} (hf : PolyRaw f) (hg : PolyRaw g) :
    Check fun a => f a = g a := by
  obtain ⟨_, h, e⟩ := h
  exact ⟨_, (hf.pair hg).comp h, fun a => e (f a, g a)⟩

private theorem EqCheck.mem (h : EqCheck B) {L : A → List B} {f : A → B}
    (hf : PolyRaw f) (hl : PolyRaw L) : Check fun a => f a ∈ L a := by
  refine (allTest (P := fun a b => b ≠ f a) hl (h.test snd (fst.comp hf)).not).not.congr ?_
  simp

private theorem EqCheck.nodup (h : EqCheck B) :
    Check fun l : List B => l.Nodup := by
  classical
  have ct : PolyRaw fun z : List B × B => z.1.count z.2 := by
    have hm := (fst (α := List B) (β := B)).listMap
      (f := fun z b => if b = z.2 then (1 : ℕ) else 0)
      ((h.test snd (fst.comp snd)).branch (const 1) (const 0))
    refine (hm.comp sumRaw).congr ?_
    rintro ⟨l, b⟩
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq, ih,
        add_comm]
  exact (allTest (P := fun l b => l.count b = 1) PolyRaw.id (eqTest ct (const 1))).congr
    fun _ => List.nodup_iff_count_eq_one.symm

private theorem Check.comp {P : B → Prop} (hp : Check P) {f : A → B} (hf : PolyRaw f) :
    Check fun a => P (f a) := by
  obtain ⟨_, h, e⟩ := hp
  exact ⟨_, hf.comp h, fun _ => e _⟩

private theorem sumRange {L : A → List B} {f : A → ℕ → ℕ} (hl : PolyRaw L)
    (hf : PolyRaw fun z : A × ℕ => f z.1 z.2) :
    PolyRaw fun a => ∑ j ∈ Finset.range (L a).length, f a j := by
  refine (((hl.comp rangeLength).listMap (f := f) hf).comp sumRaw).congr fun a => ?_
  rw [← List.sum_toFinset (f a) List.nodup_range, List.toFinset_range]

end

private abbrev Rec := ℕ × ℕ × ℕ
private abbrev Cert := List ℕ
private abbrev amounts (c : Cert) (j : ℕ) := c.getD j 0

private theorem pathListRaw : PolyRaw paths :=
  (((snd.comp snd).comp snd).comp snd).comp fst

private theorem recordRaw : PolyRaw fun i : Input => i.2.1 := snd.comp fst

private theorem arcsRaw : PolyRaw arcs :=
  recordRaw.listMap (f := fun _ (a : Rec) => (a.1, a.2.1))
    ((snd.comp fst).pair ((snd.comp snd).comp fst))

private theorem wfPaths : Check fun i : Input => ∀ p ∈ paths i,
    (∀ v ∈ p, v < i.1) ∧ 0 < p.length ∧ p.Nodup ∧ ∀ e ∈ steps p, e ∈ arcs i := by
  have hp := snd (α := Input) (β := List ℕ)
  have hv := allTest (P := fun (z : Input × List ℕ) v => v < z.1.1) hp
    (ltTest snd ((fst.comp fst).comp fst))
  have he := allTest (P := fun (z : Input × List ℕ) e => e ∈ arcs z.1) (hp.comp stepsRaw)
    (edgeCheck.mem snd ((fst.comp fst).comp arcsRaw))
  exact allTest (P := fun (i : Input) (p : List ℕ) => (∀ v ∈ p, v < i.1) ∧
    0 < p.length ∧ p.Nodup ∧ ∀ e ∈ steps p, e ∈ arcs i) pathListRaw
    (hv.and ((ltTest (const 0) (hp.comp PolyRaw.length)).and ((natCheck.nodup.comp hp).and he)))

private theorem wfTest : Check WellFormed := by
  have he := snd (α := Input) (β := Edge)
  have hs : PolyRaw source := (snd.comp snd).comp fst
  have ht : PolyRaw sink := ((snd.comp snd).comp snd).comp fst
  have hr : PolyRaw need := (((snd.comp snd).comp snd).comp snd).comp snd
  have hed := allTest (P := fun (i : Input) (e : Edge) =>
    e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) arcsRaw
    ((ltTest (he.comp fst) (fst.comp fst)).and
      ((ltTest (he.comp snd) (fst.comp fst)).and (eqTest (he.comp fst) (he.comp snd)).not))
  have hpos := allTest (P := fun _ (a : Rec) => 0 < a.2.2) recordRaw
    (ltTest (const 0) ((snd.comp snd).comp snd))
  change Check fun i => WellFormed i
  simp only [WellFormed, path_iff]
  exact ((edgeCheck.nodup.comp arcsRaw).and hed).and (hpos.and
    ((ltTest hs fst).and ((ltTest ht fst).and ((eqTest hs ht).not.and
      (wfPaths.and (ltTest (const 0) hr))))))

section
variable {A : Type} [BitstringEncoding A] {i : A → Input} {c : A → Cert} {v : A → ℕ}

private theorem totalRaw (hi : PolyRaw i) (hc : PolyRaw c) (hv : PolyRaw v)
    {f : List ℕ → List ℕ} (hf : PolyRaw f) :
    PolyRaw fun a => total (i a) (amounts (c a)) f (v a) := by
  have hp := hi.comp pathListRaw
  unfold total amounts
  refine sumRange (f := fun a j => if v a ∈ f ((paths (i a)).getD j []) then
    (c a).getD j 0 else 0) hp ?_
  exact (natCheck.mem (fst.comp hv) ((((fst.comp hp).pair snd).comp (getRaw [])).comp hf)).branch
    (((fst.comp hc).pair snd).comp (getRaw 0)) (const 0)

private theorem flowRaw {u : A → ℕ} (hi : PolyRaw i) (hc : PolyRaw c) (hu : PolyRaw u)
    (hv : PolyRaw v) : PolyRaw fun a => pathFlow (i a) (amounts (c a)) (u a) (v a) := by
  simp only [pathFlow, Finset.sum_filter]
  have hp := hi.comp pathListRaw
  refine sumRange (f := fun a j => if (u a, v a) ∈ steps ((paths (i a)).getD j []) then
    (c a).getD j 0 else 0) hp ?_
  exact (edgeCheck.mem (fst.comp (hu.pair hv))
    ((((fst.comp hp).pair snd).comp (getRaw [])).comp stepsRaw)).branch
      (((fst.comp hc).pair snd).comp (getRaw 0)) (const 0)

private theorem balanceTest (hi : PolyRaw i) (hc : PolyRaw c) (hv : PolyRaw v) :
    Check fun a => balanced (i a) (amounts (c a)) (v a) := by
  have hs := ((hi.comp snd).comp snd).comp fst
  have ht := (((hi.comp snd).comp snd).comp snd).comp fst
  exact (eqTest hv hs).not.imp ((eqTest hv ht).not.imp
    (eqTest (totalRaw hi hc hv tailRaw) (totalRaw hi hc hv dropLastRaw)))

end

private theorem verifyTest : Check fun z : Input × Cert =>
    WellFormed z.1 ∧ valid z.1 (amounts z.2) := by
  have hi := fst (α := Input) (β := Cert)
  have hc := snd (α := Input) (β := Cert)
  have ht := (((hi.comp snd).comp snd).comp snd).comp fst
  have hr := ((((hi.comp snd).comp snd).comp snd).comp snd).comp snd
  have ha := allTest (P := fun (z : Input × Cert) (a : Rec) =>
      pathFlow z.1 (amounts z.2) a.1 a.2.1 ≤ a.2.2) (hi.comp recordRaw)
    (leTest (flowRaw (fst.comp hi) (fst.comp hc) (snd.comp fst) ((snd.comp snd).comp fst))
      ((snd.comp snd).comp snd))
  have hb := allTest (P := fun (z : Input × Cert) (p : List ℕ) =>
    ∀ v ∈ p, balanced z.1 (amounts z.2) v) (hi.comp pathListRaw)
    (allTest (P := fun (z : (Input × Cert) × List ℕ) v => balanced z.1.1 (amounts z.1.2) v) snd
      (balanceTest ((fst.comp fst).comp hi) ((fst.comp fst).comp hc) snd))
  have hv := leTest ((hr.pair (totalRaw hi hc ht dropLastRaw)).comp addRaw)
    (totalRaw hi hc ht tailRaw)
  exact (wfTest.comp hi).and (ha.and (hb.and hv))

private theorem canonical : PolyCanonical Input := by
  have hn := polyCanonical_nat
  have h := polyCanonical_prod hn (polyCanonical_prod hn hn)
  exact polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list h) (polyCanonical_prod hn
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list (polyCanonical_list hn)) hn))))

private theorem decodable : PolyDecodable Input := by
  have hn := polyDecodable_nat
  have h := polyDecodable_prod hn (polyDecodable_prod hn hn)
  exact polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list h) (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn)) hn))))

private def bound (i : Input) := (i.2.1.map fun a => a.2.2).sum

private theorem bounds : ∃ p : Polynomial ℕ, ∀ {x : Bits} {i : Input}, bitDecode x = some i →
    (paths i).length ≤ p.eval x.length ∧ (bound i).size ≤ p.eval x.length := by
  have hb : PolyRaw bound := (recordRaw.listMap (f := fun _ (a : Rec) => a.2.2)
    ((snd.comp snd).comp snd)).comp sumRaw
  obtain ⟨_, hc, ec⟩ := canonical
  obtain ⟨_, hd, ed⟩ := pathListRaw.pair hb
  obtain ⟨p, hp⟩ := (hc.comp hd).length_bound
  refine ⟨p, fun {x i} hx => ?_⟩
  have h := hp x
  rw [Function.comp_apply, ec x i hx, ed, encode_pair, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode] at h
  have := length_le_encode_list (paths i)
  omega

-- Amounts on paths with no arcs are unconstrained. Truncating them does not change any flow.
private theorem certificate {i : Input} (hi : WellFormed i)
    (hf : PathConstrainedNetworkFlowFeasible i) :
    ∃ c : Cert, (bitEncode c).length ≤ (paths i).length * (2 * (bound i).size + 1) ∧
      valid i (amounts c) := by
  obtain ⟨g, hg⟩ := (feasible_iff hi).mp hf
  let c := (List.range (paths i).length).map fun j => min (g j) (bound i)
  have same (u v : ℕ) : pathFlow i (amounts c) u v = pathFlow i g u v := by
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hj', he⟩ := Finset.mem_filter.mp hj
    have hjl := Finset.mem_range.mp hj'
    have hm := (path_props hi hjl).2.2 _ he
    obtain ⟨a, ha, hk⟩ := List.mem_map.mp hm
    have h₁ : g j ≤ pathFlow i g u v := Finset.single_le_sum (fun b _ => Nat.zero_le (g b)) hj
    have h₂ : pathFlow i g u v ≤ a.2.2 := by
      rw [← show a.1 = u from congrArg Prod.fst hk, ← show a.2.1 = v from congrArg Prod.snd hk]
      exact hg.1 a ha
    have h₃ : a.2.2 ≤ bound i := List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem ha)
    simp [amounts, c, List.getD_eq_getElem?_getD, hjl, min_eq_left (h₁.trans (h₂.trans h₃))]
  have sameTotals (v : Fin i.1) : incoming i (amounts c) v = incoming i g v ∧
      outgoing i (amounts c) v = outgoing i g v := by
    rw [← (totals hi _ _).1, ← (totals hi _ _).1, ← (totals hi _ _).2, ← (totals hi _ _).2]
    simp only [same, and_self]
  refine ⟨c, ?_, fun a ha => by rw [same]; exact hg.1 a ha, ?_, ?_⟩
  · have hs : ∀ a ∈ c, a.size ≤ (bound i).size := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      exact Nat.size_le_size (min_le_right _ _)
    simpa only [c, List.length_map, List.length_range] using list_nat_encode_length_le c _ hs
  · rw [← balances hi]
    intro v
    unfold balanced
    rw [(sameTotals v).1, (sameTotals v).2]
    exact (balances hi g).mpr hg.2.1 v
  · have ht := sameTotals ⟨_, hi.2.2.2.1⟩
    dsimp only at ht
    unfold sink
    rw [ht.1, ht.2]
    exact hg.2.2

private theorem pairDecode (x w : Bits) : bitDecode (α := Input × Cert) (delimit x ++ w) =
    (bitDecode (α := Input) x).bind fun i => (bitDecode (α := Cert) w).map fun c => (i, c) := by
  rw [Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  rfl

private theorem memNP : pathConstrainedNetworkFlowDec ∈ NP := by
  obtain ⟨f, h, e⟩ := verifyTest
  have hd := h.decodeElim (polyCanonical_prod canonical (polyCanonical_list polyCanonical_nat))
    (polyDecodable_prod decodable (polyDecodable_list polyDecodable_nat)) false
  have hp : PolyRaw fun z : Bits × Bits => delimit z.1 ++ z.2 :=
    (fst.comp (of_bits StreamScan.polyDelimit)).append snd
  obtain ⟨p, hb⟩ := bounds
  refine ⟨p * (2 * p + 1), _, hp.isPolyTime.comp hd, fun x => ?_⟩
  simp only [Function.comp_apply, pairDecode, pathConstrainedNetworkFlowDec]
  cases hx : bitDecode (α := Input) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq, Option.bind_some]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨c, hc, hv⟩ := certificate hi hf
      obtain ⟨hl, hs⟩ := hb hx
      refine ⟨bitEncode c, hc.trans ?_, ?_⟩
      · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_ofNat]
        exact Nat.mul_le_mul hl (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _)
      · simpa using (e (i, c)).mpr ⟨hi, hv⟩
    · rintro ⟨w, _, hw⟩
      cases hw' : bitDecode (α := Cert) w with
      | none => simp [hw'] at hw
      | some c =>
        have h' := (e (i, c)).mp (by simpa [hw'] using hw)
        exact ⟨h'.1, (feasible_iff h'.1).mpr ⟨_, h'.2⟩⟩

/-! ### A unit-capacity network for independent set -/

open Karp

-- Each vertex has its own resource, and each edge gives one more to its two endpoints.
private def resources (n : ℕ) (b : Bits) : List Edge :=
  (List.range n).map (fun v => (v, v)) ++
    (((pairs n).zip b).filter Prod.snd).map Prod.fst

private def touches (v : ℕ) (e : Edge) : Bool := (v == e.1) || (v == e.2)

private def slots (L : List Edge) (v : ℕ) :=
  (L.zipIdx.filter fun p => touches v p.1).map Prod.snd

private def block (j : ℕ) := [j + j + 2, j + j + 3]
private def middle (L : List Edge) (v : ℕ) := (slots L v).flatMap block
private def route (L : List Edge) (v : ℕ) := 0 :: (middle L v ++ [1])
private def order (L : List Edge) := L.length + L.length + 2
private def complete (m : ℕ) := ((List.range m).product (List.range m)).filter fun e => e.1 != e.2

private def network (k n : ℕ) (L : List Edge) : Input :=
  (order L, (complete (order L)).map (fun e => (e.1, e.2, 1)), 0, 1,
    (List.range n).map (route L), k)

private theorem mem_slots {L : List Edge} {v j : ℕ} :
    j ∈ slots L v ↔ ∃ e, L[j]? = some e ∧ touches v e = true := by
  simp [slots, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?, Prod.exists]

private theorem slot_of_mem {L : List Edge} {v : ℕ} {e : Edge} (he : e ∈ L)
    (hv : touches v e = true) : ∃ j ∈ slots L v, L[j]? = some e := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  exact ⟨j, mem_slots.mpr ⟨_, List.getElem?_eq_getElem hj, hv⟩, List.getElem?_eq_getElem hj⟩

private theorem privateSlot {v n : ℕ} (hv : v < n) (b : Bits) :
    ∃ j, j ∈ slots (resources n b) v := by
  have hm : (v, v) ∈ resources n b := List.mem_append_left _
    (List.mem_map_of_mem (List.mem_range.mpr hv))
  obtain ⟨j, hj, _⟩ := slot_of_mem (v := v) hm (by simp [touches])
  exact ⟨j, hj⟩

private theorem shared {n : ℕ} {b : Bits} (hb : b.length = (pairs n).length)
    {u v : ℕ} (hne : u ≠ v) :
    (∃ j ∈ slots (resources n b) u, j ∈ slots (resources n b) v) ↔
      adjBits n b u v = true := by
  let E := (pairs n).zip b
  have hd : (E.map Prod.fst).Nodup := by
    rw [show E.map Prod.fst = pairs n from List.map_fst_zip hb.ge]
    exact pairs_nodup n
  constructor
  · rintro ⟨j, hu, hv⟩
    obtain ⟨e, he, hu⟩ := mem_slots.mp hu
    obtain ⟨d, hd', hv⟩ := mem_slots.mp hv
    obtain rfl := Option.some.inj (hd'.symm.trans he)
    have hm := List.mem_of_getElem? hd'
    simp only [touches, Bool.or_eq_true, beq_iff_eq] at hu hv
    rcases List.mem_append.mp hm with h | h
    · obtain ⟨w, _, eq⟩ := List.mem_map.mp h
      subst d
      simp_all
    · obtain ⟨⟨⟨a, c⟩, t⟩, hm', rfl⟩ := List.mem_map.mp h
      obtain ⟨hzip, ht⟩ := List.mem_filter.mp hm'
      change t = true at ht
      subst t
      have hac := (mem_pairs.mp (List.of_mem_zip hzip).1).1
      have eq : (min u v, max u v) = (a, c) := by
        change u = a ∨ u = c at hu
        change v = a ∨ v = c at hv
        apply Prod.ext <;> dsimp <;> omega
      rw [adjBits, eq, KGVerify.lookup_of_mem hd hzip]
      rfl
  · intro h
    have hl : E.lookup (min u v, max u v) = some true := by
      simpa [adjBits, Option.getD_eq_iff, E] using h
    obtain ⟨xs, ys, he, _⟩ := List.lookup_eq_some_iff.mp hl
    have hm : (min u v, max u v) ∈ resources n b := by
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨((min u v, max u v), true), List.mem_filter.mpr
        ⟨show ((min u v, max u v), true) ∈ E by rw [he]; simp, rfl⟩, rfl⟩
    have touch (a : ℕ) (ha : a = u ∨ a = v) : touches a (min u v, max u v) = true := by
      simp only [touches, Bool.or_eq_true, beq_iff_eq]; omega
    obtain ⟨j, hj, hj'⟩ := slot_of_mem hm (touch u (.inl rfl))
    exact ⟨j, hj, mem_slots.mpr ⟨_, hj', touch v (.inr rfl)⟩⟩

private theorem block_inj {j k x : ℕ} (hx : x ∈ block j) (hy : x ∈ block k) : j = k := by
  simp [block] at hx hy
  omega

private theorem middle_bounds {L : List Edge} {v x : ℕ} (h : x ∈ middle L v) :
    1 < x ∧ x < order L := by
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨e, he, _⟩ := mem_slots.mp hj
  have := (List.getElem?_eq_some_iff.mp he).1
  simp [block] at hx
  unfold order
  omega

private theorem route_nodup (L : List Edge) (v : ℕ) : (route L v).Nodup := by
  have hs : (slots L v).Nodup := (List.nodup_zipIdx_map_snd L).sublist
    (List.filter_sublist.map _)
  have hm : (middle L v).Nodup := List.nodup_flatMap.mpr
    ⟨fun j _ => by simp [block], hs.imp fun h _ hx hy => h (block_inj hx hy)⟩
  have h0 : 0 ∉ middle L v := fun h => by have := (middle_bounds h).1; omega
  have h1 : 1 ∉ middle L v := fun h => by have := (middle_bounds h).1; omega
  have hne : ∀ a ∈ middle L v, a ≠ 1 := fun _ h eq => h1 (eq ▸ h)
  simpa [route, List.nodup_append, h0, hm] using hne

private theorem mem_complete {m : ℕ} {e : Edge} :
    e ∈ complete m ↔ e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2 := by
  cases e
  simp [complete, and_assoc]

private theorem network_wf {k : ℕ} (hk : 0 < k) (n : ℕ) (L : List Edge) :
    WellFormed (network k n L) := by
  have ha : arcs (network k n L) = complete (order L) := by
    simp [arcs, network, List.map_map, Function.comp_def]
  have ht : 1 < order L := by unfold order; omega
  unfold WellFormed
  rw [ha]
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, fun _ h => mem_complete.mp h⟩,
    ?_, Nat.zero_lt_of_lt ht, ht, Nat.zero_ne_one, ?_, hk⟩
  · intro a ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    exact Nat.zero_lt_one
  · intro p hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
    have hb : ∀ x ∈ route L v, x < order L := by
      intro x hx
      simp only [route, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · omega
      · exact (middle_bounds hx).2
      · exact ht
    have hn := route_nodup L v
    refine ⟨hb, (path_iff _ _).mpr ⟨by simp [route], hn, (chain_iff _ _).mp ?_⟩⟩
    apply List.Pairwise.isChain
    exact hn.imp_of_mem fun hx hy h => mem_complete.mpr ⟨hb _ hx, hb _ hy, h⟩

private theorem block_step {L : List Edge} {v j : ℕ} (hj : j ∈ slots L v) :
    (j + j + 2, j + j + 3) ∈ steps (route L v) := by
  suffices ∀ (l : List ℕ) (s : ℕ), j ∈ l →
      (j + j + 2, j + j + 3) ∈ steps (s :: (l.flatMap block ++ [1])) from
    this _ _ hj
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro s h
    simp only [List.flatMap_cons, block, List.cons_append, List.nil_append, steps,
      List.tail_cons, List.zip_cons_cons, List.mem_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr (.inl rfl)
    · exact .inr (.inr (ih _ h))

private theorem route_dropLast (L : List Edge) (v : ℕ) :
    (route L v).dropLast = 0 :: middle L v := by
  rw [route, ← List.cons_append, List.dropLast_concat]

private theorem share_step {n u v : ℕ} {b : Bits} {a : Edge}
    (hb : b.length = (pairs n).length) (hu : u < n) (hne : u ≠ v)
    (eu : a ∈ steps (route (resources n b) u)) (ev : a ∈ steps (route (resources n b) v)) :
    adjBits n b u v = true := by
  let L := resources n b
  have e {w : ℕ} (h : a ∈ steps (route L w)) :
      (a.1 = 0 ∨ a.1 ∈ middle L w) ∧ (a.2 ∈ middle L w ∨ a.2 = 1) := by
    rw [zip_eq, route_dropLast] at h
    simpa [route] using List.of_mem_zip h
  have em : a.1 ∈ middle L u ∨ a.2 ∈ middle L u := by
    obtain ⟨j, hj⟩ := privateSlot hu b
    have hm : middle L u ≠ [] := by
      have : j + j + 2 ∈ middle L u := List.mem_flatMap.mpr ⟨j, hj, by simp [block]⟩
      exact List.ne_nil_of_mem this
    rw [zip_eq, route_dropLast, route, List.tail_cons] at eu
    generalize middle L u = l at eu hm ⊢
    cases l with
    | nil => contradiction
    | cons x xs =>
      rw [List.cons_append, List.zip_cons_cons, List.mem_cons] at eu
      rcases eu with rfl | eu
      · exact .inr (by simp)
      · exact .inl (List.of_mem_zip eu).1
  have both : ∃ x ∈ middle L u, x ∈ middle L v := by
    rcases em with h | h
    · exact ⟨_, h, (e ev).1.resolve_left (by have := (middle_bounds h).1; omega)⟩
    · exact ⟨_, h, (e ev).2.resolve_right (by have := (middle_bounds h).1; omega)⟩
  obtain ⟨x, hx, hy⟩ := both
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨k, hk, hy⟩ := List.mem_flatMap.mp hy
  obtain rfl := block_inj hx hy
  exact (shared hb hne).mp ⟨_, hj, hk⟩

private def users (n : ℕ) (L : List Edge) (a : Edge) :=
  (Finset.range n).filter fun j => a ∈ steps (route L j)

private theorem network_valid {k n : ℕ} {L : List Edge} (hk : 0 < k) (g : ℕ → ℕ) :
    valid (network k n L) g ↔
      (∀ a, ∑ j ∈ users n L a, g j ≤ 1) ∧ k ≤ ∑ j ∈ Finset.range n, g j := by
  let i := network k n L
  have hl : (paths i).length = n := by simp [i, paths, network]
  have hj (j : ℕ) (h : j ∈ Finset.range n) : (paths i).getD j [] = route L j := by
    simp [paths, i, network, List.getD_eq_getElem?_getD, Finset.mem_range.mp h]
  have hc : (∀ a ∈ i.2.1, pathFlow i g a.1 a.2.1 ≤ a.2.2) ↔
      (∀ a, ∑ j ∈ users n L a, g j ≤ 1) := by
    have hflow (u v : ℕ) : pathFlow i g u v = ∑ j ∈ users n L (u, v), g j := by
      unfold pathFlow users
      rw [hl]
      congr 1
      exact Finset.filter_congr fun j h => by rw [hj j h]
    constructor
    · rintro h ⟨u, v⟩
      by_cases ha : (u, v) ∈ complete (order L)
      · rw [← hflow]
        exact h (u, v, 1) (List.mem_map_of_mem (f := fun e : Edge => (e.1, e.2, 1)) ha)
      · have hempty : users n L (u, v) = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun j hm => ?_
          obtain ⟨hr, he⟩ := Finset.mem_filter.mp hm
          have hp := path_props (network_wf hk n L) (j := j)
            (by rw [hl]; exact Finset.mem_range.mp hr)
          change _ ∈ steps (route L j) at he
          rw [← hj j hr] at he
          have ha' := hp.2.2 _ he
          exact ha (by simpa [arcs, network, List.map_map, Function.comp_def] using ha')
        simp [hempty]
    · intro h a ha
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
      rw [hflow]
      exact h e
  have hbal (v : ℕ) : balanced i g v := by
    intro hs ht
    change v ≠ 0 at hs
    change v ≠ 1 at ht
    unfold incoming outgoing total
    rw [hl]
    refine Finset.sum_congr rfl fun j h => ?_
    rw [hj j h]
    rw [route_dropLast]
    simp [route, hs, ht]
  have hnet : need i + outgoing i g (sink i) = k ∧
      incoming i g (sink i) = ∑ j ∈ Finset.range n, g j := by
    change k + total i g List.dropLast 1 = k ∧ total i g List.tail 1 = _
    unfold total
    rw [hl, Nat.add_eq_left]
    constructor
    · refine Finset.sum_eq_zero fun j h => ?_
      rw [hj j h]
      have hm : 1 ∉ middle L j := fun h => (Nat.lt_irrefl _ (middle_bounds h).1)
      rw [route_dropLast]
      simp [hm]
    · refine Finset.sum_congr rfl fun j h => ?_
      rw [hj j h]
      simp [route]
  change valid i g ↔ _
  rw [valid, hc, hnet.1, hnet.2, and_iff_right (show ∀ p ∈ paths i, ∀ v ∈ p, balanced i g v
    from fun _ _ _ _ => hbal _)]

private theorem cover {n : ℕ} {b : Bits} (hb : b.length = (pairs n).length)
    {g : ℕ → ℕ} (h : ∀ a, ∑ j ∈ users n (resources n b) a, g j ≤ 1) :
    ∃ s : Finset (Fin n), (toGraph n b).IsIndepSet s ∧ (∑ j ∈ Finset.range n, g j) ≤ s.card := by
  let s := Finset.univ.filter fun v : Fin n => g v ≠ 0
  have mem {j v : ℕ} (hv : v < n) (hj : j ∈ slots (resources n b) v) :
      v ∈ users n (resources n b) (j + j + 2, j + j + 3) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, block_step hj⟩
  refine ⟨s, ?_, ?_⟩
  · intro u hu v hv hne hadj
    have gu : g u ≠ 0 := (Finset.mem_filter.mp hu).2
    have gv : g v ≠ 0 := (Finset.mem_filter.mp hv).2
    have hne' := Fin.val_ne_of_ne hne
    obtain ⟨j, hj, hj'⟩ := (shared hb hne').mpr hadj.2
    have hsub : {u.val, v.val} ⊆ users n (resources n b) (j + j + 2, j + j + 3) := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        And.intro (mem u.isLt hj) (mem v.isLt hj')
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => Nat.zero_le (g x))).trans (h _)
    rw [Finset.sum_pair hne'] at hle
    omega
  · rw [← Fin.sum_univ_eq_sum_range]
    have eq : s.card = ∑ v : Fin n, if g v ≠ 0 then (1 : ℕ) else 0 := by
      rw [← Finset.sum_filter]
      simp [s]
    rw [eq]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨j, hj⟩ := privateSlot v.isLt b
    have hv := (Finset.single_le_sum (fun x _ => Nat.zero_le (g x)) (mem v.isLt hj)).trans (h _)
    split <;> omega

private theorem pack {n : ℕ} {b : Bits} (hb : b.length = (pairs n).length)
    {s : Finset (Fin n)} (hs : (toGraph n b).IsIndepSet s) :
    ∃ g : ℕ → ℕ, (∀ a, ∑ j ∈ users n (resources n b) a, g j ≤ 1) ∧
      s.card = ∑ j ∈ Finset.range n, g j := by
  let g : ℕ → ℕ := fun j => if j ∈ s.image Fin.val then 1 else 0
  refine ⟨g, fun a => ?_, ?_⟩
  · simp only [g, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu, hu'⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv, hv'⟩ := Finset.mem_filter.mp hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv'
    by_contra hne
    have hij : i ≠ j := fun e => hne (congrArg Fin.val e)
    exact hs hi hj hij ⟨hij,
      share_step hb i.isLt hne (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2⟩
  · rw [← Fin.sum_univ_eq_sum_range]
    simp [g, Fin.val_inj]

private theorem network_correct {k n : ℕ} {b : Bits} (hk : 0 < k)
    (hb : b.length = (pairs n).length) :
    pathConstrainedNetworkFlowDec (bitEncode (network k n (resources n b))) = true ↔
      ∃ s, (toGraph n b).IsNIndepSet k s := by
  have hw := network_wf hk n (resources n b)
  simp only [pathConstrainedNetworkFlowDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right hw, feasible_iff hw, network_valid hk]
  constructor
  · rintro ⟨g, h, hsum⟩
    obtain ⟨s, hs, hle⟩ := cover hb h
    obtain ⟨t, ht, he⟩ := Finset.exists_subset_card_eq (hsum.trans hle)
    exact ⟨t, fun _ hu _ hv => hs (ht hu) (ht hv), he⟩
  · rintro ⟨s, hs⟩
    obtain ⟨g, h, eq⟩ := pack hb hs.isIndepSet
    exact ⟨g, h, (hs.card_eq.symm.trans eq).le⟩

/-! ### Polynomial-time construction -/

private theorem filterRaw {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {L : A → List B} {p : A → B → Bool} (hl : PolyRaw L)
    (hp : PolyRaw fun z : A × B => p z.1 z.2) :
    PolyRaw fun a => (L a).filter (p a) := by
  refine (hl.listFlatMap (f := fun a b => if p a b then [b] else [])
    (hp.ite snd.singleton nil)).congr fun a => ?_
  induction L a with
  | nil => rfl
  | cons x l ih => cases h : p a x <;> simp [h, ih]

private theorem reverseRaw : PolyRaw (List.reverse : List ℕ → List ℕ) := by
  have step : PolyRaw fun z : List ℕ × ℕ => z.2 :: z.1 := snd.cons fst
  have eq (l c : List ℕ) : l.foldl (fun xs x => x :: xs) c = l.reverse ++ c := by
    induction l generalizing c with
    | nil => simp
    | cons x l ih => simp [ih]
  have hl (l : List ℕ) : (bitEncode l.reverse).length = (bitEncode l).length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.reverse_cons, encode_append, List.length_append, ih, encode_cons, encode_cons,
        encode_nil, List.append_nil, List.length_append, add_comm]
  have h := step.foldl Polynomial.X (by
    intro c l
    rw [eq, encode_append, List.length_append, hl, encode_pair, List.length_append,
      length_delimit, Polynomial.eval_X]
    omega)
  exact (((const []).pair PolyRaw.id).comp h).congr fun l => by simp [eq]

private theorem pairsRaw : PolyRaw fun x : Bits => pairs x.length := by
  have hr := rangeLength (α := Bool)
  have hj := (fst (α := Bits) (β := ℕ)).comp (hr.comp reverseRaw)
  have h := filterRaw (p := fun (z : Bits × ℕ) j => decide (z.2 < j)) hj
    (((fst.comp snd).pair snd).comp natLt)
  exact hr.listFlatMap (f := fun x i =>
    ((List.range x.length).reverse.filter (i < ·)).map (i, ·))
      (h.listMap (f := fun z j => (z.2, j)) ((fst.comp snd).pair snd))

private theorem resourcesRaw : PolyRaw fun z : Bits × Bits => resources z.1.length z.2 := by
  have hd := (fst (α := Bits) (β := Bits)).comp rangeLength
  have he := ((fst.comp pairsRaw).pair (snd (β := Bits))).comp zip
  have ht := filterRaw (p := fun _ (p : Edge × Bool) => p.2) he (snd.comp snd)
  exact (hd.listMap (f := fun _ j => (j, j)) (snd.pair snd)).append
    (ht.listMap (f := fun _ e => e.1) (snd.comp fst))

private theorem routeRaw : PolyRaw fun z : List Edge × ℕ => route z.1 z.2 := by
  have h := (fst (α := List Edge) (β := ℕ)).comp zipIdx
  have hv := (fst (α := List Edge × ℕ) (β := Edge × ℕ)).comp snd
  have he := (snd (α := List Edge × ℕ) (β := Edge × ℕ)).comp fst
  have ht : PolyRaw fun z : (List Edge × ℕ) × (Edge × ℕ) => touches z.1.2 z.2.1 := by
    refine (boolOp Bool.or ((hv.pair (he.comp fst)).comp natEq)
      ((hv.pair (he.comp snd)).comp natEq)).congr fun z => ?_
    apply Bool.eq_iff_iff.mpr
    simp [touches]
  have hf := filterRaw (p := fun (z : List Edge × ℕ) (p : Edge × ℕ) => touches z.2 p.1) h ht
  have hs := hf.listMap (f := fun _ p => p.2) (snd.comp snd)
  have hd := ((PolyRaw.id (α := ℕ)).pair PolyRaw.id).comp addRaw
  have hb : PolyRaw block := ((hd.pair (const 2)).comp addRaw).cons
    ((hd.pair (const 3)).comp addRaw).singleton
  have hm := hs.listFlatMap (f := fun _ j => block j) (snd.comp hb)
  exact (const 0).cons (hm.append (const [1]))

private theorem orderRaw : PolyRaw order := by
  have hl := PolyRaw.length (α := Edge)
  exact (((hl.pair hl).comp addRaw).pair (const 2)).comp addRaw

private theorem graphRaw : PolyRaw fun L => complete (order L) := by
  have hr := orderRaw.range (Polynomial.X + Polynomial.X + 2) (by
    intro L
    have := length_le_encode_list L
    simp [order]; omega)
  have h : PolyRaw fun L => (List.range (order L)).product (List.range (order L)) :=
    hr.listFlatMap (f := fun L u => (List.range (order L)).map (u, ·))
      ((fst.comp hr).listMap (f := fun z v => (z.2, v)) ((fst.comp snd).pair snd))
  refine filterRaw (p := fun _ (e : Edge) => e.1 != e.2) h ?_
  exact (((snd.comp fst).pair (snd.comp snd)).comp natEq |>.ite (const false) (const true)).congr
    fun _ => by apply Bool.eq_iff_iff.mpr; simp

private theorem networkRaw : PolyRaw fun z : ℕ × Bits × List Edge =>
    network z.1 z.2.1.length z.2.2 := by
  have hl := (snd (α := ℕ) (β := Bits × List Edge)).comp snd
  have hn := (snd (α := ℕ) (β := Bits × List Edge)).comp fst
  have ha := graphRaw.listMap (f := fun _ (e : Edge) => (e.1, e.2, (1 : ℕ)))
    ((snd.comp fst).pair ((snd.comp snd).pair (const 1)))
  have hp := (hn.comp rangeLength).listMap (f := fun z j => route z.2.2 j)
    (((fst.comp hl).pair snd).comp routeRaw)
  exact (hl.comp orderRaw).pair ((hl.comp ha).pair ((const 0).pair ((const 1).pair (hp.pair fst))))

open StreamScan

-- Read either the leading unary word or the suffix after its zero terminator.
private def partStep (front before b : Bool) : Bool × Bits :=
  if before then (b, if front && b then [true] else []) else (false, if front then [] else [b])

private def part (front : Bool) := scan (partStep front) (fun _ => []) true

private theorem part_spec (front : Bool) (k : ℕ) (x : Bits) :
    part front (List.replicate k true ++ false :: x) =
      if front then List.replicate k true else x := by
  have h (l : Bits) : scan (partStep front) (fun _ => []) false l =
      if front then [] else l := by
    induction l with
    | nil => simp [scan]
    | cons b l ih => cases front <;> simp_all [scan, partStep]
  unfold part
  induction k with
  | zero => simp [scan, partStep, h]
  | succ k ih => cases front <;> simp_all [List.replicate_succ, scan, partStep]

private def transform (x : Bits) : Input :=
  let k := (part true x).length
  let n := (part true (part false x)).length
  let b := part false (part false x)
  if k = 0 then network 1 1 (resources 1 []) else network k n (resources n b)

private theorem polyTransform : IsPolyTime (fun x => bitEncode (transform x)) := by
  have hp (front : Bool) : PolyRaw (part front) := of_bits (polyScan _ _ _)
  have hk := (hp true).comp PolyRaw.length
  have hn := (hp false).comp (hp true)
  have hb := (hp false).comp (hp false)
  have hr := (hn.pair hb).comp resourcesRaw
  have h : PolyRaw transform := (eqTest hk (const 0)).branch
    (const (network 1 1 (resources 1 []))) ((hk.pair (hn.pair hr)).comp networkRaw)
  exact h.isPolyTime.comp KeyTheorems.PHCollapse.polyEncode

private theorem transform_correct {k n : ℕ} {b : Bits} (hb : b.length = (pairs n).length) :
    indSetDec (encodeKG k n b) =
      pathConstrainedNetworkFlowDec (bitEncode (transform (encodeKG k n b))) := by
  apply Bool.eq_iff_iff.mpr
  rw [indSetDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [transform, encodeKG, part_spec, ↓reduceIte, Bool.false_eq_true, List.length_replicate]
  by_cases hk : k = 0
  · rw [ite_eq_left hk, network_correct (by decide) (by decide), hk]
    exact iff_of_true ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
      ⟨{0}, by simp [SimpleGraph.isNIndepSet_iff]⟩
  · rw [ite_eq_right hk, network_correct (Nat.pos_of_ne_zero hk) hb]

-- Karp's total SAT reduction also emits a correctly sized graph on an undecodable input.
private theorem graph_output (x : Bits) : ∃ k n b,
    flipKG (reduceClique x) = encodeKG k n b ∧ b.length = (pairs n).length := by
  unfold reduceClique
  split
  · simp only [toClique, flipKG, decodeKG_encodeKG]
    exact ⟨_, _, _, rfl, by simp [cliqueBits]⟩
  · exact ⟨1, 0, [], by simp [noKG, flipKG], rfl⟩

private theorem hard : NPHard pathConstrainedNetworkFlowDec := by
  apply NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
  refine ⟨_, (isPolyTime_reduceClique.comp isPolyTime_flipKG).comp polyTransform, fun x => ?_⟩
  obtain ⟨k, n, b, e, hb⟩ := graph_output x
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG, Function.comp_apply,
    Function.comp_apply, e, transform_correct hb]

/-- **PATH CONSTRAINED NETWORK FLOW is NP-complete.** Source: Garey and Johnson (1979), [ND34]
(Prömel, 1978). -/
public theorem pathConstrainedNetworkFlow_npComplete :
    pathConstrainedNetworkFlowDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L pathConstrainedNetworkFlowDec :=
  ⟨memNP, hard⟩

end MetaMathlibExt.Complexity.NPComplete.PathConstrainedNetworkFlow
