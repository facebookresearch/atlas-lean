/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# NP membership for the two-machine unit MPT flow shop with weighted completion times

The witness lists indices, start times, completion bounds and cumulative costs. A local
successor check guarantees that the indices cover every job, stage and arc. We need not
compute transitive closure: the completion bounds increase strictly along every arc.
The cost check uses binary arithmetic even when the weights dwarf the schedule.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le size_le_self)
open DecodedInputTests
open Decoded.Reads (getD ltLen add le)
open MPTFlowShopTwoMachinesUnitChainsLateJobs (WellFormed)
open MultipurposeFlowShopPrecedenceMakespan (completionTime StagesWellFormed)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTPrecedenceSchedule)

open MPMOpenShopTwoMachinesUnitChainsWeightedCompletion
  (MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance)

private abbrev Shop := MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance
private abbrev Plan := List ℕ × List (List ℕ) × List ℕ × List ℕ
private abbrev Bits := List Bool

/-! ### The local conditions -/

private def Covers (l : List ℕ) (n : ℕ) : Prop :=
  0 ∈ l ∧ ∀ j ∈ l, j < n → j + 1 ∈ l

private def Sweep (l : List ℕ) (n : ℕ) (p : ℕ → Prop) : Prop := ∀ j ∈ l, j < n → p j

private theorem sweep_iff {l : List ℕ} {n : ℕ} (h : Covers l n) {p : ℕ → Prop} :
    Sweep l n p ↔ ∀ j : Fin n, p j := by
  have mem (k : ℕ) (hk : k ≤ n) : k ∈ l := by
    induction k with
    | zero => exact h.1
    | succ k ih => exact h.2 k (ih (by omega)) hk
  exact ⟨fun f j => f j (mem j j.isLt.le) j.isLt, fun f j _ hj => f ⟨j, hj⟩⟩

-- Missing schedule entries denote zero. All checks use this same total interpretation,
-- so a short row can never suppress a machine conflict or a contribution to the cost.
private def start (w : Plan) (j s : ℕ) := (w.2.1.getD j []).getD s 0
private def finish (w : Plan) (j : ℕ) := w.2.2.1.getD j 0
private def paid (w : Plan) (j : ℕ) := w.2.2.2.getD j 0

private def Included (a b : List ℕ) : Prop := ∀ k ∈ a, k ∈ b

private def Machines (l : List ℕ) (μ : List (List ℕ)) : Prop :=
  0 < μ.length ∧ (∀ m ∈ μ, ∀ k ∈ m, k < 2) ∧
  Sweep l μ.length fun s => Sweep l μ.length fun t =>
    Included (μ.getD s []) (μ.getD t []) → Included (μ.getD t []) (μ.getD s []) → s = t

private def Arcs (l : List ℕ) (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧
  Sweep l es.length fun j => Sweep l es.length fun k =>
    let a := es.getD j (0, 0)
    let b := es.getD k (0, 0)
    (a.1 = b.1 → j = k) ∧ (a.2 = b.2 → j = k)

private def Slots (i : Shop) (w : Plan) : Prop :=
  Sweep w.1 i.2.1.length fun j => Sweep w.1 i.1.length fun s =>
    start w j s < finish w j ∧
    (s + 1 < i.1.length → start w j s < start w j (s + 1)) ∧
    Sweep w.1 i.2.1.length fun k => Sweep w.1 i.1.length fun t =>
      start w j s = start w k t → ∀ m ∈ i.1.getD s [], m ∈ i.1.getD t [] → j = k ∧ s = t

private def Costs (i : Shop) (w : Plan) : Prop :=
  Sweep w.1 i.2.1.length fun j =>
    paid w j + i.2.1.getD j 0 * finish w j ≤ paid w (j + 1) ∧ paid w (j + 1) ≤ i.2.2.2

private def Accept (i : Shop) (w : Plan) : Prop :=
  Covers w.1 i.1.length ∧ Covers w.1 i.2.1.length ∧ Covers w.1 i.2.2.1.length ∧
  Machines w.1 i.1 ∧ Arcs w.1 i.2.1.length i.2.2.1 ∧ Slots i w ∧
  (∀ e ∈ i.2.2.1, Sweep w.1 i.1.length fun s => finish w e.1 ≤ start w e.2 s) ∧ Costs i w

section
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
  {l : A → List ℕ} {xs : A → List B}

private theorem testSweep (hl : Reads l) (hx : Reads xs) {q : A → ℕ → Prop}
    (hq : Checks (fun z : A × ℕ => q z.1 z.2)) :
    Checks (fun a => Sweep (l a) (xs a).length (q a)) :=
  Checks.all hl (p := fun a j => j < (xs a).length → q a j)
    (Checks.imp (ltLen Reads.self.snd hx.lift) hq)

private theorem testCover (hl : Reads l) (hx : Reads xs) :
    Checks (fun a => Covers (l a) (xs a).length) :=
  (Checks.mem (Reads.const 0) hl).and (testSweep hl hx (q := fun a j => j + 1 ∈ l a)
    (Checks.mem (add Reads.self.snd (Reads.const 1)) hl.lift))

private theorem testIncl {v : A → List ℕ} (hl : Reads l) (hv : Reads v) :
    Checks (fun a => Included (l a) (v a)) :=
  Checks.all hl (p := fun a k => k ∈ v a) (Checks.mem Reads.self.snd hv.lift)

private theorem readSlot {w : A → Plan} {j s : A → ℕ} (hw : Reads w) (hj : Reads j)
    (hs : Reads s) : Reads (fun a => start (w a) (j a) (s a)) :=
  getD (getD hw.snd.fst hj []) hs 0

private theorem testMachines {μ : A → List (List ℕ)} (hl : Reads l) (hm : Reads μ) :
    Checks (fun a => Machines (l a) (μ a)) := by
  unfold Machines
  refine Checks.and (ltLen (Reads.const 0) hm) (Checks.and ?_ ?_)
  · apply Checks.all hm
    apply Checks.all Reads.self.snd
    exact Checks.lt Reads.self.snd (Reads.const 2)
  apply testSweep hl hm
  apply testSweep hl.lift hm.lift
  have s := getD (hm.lift.lift (γ := ℕ)) Reads.self.fst.snd []
  have t := getD (hm.lift (γ := ℕ)).lift Reads.self.snd []
  exact (testIncl s t).imp ((testIncl t s).imp (Checks.eq Reads.self.fst.snd Reads.self.snd))

private theorem testArcs {es : A → List (ℕ × ℕ)} (hl : Reads l) (hx : Reads xs) (he : Reads es) :
    Checks (fun a => Arcs (l a) (xs a).length (es a)) := by
  unfold Arcs
  refine Checks.and ?_ ?_
  · apply Checks.all he
    exact Checks.and (ltLen Reads.self.snd.fst hx.lift) (ltLen Reads.self.snd.snd hx.lift)
  apply testSweep hl he
  apply testSweep hl.lift he.lift
  have j := getD (he.lift.lift (γ := ℕ)) Reads.self.fst.snd (0, 0)
  have k := getD (he.lift (γ := ℕ)).lift Reads.self.snd (0, 0)
  have same : Checks (fun z : (A × ℕ) × ℕ => z.1.2 = z.2) :=
    Checks.eq Reads.self.fst.snd Reads.self.snd
  exact ((Checks.eq (Reads.fst j) (Reads.fst k)).imp same).and
    ((Checks.eq (Reads.snd j) (Reads.snd k)).imp same)

private theorem testCollision {i : A → Shop} {w : A → Plan} {j k s t : A → ℕ}
    (hi : Reads i) (hw : Reads w) (hj : Reads j) (hs : Reads s) (hk : Reads k) (ht : Reads t) :
    Checks (fun a => start (w a) (j a) (s a) = start (w a) (k a) (t a) →
      ∀ m ∈ (i a).1.getD (s a) [], m ∈ (i a).1.getD (t a) [] → j a = k a ∧ s a = t a) := by
  apply Checks.imp (Checks.eq (readSlot hw hj hs) (readSlot hw hk ht))
  apply Checks.all (getD hi.fst hs [])
  exact (Checks.mem Reads.self.snd (getD hi.fst.lift ht.lift [])).imp
    ((Checks.eq hj.lift hk.lift).and (Checks.eq hs.lift ht.lift))

private theorem testSlots {i : A → Shop} {w : A → Plan} (hi : Reads i) (hw : Reads w) :
    Checks (fun a => Slots (i a) (w a)) := by
  unfold Slots
  apply testSweep hw.fst hi.snd.fst
  apply testSweep hw.fst.lift hi.fst.lift
  have startJS := readSlot hw.lift.lift Reads.self.fst.snd Reads.self.snd
  refine (Checks.lt startJS (getD hw.snd.snd.fst.lift.lift Reads.self.fst.snd 0)).and
    (Checks.and ?_ ?_)
  · have next := add (Reads.self (α := (A × ℕ) × ℕ)).snd (Reads.const 1)
    exact Checks.imp (ltLen next hi.fst.lift.lift)
      (Checks.lt startJS (readSlot hw.lift.lift Reads.self.fst.snd next))
  apply testSweep hw.fst.lift.lift hi.snd.fst.lift.lift
  apply testSweep hw.fst.lift.lift.lift hi.fst.lift.lift.lift
  exact testCollision hi.lift.lift.lift.lift hw.lift.lift.lift.lift
    Reads.self.fst.fst.fst.snd Reads.self.fst.fst.snd Reads.self.fst.snd Reads.self.snd

end

private theorem testAccept : Checks (fun z : Shop × Plan => Accept z.1 z.2) := by
  have i : Reads (fun z : Shop × Plan => z.1) := Reads.self.fst
  have w : Reads (fun z : Shop × Plan => z.2) := Reads.self.snd
  have μ := i.fst
  have jobs := i.snd.fst
  have es := i.snd.snd.fst
  unfold Accept
  refine (testCover w.fst μ).and ((testCover w.fst jobs).and ((testCover w.fst es).and
    ((testMachines w.fst μ).and ((testArcs w.fst jobs es).and
      ((testSlots i w).and (Checks.and ?_ ?_))))))
  · apply Checks.all es
    apply testSweep w.fst.lift μ.lift
    exact le (getD w.snd.snd.fst.lift.lift Reads.self.fst.snd.fst 0)
      (readSlot w.lift.lift Reads.self.fst.snd.snd Reads.self.snd)
  · unfold Costs
    apply testSweep w.fst jobs
    have p := w.snd.snd.snd.lift (γ := ℕ)
    have next := getD p (add Reads.self.snd (Reads.const 1)) 0
    have charge : Reads (fun z : (Shop × Plan) × ℕ =>
        z.1.1.2.1.getD z.2 0 * finish z.1.2 z.2) := by
      obtain ⟨_, hu, eu⟩ := getD (jobs.lift (γ := ℕ)) Reads.self.snd 0
      obtain ⟨_, hv, ev⟩ := getD (w.snd.snd.fst.lift (γ := ℕ)) Reads.self.snd 0
      refine ⟨_, polyEncodeMul hu hv, fun h => ?_⟩
      rw [Option.some.inj (eu _ _ h), Option.some.inj (ev _ _ h)]
      exact bitDecode_bitEncode _
    exact Checks.and (le (add (getD p Reads.self.snd 0) charge) next) (le next i.snd.snd.snd.lift)

/-! ### Soundness -/

private theorem machines_iff {l : List ℕ} {μ : List (List ℕ)} (h : Covers l μ.length) :
    Machines l μ ↔ StagesWellFormed 2 μ := by
  simp only [Machines, StagesWellFormed, List.length_pos_iff, sweep_iff h,
    List.getD_eq_get, List.nodup_iff_injective_get]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro f a b e
    have he : (μ.get ⟨a.val, by simpa using a.isLt⟩).toFinset =
        (μ.get ⟨b.val, by simpa using b.isLt⟩).toFinset := by simpa using e
    exact Fin.ext (f _ _ (fun k hk => List.mem_toFinset.mp (he ▸ List.mem_toFinset.mpr hk))
      (fun k hk => List.mem_toFinset.mp (he.symm ▸ List.mem_toFinset.mpr hk)))
  · intro inj s t hst hts
    have he : (μ.get s).toFinset = (μ.get t).toFinset := by
      ext k
      simp only [List.mem_toFinset]
      exact ⟨hst k, hts k⟩
    have H := inj (a₁ := ⟨s.val, by simp⟩) (a₂ := ⟨t.val, by simp⟩) (by simpa using he)
    exact congrArg (fun x : Fin (μ.map List.toFinset).length => x.val) H

private theorem arcs_iff {l : List ℕ} {es : List (ℕ × ℕ)} {n : ℕ} (h : Covers l es.length) :
    Arcs l n es ↔ (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧ es.Nodup ∧
      (∀ a ∈ es, ∀ b ∈ es, a.1 = b.1 → a = b) ∧
      (∀ a ∈ es, ∀ b ∈ es, a.2 = b.2 → a = b) := by
  simp only [Arcs, sweep_iff h, List.getD_eq_get, List.nodup_iff_injective_get]
  refine and_congr_right fun _ => ?_
  constructor
  · intro f
    refine ⟨fun a b e => Fin.ext ((f a b).1 (congrArg Prod.fst e)), ?_, ?_⟩
    · intro a ha b hb e
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb
      exact congrArg es.get (Fin.ext ((f j k).1 e))
    · intro a ha b hb e
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb
      exact congrArg es.get (Fin.ext ((f j k).2 e))
  · rintro ⟨inj, src, dst⟩ j k
    exact ⟨fun e => congrArg Fin.val (inj (src _ (List.get_mem ..) _ (List.get_mem ..) e)),
      fun e => congrArg Fin.val (inj (dst _ (List.get_mem ..) _ (List.get_mem ..) e))⟩

private theorem separate {u v : ℕ} :
    Disjoint (Finset.Ico u (u + 1)) (Finset.Ico v (v + 1)) ↔ u ≠ v := by
  simp

private abbrev Job (i : Shop) := Fin i.2.1.length
private abbrev Stage (i : Shop) := Fin i.1.length

private def bill (i : Shop) (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, i.2.1.getD j 0 * c j

private theorem bill_total (i : Shop) (c : ℕ → ℕ) :
    bill i c i.2.1.length = ∑ j : Job i, i.2.1.get j * c j := by
  unfold bill
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [List.getD_eq_get]

private theorem sound {i : Shop} {w : Plan} (h : Accept i w) :
    WellFormed i ∧ MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i := by
  obtain ⟨hs, hj, he, hm, ha, ht, hp, hc⟩ := h
  have stages := (machines_iff hs).mp hm
  obtain ⟨bounds, nd, src, dst⟩ := (arcs_iff he).mp ha
  simp only [Slots, Costs, sweep_iff hs, sweep_iff hj, List.getD_eq_get] at ht hp hc
  let σ : Job i → Stage i → ℕ := fun j s => start w j s
  have done (j : Job i) : completionTime (fun _ _ => 1) σ j ≤ finish w j :=
    Finset.sup_le_iff.mpr fun s _ => (ht j s).1
  have path {j k : ℕ} (p : Relation.TransGen (fun a b => (a, b) ∈ i.2.2.1) j k) :
      finish w j < finish w k := by
    have step {a b : ℕ} (e : (a, b) ∈ i.2.2.1) : finish w a < finish w b := by
      let s : Stage i := ⟨0, List.length_pos_iff.mpr stages.1⟩
      exact lt_of_le_of_lt (hp _ e s) (ht ⟨b, (bounds _ e).2⟩ s).1
    induction p with
    | single e => exact step e
    | tail _ e ih => exact ih.trans (step e)
  refine ⟨⟨stages, nd, bounds, src, dst, fun _ p => (lt_irrefl _) (path p)⟩,
    σ, ⟨⟨fun j s => (ht j s).2.1, ?_⟩, fun j k e s => (done j).trans (hp _ e s)⟩, ?_⟩
  · rintro j s k t hne ⟨m, hm, hn⟩
    apply separate.mpr
    intro eq
    have pair := (ht j s).2.2 k t eq m hm hn
    exact hne (Prod.ext (Fin.ext pair.1) (Fin.ext pair.2))
  · have cost (n : ℕ) (hn : n ≤ i.2.1.length) :
        bill i (finish w) n ≤ paid w n ∧ bill i (finish w) n ≤ i.2.2.2 := by
      induction n with
      | zero => simp [bill]
      | succ n ih =>
        have hstep := hc ⟨n, hn⟩
        have b : bill i (finish w) (n + 1) ≤ paid w (n + 1) := by
          rw [bill, Finset.sum_range_succ, List.getD_eq_getElem _ _ hn]
          exact le_trans (Nat.add_le_add_right (ih (by omega)).1 _) hstep.1
        exact ⟨b, b.trans hstep.2⟩
    have bound := (cost i.2.1.length le_rfl).2
    rw [bill_total] at bound
    exact le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (done j)) bound

/-! ### Compression and completeness -/

-- Replace each start by its rank among the occupied slots, including operations that use
-- no machine. Unit processing times make every temporal constraint a strict comparison.
private theorem compress {i : Shop}
    (h : MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i) :
    ∃ σ : Job i → Stage i → ℕ, IsMPTPrecedenceSchedule i.1 i.2.2.1 σ ∧
      (∑ j, i.2.1.get j * completionTime (fun _ _ => 1) σ j) ≤ i.2.2.2 ∧
      ∀ j s, σ j s < i.2.1.length * i.1.length := by
  obtain ⟨σ, ⟨⟨flow, cap⟩, prec⟩, cost⟩ := h
  let U := Finset.univ.image fun p : Job i × Stage i => σ p.1 p.2
  let e := U.orderIsoOfFin rfl
  let time (j : Job i) (s : Stage i) : U :=
    ⟨σ j s, Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩⟩
  let τ (j : Job i) (s : Stage i) := (e.symm (time j s)).val
  have earlier (j s) : τ j s ≤ σ j s := by
    have lower (x : Fin U.card) : x.val ≤ (e x).val := by
      induction hx : x.val generalizing x with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        let y : Fin U.card := ⟨n, by omega⟩
        exact Nat.succ_le_of_lt ((ih y rfl).trans_lt (show (e y).val < (e x).val from
          e.strictMono (show y < x from Fin.lt_def.mpr (by simp [y, hx]))))
    have hle := lower (e.symm (time j s))
    rw [e.apply_symm_apply] at hle
    exact hle
  have strict {j k s t} (lt : σ j s < σ k t) : τ j s < τ k t :=
    e.symm.strictMono (show time j s < time k t from lt)
  refine ⟨τ, ⟨⟨fun j s hs => strict (flow j s hs), ?_⟩, ?_⟩, ?_, ?_⟩
  · intro j s k t hne hm
    apply separate.mpr
    intro eq
    exact (separate.mp (cap j s k t hne hm))
      (congrArg Subtype.val (e.symm.injective (Fin.ext eq)))
  · intro j k h s
    exact Finset.sup_le_iff.mpr fun t ht => strict ((Finset.sup_le_iff.mp (prec j k h s)) t ht)
  · refine le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_) cost
    exact Finset.sup_le_iff.mpr fun s hs =>
      le_trans (Nat.succ_le_succ (earlier j s)) (Finset.le_sup (f := fun t => σ j t + 1) hs)
  · intro j s
    have card : U.card ≤ i.2.1.length * i.1.length := by
      unfold U
      exact Finset.card_image_le.trans (by simp [Job, Stage, Fintype.card_prod])
    exact (e.symm (time j s)).isLt.trans_le card

private theorem small {N : ℕ} {l c p : List ℕ} {rows : List (List ℕ)}
    (hl : l.length ≤ N) (hr : rows.length ≤ N) (hc : c.length ≤ N) (hp : p.length ≤ N)
    (bl : ∀ j ∈ l, j ≤ N) (br : ∀ r ∈ rows, r.length ≤ N ∧ ∀ t ∈ r, t ≤ N * N)
    (bc : ∀ j ∈ c, j ≤ N * N) (bp : ∀ j ∈ p, j.size ≤ N) :
    (bitEncode (l, rows, c, p)).length ≤ 40 * (N + 1) ^ 4 := by
  have listBound (a : List ℕ) (m : ℕ) (ha : a.length ≤ N) (hb : ∀ t ∈ a, t.size ≤ m) :=
    (list_nat_encode_length_le a m hb).trans (Nat.mul_le_mul_right _ ha)
  have L := listBound l N hl (fun t ht => (size_le_self t).trans (bl t ht))
  have C := listBound c (N * N) hc fun t ht =>
    (size_le_self t).trans (bc t ht)
  have P := listBound p N hp bp
  have R := (length_bitEncode_list_le (l := rows) (fun r h => listBound r (N * N) (br r h).1
    fun t ht => (size_le_self t).trans ((br r h).2 t ht))).trans
    (Nat.mul_le_mul_right _ hr)
  change (delimit (bitEncode l) ++ (delimit (bitEncode rows) ++
    (delimit (bitEncode c) ++ bitEncode p))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith [Nat.zero_le (N ^ 4), Nat.zero_le (N ^ 3)]

private theorem complete {x : Bits} {i : Shop} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i) :
    ∃ w, Accept i w ∧ (bitEncode w).length ≤ 40 * (x.length + 1 + 1) ^ 4 := by
  obtain ⟨σ, ⟨⟨flow, cap⟩, prec⟩, cost, short⟩ := compress hf
  have ns := decoded_fst_list_length_le hx
  have nj := decoded_middle_list_length_le hx
  have tail := (decode_pair_fields (decode_pair_fields hx).2).2
  have ne := (decoded_fst_list_length_le tail).trans
    ((length_afterFrame_le _).trans (length_afterFrame_le _))
  have budget : i.2.2.2.size ≤ x.length + 1 := by
    have hk := (decode_pair_fields tail).2
    let b := afterFrame (afterFrame (afterFrame x))
    have hb : b.length ≤ x.length := (length_afterFrame_le _).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le _))
    rw [← BinaryNatEncoding.length_encodeNat, ← (Option.some.inj hk : decodeNat b = i.2.2.2),
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le b).trans (Nat.succ_le_succ hb)
  let l := List.range (x.length + 1)
  have cover {n} (hn : n ≤ x.length) : Covers l n := by
    simp only [Covers, l, List.mem_range]
    exact ⟨Nat.zero_lt_succ _, fun j _ hj => Nat.succ_lt_succ (hj.trans_le hn)⟩
  let c := completionTime (fun _ _ => 1) σ
  let w : Plan := (l, List.ofFn (fun j => List.ofFn (σ j)), List.ofFn c,
    List.ofFn (fun j : Fin (i.2.1.length + 1) => bill i ((List.ofFn c).getD · 0) j))
  have atStart (j : Job i) (s : Stage i) : start w j s = σ j s := by
    simp only [start, w, List.getD_eq_getElem _ _ (show j.val < (List.ofFn
      (fun k => List.ofFn (σ k))).length by simp), List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have atEnd (j : Job i) : finish w j = c j := by
    unfold finish w
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have atPay (j : ℕ) (hj : j ≤ i.2.1.length) : paid w j = bill i (finish w) j := by
    unfold paid w
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    rfl
  have within (j : ℕ) (hj : j ≤ i.2.1.length) : bill i (finish w) j ≤ i.2.2.2 := by
    refine le_trans (b := bill i (finish w) i.2.1.length)
      (Finset.sum_le_sum_of_subset (Finset.range_mono hj)) ?_
    rw [bill_total]
    simp only [atEnd]
    exact cost
  refine ⟨w, ⟨cover ns, cover nj, cover ne, (machines_iff (cover ns)).mpr hw.1,
    (arcs_iff (cover ne)).mpr ⟨hw.2.2.1, hw.2.1, hw.2.2.2.1, hw.2.2.2.2.1⟩, ?_, ?_, ?_⟩, ?_⟩
  · have hs : Covers w.1 i.1.length := cover ns
    have hj : Covers w.1 i.2.1.length := cover nj
    simp only [Slots, sweep_iff hs, sweep_iff hj, List.getD_eq_get, atStart, atEnd]
    intro j s
    refine ⟨Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s), ?_, ?_⟩
    · intro h
      rw [atStart j ⟨s.val + 1, h⟩]
      exact flow j s h
    · intro k t eq m hm hn
      have h : (j, s) = (k, t) := by
        by_contra hne
        exact (separate.mp (cap j s k t hne ⟨m, hm, hn⟩)) eq
      exact ⟨congrArg Fin.val (congrArg Prod.fst h), congrArg Fin.val (congrArg Prod.snd h)⟩
  · intro e he
    obtain ⟨a, b⟩ := hw.2.2.1 e he
    rw [sweep_iff (show Covers w.1 i.1.length from cover ns)]
    intro s
    rw [atEnd ⟨e.1, a⟩, atStart ⟨e.2, b⟩ s]
    exact prec ⟨e.1, a⟩ ⟨e.2, b⟩ he s
  · rw [Costs, sweep_iff (show Covers w.1 i.2.1.length from cover nj)]
    intro j
    rw [atPay j j.isLt.le, atPay (j.val + 1) j.isLt]
    exact ⟨by simp [bill, Finset.sum_range_succ], within _ j.isLt⟩
  · have prod := Nat.mul_le_mul (nj.trans (Nat.le_succ _)) (ns.trans (Nat.le_succ _))
    apply small
    · simp [l]
    · rw [List.length_ofFn]; exact nj.trans (Nat.le_succ _)
    · rw [List.length_ofFn]; exact nj.trans (Nat.le_succ _)
    · simp [nj]
    · simp [l]; omega
    · intro row hrow
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
      refine ⟨by simp; omega, ?_⟩
      intro t ht
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ht
      exact (short j s).le.trans prod
    · intro t ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
      exact Finset.sup_le_iff.mpr fun s _ => (short j s).trans_le prod
    · intro t ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
      exact (Nat.size_le_size (within j (Nat.le_of_lt_succ j.isLt))).trans budget

/-- **MPT FLOW SHOP FMPT2|chains;p_ij=1|Σw_iC_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mptFlowShopTwoMachinesUnitChainsWeightedCompletion_mem_NP :
    mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have nums := polyDecodable_list polyDecodable_nat
  have rows := polyDecodable_list nums
  have arcs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have shop : PolyDecodable Shop := polyDecodable_prod rows
    (polyDecodable_prod nums (polyDecodable_prod arcs polyDecodable_nat))
  have plan : PolyDecodable Plan := polyDecodable_prod nums
    (polyDecodable_prod rows (polyDecodable_prod nums nums))
  refine mem_NP_of_checks (check := Accept) (good := fun i => WellFormed i ∧
      MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i)
    shop plan (Polynomial.C 40 * (Polynomial.X + 1 + 1) ^ 4) (fun x => ?_)
    testAccept (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Shop) x <;>
      simp [mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec, hx]
  · simpa using complete hx h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion
