/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMOpenShopThreeMachinesDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Three-machine multipurpose open shop belongs to NP

`mpmOpenShopThreeMachines_mem_NP` uses tables of start times and machine assignments.
A list of indices, checked for coverage by induction, lets the verifier compare
every pair of operations even when two jobs have identical processing times.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopThreeMachines

open MPMFlowShopThreeMachines (MPMFlowShopInstance WellFormed)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

section Helpers

private abbrev Bits := List Bool
private abbrev Table := List (List ℕ)
private abbrev Cert := List ℕ × Table × Table
private abbrev Input := MPMFlowShopInstance × Cert

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

-- Work on arbitrary successful decodings, including noncanonical binary numbers.
private def Reads (f : A → B) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → bitDecode (r x) = some (f a)

private def Checks (P : A → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → (r x = true ↔ P a)

private theorem selfRead : Reads (fun a : A => a) := by
  refine ⟨id, ?_, fun _ _ h => h⟩
  let step (_ : Unit) (b : Bool) := ((), [b])
  have e : scan step (fun _ => []) () = id := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, step, ih]
  rw [← e]
  exact polyScan _ _ _

private theorem num (n : ℕ) : Reads (fun _ : A => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode n⟩

private theorem Reads.left {f : A → B × C} (h : Reads f) :
    Reads (fun a => (f a).1) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun x a ha => (decode_pair_fields (e x a ha)).1⟩

private theorem Reads.right {f : A → B × C} (h : Reads f) :
    Reads (fun a => (f a).2) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun x a ha => (decode_pair_fields (e x a ha)).2⟩

private theorem Reads.up {f : A → B} (h : Reads f) :
    Reads (fun a : A × C => f a.1) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, polyFirstFrame.comp hr, fun x _ ha => e _ _ (decode_pair_fields ha).1⟩

private theorem Reads.get {f : A → List B} {g : A → ℕ} (hf : Reads f) (hg : Reads g)
    (d : B) (hd : bitDecode [] = some d) :
    Reads (fun a => (f a).getD (g a) d) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyFrameAt hv hu, fun x a ha => ?_⟩
  have en : decodeNat (v x) = g a := Option.some.inj (ev x a ha)
  dsimp only
  rw [← en]
  have h := eu x a ha
  by_cases hj : decodeNat (v x) < (f a).length
  · simpa [List.getD, hj] using frameAt_decode h hj
  change (undelimitBlocks (u x)).bind (List.mapM bitDecode) = some (f a) at h
  obtain ⟨bs, hb, he⟩ := Option.bind_eq_some_iff.mp h
  have hl := (List.mapM_eq_some_iff_forall₂.mp he).length_eq
  simpa [frameAt, hb, List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
    List.getElem?_eq_none (show bs.length ≤ decodeNat (v x) by omega)] using hd

private theorem Reads.add {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => f a + g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  have hp := (polyPack hu (hv.comp polyDelimit)).comp
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp (polyField true false))
  refine ⟨_, hp, fun x a ha => ?_⟩
  have e₁ : decodeNat (u x) = f a := Option.some.inj (eu x a ha)
  have e₂ : decodeNat (v x) = g a := Option.some.inj (ev x a ha)
  have e : bitDecode (delimit (u x) ++ delimit (v x)) = some [f a, g a] := by
    have h := undelimitBlocks_flatten_delimit [u x, v x]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at h
    rw [decode_list_nat, h]
    simp [e₁, e₂]
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, e, Cslib.Complexity.Karp.encodeSS,
    field_delimit, List.sum_cons, List.sum_nil, Nat.add_zero, ↓reduceIte, Bool.false_eq_true,
    List.append_nil]
  exact bitDecode_bitEncode (f a + g a)

private theorem Checks.both {P Q : A → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a ∧ Q a) := by
  obtain ⟨u, hu, eu⟩ := hp
  obtain ⟨v, hv, ev⟩ := hq
  refine ⟨_, IsPolyTime.combine Bool.and hu hv, fun x a ha => ?_⟩
  simp only [Bool.and_eq_true, eu x a ha, ev x a ha]

private theorem Checks.neg {P : A → Prop} (hp : Checks P) : Checks (fun a => ¬ P a) := by
  obtain ⟨u, hu, eu⟩ := hp
  refine ⟨_, polyNotB hu, fun x a ha => ?_⟩
  simp [← eu x a ha]

private theorem Checks.imp {P Q : A → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a → Q a) := by
  simpa only [not_and, not_not] using (hp.both hq.neg).neg

private theorem Checks.either {P Q : A → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a ∨ Q a) := by
  obtain ⟨u, hu, eu⟩ := hp
  obtain ⟨v, hv, ev⟩ := hq
  refine ⟨_, IsPolyTime.combine Bool.or hu hv, fun x a ha => ?_⟩
  simp only [Bool.or_eq_true, eu x a ha, ev x a ha]

private theorem Reads.eq {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => f a = g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyNatEq hu hv, fun x a ha => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (u x) = f a from Option.some.inj (eu x a ha),
    show decodeNat (v x) = g a from Option.some.inj (ev x a ha)]

private theorem Reads.lt {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => f a < g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyNatLt hu hv, fun x a ha => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (u x) = f a from Option.some.inj (eu x a ha),
    show decodeNat (v x) = g a from Option.some.inj (ev x a ha)]

private theorem Reads.le {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => f a ≤ g a) := by
  simpa only [not_lt] using (hg.lt hf).neg

private theorem Reads.count {f : A → List B} {g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => (f a).length = g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyFrameCountEq hv hu, fun x a ha => ?_⟩
  rw [frameCountEq_decode (eu x a ha), decide_eq_true_eq,
    show decodeNat (v x) = g a from Option.some.inj (ev x a ha)]

private theorem Reads.bound {f : A → List B} {g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => g a < (f a).length) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyFrameLt hv hu, fun x a ha => ?_⟩
  rw [frameLt_decode (eu x a ha), decide_eq_true_eq,
    show decodeNat (v x) = g a from Option.some.inj (ev x a ha)]

private theorem Reads.all {f : A → List B} (hf : Reads f) {P : A × B → Prop} (hp : Checks P) :
    Checks (fun a => ∀ b ∈ f a, P (a, b)) := by
  classical
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hp
  let R := fun c b => v (delimit c ++ b)
  have hR := (polyPack polyFirstFrame polyAfterFrame).comp hv
  obtain ⟨w, hw, ew⟩ := selfRead (A := A)
  refine ⟨_, polyAllF (P := R) hR hw hu, fun x a ha => ?_⟩
  rw [allF_decode (Q := fun b => decide (P (a, b))) (eu x a ha) ?_, List.all_eq_true]
  · simp only [decide_eq_true_eq]
  intro y b hb
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  apply ev _ (a, b)
  change (match undelimit (delimit (w x) ++ y) with
    | none => none
    | some (p, q) =>
      match bitDecode (α := A) p, bitDecode (α := B) q with
      | some i, some j => some (i, j)
      | _, _ => none) = some (a, b)
  rw [undelimit_delimit]
  simp [ew x a ha, hb]

private theorem Reads.mem {f : A → List ℕ} {g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => g a ∈ f a) := by
  simpa using (hf.all (selfRead.right.eq hg.up).neg).neg

private def Covers (l : List ℕ) (t : Table) : Prop :=
  0 ∈ l ∧ ∀ j ∈ l, j + 1 < t.length → j + 1 ∈ l

private def Each (l : List ℕ) (t : Table) (P : ℕ → Prop) : Prop :=
  ∀ j ∈ l, j < t.length → P j

private theorem Covers.each {l : List ℕ} {t : Table} (h : Covers l t) {P : ℕ → Prop} :
    Each l t P ↔ ∀ j : Fin t.length, P j := by
  have incl (j : ℕ) (hj : j < t.length) : j ∈ l := by
    induction j with
    | zero => exact h.1
    | succ j ih => exact h.2 j (ih (by omega)) hj
  exact ⟨fun e j => e j (incl j j.isLt) j.isLt, fun e j _ hj => e ⟨j, hj⟩⟩

private theorem Reads.covers {l : A → List ℕ} {t : A → Table} (hl : Reads l) (ht : Reads t) :
    Checks (fun a => Covers (l a) (t a)) := by
  have step := (selfRead (A := A × ℕ)).right.add (num 1)
  exact (hl.mem (num 0)).both (hl.all ((ht.up.bound step).imp (hl.up.mem step)))

private theorem Reads.each {l : A → List ℕ} {t : A → Table} (hl : Reads l) (ht : Reads t)
    {P : A × ℕ → Prop} (hp : Checks P) :
    Checks (fun a => Each (l a) (t a) (fun j => P (a, j))) :=
  hl.all ((ht.up.bound selfRead.right).imp hp)

private theorem Reads.sameSet {f g : A → List ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => (f a).toFinset = (g a).toFinset) := by
  have h := (hf.all (hg.up.mem selfRead.right)).both (hg.all (hf.up.mem selfRead.right))
  convert h using 1
  funext a
  apply propext
  rw [le_antisymm_iff]
  simp [Finset.subset_iff]

private def cell (t : Table) (j s : ℕ) := (t.getD j []).getD s 0

private theorem Reads.cellAt {t : A → Table} {j s : A → ℕ} (ht : Reads t)
    (hj : Reads j) (hs : Reads s) : Reads (fun a => cell (t a) (j a) (s a)) :=
  (ht.get hj [] rfl).get hs 0 rfl

private def Valid (i : MPMFlowShopInstance) (l : List ℕ) : Prop :=
  FlowShopScheduling.WellFormed i.1 ∧ i.2.length = i.1.1 ∧
    (∀ u ∈ i.2, u ≠ [] ∧ ∀ m ∈ u, m < 3) ∧
    Each l i.2 fun s => Each l i.2 fun t =>
      s < t → (i.2.getD s []).toFinset ≠ (i.2.getD t []).toFinset

private theorem valid_iff {i : MPMFlowShopInstance} {l : List ℕ} (h : Covers l i.2) :
    Valid i l ↔ WellFormed i := by
  simp only [Valid, h.each, WellFormed, MPMFlowShopThreeMachines.MPMWellFormed,
    List.Nodup, List.pairwise_iff_getElem, List.length_map, List.getElem_map]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  simp [Fin.forall_iff, List.getD]
  exact ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩

private theorem checkValid : Checks (fun a : Input => Valid a.1 a.2.1) := by
  have i := (selfRead (A := Input)).left
  have l := (selfRead (A := Input)).right.left
  have r := i.left.left
  have u := i.right
  have hw := ((num 0).lt r).both ((i.left.right.left.all
    (selfRead.right.count r.up)).both ((num 0).lt i.left.right.right))
  have hn : Checks (fun a : Input × List ℕ => a.2 ≠ []) := by
    have h := (selfRead (A := Input × List ℕ)).right.bound (num 0)
    simp only [List.length_pos_iff] at h
    exact h
  have hm := u.all (hn.both (selfRead.right.all (selfRead.right.lt (num 3))))
  have p := (selfRead (A := (Input × ℕ) × ℕ)).left.right
  have q := (selfRead (A := (Input × ℕ) × ℕ)).right
  have sets : Reads (fun a : (Input × ℕ) × ℕ => a.1.1.1.2) := u.up.up
  have hd := (p.lt q).imp (((sets.get p [] rfl).sameSet (sets.get q [] rfl)).neg)
  exact hw.both ((u.count r).both (hm.both (l.each u (l.up.each u.up hd))))

private def Fits (a : Input) (j s : ℕ) : Prop :=
  cell a.2.2.2 j s ∈ a.1.2.getD s [] ∧
    cell a.2.2.1 j s + cell a.1.1.2.1 j s ≤ a.1.1.2.2

private def Apart (a : Input) (j s k t : ℕ) : Prop :=
  ¬ (j = k ∧ s = t) → (j = k ∨ cell a.2.2.2 j s = cell a.2.2.2 k t) →
    cell a.1.1.2.1 j s = 0 ∨ cell a.1.1.2.1 k t = 0 ∨
    cell a.2.2.1 j s + cell a.1.1.2.1 j s ≤ cell a.2.2.1 k t ∨
    cell a.2.2.1 k t + cell a.1.1.2.1 k t ≤ cell a.2.2.1 j s

private def Accept (a : Input) : Prop :=
  Covers a.2.1 a.1.1.2.1 ∧ Covers a.2.1 a.1.2 ∧ Valid a.1 a.2.1 ∧
    Each a.2.1 a.1.1.2.1 fun j => Each a.2.1 a.1.2 fun s =>
      Fits a j s ∧ Each a.2.1 a.1.1.2.1 fun k => Each a.2.1 a.1.2 fun t =>
        Apart a j s k t

private theorem checkAccept : Checks Accept := by
  have x := selfRead (A := Input)
  have l := x.right.left
  have jobs := x.left.left.right.left
  have stages := x.left.right
  have y := selfRead (A := (Input × ℕ) × ℕ)
  have fits := (y.left.left.left.right.get y.right [] rfl).mem
    (y.left.left.right.right.right.cellAt y.left.right y.right)
  have deadline := ((y.left.left.right.right.left.cellAt y.left.right y.right).add
    (y.left.left.left.left.right.left.cellAt y.left.right y.right)).le
    y.left.left.left.left.right.right
  have z := selfRead (A := (((Input × ℕ) × ℕ) × ℕ) × ℕ)
  have j := z.left.left.left.right
  have s := z.left.left.right
  have k := z.left.right
  have t := z.right
  have a := z.left.left.left.left
  have m := a.right.right.right
  have p := a.left.left.right.left
  have b := a.right.right.left
  have diff := ((j.eq k).both (s.eq t)).neg
  have conflict := (j.eq k).either ((m.cellAt j s).eq (m.cellAt k t))
  have sep := ((p.cellAt j s).eq (num 0)).either (((p.cellAt k t).eq (num 0)).either
    ((((b.cellAt j s).add (p.cellAt j s)).le (b.cellAt k t)).either
      (((b.cellAt k t).add (p.cellAt k t)).le (b.cellAt j s))))
  have pair := diff.imp (conflict.imp sep)
  have rest := y.left.left.right.left.each y.left.left.left.left.right.left
    (y.left.left.right.left.up.each y.left.left.left.right.up pair)
  exact (l.covers jobs).both ((l.covers stages).both (checkValid.both
    (l.each jobs (l.up.each stages.up ((fits.both deadline).both rest)))))

private theorem disjoint_iff (a p b q : ℕ) :
    Disjoint (Finset.Ico a (a + p)) (Finset.Ico b (b + q)) ↔
      p = 0 ∨ q = 0 ∨ a + p ≤ b ∨ b + q ≤ a := by
  constructor
  · intro h
    by_contra hc
    simp only [not_or] at hc
    have hx : max a b ∉ Finset.Ico b (b + q) :=
      Finset.disjoint_left.mp h (Finset.mem_Ico.mpr ⟨le_max_left _ _, by omega⟩)
    exact hx (Finset.mem_Ico.mpr ⟨le_max_right _ _, by omega⟩)
  · intro h
    rw [Finset.disjoint_left]
    intro n hn hn'
    rw [Finset.mem_Ico] at hn hn'
    omega

private theorem finish_iff {n r : ℕ} (p σ : Fin n → Fin r → ℕ) (j : Fin n) (d : ℕ) :
    completionTime p σ j ≤ d ↔ ∀ s, σ j s + p j s ≤ d := by
  simp [completionTime, Finset.sup_le_iff]

private theorem cell_fin (t : Table) (j : Fin t.length) (s : ℕ) :
    cell t j s = (t.get j).getD s 0 := by
  rw [cell, List.getD_eq_getElem _ _ j.isLt, List.get_eq_getElem]

private def tableOf {n r : ℕ} (f : Fin n → Fin r → ℕ) : Table :=
  List.ofFn fun j => List.ofFn fun s => f j s

private theorem cell_tableOf {n r : ℕ} (f : Fin n → Fin r → ℕ) (j : Fin n) (s : Fin r) :
    cell (tableOf f) j s = f j s := by
  simp [cell, tableOf]

private theorem covers_range {t : Table} {N : ℕ} (h : t.length ≤ N) :
    Covers (List.range (N + 1)) t :=
  ⟨List.mem_range.mpr (by omega), fun _ _ hj => List.mem_range.mpr (by omega)⟩

private theorem sound {a : Input} (h : Accept a) :
    WellFormed a.1 ∧ MPMOpenShopThreeMachinesFeasible a.1 := by
  obtain ⟨i, l, st, mt⟩ := a
  obtain ⟨cj, cs, hv, he⟩ := h
  have hw := (valid_iff cs).mp hv
  have he' := fun j s => (cs.each.mp (cj.each.mp he j)) s
  have hm (j : Fin i.1.2.1.length) (s : Fin i.2.length) : cell mt j s < 3 := by
    have hf := (he' j s).1.1
    rw [List.getD_eq_getElem _ _ s.isLt] at hf
    exact (hw.2.2.1 _ (List.getElem_mem s.isLt)).2 _ hf
  refine ⟨hw, fun j s => cell st j s, fun j s => ⟨cell mt j s, hm j s⟩,
    ⟨fun j s => ?_, fun j s s' hne => ?_, fun j s k t hne hjk => ?_⟩,
    fun j => (finish_iff _ _ _ _).mpr fun s => ?_⟩
  · simpa [List.getD_eq_getElem _ _ s.isLt] using (he' j s).1.1
  · rw [disjoint_iff]
    have hp := cj.each.mp (he' j s).2 j
    have hq := cs.each.mp hp s' (fun h => hne (Fin.ext h.2)) (Or.inl rfl)
    simpa [cell_fin] using hq
  · rw [disjoint_iff]
    have hne' : ¬ ((j : ℕ) = k ∧ (s : ℕ) = t) := fun h => hne (by rw [Fin.ext h.1, Fin.ext h.2])
    have hp := cj.each.mp (he' j s).2 k
    have hq := cs.each.mp hp t hne' (Or.inr (congrArg Fin.val hjk))
    simpa [cell_fin] using hq
  · simpa [cell_fin] using (he' j s).1.2

private theorem complete {i : MPMFlowShopInstance} (hw : WellFormed i)
    {σ : Fin i.1.2.1.length → Fin i.2.length → ℕ}
    {a : Fin i.1.2.1.length → Fin i.2.length → Fin 3}
    (hs : IsMPMOpenShopSchedule 3 i.2 (fun j s => (i.1.2.1.get j).getD s 0) σ a)
    (hk : ∀ j, completionTime (fun j s => (i.1.2.1.get j).getD s 0) σ j ≤ i.1.2.2) :
    Accept (i, List.range (i.1.2.1.length + i.2.length + 1), tableOf σ,
      tableOf fun j s => (a j s : ℕ)) := by
  have cj : Covers (List.range (i.1.2.1.length + i.2.length + 1)) i.1.2.1 :=
    covers_range (by omega)
  have cs : Covers (List.range (i.1.2.1.length + i.2.length + 1)) i.2 :=
    covers_range (by omega)
  obtain ⟨hμ, hjob, hmach⟩ := hs
  refine ⟨cj, cs, (valid_iff cs).mpr hw, cj.each.mpr fun j => cs.each.mpr fun s =>
    ⟨⟨?_, ?_⟩, cj.each.mpr fun k => cs.each.mpr fun t => fun hne hor => ?_⟩⟩
  · simpa [cell_tableOf, List.getD_eq_getElem _ _ s.isLt] using hμ j s
  · simpa [cell_tableOf, cell_fin] using (finish_iff _ _ _ _).mp (hk j) s
  · rcases hor with h | h
    · obtain rfl : j = k := Fin.ext h
      have hd := (disjoint_iff _ _ _ _).mp (hjob j s t fun e => hne ⟨rfl, congrArg Fin.val e⟩)
      simpa [cell_tableOf, cell_fin] using hd
    · have hne' : (j, s) ≠ (k, t) := fun e =>
        hne ⟨congrArg (fun x => (x.1 : ℕ)) e, congrArg (fun x => (x.2 : ℕ)) e⟩
      have hd := (disjoint_iff _ _ _ _).mp
        (hmach j s k t hne' (Fin.ext (by simpa [cell_tableOf] using h)))
      simpa [cell_tableOf, cell_fin] using hd

private theorem list_encode_le (l : List A) (c : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ c) :
    (bitEncode l).length ≤ l.length * (2 * c + 1) := by
  induction l with
  | nil =>
    change (0 : ℕ) ≤ _
    exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem pair_length (a : A) (b : B) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]

private theorem size_decodeNat_le (p : Bits) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem size_le_self (k : ℕ) : k.size ≤ k :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem input_bounds {x : Bits} {i : MPMFlowShopInstance} (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧ i.2.length ≤ x.length ∧ i.1.2.2.size ≤ x.length := by
  obtain ⟨⟨r, J, K⟩, μ⟩ := i
  obtain ⟨Ip, Mp, rfl, hI, hM⟩ := decoded_pair_parts hx
  obtain ⟨rp, r₁, rfl, -, hr₁⟩ := decoded_pair_parts hI
  obtain ⟨Jp, Kp, rfl, hJ, hK⟩ := decoded_pair_parts hr₁
  have h₂ := decoded_list_length_le hJ
  have h₃ := decoded_list_length_le hM
  have h₄ := size_decodeNat_le Kp
  rw [show decodeNat Kp = K from Option.some.inj hK] at h₄
  simp only [List.length_append, length_delimit]
  omega

private theorem table_length_le {n r : ℕ} (f : Fin n → Fin r → ℕ) (L c : ℕ) (hn : n ≤ L)
    (hr : r ≤ L) (hc : ∀ j s, (f j s).size ≤ c) :
    (bitEncode (tableOf f)).length ≤ L * (2 * (L * (2 * c + 1)) + 1) := by
  have hrow : ∀ row ∈ tableOf f, (bitEncode row).length ≤ L * (2 * c + 1) := by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    refine (list_encode_le _ c fun p hp => ?_).trans ?_
    · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp
      rw [BinaryNatEncoding.length_bitEncode]
      exact hc j s
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul hr le_rfl
  refine (list_encode_le _ _ hrow).trans ?_
  rw [tableOf, List.length_ofFn]
  exact Nat.mul_le_mul hn le_rfl

private theorem cert_length_le {x : Bits} {i : MPMFlowShopInstance} (hx : bitDecode x = some i)
    (σ : Fin i.1.2.1.length → Fin i.2.length → ℕ)
    (a : Fin i.1.2.1.length → Fin i.2.length → Fin 3) (hk : ∀ j s, σ j s ≤ i.1.2.2) :
    (bitEncode ((List.range (i.1.2.1.length + i.2.length + 1), tableOf σ,
      tableOf fun j s => (a j s : ℕ)) : Cert)).length ≤ 60 * (x.length + 1) ^ 3 := by
  obtain ⟨hn, hr, hK⟩ := input_bounds hx
  have h₁ := table_length_le σ (x.length + 1) (x.length + 1) (by omega) (by omega)
    fun j s => (Nat.size_le_size (hk j s)).trans (by omega)
  have h₂ := table_length_le (fun j s => (a j s : ℕ)) (x.length + 1) 2 (by omega) (by omega)
    fun j s => (size_le_self _).trans (Nat.le_of_lt_succ (a j s).isLt)
  have h₃ : (bitEncode (List.range (i.1.2.1.length + i.2.length + 1))).length ≤
      (2 * (x.length + 1)) * (2 * (2 * (x.length + 1)) + 1) := by
    refine (list_encode_le _ (2 * (x.length + 1)) fun k hk' => ?_).trans ?_
    · rw [BinaryNatEncoding.length_bitEncode]
      have := List.mem_range.mp hk'
      have := size_le_self k
      omega
    · rw [List.length_range]
      exact Nat.mul_le_mul (by omega) le_rfl
  rw [pair_length, pair_length]
  have h₄ : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h₅ : x.length + 1 ≤ (x.length + 1) ^ 2 := by nlinarith
  have h₆ : 1 ≤ x.length + 1 := by omega
  nlinarith

private theorem decode_delimit {x w : Bits} {e : A} {c : B} (he : bitDecode x = some e)
    (hc : bitDecode w = some c) : bitDecode (delimit x ++ w) = some (e, c) := by
  change (match undelimit (delimit x ++ w) with
    | none => none
    | some (u, v) => match bitDecode u, bitDecode v with
      | some b, some c => some (b, c)
      | _, _ => none) = some (e, c)
  simp [he, hc]

private theorem verifier_exists : ∃ R : Bits × Bits → Bool, IsPolyTime R ∧
    ∀ x w, R (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept (i, c) := by
  obtain ⟨r, hr, hs⟩ := checkAccept
  have hdec : PolyDecodable Input :=
    polyDecodable_prod (polyDecodable_prod (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        polyDecodable_nat)) (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
          (polyDecodable_list (polyDecodable_list polyDecodable_nat))))
  refine ⟨fun q => (bitDecode (α := Input) (delimit q.1 ++ q.2)).isSome &&
    r (delimit q.1 ++ q.2), ?_, fun x w => ⟨fun h => ?_, ?_⟩⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hy := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
    refine polyFromRaw (IsPolyTime.combine Bool.and (hdec _ hy) (hy.comp hr)) fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  · simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨i, c⟩, he⟩, hrt⟩ := h
    have hf := decode_pair_fields he
    simp only [firstFrame_delimit, afterFrame_delimit] at hf
    exact ⟨i, c, hf.1, hf.2, (hs _ _ he).mp hrt⟩
  · rintro ⟨i, c, hi, hc, ha⟩
    have he : bitDecode (α := Input) (delimit x ++ w) = some (i, c) := decode_delimit hi hc
    simp [he, (hs _ _ he).mpr ha]

end Helpers

/-- **MPM OPEN SHOP WITH THREE MACHINES (OMPM3||C_max) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem mpmOpenShopThreeMachines_mem_NP :
    mpmOpenShopThreeMachinesDec ∈ Cslib.Complexity.NP := by
  obtain ⟨R, hR, hiff⟩ := verifier_exists
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 3, R, hR, fun x => ?_⟩
  cases hx : bitDecode (α := MPMFlowShopInstance) x with
  | none =>
    simp [mpmOpenShopThreeMachinesDec, hx, hiff]
  | some i =>
    simp only [mpmOpenShopThreeMachinesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, a, hs, hk⟩
      refine ⟨bitEncode ((List.range (i.1.2.1.length + i.2.length + 1), tableOf σ,
        tableOf fun j s => (a j s : ℕ)) : Cert),
        ?_, (hiff _ _).mpr ⟨i, _, hx, bitDecode_bitEncode _, complete hw hs hk⟩⟩
      have hb := cert_length_le hx σ a fun j s =>
        le_trans (Nat.le_add_right _ _) ((finish_iff _ _ _ _).mp (hk j) s)
      simpa using hb
    · rintro ⟨w, -, hv⟩
      obtain ⟨i', c, hi', -, ha⟩ := (hiff _ _).mp hv
      rw [hx] at hi'
      cases hi'
      exact sound ha

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopThreeMachines
