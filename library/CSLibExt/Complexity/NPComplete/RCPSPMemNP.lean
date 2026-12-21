/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RCPSPDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Resource-constrained project scheduling belongs to NP

The certificate supplies a topological ordering, the start times and a table of cumulative
resource demands. There is one row per job start, not one per time unit: any nonempty set of
simultaneously active jobs was already active at its latest start. Each row is checked by
local binary additions. The ordering also serves as the list of indices for the checks.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RCPSP

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyDecode polyEncode polyFromRaw polyConst)

private abbrev Word := List Bool

/-! ### Checking predicates on decoded data

A reader may return any payload decoding to the right value. In particular we do not assume
that either input field or a nested number is canonically encoded. A bounded quantifier
extends the input by one field, the current element.
-/

section

variable {Γ α β : Type} [BitstringEncoding Γ] [BitstringEncoding α] [BitstringEncoding β]

private def Reads (f : Γ → α) : Prop :=
  ∃ r : Word → Word, IsPolyTime r ∧ ∀ x g, bitDecode x = some g → bitDecode (r x) = some (f g)

private def Checks (p : Γ → Prop) : Prop :=
  ∃ v : Word → Bool, IsPolyTime v ∧ ∀ x g, bitDecode x = some g → (v x = true ↔ p g)

private theorem readInput (γ : Type) [BitstringEncoding γ] : Reads (fun g : γ => g) :=
  ⟨id, polyDecode polyEncode, fun _ _ h => h⟩

private theorem readConst (a : α) : Reads (fun _ : Γ => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

private theorem Reads.left {f : Γ → α × β} (h : Reads f) : Reads (fun g => (f g).1) := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun x g hx => (decode_pair_fields (he x g hx)).1⟩

private theorem Reads.right {f : Γ → α × β} (h : Reads f) : Reads (fun g => (f g).2) := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun x g hx => (decode_pair_fields (he x g hx)).2⟩

private theorem Reads.nat {n : Γ → ℕ} (hn : Reads n) :
    ∃ r : Word → Word, IsPolyTime r ∧ ∀ x g, bitDecode x = some g → decodeNat (r x) = n g := by
  obtain ⟨r, hr, he⟩ := hn
  exact ⟨r, hr, fun x g hx => Option.some.inj (he x g hx)⟩

variable {a b : Γ → ℕ} {xs : Γ → List α} {p q : Γ → Prop}

private theorem Reads.add (ha : Reads a) (hb : Reads b) : Reads (fun g => a g + b g) := by
  obtain ⟨_, hu, eu⟩ := ha.nat
  obtain ⟨_, hv, ev⟩ := hb.nat
  refine ⟨_, polyEncodeAdd hu hv, fun x g hx => ?_⟩
  rw [eu x g hx, ev x g hx]
  exact bitDecode_bitEncode _

private theorem Reads.lt (ha : Reads a) (hb : Reads b) : Checks (fun g => a g < b g) := by
  obtain ⟨_, hu, eu⟩ := ha.nat
  obtain ⟨_, hv, ev⟩ := hb.nat
  exact ⟨_, polyNatLt hu hv, fun x g hx => by simp [eu x g hx, ev x g hx]⟩

private theorem Reads.eq (ha : Reads a) (hb : Reads b) : Checks (fun g => a g = b g) := by
  obtain ⟨_, hu, eu⟩ := ha.nat
  obtain ⟨_, hv, ev⟩ := hb.nat
  exact ⟨_, polyNatEq hu hv, fun x g hx => by simp [eu x g hx, ev x g hx]⟩

private theorem Reads.le (ha : Reads a) (hb : Reads b) : Checks (fun g => a g ≤ b g) := by
  obtain ⟨_, hv, ev⟩ := hb.lt ha
  exact ⟨_, polyNotB hv, fun x g hx => by simp [← Bool.not_eq_true, ev x g hx]⟩

private theorem Reads.count (hl : Reads xs) (ha : Reads a) :
    Checks (fun g => (xs g).length = a g) := by
  obtain ⟨_, hu, eu⟩ := ha.nat
  obtain ⟨_, hv, ev⟩ := hl
  exact ⟨_, polyFrameCountEq hu hv, fun x g hx => by
    rw [frameCountEq_decode (ev x g hx), eu x g hx, decide_eq_true_eq]⟩

private theorem Reads.atD (hl : Reads xs) (ha : Reads a) (d : α) :
    Reads (fun g => (xs g).getD (a g) d) := by
  obtain ⟨u, hu, eu⟩ := ha.nat
  obtain ⟨v, hv, ev⟩ := hl
  refine ⟨_, polyIte (polyFrameLt hu hv) (polyFrameAt hu hv) (polyConst (bitEncode d)), ?_⟩
  intro x g hx
  simp only [frameLt_decode (ev x g hx), ← eu x g hx, decide_eq_true_eq]
  split
  · next h => rw [List.getD_eq_getElem _ _ h]; exact frameAt_decode (ev x g hx) h
  · next h => rw [List.getD_eq_default _ _ (le_of_not_gt h), bitDecode_bitEncode]

private theorem Checks.and (hp : Checks p) (hq : Checks q) : Checks (fun g => p g ∧ q g) := by
  obtain ⟨_, hu, eu⟩ := hp
  obtain ⟨_, hv, ev⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hu hv, fun x g hx => by simp [eu x g hx, ev x g hx]⟩

private theorem Checks.imp (hp : Checks p) (hq : Checks q) : Checks (fun g => p g → q g) := by
  obtain ⟨_, hu, eu⟩ := hp
  obtain ⟨_, hv, ev⟩ := hq
  refine ⟨_, IsPolyTime.combine (fun u v => !u || v) hu hv, fun x g hx => ?_⟩
  simp [← eu x g hx, ← ev x g hx, imp_iff_not_or]

private theorem Checks.select [DecidablePred p] (hp : Checks p) (ha : Reads a) :
    Reads (fun g => if p g then a g else 0) := by
  obtain ⟨_, hu, eu⟩ := hp
  obtain ⟨_, hv, ev⟩ := ha
  refine ⟨_, polyIte hu hv (polyConst (bitEncode (0 : ℕ))), fun x g hx => ?_⟩
  by_cases h : p g <;>
    simp only [eu x g hx, h, ite_true, ite_false, ev x g hx, bitDecode_bitEncode]

private theorem joined {x y : Word} {g : Γ} {a : α} (hx : bitDecode x = some g)
    (hy : bitDecode y = some a) : bitDecode (delimit x ++ y) = some (g, a) := by
  have hd : (bitDecode (α := Γ × α) (delimit x ++ y)).isSome = true := by
    simp [decode_pair_isSome, undelimit_delimit, hx, hy]
  obtain ⟨⟨b, c⟩, h⟩ := Option.isSome_iff_exists.mp hd
  have hf := decode_pair_fields h
  simp only [firstFrame_delimit, afterFrame_delimit, hx, hy, Option.some.injEq] at hf
  exact hf.1 ▸ hf.2 ▸ h

private theorem Reads.each {P : Γ × α → Prop} (hl : Reads xs) (hp : Checks P) :
    Checks (fun g => ∀ a ∈ xs g, P (g, a)) := by
  classical
  obtain ⟨l, hl, el⟩ := hl
  obtain ⟨v, hv, ev⟩ := hp
  have hi : IsPolyTime (id : Word → Word) := polyDecode polyEncode
  refine ⟨_, polyAllF (P := fun x y => v (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hv) hi hl, fun x g hx => ?_⟩
  rw [allF_decode (Q := fun a => decide (P (g, a))) (el x g hx) (by
    intro y a hy
    apply Bool.eq_iff_iff.mpr
    simpa only [id_eq, decide_eq_true_eq] using ev _ _ (joined hx hy))]
  simp

private theorem Reads.someIn {P : Γ × α → Prop} (hl : Reads xs) (hp : Checks P) :
    Checks (fun g => ∃ a ∈ xs g, P (g, a)) := by
  classical
  obtain ⟨l, hl, el⟩ := hl
  obtain ⟨v, hv, ev⟩ := hp
  have hi : IsPolyTime (id : Word → Word) := polyDecode polyEncode
  refine ⟨_, polyAnyF (P := fun x y => v (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hv) hi hl, fun x g hx => ?_⟩
  rw [anyF_decode (Q := fun a => decide (P (g, a))) (el x g hx) (by
    intro y a hy
    apply Bool.eq_iff_iff.mpr
    simpa only [id_eq, decide_eq_true_eq] using ev _ _ (joined hx hy))]
  simp

end

/-! ### The certificate and its local tests -/

private abbrev Cert := ℕ × List ℕ × List ℕ × List (List ℕ)
private abbrev Input := RCPSPInstance × Cert

private def finish (i : RCPSPInstance) (s : List ℕ) (j : ℕ) :=
  s.getD j 0 + (i.1.getD j (0, 0)).1

private def load (i : RCPSPInstance) (s : List ℕ) (t j : ℕ) :=
  if s.getD j 0 ≤ t ∧ t < finish i s j then (i.1.getD j (0, 0)).2 else 0

private def orderTest (n : ℕ) (o : List ℕ) : Prop :=
  o.length = n ∧ (0 < n → ∃ k ∈ o, k = 0) ∧
    ∀ j ∈ o, j + 1 < n → ∃ k ∈ o, k = j + 1

private def edgeTest (i : RCPSPInstance) (o s : List ℕ) : Prop :=
  ∀ p ∈ i.2.1, finish i s p.1 ≤ s.getD p.2 0 ∧
    ∃ a ∈ o, ∃ b ∈ o, a < b ∧ o.getD a 0 = p.1 ∧ o.getD b 0 = p.2

-- The row entries need only be upper bounds. Even a short row (zero-padded by `getD`)
-- cannot hide positive demand: the inequalities propagate to the last column.
private def rowTest (i : RCPSPInstance) (n : ℕ) (o s : List ℕ) (rows : List (List ℕ)) : Prop :=
  ∀ k ∈ o, finish i s k ≤ i.2.2.2 ∧ (rows.getD k []).getD n 0 ≤ i.2.2.1 ∧
    ∀ j ∈ o, (rows.getD k []).getD j 0 + load i s (s.getD k 0) j ≤
      (rows.getD k []).getD (j + 1) 0

private def valid (i : RCPSPInstance) (c : Cert) : Prop :=
  i.1.length = c.1 ∧ c.2.2.1.length = c.1 ∧ orderTest c.1 c.2.1 ∧
    edgeTest i c.2.1 c.2.2.1 ∧ rowTest i c.1 c.2.1 c.2.2.1 c.2.2.2

private theorem checkOrder : Checks (fun z : Input => orderTest z.2.1 z.2.2.1) := by
  have x := (readInput Input).right
  have y := readInput (Input × ℕ)
  have z := readInput ((Input × ℕ) × ℕ)
  exact (x.right.left.count x.left).and
    ((((readConst 0).lt x.left).imp (x.right.left.someIn (y.right.eq (readConst 0)))).and
      (x.right.left.each (((y.right.add (readConst 1)).lt y.left.right.left).imp
        (y.left.right.right.left.someIn (z.right.eq (z.left.right.add (readConst 1)))))))

private theorem checkEdges : Checks (fun z : Input => edgeTest z.1 z.2.2.1 z.2.2.2.1) := by
  have x := readInput Input
  have y := readInput (Input × (ℕ × ℕ))
  have s := y.left.right.right.right.left
  have dur := (y.left.left.left.atD y.right.left (0, 0)).left
  have t := ((s.atD y.right.left 0).add dur).le (s.atD y.right.right 0)
  have u := readInput ((Input × (ℕ × ℕ)) × ℕ)
  have v := readInput (((Input × (ℕ × ℕ)) × ℕ) × ℕ)
  have o := v.left.left.left.right.right.left
  have pos := (v.left.right.lt v.right).and
    (((o.atD v.left.right 0).eq v.left.left.right.left).and
      ((o.atD v.right 0).eq v.left.left.right.right))
  exact x.left.right.left.each (t.and (y.left.right.right.left.someIn
    (u.left.left.right.right.left.someIn pos)))

private theorem checkRows : Checks (fun z : Input =>
    rowTest z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  have x := readInput Input
  have y := readInput (Input × ℕ)
  have s := y.left.right.right.right.left
  have endBy := ((s.atD y.right 0).add (y.left.left.left.atD y.right (0, 0)).left).le
    y.left.left.right.right.right
  have bound := ((y.left.right.right.right.right.atD y.right []).atD y.left.right.left 0).le
    y.left.left.right.right.left
  have z := readInput ((Input × ℕ) × ℕ)
  have starts := z.left.left.right.right.right.left
  have job := z.left.left.left.left.atD z.right (0, 0)
  have time := starts.atD z.left.right 0
  have beginAt := starts.atD z.right 0
  have active := (beginAt.le time).and (time.lt (beginAt.add job.left))
  have row := z.left.left.right.right.right.right.atD z.left.right []
  have step := ((row.atD z.right 0).add (active.select job.right)).le
    (row.atD (z.right.add (readConst 1)) 0)
  exact x.right.right.left.each (endBy.and (bound.and (y.left.right.right.left.each step)))

private theorem checkValid : Checks (fun z : Input => valid z.1 z.2) := by
  have x := readInput Input
  exact (x.left.left.count x.right.left).and ((x.right.right.right.left.count x.right.left).and
    (checkOrder.and (checkEdges.and checkRows)))

/-! ### Soundness -/

private theorem orderTest_iff {n : ℕ} {o : List ℕ} : orderTest n o ↔ o.Perm (List.range n) := by
  constructor
  · rintro ⟨hlen, hz, hs⟩
    have sub : List.range n ⊆ o := by
      intro j hj
      replace hj := List.mem_range.mp hj
      induction j with
      | zero => simpa using hz hj
      | succ j ih => simpa using hs j (ih (by omega)) hj
    exact ((List.subperm_of_subset List.nodup_range sub).perm_of_length_le (by simp [hlen])).symm
  · intro h
    simp [orderTest, h.length_eq, h.mem_iff]

private theorem edge_sound {i : RCPSPInstance} {o s : List ℕ} (ho : o.Perm (List.range i.1.length))
    (he : edgeTest i o s) : WellFormed i := by
  have len : o.length = i.1.length := by simp [ho.length_eq]
  have pos (j : ℕ) (hj : j ∈ o) (v : ℕ) (hv : o.getD j 0 = v) :
      v < i.1.length ∧ o.idxOf v = j := by
    have hj' : j < o.length := len.symm ▸ List.mem_range.mp (ho.mem_iff.mp hj)
    rw [List.getD_eq_getElem _ _ hj'] at hv
    subst v
    exact ⟨List.mem_range.mp (ho.mem_iff.mp (List.getElem_mem hj')),
      (ho.nodup_iff.mpr List.nodup_range).idxOf_getElem j hj'⟩
  have edges (p) (hp : p ∈ i.2.1) :
      p.1 < i.1.length ∧ p.2 < i.1.length ∧ o.idxOf p.1 < o.idxOf p.2 := by
    obtain ⟨a, ha, b, hb, hab, ea, eb⟩ := (he p hp).2
    obtain ⟨h₁, e₁⟩ := pos a ha _ ea
    obtain ⟨h₂, e₂⟩ := pos b hb _ eb
    exact ⟨h₁, h₂, by rw [e₁, e₂]; exact hab⟩
  intro p hp
  obtain ⟨h₁, h₂, hlt⟩ := edges p hp
  exact ⟨h₁, h₂, fun e => hlt.ne (congrArg (fun j => o.idxOf j) e),
    o, ho, fun q hq => (edges q hq).2.2⟩

private def safe (i : RCPSPInstance) (s : List ℕ) : Prop :=
  ∀ t < i.2.2.2, ¬ ∃ active : List ℕ, active.Nodup ∧
    (∀ j ∈ active, j < i.1.length ∧ s.getD j 0 ≤ t ∧ t < finish i s j) ∧
    i.2.2.1 < (active.map (fun j => (i.1.getD j (0, 0)).2)).sum

private def total (i : RCPSPInstance) (s : List ℕ) (t m : ℕ) :=
  ∑ j ∈ Finset.range m, load i s t j

-- At the latest start of a nonempty active set, all its members contribute to the sum.
private theorem safe_of_starts {i : RCPSPInstance} {s : List ℕ}
    (hs : ∀ k < i.1.length, total i s (s.getD k 0) i.1.length ≤ i.2.2.1) : safe i s := by
  rintro t _ ⟨l, hd, ha, hbad⟩
  have ne : l.toFinset.Nonempty := by
    cases l with
    | nil => simp at hbad
    | cons j l => exact ⟨j, by simp⟩
  obtain ⟨k, hk, hmax⟩ := l.toFinset.exists_max_image (fun j => s.getD j 0) ne
  obtain ⟨hki, hkt, _⟩ := ha k (List.mem_toFinset.mp hk)
  apply hbad.not_ge
  rw [← List.sum_toFinset _ hd]
  calc
    _ = ∑ j ∈ l.toFinset, load i s (s.getD k 0) j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hfinish := (ha j (List.mem_toFinset.mp hj)).2.2
      exact (ite_eq_left (And.intro (hmax j hj) (lt_of_le_of_lt hkt hfinish))).symm
    _ ≤ total i s (s.getD k 0) i.1.length := Finset.sum_le_sum_of_subset fun j hj =>
      Finset.mem_range.mpr (ha j (List.mem_toFinset.mp hj)).1
    _ ≤ _ := hs k hki

private theorem sound {i : RCPSPInstance} {c : Cert} (h : valid i c) :
    WellFormed i ∧ RCPSPFeasible i := by
  rcases c with ⟨n, o, s, rows⟩
  obtain ⟨rfl, hlen, ho, he, hr⟩ := h
  have hp := orderTest_iff.mp ho
  have mem (j : ℕ) (hj : j < i.1.length) := hp.mem_iff.mpr (List.mem_range.mpr hj)
  refine ⟨edge_sound hp he, s, hlen, fun j hj => (hr j (mem j hj)).1,
    fun p h => (he p h).1, safe_of_starts ?_⟩
  intro k hk
  obtain ⟨_, hb, step⟩ := hr k (mem k hk)
  suffices ∀ m ≤ i.1.length, total i s (s.getD k 0) m ≤ (rows.getD k []).getD m 0 from
    (this _ le_rfl).trans hb
  intro m hm
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [total, Finset.sum_range_succ]
    exact (Nat.add_le_add_right (ih (by omega)) _).trans (step m (mem m hm))

/-! ### Constructing a certificate -/

private theorem total_le {i : RCPSPInstance} {s : List ℕ}
    (hd : ∀ j < i.1.length, finish i s j ≤ i.2.2.2) (hs : safe i s)
    (t m : ℕ) (hm : m ≤ i.1.length) : total i s t m ≤ i.2.2.1 := by
  let a := (Finset.range m).filter fun j => s.getD j 0 ≤ t ∧ t < finish i s j
  have ha (j) (hj : j ∈ a.toList) : j < i.1.length ∧ s.getD j 0 ≤ t ∧ t < finish i s j := by
    obtain ⟨hj, h⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hj)
    exact ⟨lt_of_lt_of_le (Finset.mem_range.mp hj) hm, h⟩
  have eq : total i s t m = (a.toList.map fun j => (i.1.getD j (0, 0)).2).sum := by
    rw [← List.sum_toFinset _ a.nodup_toList, Finset.toList_toFinset]
    exact (Finset.sum_filter _ _).symm
  rw [eq]
  by_contra! h
  have ne : a.Nonempty := by
    by_contra! hempty
    simp [hempty] at h
  obtain ⟨j, hj⟩ := ne
  have hj' := ha j (Finset.mem_toList.mpr hj)
  exact hs t (lt_of_lt_of_le hj'.2.2 (hd j hj'.1)) ⟨_, a.nodup_toList, ha, h⟩

private def table (i : RCPSPInstance) (s : List ℕ) :=
  (List.range i.1.length).map fun k =>
    (List.range (i.1.length + 1)).map (total i s (s.getD k 0))

private theorem table_entry {i : RCPSPInstance} {s : List ℕ} {k m : ℕ}
    (hk : k < i.1.length) (hm : m ≤ i.1.length) :
    ((table i s).getD k []).getD m 0 = total i s (s.getD k 0) m := by
  unfold table
  rw [List.getD_eq_getElem _ [] (n := k) (by simpa using hk), List.getElem_map,
    List.getElem_range, List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map,
    List.getElem_range]

private theorem complete {i : RCPSPInstance} (hw : WellFormed i) (hf : RCPSPFeasible i) :
    ∃ o s : List ℕ, valid i (i.1.length, o, s, table i s) ∧
      ∀ t m, m ≤ i.1.length → total i s t m ≤ i.2.2.1 := by
  obtain ⟨s, hlen, hd, he, hs⟩ := hf
  obtain ⟨o, ho, before⟩ : ∃ o : List ℕ, o.Perm (List.range i.1.length) ∧
      ∀ p ∈ i.2.1, o.idxOf p.1 < o.idxOf p.2 := by
    by_cases h : ∃ p, p ∈ i.2.1
    · obtain ⟨p, hp⟩ := h
      exact (hw p hp).2.2.2
    · exact ⟨_, List.Perm.refl _, fun p hp => (h ⟨p, hp⟩).elim⟩
  have bound := total_le (i := i) (s := s) hd hs
  refine ⟨o, s, ⟨rfl, hlen, orderTest_iff.mpr ho, ?_, ?_⟩, bound⟩
  · have pos (j) (hj : j < i.1.length) : o.idxOf j ∈ o ∧ o.getD (o.idxOf j) 0 = j := by
      have hj' := List.idxOf_lt_length_iff.mpr (ho.mem_iff.mpr (List.mem_range.mpr hj))
      refine ⟨ho.mem_iff.mpr (List.mem_range.mpr (by simpa [ho.length_eq] using hj')), ?_⟩
      rw [List.getD_eq_getElem _ _ hj', List.getElem_idxOf]
    intro p hp
    have ha := pos _ (hw p hp).1
    have hb := pos _ (hw p hp).2.1
    exact ⟨he p hp, _, ha.1, _, hb.1, before p hp, ha.2, hb.2⟩
  · intro k hk
    have hk' := List.mem_range.mp (ho.mem_iff.mp hk)
    refine ⟨hd k hk', ?_, ?_⟩
    · rw [table_entry hk' le_rfl]
      exact bound _ _ le_rfl
    · intro j hj
      have hj' := List.mem_range.mp (ho.mem_iff.mp hj)
      rw [table_entry hk' hj'.le, table_entry hk' hj', total, total, Finset.sum_range_succ]

/-! ### Size of the canonical certificate -/

-- The binary sizes of the capacity and deadline are bounded even for noncanonical inputs.
private theorem field_sizes {x : Word} {i : RCPSPInstance} (hx : bitDecode x = some i) :
    i.2.2.1.size ≤ x.length + 1 ∧ i.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨p, r, rfl, _, hr⟩ := decoded_pair_parts hx
  obtain ⟨q, u, rfl, _, hu⟩ := decoded_pair_parts hr
  obtain ⟨c, d, rfl, hc, hd⟩ := decoded_pair_parts hu
  have size (w : Word) (n : ℕ) (h : bitDecode w = some n) : n.size ≤ w.length + 1 := by
    have he : decodeNat w = n := Option.some.inj h
    have hw := Cslib.Complexity.FramedCNF.length_normalizeNat_le w
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, he,
      BinaryNatEncoding.length_encodeNat] at hw
    exact hw
  refine ⟨(size c i.2.2.1 hc).trans ?_, (size d i.2.2.2 hd).trans ?_⟩ <;>
    simp only [List.length_append, length_delimit] <;> omega

private theorem table_size {x : Word} {i : RCPSPInstance} {s : List ℕ}
    (hx : bitDecode x = some i) (hb : ∀ t m, m ≤ i.1.length → total i s t m ≤ i.2.2.1) :
    (bitEncode (table i s)).length ≤
      x.length * (2 * ((x.length + 1) * (2 * (x.length + 1) + 1)) + 1) := by
  have hn := decoded_fst_list_length_le hx
  have hc := (field_sizes hx).1
  let b := (x.length + 1) * (2 * (x.length + 1) + 1)
  have hr (r) (h : r ∈ table i s) : (bitEncode r).length ≤ b := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
    refine (list_nat_encode_length_le _ (x.length + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hn))
    intro y hy
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hy
    exact (Nat.size_le_size (hb _ _ (Nat.le_of_lt_succ (List.mem_range.mp hm)))).trans hc
  suffices ∀ rows : List (List ℕ), (∀ r ∈ rows, (bitEncode r).length ≤ b) →
      (bitEncode rows).length ≤ rows.length * (2 * b + 1) from
    (this _ hr).trans (Nat.mul_le_mul_right _ (by simpa [table] using hn))
  intro rows h
  induction rows with
  | nil => simp only [List.length_nil, Nat.zero_mul]; exact le_rfl
  | cons r rows ih =>
    change (delimit (bitEncode r) ++ bitEncode rows).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul rows.length,
      Nat.add_comm (rows.length * _)]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (h r List.mem_cons_self)) _) (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

open Polynomial in
private noncomputable def budget : Polynomial ℕ :=
  let width := C 2 * (X + 1) + 1
  C 2 * X + 1 + (C 2 * (X * (C 2 * X + 1)) + 1 +
    (C 2 * (X * width) + 1 + X * (C 2 * ((X + 1) * width) + 1)))

private theorem cert_size {x : Word} {i : RCPSPInstance} {o s : List ℕ}
    (hx : bitDecode x = some i) (hv : valid i (i.1.length, o, s, table i s))
    (hb : ∀ t m, m ≤ i.1.length → total i s t m ≤ i.2.2.1) :
    (bitEncode (i.1.length, o, s, table i s)).length ≤ budget.eval x.length := by
  have hn := decoded_fst_list_length_le hx
  have hn' : i.1.length.size ≤ x.length := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
  have ho : o.Perm (List.range i.1.length) := orderTest_iff.mp hv.2.2.1
  have hlen : s.length = i.1.length := hv.2.1
  have ord := bounded_nat_list_encode_length_le o x.length (by simpa [ho.length_eq] using hn)
    (fun _ h => lt_of_lt_of_le (List.mem_range.mp (ho.mem_iff.mp h)) hn)
  have starts : (bitEncode s).length ≤ x.length * (2 * (x.length + 1) + 1) := by
    refine (list_nat_encode_length_le s _ ?_).trans (Nat.mul_le_mul_right _ (hlen.le.trans hn))
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    have hj' : j ∈ o := ho.mem_iff.mpr (List.mem_range.mpr (hlen ▸ hj))
    have endBy : finish i s j ≤ i.2.2.2 := (hv.2.2.2.2 j hj').1
    rw [finish, List.getD_eq_getElem _ _ hj] at endBy
    exact (Nat.size_le_size (le_trans (Nat.le_add_right _ _) endBy)).trans (field_sizes hx).2
  have rows := table_size hx hb
  change (delimit (bitEncode i.1.length) ++ (delimit (bitEncode o) ++
    (delimit (bitEncode s) ++ bitEncode (table i s)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, budget,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  omega

/-! ### Rejecting malformed inputs and witnessing NP membership -/

private theorem verifier : ∃ R : Word × Word → Bool, IsPolyTime R ∧ ∀ x w,
    R (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ valid i c := by
  have nat := polyDecodable_nat
  have ns := polyDecodable_list nat
  have pairs := polyDecodable_list (polyDecodable_prod nat nat)
  have dec : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_prod pairs (polyDecodable_prod pairs (polyDecodable_prod nat nat)))
    (polyDecodable_prod nat (polyDecodable_prod ns (polyDecodable_prod ns (polyDecodable_list ns))))
  obtain ⟨v, hv, ev⟩ := checkValid
  let test := fun z : Word => (bitDecode (α := Input) z).isSome && v z
  have ht : IsPolyTime test := IsPolyTime.combine Bool.and (dec id (polyDecode polyEncode)) hv
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine ⟨fun z => test (delimit z.1 ++ z.2), ?_, ?_⟩
  · apply polyFromRaw ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp ht)
    rintro ⟨x, w⟩
    change test (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
    simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  · intro x w
    simp only [test, Bool.and_eq_true, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟨i, c⟩, h⟩, hv⟩
      obtain ⟨hi, hc⟩ := decode_pair_fields h
      exact ⟨i, c, by simpa using hi, by simpa using hc, (ev _ _ h).mp hv⟩
    · rintro ⟨i, c, hi, hc, h⟩
      exact ⟨⟨_, joined hi hc⟩, (ev _ _ (joined hi hc)).mpr h⟩

/-- **RESOURCE-CONSTRAINED PROJECT SCHEDULING belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem rcpsp_mem_NP : rcpspDec ∈ Cslib.Complexity.NP := by
  obtain ⟨R, hR, spec⟩ := verifier
  refine ⟨budget, R, hR, fun x => ?_⟩
  cases hx : bitDecode (α := RCPSPInstance) x with
  | none => simp [rcpspDec, hx, spec]
  | some i =>
    simp only [rcpspDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨o, s, hv, hb⟩ := complete hw hf
      exact ⟨_, cert_size hx hv hb, (spec _ _).mpr ⟨i, _, hx, bitDecode_bitEncode _, hv⟩⟩
    · rintro ⟨w, _, h⟩
      obtain ⟨j, c, hj, _, hv⟩ := (spec _ _).mp h
      exact Option.some.inj (hj.symm.trans hx) ▸ sound hv

end MetaMathlibExt.Complexity.NPComplete.RCPSP
