/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphMinorTestingDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.Graph.MinorBranchSets
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Logic.Equiv.Fintype

/-!
# GRAPH MINOR TESTING belongs to NP

The vertex counts `n` and `k` are binary. Even listing all the isolated vertices can take
exponential space. We certify a branch-set model by listing only host vertices incident to an
edge, and only those used by the model. A row `(v, t, i, d)` gives the vertex, its slot in a
permutation of the host vertices, its branch and its depth. The first `k` slots hold the roots,
one per pattern vertex. Each remaining listed vertex has an adjacent vertex of smaller depth in
the same branch. The partial permutation extends to a permutation, so even branches not mentioned
in the table get distinct roots, without the verifier enumerating them.

Two sparse GRAPH COLORING certificates check the well-formedness of the edge lists. The remaining
checks are bounded quantifiers over lists and comparisons of binary numbers, implemented with
`FrameLoop` on the original bit strings, including noncanonical encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphMinorTesting

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw polyDecode polyEncode)

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Witness := Pairs × Pairs × List Row

private def Linked (E : Pairs) (x y : ℕ) : Prop :=
  ¬ x = y ∧ ∃ e ∈ E, (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x)

private theorem linked_iff {n : ℕ} {E : Pairs} {x y : Fin n} :
    Linked E x.val y.val ↔ (edgeGraph n E).Adj x y := by
  change _ ↔ x ≠ y ∧ ((x.val, y.val) ∈ E ∨ (y.val, x.val) ∈ E)
  have mem (a b : ℕ) : (∃ e ∈ E, e.1 = a ∧ e.2 = b) ↔ (a, b) ∈ E := by
    constructor
    · rintro ⟨e, he, ha, hb⟩
      exact (show e = (a, b) from Prod.ext ha hb) ▸ he
    · exact fun h => ⟨_, h, rfl, rfl⟩
  simp only [Linked, ← Fin.ext_iff, ne_eq, exists_or, and_or_left, mem]

private def Table (n : ℕ) (E : Pairs) (k : ℕ) (F : Pairs) (C : List Row) : Prop :=
  k ≤ n ∧
  (∀ r ∈ C, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < k ∧
    (r.2.1 = r.2.2.1 ∨ (k ≤ r.2.1 ∧ ∃ s ∈ C, s.2.2.1 = r.2.2.1 ∧
      s.2.2.2 < r.2.2.2 ∧ Linked E r.1 s.1))) ∧
  (∀ r ∈ C, ∀ s ∈ C,
    (r.1 = s.1 → r.2.1 = s.2.1 ∧ r.2.2.1 = s.2.2.1 ∧ r.2.2.2 = s.2.2.2) ∧
    (r.2.1 = s.2.1 → r.1 = s.1)) ∧
  ∀ e ∈ F, ∃ r ∈ C, ∃ s ∈ C, r.2.2.1 = e.1 ∧ s.2.2.1 = e.2 ∧ Linked E r.1 s.1

private def Accept (i : GraphMinorTestingInstance) (w : Witness) : Prop :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 w.1 = true ∧
  GraphColoring.Verification.ok i.2.2.1 i.2.2.1 i.2.2.2 w.2.1 = true ∧
  Table i.1 i.2.1 i.2.2.1 i.2.2.2 w.2.2

/-! ### Recovering a model from a sparse table -/

private theorem table_sound {n k : ℕ} {E F : Pairs} {C : List Row} (h : Table n E k F C) :
    GraphMinorTestingFeasible (n, E, k, F) := by
  classical
  obtain ⟨hkn, hrow, hpair, hedge⟩ := h
  let R := ↥C.toFinset
  have mem (r : R) : r.val ∈ C := List.mem_toFinset.mp r.property
  let v : R → Fin n := fun r => ⟨r.val.1, (hrow _ (mem r)).1⟩
  let slot : R → Fin n := fun r => ⟨r.val.2.1, (hrow _ (mem r)).2.1⟩
  let label : R → ℕ := fun r => r.val.2.2.1
  have vinj : Function.Injective v := by
    intro r s he
    have hv : r.val.1 = s.val.1 := congrArg Fin.val he
    obtain ⟨ht, hi, hd⟩ := (hpair _ (mem r) _ (mem s)).1 hv
    exact Subtype.ext (Prod.ext hv (Prod.ext ht (Prod.ext hi hd)))
  have tinj : Function.Injective slot := fun r s he =>
    vinj (Fin.ext ((hpair _ (mem r) _ (mem s)).2 (congrArg Fin.val he)))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair slot v tinj vinj
  let root (i : Fin k) := σ (i.castLE hkn)
  let B (i : Fin k) : Set (Fin n) := {x | x = root i ∨ ∃ r, label r = i.val ∧ v r = x}
  have rooted (i : Fin k) (r : R) (he : v r = root i) : label r = i.val := by
    have hs : slot r = i.castLE hkn := σ.injective ((hσ r).trans he)
    have ht : r.val.2.1 = i.val := congrArg Fin.val hs
    rcases (hrow _ (mem r)).2.2.2 with h | ⟨h, -⟩
    · exact h.symm.trans ht
    · omega
  apply (isMinor_iff_exists_branchSetModel _ _).mpr
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i
    change Fin k at i
    let G := (edgeGraph n E).induce (B i)
    let a : B i := ⟨root i, Or.inl rfl⟩
    have reach (r : R) (hi : label r = i.val) :
        G.Reachable a ⟨v r, Or.inr ⟨r, hi, rfl⟩⟩ := by
      induction hd : r.val.2.2.2 using Nat.strong_induction_on generalizing r with
      | _ d ih =>
        rcases (hrow _ (mem r)).2.2.2 with he | ⟨-, s, hs, hl, hlt, hadj⟩
        · have ht : slot r = i.castLE hkn := Fin.ext (he.trans hi)
          have hv : v r = root i := (hσ r).symm.trans (congrArg σ ht)
          have heq : (⟨v r, Or.inr ⟨r, hi, rfl⟩⟩ : B i) = a := Subtype.ext hv
          rw [heq]
        · let t : R := ⟨s, List.mem_toFinset.mpr hs⟩
          have ht : label t = i.val := hl.trans hi
          have hh := ih s.2.2.2 (hlt.trans_eq hd) t ht rfl
          have ha : (edgeGraph n E).Adj (v r) (v t) := linked_iff.mp hadj
          exact hh.trans (SimpleGraph.induce_adj.mpr ha.symm).reachable
    have allReach (x : B i) : G.Reachable a x := by
      rcases x with ⟨x, hx⟩
      rcases hx with rfl | ⟨r, hi, rfl⟩
      · exact SimpleGraph.Reachable.refl _
      · exact reach r hi
    rw [SimpleGraph.connected_iff]
    exact ⟨fun x y => (allReach x).symm.trans (allReach y), ⟨a⟩⟩
  · intro i j hij
    change Fin k at i j
    refine Set.disjoint_left.mpr fun x hx hy => hij (Fin.ext ?_)
    rcases hx with rfl | ⟨r, hr, rfl⟩
    · rcases hy with he | ⟨s, hs, he⟩
      · exact congrArg (@Fin.val n) (σ.injective he)
      · exact (rooted i s he).symm.trans hs
    · rcases hy with he | ⟨s, hs, he⟩
      · exact hr.symm.trans (rooted j r he)
      · exact hr.symm.trans ((congrArg label (vinj he).symm).trans hs)
  · have lift (i j : Fin k) (he : (i.val, j.val) ∈ F) :
        ∃ x ∈ B i, ∃ y ∈ B j, (edgeGraph n E).Adj x y := by
      obtain ⟨r, hr, s, hs, hi, hj, ha⟩ := hedge _ he
      let a : R := ⟨r, List.mem_toFinset.mpr hr⟩
      let b : R := ⟨s, List.mem_toFinset.mpr hs⟩
      exact ⟨v a, Or.inr ⟨a, hi, rfl⟩, v b, Or.inr ⟨b, hj, rfl⟩, linked_iff.mp ha⟩
    intro i j hij
    change Fin k at i j
    change i ≠ j ∧ ((i.val, j.val) ∈ F ∨ (j.val, i.val) ∈ F) at hij
    rcases hij.2 with h | h
    · exact lift i j h
    · obtain ⟨y, hy, x, hx, ha⟩ := lift j i h
      exact ⟨x, hx, y, hy, ha.symm⟩

/-! ### Listing only incident vertices -/

private theorem table_complete {n k : ℕ} {E F : Pairs} (hw : WellFormed (n, E, k, F))
    (hf : GraphMinorTestingFeasible (n, E, k, F)) :
    ∃ C, Table n E k F C ∧ C.length ≤ 2 * E.length ∧
      ∀ r ∈ C, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n := by
  classical
  obtain ⟨B, h⟩ := (isMinor_iff_exists_branchSetModel _ _).mp hf
  change Fin k → Set (Fin n) at B
  let G := edgeGraph n E
  have conn (i : Fin k) : (G.induce (B i)).Connected := h.connected i
  let root (i : Fin k) : B i := Classical.choice (conn i).nonempty
  let D := Σ i : Fin k, ↥(B i)
  let v (a : D) := a.2.val
  have vinj : Function.Injective v := by
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    change x.val = y.val at he
    have hij : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (h.disjoint hn) x.property (he.symm ▸ y.property)
    subst j
    rw [Subtype.ext he]
  let roots (i : Fin k) : Fin n := (root i).val
  have rinj : Function.Injective roots := fun i j he =>
    congrArg (fun a : D => a.1) (vinj (a₁ := ⟨i, root i⟩) (a₂ := ⟨j, root j⟩) he)
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective roots rinj
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair roots (Fin.castLE hkn) rinj
    (fun _ _ he => Fin.ext (congrArg (@Fin.val n) he))
  let row (a : D) : Row :=
    ((v a).val, (σ (v a)).val, a.1.val, (G.induce (B a.1)).dist (root a.1) a.2)
  let S : Finset D := Finset.univ.filter fun a => ∃ y, G.Adj (v a) y
  have listed (a : D) {y} (ha : G.Adj (v a) y) : row a ∈ S.toList.map row :=
    List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, y, ha⟩), rfl⟩
  refine ⟨S.toList.map row, ⟨hkn, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro r hr
    obtain ⟨⟨i, x⟩, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨x.val.isLt, (σ x.val).isLt, i.isLt, ?_⟩
    by_cases hx : x = root i
    · left
      subst x
      exact congrArg Fin.val (hσ i)
    right
    obtain ⟨p, ha, hd⟩ := SimpleGraph.exists_parent (conn i) hx
    refine ⟨?_, row ⟨i, p⟩, listed ⟨i, p⟩ (SimpleGraph.induce_adj.mp ha.symm), rfl,
      Nat.lt_of_succ_le hd.le, linked_iff.mpr (SimpleGraph.induce_adj.mp ha)⟩
    change k ≤ (σ x.val).val
    by_contra! hlt
    let j : Fin k := ⟨_, hlt⟩
    have he : roots j = x.val := σ.injective ((hσ j).trans (Fin.ext rfl))
    have he' : (⟨j, root j⟩ : D) = ⟨i, x⟩ := vinj he
    have hji : j = i := congrArg (fun a : D => a.1) he'
    exact hx (Subtype.ext (he.symm.trans (congrArg roots hji)))
  · intro r hr s hs
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hr
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hs
    constructor
    · intro he
      obtain rfl : a = b := vinj (Fin.ext he)
      exact ⟨rfl, rfl, rfl⟩
    · exact fun he => congrArg Fin.val (σ.injective (Fin.ext he))
  · intro e he
    obtain ⟨hu, hv, hne, -⟩ := hw.2.2 e he
    let i : Fin k := ⟨e.1, hu⟩
    let j : Fin k := ⟨e.2, hv⟩
    have hij : (edgeGraph k F).Adj i j :=
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    obtain ⟨x, hx, y, hy, ha⟩ := h.edge hij
    let a : D := ⟨i, x, hx⟩
    let b : D := ⟨j, y, hy⟩
    exact ⟨row a, listed a ha, row b, listed b ha.symm, rfl, rfl, linked_iff.mpr ha⟩
  · let ends := E.map Prod.fst ++ E.map Prod.snd
    rw [List.length_map, Finset.length_toList]
    have hm : Set.MapsTo (fun a => (v a).val) S (ends.toFinset : Set ℕ) := by
      intro a ha
      obtain ⟨y, hy⟩ := (Finset.mem_filter.mp ha).2
      change _ ≠ _ ∧ (((v a).val, y.val) ∈ E ∨ (y.val, (v a).val) ∈ E) at hy
      apply List.mem_toFinset.mpr
      rcases hy.2 with h | h
      · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) h)
      · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) h)
    refine (Finset.card_le_card_of_injOn _ hm (fun _ _ _ _ he => vinj (Fin.ext he))).trans
      ((List.toFinset_card_le _).trans ?_)
    simp [ends, two_mul]
  · intro r hr
    obtain ⟨⟨i, x⟩, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨x.val.isLt, (σ x.val).isLt, i.isLt.trans_le hkn, ?_⟩
    obtain ⟨p, hp, hd⟩ := ((conn i).preconnected (root i) x).exists_path_of_dist
    have hc : Fintype.card (B i) ≤ n := by
      simpa using Fintype.card_le_of_injective (fun z : B i => z.val) Subtype.val_injective
    exact lt_of_eq_of_lt hd.symm (hp.length_lt.trans_le hc)

/-! ### Polynomial checks on decoded data

`Extract f` supplies a raw map which reads `f` on any successful decode. `Test P` supplies a
Boolean check with the same guarantee. In each list loop, pair the original raw input with a
single row and apply the check for the body. Malformed inputs are rejected separately.
-/

section Checks

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Extract (f : α → β) : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧
    ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Test (P : α → Prop) : Prop :=
  ∃ g : List Bool → Bool, IsPolyTime g ∧
    ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

private theorem decodePack {x y : List Bool} {a : α} {b : β}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hx, hy]

private theorem Extract.self : Extract (fun a : α => a) :=
  ⟨fun x => x, polyDecode polyEncode, fun _ _ h => h⟩

private theorem Extract.left {f : α → β × γ} (h : Extract f) : Extract fun a => (f a).1 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun x a ha => (decode_pair_fields (he x a ha)).1⟩

private theorem Extract.right {f : α → β × γ} (h : Extract f) : Extract fun a => (f a).2 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun x a ha => (decode_pair_fields (he x a ha)).2⟩

private theorem Test.both {P Q : α → Prop} (hp : Test P) (hq : Test Q) :
    Test fun a => P a ∧ Q a := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  exact ⟨_, combine Bool.and hp hq, fun x a ha => by simp [ep x a ha, eq x a ha]⟩

private theorem Test.either {P Q : α → Prop} (hp : Test P) (hq : Test Q) :
    Test fun a => P a ∨ Q a := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  exact ⟨_, combine Bool.or hp hq, fun x a ha => by simp [ep x a ha, eq x a ha]⟩

private theorem Test.neg {P : α → Prop} (hp : Test P) : Test fun a => ¬ P a := by
  obtain ⟨p, hp, ep⟩ := hp
  exact ⟨_, polyNotB hp, fun x a ha => by simp [← ep x a ha]⟩

private theorem Test.imp {P Q : α → Prop} (hp : Test P) (hq : Test Q) :
    Test fun a => P a → Q a := by
  simpa only [imp_iff_not_or] using hp.neg.either hq

private theorem Test.lt {f g : α → ℕ} (hf : Extract f) (hg : Extract g) :
    Test fun a => f a < g a := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨_, polyNatLt hp hq, fun x a ha => by
    simp only [decide_eq_true_eq, Option.some.inj (ep x a ha), Option.some.inj (eq x a ha)]⟩

private theorem Test.le {f g : α → ℕ} (hf : Extract f) (hg : Extract g) :
    Test fun a => f a ≤ g a := by
  simpa only [not_lt] using (Test.lt hg hf).neg

private theorem Test.eq {f g : α → ℕ} (hf : Extract f) (hg : Extract g) :
    Test fun a => f a = g a := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨_, polyNatEq hp hq, fun x a ha => by
    simp only [decide_eq_true_eq, Option.some.inj (ep x a ha), Option.some.inj (eq x a ha)]⟩

private theorem Test.each {f : α → List β} {P : α → β → Prop}
    (hf : Extract f) (hp : Test fun z : α × β => P z.1 z.2) :
    Test fun a => ∀ b ∈ f a, P a b := by
  classical
  obtain ⟨g, hg, eg⟩ := hf
  obtain ⟨p, hp, ep⟩ := hp
  let step := fun x y => p (delimit x ++ y)
  have hs : IsPolyTime fun s => step (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hp
  refine ⟨_, polyAllF (P := step) hs (c := fun x => x) (polyDecode polyEncode) hg,
    fun x a ha => ?_⟩
  rw [allF_decode (Q := fun b => decide (P a b)) (eg x a ha) ?_]
  · simp
  · intro y b hb
    exact Bool.eq_iff_iff.mpr ((ep _ _ (decodePack ha hb)).trans decide_eq_true_iff.symm)

private theorem Test.someRow {f : α → List β} {P : α → β → Prop}
    (hf : Extract f) (hp : Test fun z : α × β => P z.1 z.2) :
    Test fun a => ∃ b ∈ f a, P a b := by
  classical
  simpa using (Test.each (P := fun a b => ¬ P a b) hf hp.neg).neg

private theorem Test.colors {n : α → ℕ} {E C : α → Pairs}
    (hn : Extract n) (hE : Extract E) (hC : Extract C) :
    Test fun a => GraphColoring.Verification.ok (n a) (n a) (E a) (C a) = true := by
  obtain ⟨p, hp, ep⟩ := hn
  obtain ⟨q, hq, eq⟩ := hE
  obtain ⟨r, hr, er⟩ := hC
  refine ⟨_, (StreamScan.polyPair (polyPack hp (polyPack hq hp)) hr).comp
    GraphColoring.Verification.isPolyTime_gcCheck, fun x a ha => ?_⟩
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck,
    decodePack (ep x a ha) (decodePack (eq x a ha) (ep x a ha)), er x a ha]

end Checks

private theorem test_accept : Test (fun z : GraphMinorTestingInstance × Witness =>
    Accept z.1 z.2) := by
  unfold Accept Table Linked
  repeat' first
    | apply Test.both
    | apply Test.colors
    | apply Test.either
    | apply Test.each
    | apply Test.someRow
    | apply Test.neg
    | apply Test.imp
    | apply Test.eq
    | apply Test.lt
    | apply Test.le
    | exact Extract.self
    | apply Extract.left
    | apply Extract.right

/-! ### Bounding the witness -/

private theorem color_witness {n : ℕ} {E : Pairs} (hw : GraphColoring.WellFormed (n, E, n)) :
    ∃ c, GraphColoring.Verification.ok n n E c = true ∧
      (bitEncode c).length ≤ E.length * (12 * E.length + 3) := by
  have hf : GraphColoring.GraphColoringFeasible (n, E, n) := by
    unfold GraphColoring.GraphColoringFeasible
    simpa using (GraphColoring.Graph (n, E, n)).colorable_of_fintype
  obtain ⟨c, hc, hl, hb⟩ := GraphColoring.Verification.complete hw hf
  refine ⟨c, hc, ?_⟩
  simpa only [hl, ← Nat.mul_assoc] using GraphColoring.Verification.witness_length_le c _ hb

private theorem short_witness {x : List Bool} {i : GraphMinorTestingInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : GraphMinorTestingFeasible i) :
    ∃ w, Accept i w ∧ (bitEncode w).length ≤ 80 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, k, F⟩ := i
  obtain ⟨c, hc, lc⟩ := color_witness (n := n) (E := E) hw.1
  obtain ⟨b, hb, lb⟩ := color_witness (n := k) (E := F) hw.2
  obtain ⟨C, hC, hl, hr⟩ := table_complete hw hf
  refine ⟨(c, b, C), ⟨hc, hb, hC⟩, ?_⟩
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨-, hkF⟩ := decode_pair_fields hrest
  have hE := decoded_middle_list_length_le hx
  have hF : F.length ≤ x.length := by
    have := decoded_snd_list_length_le hkF
    have := length_frames x
    have := length_frames (afterFrame x)
    omega
  have hsize : n.size ≤ x.length + 1 := by
    have := MaximumWeightConnectedSubgraph.size_decodeNat_le (firstFrame x)
    rw [Option.some.inj hn] at this
    have := length_frames x
    omega
  have hrow (r : Row) (h : r ∈ C) : (bitEncode r).length ≤ 7 * x.length + 10 := by
    obtain ⟨hv, ht, hi, hd⟩ := hr r h
    have small (m : ℕ) (hm : m < n) := (Nat.size_le_size hm.le).trans hsize
    have := small _ hv
    have := small _ ht
    have := small _ hi
    have := small _ hd
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
      (delimit (bitEncode r.2.2.1) ++ bitEncode r.2.2.2))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have lC := MaximumWeightConnectedSubgraph.length_encode_list_le _ C hrow
  have lc' := lc.trans (Nat.mul_le_mul hE (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hE) 3))
  have lb' := lb.trans (Nat.mul_le_mul hF (Nat.add_le_add_right (Nat.mul_le_mul_left 12 hF) 3))
  have lC' := lC.trans (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left 2 hE)))
  change (delimit (bitEncode c) ++ (delimit (bitEncode b) ++ bitEncode C)).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

/-! ### The verifier on arbitrary strings -/

private def verify (g : List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := GraphMinorTestingInstance) q.1).isSome &&
    (bitDecode (α := Witness) q.2).isSome && g (delimit q.1 ++ q.2)

private theorem poly_verify {g : List Bool → Bool} (hg : IsPolyTime g) :
    IsPolyTime (verify g) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hl := polyDecodable_list hp
  have hi : PolyDecodable GraphMinorTestingInstance :=
    polyDecodable_prod hn (polyDecodable_prod hl (polyDecodable_prod hn hl))
  have hc : PolyDecodable Witness := polyDecodable_prod hl (polyDecodable_prod hl
    (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hp))))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) ((polyPack hx hw).comp hg)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **GRAPH MINOR TESTING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphMinorTesting_mem_NP :
    graphMinorTestingDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨g, hg, eg⟩ := test_accept
  refine ⟨Polynomial.C 80 * (Polynomial.X + 1) ^ 2, verify g, poly_verify hg, fun x => ?_⟩
  cases hx : bitDecode (α := GraphMinorTestingInstance) x with
  | none => simp [graphMinorTestingDec, verify, hx]
  | some i =>
    simp only [graphMinorTestingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, ha, hl⟩ := short_witness hx hw hf
      refine ⟨bitEncode w, by simpa using hl, ?_⟩
      have h := (eg _ _ (decodePack hx (bitDecode_bitEncode w))).mpr ha
      simp [verify, hx, h]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hv.1.2
      obtain ⟨hE, hF, ht⟩ := (eg _ _ (decodePack hx hc)).mp hv.2
      exact ⟨⟨(GraphColoring.Verification.sound hE).1,
        (GraphColoring.Verification.sound hF).1⟩, table_sound ht⟩

end MetaMathlibExt.Complexity.NPComplete.GraphMinorTesting
