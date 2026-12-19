/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CliqueGraphRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Preorder.Finite

/-!
# Clique graph recognition belongs to NP

For each listed edge, choose a point shared by the two corresponding maximal cliques.
Record the vertices whose cliques contain that point. These rows cover the edges, and
any pairwise intersecting collection of rows has a common vertex. We check the latter
property by testing triples of vertices, not by enumerating subfamilies. In the reverse
direction adjoining singleton rows makes the stars of distinct vertices incomparable.

The vertex count is binary. Only endpoints and one default vertex need occur in the
certificate; in particular, isolated vertices need not be enumerated.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Certificate := List ℕ × List (List ℕ)

private def two (p q r : Prop) : Prop := (p ∧ q) ∨ (p ∧ r) ∨ (q ∧ r)

private def triples (D : List ℕ) (rows : List (List ℕ)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∃ d ∈ D, ∀ r ∈ rows, two (a ∈ r) (b ∈ r) (c ∈ r) → d ∈ r

private def valid (i : CliqueGraphRecognitionInstance) (w : Certificate) : Prop :=
  0 ∈ w.1 ∧ (∀ a ∈ w.1, a < i.1) ∧
  (∀ r ∈ w.2, (∃ a ∈ w.1, a ∈ r) ∧ ∀ a ∈ r, a ∈ w.1 ∧ ∀ b ∈ r,
    a = b ∨ (a, b) ∈ i.2 ∨ (b, a) ∈ i.2) ∧
  (∀ e ∈ i.2, ∃ r ∈ w.2, e.1 ∈ r ∧ e.2 ∈ r) ∧ triples w.1 w.2

-- With a common point for the old rows, add one new row. Maintain a point in the
-- new row and in the old rows processed so far, using one triple per step.
private theorem commonPoint {J : Type} (R : J → ℕ → Prop) {D : List ℕ} (hD : 0 ∈ D)
    (s : Finset J) (hp : ∀ j ∈ s, ∀ k ∈ s, ∃ a ∈ D, R j a ∧ R k a)
    (ht : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∃ d ∈ D, ∀ j ∈ s,
      two (R j a) (R j b) (R j c) → R j d) : ∃ a ∈ D, ∀ j ∈ s, R j a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, hD, by simp⟩
  | @insert j s _ ih =>
    have hs := Finset.subset_insert j s
    have hj := Finset.mem_insert_self j s
    obtain ⟨a, ha, hA⟩ := ih (fun k hk l hl => hp k (hs hk) l (hs hl)) (by
      intro a ha b hb c hc
      obtain ⟨d, hd, h⟩ := ht a ha b hb c hc
      exact ⟨d, hd, fun k hk => h k (hs hk)⟩)
    have aux (t : Finset J) (hst : t ⊆ s) : ∃ b ∈ D, R j b ∧ ∀ k ∈ t, R k b := by
      induction t using Finset.induction_on with
      | empty =>
        obtain ⟨b, hb, h, _⟩ := hp j hj j hj
        exact ⟨b, hb, h, by simp⟩
      | @insert k t _ ih' =>
        have hts := (Finset.subset_insert k t).trans hst
        have hk := hst (Finset.mem_insert_self k t)
        obtain ⟨b, hb, hbj, hB⟩ := ih' hts
        obtain ⟨c, hc, hcj, hck⟩ := hp j hj k (hs hk)
        obtain ⟨d, hd, h⟩ := ht a ha b hb c hc
        refine ⟨d, hd, h j hj (.inr (.inr ⟨hbj, hcj⟩)), ?_⟩
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact h _ (hs hk) (.inr (.inl ⟨hA _ hk, hck⟩))
        · exact h l (hs (hts hl)) (.inl ⟨hA l (hts hl), hB l hl⟩)
    obtain ⟨b, hb, hbj, hB⟩ := aux s (Finset.Subset.refl _)
    exact ⟨b, hb, by simpa using And.intro hbj hB⟩

private theorem graph_iff {i : CliqueGraphRecognitionInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2) := Iff.rfl

private theorem clique_iff {V : Type} {H : SimpleGraph V}
    {s t : {s : Set V // Maximal H.IsClique s}} :
    (cliqueGraph H).Adj s t ↔ s ≠ t ∧ ∃ x, x ∈ s.val ∧ x ∈ t.val := by
  rw [cliqueGraph, SimpleGraph.fromRel_adj, Set.inter_comm t.val, or_self]
  rfl

-- The intersection graph of the rows is a root. Singleton rows ensure that a
-- clique containing the star of a vertex cannot be centred on any other vertex.
private theorem sound {i : CliqueGraphRecognitionInstance} {w : Certificate}
    (h : valid i w) : CliqueGraphRecognitionFeasible i := by
  classical
  obtain ⟨hz, hrange, hrow, hcover, ht⟩ := h
  let Rows := {r : List ℕ // r ∈ w.2}
  let : Fintype Rows := w.2.finite_toSet.fintype
  let m := Fintype.card (Fin i.1 ⊕ Rows)
  let e : Fin i.1 ⊕ Rows ≃ Fin m := Fintype.equivFin _
  let R (j : Fin m) (a : ℕ) : Prop :=
    Sum.elim (fun v : Fin i.1 => a = v.val) (fun r : Rows => a ∈ r.val) (e.symm j)
  have single (v : Fin i.1) (a : ℕ) : R (e (.inl v)) a ↔ a = v.val := by simp [R]
  have row (r : Rows) (a : ℕ) : R (e (.inr r)) a ↔ a ∈ r.val := by simp [R]
  let H := SimpleGraph.fromRel fun j k : Fin m => ∃ a, R j a ∧ R k a
  let star (v : Fin i.1) : Set (Fin m) := {j | R j v.val}
  have inter {s : Set (Fin m)} (hs : H.IsClique s) (j k : Fin m) (hj : j ∈ s)
      (hk : k ∈ s) : ∃ a, R j a ∧ R k a := by
    by_cases he : j = k
    · subst k
      obtain ⟨v | r, rfl⟩ := e.surjective j
      · exact ⟨v.val, (single v _).mpr rfl, (single v _).mpr rfl⟩
      · obtain ⟨a, _, ha⟩ := (hrow r.val r.property).1
        exact ⟨a, (row r _).mpr ha, (row r _).mpr ha⟩
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp (hs hj hk he)).2 with h | ⟨a, hak, haj⟩
    · exact h
    · exact ⟨a, haj, hak⟩
  have centre (s : Set (Fin m)) (hs : H.IsClique s) : ∃ v, s ⊆ star v := by
    by_cases hx : ∃ v, e (.inl v) ∈ s
    · obtain ⟨v, hv⟩ := hx
      refine ⟨v, fun j hj => ?_⟩
      obtain ⟨a, ha, haj⟩ := inter hs _ _ hv hj
      change R j v.val
      exact (single v a).mp ha ▸ haj
    have hr (j : Fin m) (hj : j ∈ s) : ∃ r : Rows, j = e (.inr r) := by
      obtain ⟨v | r, rfl⟩ := e.surjective j
      · exact (hx ⟨v, hj⟩).elim
      · exact ⟨r, rfl⟩
    obtain ⟨d, hd, hds⟩ := commonPoint R hz s.toFinset (by
      simp only [Set.mem_toFinset]
      intro j hj k hk
      obtain ⟨a, ha, hb⟩ := inter hs _ _ hj hk
      obtain ⟨r, rfl⟩ := hr j hj
      exact ⟨a, ((hrow r.val r.property).2 a ((row r a).mp ha)).1, ha, hb⟩) (by
      simp only [Set.mem_toFinset]
      intro a ha b hb c hc
      obtain ⟨d, hd, h⟩ := ht a ha b hb c hc
      refine ⟨d, hd, fun j hj => ?_⟩
      obtain ⟨r, rfl⟩ := hr j hj
      simpa only [row] using h r.val r.property)
    exact ⟨⟨d, hrange d hd⟩, fun j hj => hds j (Set.mem_toFinset.mpr hj)⟩
  have sc (v : Fin i.1) : H.IsClique (star v) := fun _ hj _ hk hne =>
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, .inl ⟨v.val, hj, hk⟩⟩
  have sep {u v : Fin i.1} (h : star u ⊆ star v) : u = v :=
    Fin.ext ((single u _).mp (h ((single u _).mpr rfl))).symm
  have sm (v : Fin i.1) : Maximal H.IsClique (star v) := by
    refine ⟨sc v, fun t ht hsub => ?_⟩
    obtain ⟨u, hu⟩ := centre t ht
    rwa [sep (hsub.trans hu)]
  let f (v : Fin i.1) : {s // Maximal H.IsClique s} := ⟨star v, sm v⟩
  have inj : Function.Injective f := fun _ _ he => sep (le_of_eq (congrArg Subtype.val he))
  have surj : Function.Surjective f := by
    rintro ⟨s, hs⟩
    obtain ⟨v, hv⟩ := centre s hs.1
    exact ⟨v, Subtype.ext (hs.eq_of_subset (sc v) hv).symm⟩
  refine ⟨m, H, ⟨⟨Equiv.ofBijective f ⟨inj, surj⟩, fun {u v} => ?_⟩⟩⟩
  change (cliqueGraph H).Adj (f u) (f v) ↔ (Graph i).Adj u v
  rw [clique_iff, graph_iff, inj.ne_iff]
  refine and_congr_right fun huv => ?_
  constructor
  · rintro ⟨j, hu, hv⟩
    change R j u.val at hu
    change R j v.val at hv
    obtain ⟨z | r, rfl⟩ := e.surjective j
    · exact (huv (Fin.ext (((single z _).mp hu).trans ((single z _).mp hv).symm))).elim
    · exact (((hrow _ r.property).2 _ ((row r _).mp hu)).2 _ ((row r _).mp hv)).resolve_left
        (fun h => huv (Fin.ext h))
  · rintro (he | he)
    · obtain ⟨r, hr, hu, hv⟩ := hcover _ he
      exact ⟨e (.inr ⟨r, hr⟩), (row _ _).mpr hu, (row _ _).mpr hv⟩
    · obtain ⟨r, hr, hv, hu⟩ := hcover _ he
      exact ⟨e (.inr ⟨r, hr⟩), (row _ _).mpr hu, (row _ _).mpr hv⟩

-- One point per edge suffices. Even if a maximal clique containing all points
-- selected by a triple is isolated, we only need its label when it contains a
-- selected point, in which case it is not isolated.
private theorem complete {i : CliqueGraphRecognitionInstance} (hw : WellFormed i)
    (hf : CliqueGraphRecognitionFeasible i) :
    ∃ w, valid i w ∧ w.1.length ≤ 2 * i.2.length + 1 ∧ w.2.length = i.2.length ∧
      ∀ r ∈ w.2, r.length ≤ w.1.length := by
  classical
  obtain ⟨m, H, ⟨f⟩⟩ := hf
  obtain ⟨s, _, hs⟩ := Finite.exists_le_maximal (SimpleGraph.isClique_empty (G := H))
  have hn : 0 < i.1 := Nat.zero_lt_of_lt (f.symm ⟨s, hs⟩).isLt
  let D := 0 :: (i.2.map Prod.fst ++ i.2.map Prod.snd)
  have hz : 0 ∈ D := List.mem_cons_self
  have ends (e : ℕ × ℕ) (he : e ∈ i.2) : e.1 ∈ D ∧ e.2 ∈ D :=
    ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem he)),
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem he))⟩
  have range (a : ℕ) (ha : a ∈ D) : a < i.1 := by
    simp only [D, List.mem_cons, List.mem_append, List.mem_map] at ha
    rcases ha with rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact hn
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  let Edge := {e // e ∈ i.2}
  let u (e : Edge) : Fin i.1 := ⟨e.val.1, (hw.2 _ e.property).1⟩
  let v (e : Edge) : Fin i.1 := ⟨e.val.2, (hw.2 _ e.property).2.1⟩
  have points (e : Edge) : ∃ x, x ∈ (f (u e)).val ∧ x ∈ (f (v e)).val := by
    have adj : (Graph i).Adj (u e) (v e) := graph_iff.mpr
      ⟨fun he => (hw.2 _ e.property).2.2.1 (congrArg Fin.val he), .inl e.property⟩
    exact (clique_iff.mp (f.map_rel_iff.mpr adj)).2
  choose p hp hq using points
  have share (a b : Fin i.1) (x : Fin m) (ha : x ∈ (f a).val) (hb : x ∈ (f b).val) :
      a.val = b.val ∨ (a.val, b.val) ∈ i.2 ∨ (b.val, a.val) ∈ i.2 := by
    by_cases he : a = b
    · exact .inl (congrArg Fin.val he)
    exact .inr (graph_iff.mp (f.map_rel_iff.mp (clique_iff.mpr
      ⟨f.injective.ne he, x, ha, hb⟩))).2
  let row (e : Edge) := D.filter fun a => decide (∃ z : Fin i.1, z.val = a ∧ p e ∈ (f z).val)
  have mem (e : Edge) (z : Fin i.1) : z.val ∈ row e ↔ p e ∈ (f z).val := by
    simp only [row, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, t, he, ht⟩
      exact Fin.ext he ▸ ht
    · intro hz'
      refine ⟨?_, z, rfl, hz'⟩
      rcases share z (u e) _ hz' (hp e) with he | he | he
      · rw [he]; exact (ends _ e.property).1
      · exact (ends _ he).1
      · exact (ends _ he).2
  refine ⟨(D, i.2.attach.map row), ⟨hz, range, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
    refine ⟨⟨_, (ends _ e.property).1, (mem e (u e)).mpr (hp e)⟩, ?_⟩
    intro a ha
    have haD := (List.mem_filter.mp ha).1
    refine ⟨haD, fun b hb => ?_⟩
    let z : Fin i.1 := ⟨a, range a haD⟩
    let t : Fin i.1 := ⟨b, range b (List.mem_filter.mp hb).1⟩
    exact share z t (p e) ((mem e z).mp ha) ((mem e t).mp hb)
  · intro e he
    let k : Edge := ⟨e, he⟩
    exact ⟨row k, List.mem_map_of_mem (List.mem_attach _ k), (mem k (u k)).mpr (hp k),
      (mem k (v k)).mpr (hq k)⟩
  · intro a ha b hb c hc
    let A := f ⟨a, range a ha⟩
    let B := f ⟨b, range b hb⟩
    let C := f ⟨c, range c hc⟩
    let S := {x | two (x ∈ A.val) (x ∈ B.val) (x ∈ C.val)}
    have hS : H.IsClique S := by
      intro x hx y hy hne
      have hA : x ∈ A.val → y ∈ A.val → H.Adj x y := fun h k => A.property.1 h k hne
      have hB : x ∈ B.val → y ∈ B.val → H.Adj x y := fun h k => B.property.1 h k hne
      have hC : x ∈ C.val → y ∈ C.val → H.Adj x y := fun h k => C.property.1 h k hne
      simp only [S, Set.mem_ofPred_eq, two] at hx hy
      tauto
    obtain ⟨t, hst, hmax⟩ := Finite.exists_le_maximal hS
    obtain ⟨d, hd⟩ := f.surjective ⟨t, hmax⟩
    have key (e : Edge) (h : two (a ∈ row e) (b ∈ row e) (c ∈ row e)) : d.val ∈ row e := by
      rw [mem, hd]
      apply hst
      change two (p e ∈ A.val) (p e ∈ B.val) (p e ∈ C.val)
      simpa only [A, B, C, ← mem] using h
    refine ⟨if d.val ∈ D then d.val else 0, by split <;> assumption, fun r hr h => ?_⟩
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
    rw [ite_eq_left (List.mem_filter.mp (key e h)).1]
    exact key e h
  · simp [D, two_mul]
  · exact (List.length_map ..).trans List.length_attach
  · intro r hr
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
    exact List.length_filter_le _ _

/-! ### Checking bounded formulas on raw frames -/

-- A projection reads a payload that decodes correctly, without assuming canonical
-- encoding. The Boolean test likewise need only agree on successfully decoded inputs.
private def Reads {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a →
    bitDecode (g x) = some (f a)

private def Checks {α : Type} [BitstringEncoding α] (P : α → Prop) : Prop :=
  ∃ g : List Bool → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyPair unframeBits polyBlocks
  unframeBits_encode)

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem pack_decode {s t : List Bool} {a : α} {b : β} (ha : bitDecode s = some a)
    (hb : bitDecode t = some b) : bitDecode (delimit s ++ t) = some (a, b) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (p, q) => match bitDecode (α := α) p, bitDecode (α := β) q with
      | some u, some v => some (u, v)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp only [ha, hb]

private theorem polySelf : IsPolyTime (fun x : List Bool => x) :=
  isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst

private theorem readsSelf (α : Type) [BitstringEncoding α] : Reads (fun x : α => x) :=
  ⟨_, polySelf, fun _ _ h => h⟩

private theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads fun a => (f a).1 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun x a hx => (decode_pair_fields (he x a hx)).1⟩

private theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads fun a => (f a).2 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun x a hx => (decode_pair_fields (he x a hx)).2⟩

private theorem Reads.up {f : α → β} (h : Reads f) : Reads fun p : α × γ => f p.1 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun x a hx => he _ _ (decode_pair_fields hx).1⟩

private theorem Reads.nat {f : α → ℕ} (h : Reads f) :
    ∃ g : List Bool → List Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a →
      Computability.decodeNat (g x) = f a := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g, hg, fun x a hx => Option.some.inj (he x a hx)⟩

private theorem Reads.eq {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun a => f a = g a := by
  obtain ⟨u, hu, he⟩ := hf.nat
  obtain ⟨v, hv, he'⟩ := hg.nat
  exact ⟨_, polyNatEq hu hv, fun x a hx => by simp only [he x a hx, he' x a hx, decide_eq_true_eq]⟩

private theorem Reads.lt {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun a => f a < g a := by
  obtain ⟨u, hu, he⟩ := hf.nat
  obtain ⟨v, hv, he'⟩ := hg.nat
  exact ⟨_, polyNatLt hu hv, fun x a hx => by simp only [he x a hx, he' x a hx, decide_eq_true_eq]⟩

variable {P Q : α → Prop}

private theorem Checks.and (h : Checks P) (k : Checks Q) : Checks fun a => P a ∧ Q a := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, he'⟩ := k
  exact ⟨_, combine Bool.and hf hg, fun x a hx => by rw [Bool.and_eq_true, he x a hx, he' x a hx]⟩

private theorem Checks.or (h : Checks P) (k : Checks Q) : Checks fun a => P a ∨ Q a := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, he'⟩ := k
  exact ⟨_, combine Bool.or hf hg, fun x a hx => by rw [Bool.or_eq_true, he x a hx, he' x a hx]⟩

private theorem Checks.not (h : Checks P) : Checks fun a => ¬ P a := by
  obtain ⟨f, hf, he⟩ := h
  exact ⟨_, polyNotB hf, fun x a hx => by simp [← he x a hx]⟩

private theorem Checks.imp (h : Checks P) (k : Checks Q) : Checks fun a => P a → Q a := by
  simpa only [imp_iff_not_or] using h.not.or k

-- Each iteration pairs the old environment with the next raw list entry.
private theorem Reads.all {f : α → List β} (h : Reads f) {Q : α × β → Prop} (k : Checks Q) :
    Checks fun a => ∀ b ∈ f a, Q (a, b) := by
  classical
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨t, ht, ht'⟩ := k
  let body := fun c b => t (delimit c ++ b)
  refine ⟨_, polyAllF (P := body) ((polyPack polyFirstFrame polyAfterFrame).comp ht)
    polySelf hg, fun x a hx => ?_⟩
  rw [allF_decode (Q := fun b => decide (Q (a, b))) (he x a hx) (fun b y hy => ?_),
    List.all_eq_true]
  · simp
  · exact Bool.eq_iff_iff.mpr ((ht' _ _ (pack_decode hx hy)).trans (by simp))

private theorem Reads.any {f : α → List β} (h : Reads f) {Q : α × β → Prop} (k : Checks Q) :
    Checks fun a => ∃ b ∈ f a, Q (a, b) := by
  simpa using (h.all k.not).not

private theorem Reads.mem {f : α → ℕ} {g : α → List ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun a => f a ∈ g a := by
  simpa using hg.any (((readsSelf (α × ℕ)).snd).eq hf.up)

private theorem Reads.edge {f g : α → ℕ} {E : α → List (ℕ × ℕ)}
    (hE : Reads E) (hf : Reads f) (hg : Reads g) : Checks fun a => (f a, g a) ∈ E a := by
  have p := (readsSelf (α × (ℕ × ℕ))).snd
  have hp : Checks fun x : α × (ℕ × ℕ) => x.2 = (f x.1, g x.1) := by
    simp only [Prod.ext_iff]
    exact (p.fst.eq hf.up).and (p.snd.eq hg.up)
  simpa using hE.any hp

end

private abbrev Input := CliqueGraphRecognitionInstance × Certificate

private theorem checksTriples : Checks fun q : Input => triples q.2.1 q.2.2 := by
  have D := (readsSelf Input).snd.fst
  have rows := (readsSelf Input).snd.snd
  have a := (readsSelf (Input × ℕ)).snd
  have b := (readsSelf ((Input × ℕ) × ℕ)).snd
  have c := (readsSelf (((Input × ℕ) × ℕ) × ℕ)).snd
  have d := (readsSelf ((((Input × ℕ) × ℕ) × ℕ) × ℕ)).snd
  have r := (readsSelf (((((Input × ℕ) × ℕ) × ℕ) × ℕ) × List ℕ)).snd
  have A := a.up.up.up.up.mem r
  have B := b.up.up.up.mem r
  have C := c.up.up.mem r
  have h := ((A.and B).or ((A.and C).or (B.and C))).imp (d.up.mem r)
  exact D.all (D.up.all (D.up.up.all (D.up.up.up.any (rows.up.up.up.up.all h))))

private theorem checksValid : Checks fun q : Input => valid q.1 q.2 := by
  have q := readsSelf Input
  have D := q.snd.fst
  have rows := q.snd.snd
  have E := q.fst.snd
  have z : Reads (fun _ : Input => (0 : ℕ)) := ⟨_, polyConst [], fun _ _ _ => rfl⟩
  have r := (readsSelf (Input × List ℕ)).snd
  have a := (readsSelf ((Input × List ℕ) × ℕ)).snd
  have b := (readsSelf (((Input × List ℕ) × ℕ) × ℕ)).snd
  have pair := (a.up.eq b).or ((E.up.up.up.edge a.up b).or (E.up.up.up.edge b a.up))
  have hrow := rows.all ((D.up.any (a.mem r.up)).and
    (r.all ((a.mem D.up.up).and (r.up.all pair))))
  have e := (readsSelf (Input × (ℕ × ℕ))).snd
  have t := (readsSelf ((Input × (ℕ × ℕ)) × List ℕ)).snd
  have cover := E.all (rows.up.any ((e.fst.up.mem t).and (e.snd.up.mem t)))
  have range := D.all ((readsSelf (Input × ℕ)).snd.lt q.fst.fst.up)
  exact (z.mem D).and (range.and (hrow.and (cover.and checksTriples)))

-- Use the edge list itself as the colour pairs for the identity colouring. This
-- lets the graph-colouring verifier check well-formedness, including duplicates.
open GraphColoring.Verification in
private theorem identityColouring (n : ℕ) (E : List (ℕ × ℕ)) :
    ok n n E E = true ↔ WellFormed (n, E) := by
  refine ⟨fun h => (GraphColoring.Verification.sound h).1, fun h => ?_⟩
  have recEq : recs E E = E.map (fun e => (e.1, e.2, e.1, e.2)) := by
    simpa using recs_map E id
  simp only [ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, recEq,
    List.all_eq_true, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, em _⟩, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hu, hv, hne, _⟩ := h.2 e he
    exact (single_iff ..).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine h.1.imp_of_mem fun {e f} he hf hne => (pairOk_iff ..).mpr ?_
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun hr => ?_, id, id, id, id⟩
    apply (h.2 f hf).2.2.2
    rwa [show (f.2, f.1) = e from Prod.ext hr.1.symm hr.2.symm]

private theorem checksWellFormed : Checks fun q : Input => WellFormed q.1 := by
  have n := polyFirstFrame.comp polyFirstFrame
  have E := polyFirstFrame.comp polyAfterFrame
  have hg := (polyPair (polyPack n (polyPack E n)) E).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  refine ⟨_, hg, fun x q hx => ?_⟩
  obtain ⟨hn, he⟩ := decode_pair_fields (decode_pair_fields hx).1
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck,
    pack_decode hn (pack_decode he hn), he, identityColouring]

-- Reject undecodable inputs on either tape before using the decoded formula.
private theorem verifier : ∃ V : List Bool × List Bool → Bool, IsPolyTime V ∧
    ∀ x w, V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧
      WellFormed i ∧ valid i c := by
  obtain ⟨t, ht, he⟩ := checksWellFormed.and checksValid
  have hi : PolyDecodable CliqueGraphRecognitionInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hc : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  let V (q : List Bool × List Bool) :=
    (bitDecode (α := CliqueGraphRecognitionInstance) q.1).isSome &&
      (bitDecode (α := Certificate) q.2).isSome && t (delimit q.1 ++ q.2)
  refine ⟨V, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have X := polyFirstFrame.comp hu
    have W := polyAfterFrame.comp hu
    have h := combine Bool.and (combine Bool.and (hi _ X) (hc _ W)) ((polyPack X W).comp ht)
    refine polyFromRaw h fun ⟨x, w⟩ => ?_
    have hq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [hq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, V]
  · cases hx : bitDecode (α := CliqueGraphRecognitionInstance) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [V, hw]
      | some c => simp [V, hx, hw, he _ _ (pack_decode hx hw)]

/-! ### Certificate size and membership -/

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)
open Polynomial (C X)

-- There are at most L + 1 lists (including the domain), each with at most
-- 2L + 1 entries of at most L + 1 bits, for L the length of the raw input.
private noncomputable def bound : Polynomial ℕ :=
  (X + 1) * (C 2 * ((C 2 * X + 1) * (C 2 * (X + 1) + 1)) + 1)

private theorem short {x : List Bool} {i : CliqueGraphRecognitionInstance} {w : Certificate}
    (hx : bitDecode x = some i) (h : valid i w) (hd : w.1.length ≤ 2 * i.2.length + 1)
    (hl : w.2.length = i.2.length) (hr : ∀ r ∈ w.2, r.length ≤ w.1.length) :
    (bitEncode w).length ≤ bound.eval x.length := by
  have hE : i.2.length ≤ x.length := decoded_snd_list_length_le hx
  have hn : i.1.size ≤ x.length + 1 := by
    obtain ⟨p, r, he, hp, _⟩ := decoded_pair_parts hx
    have hp' : Computability.decodeNat p = i.1 := Option.some.inj hp
    rw [← hp', ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode, he]
    apply (length_normalizeNat_le p).trans
    simp only [List.length_append, length_delimit]
    omega
  let B := (2 * x.length + 1) * (2 * (x.length + 1) + 1)
  have size (r : List ℕ) (mem : r ∈ w.1 :: w.2) : (bitEncode r).length ≤ B := by
    have hs : r.length ≤ w.1.length ∧ ∀ a ∈ r, a ∈ w.1 := by
      rcases List.mem_cons.mp mem with rfl | hm
      · exact ⟨le_rfl, fun _ ha => ha⟩
      · exact ⟨hr _ hm, fun a ha => ((h.2.2.1 _ hm).2 a ha).1⟩
    exact (list_nat_encode_length_le r (x.length + 1) (fun a ha =>
      (Nat.size_le_size (h.2.1 a (hs.2 a ha)).le).trans hn)).trans
        (Nat.mul_le_mul_right _ (by omega))
  -- The domain is the first frame and each subsequent frame is a row.
  change (((w.1 :: w.2).map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten]
  refine (List.sum_le_length_nsmul _ (2 * B + 1) ?_).trans ?_
  · intro l hl'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hq
    rw [length_delimit]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (size r hr')) _
  · simp only [List.length_map, List.length_cons, hl, smul_eq_mul, bound, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hE)

/-- **CLIQUE GRAPH (clique graph recognition) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem cliqueGraphRecognition_mem_NP :
    cliqueGraphRecognitionDec ∈ Cslib.Complexity.NP := by
  obtain ⟨V, hv, spec⟩ := verifier
  refine ⟨bound, V, hv, fun x => ?_⟩
  constructor
  · intro h
    unfold cliqueGraphRecognitionDec at h
    cases hx : bitDecode (α := CliqueGraphRecognitionInstance) x with
    | none => simp [hx] at h
    | some i =>
      simp only [hx, decide_eq_true_eq] at h
      obtain ⟨w, hw, hd, hl, hr⟩ := complete h.1 h.2
      exact ⟨bitEncode w, short hx hw hd hl hr,
        (spec _ _).mpr ⟨i, w, hx, bitDecode_bitEncode _, h.1, hw⟩⟩
  · rintro ⟨w, _, hw⟩
    obtain ⟨i, c, hx, _, hi, hc⟩ := (spec x w).mp hw
    simp [cliqueGraphRecognitionDec, hx, hi, sound hc]

end MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition
