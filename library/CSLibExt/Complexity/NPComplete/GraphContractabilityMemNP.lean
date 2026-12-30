/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphContractabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum

/-!
# GRAPH CONTRACTABILITY belongs to NP

The vertex counts are binary. Even writing down all the isolated vertices could therefore
exceed the certificate budget. Instead, list just the non-roots of the contraction forest,
and give a row (vertex, image, depth) for each edge endpoint. A non-root must have a
neighbour of smaller depth with the same image. The roots with rows have distinct images;
the count of non-roots makes the remaining roots and the unused images equinumerous.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphContractability

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open DecodedInputTests
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Cert := ℕ × List ℕ × List Row

private def linked (E : Edges) (u v : ℕ) : Prop :=
  ∃ e ∈ E, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)

private def rowsOk (n m : ℕ) (E : Edges) (L : List ℕ) (R : List Row) : Prop :=
  (∀ v ∈ L, ∃ a ∈ R, a.1 = v) ∧
  ∀ a ∈ R, a.1 < n ∧ a.2.1 < m ∧
    (∀ b ∈ R, (a.1 = b.1 → a.2.1 = b.2.1) ∧
      (a.1 ∉ L → b.1 ∉ L → a.2.1 = b.2.1 → a.1 = b.1)) ∧
    (a.1 ∈ L → ∃ b ∈ R, a.2.1 = b.2.1 ∧ b.2.2 < a.2.2 ∧ linked E a.1 b.1)

private def edgesOk (E F : Edges) (R : List Row) : Prop :=
  (∀ e ∈ E, ∃ a ∈ R, ∃ b ∈ R, a.1 = e.1 ∧ b.1 = e.2 ∧
    (a.2.1 = b.2.1 ∨ linked F a.2.1 b.2.1)) ∧
  ∀ e ∈ F, ∃ a ∈ R, ∃ b ∈ R, a.2.1 = e.1 ∧ b.2.1 = e.2 ∧ linked E a.1 b.1

private def check (i : GraphContractabilityInstance) (c : Cert) : Prop :=
  WellFormed i ∧ c.2.1.length = c.1 ∧ i.2.2.1 + c.1 = i.1 ∧
  (c.2.1 ++ [i.1]).Pairwise (· < ·) ∧
  rowsOk i.1 i.2.2.1 i.2.1 c.2.1 c.2.2 ∧ edgesOk i.2.1 i.2.2.2 c.2.2

/-! ### Reading fields and quantifying over framed lists

A reader can return any encoding of the indicated field. In particular, natural numbers
in the input need not be canonically encoded. A test need only agree with its specification
on decodable words; we check decodability separately at the top level.
-/

section Readers

variable {α : Type} [BitstringEncoding α] {u v : α → ℕ}

private theorem Checks.link {l : α → Edges} (h : Reads l) (k : Reads u) (j : Reads v) :
    Checks (fun a => linked (l a) (u a) (v a)) := by
  unfold linked
  apply Checks.any h
  have e := (Reads.self (α := α × ℕ × ℕ)).snd
  exact ((Checks.eq e.fst k.lift).and (Checks.eq e.snd j.lift)).or
    ((Checks.eq e.fst j.lift).and (Checks.eq e.snd k.lift))

-- The chain test compares consecutive entries up to the sentinel and rejects the empty list.
private theorem Checks.sorted {l : α → List ℕ} (h : Reads l) (k : Reads u) :
    Checks (fun a => (l a ++ [u a]).Pairwise (· < ·)) := by
  have hc : Checks (fun a =>
      ListChecks.chainTo (fun x y => decide (x < y)) (l a) (u a) = true) := by
    obtain ⟨f, hf, ef⟩ := h
    obtain ⟨g, hg, eg⟩ := k
    let lt := fun (_ x y : List Bool) => decide (decodeNat x < decodeNat y)
    have hp := polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
    refine ⟨_, ListChecks.polyChainToRaw (P := lt) hp polyId hf hg, ?_⟩
    intro s a ha
    rw [ListChecks.chainToRaw_eq (Q := fun x y => decide (x < y)) (ef ha) (eg ha)
      fun _ _ _ _ hx hy => by simp only [lt, Option.some.inj hx, Option.some.inj hy]]
  convert (Checks.lengthEq h (Reads.const 0)).or hc using 1
  funext a
  apply propext
  cases l a with
  | nil => simp
  | cons b bs =>
    rw [← List.isChain_iff_pairwise, List.isChain_cons_append_singleton_iff_forall₂,
      List.forall₂_iff_zip]
    simp [ListChecks.chainTo_def, List.all_eq_true]

private theorem Checks.graph {l : α → Edges} (h : Reads u) (k : Reads l) :
    Checks (fun a => GraphColoring.WellFormed (u a, l a, u a)) := by
  have hd : Checks (fun a => (l a).Nodup) := by
    obtain ⟨f, hf, ef⟩ := k
    have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
    have he := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
    have hp : PolyRaw (fun es : Edges => decide (es.dedup.length = es.length)) := by fun_prop
    refine ⟨_, hf.comp (PolyRaw.decodeElim hc he hp false), ?_⟩
    intro s a ha
    simp [ef ha, List.nodup_iff_length_dedup_eq]
  unfold GraphColoring.WellFormed
  apply Checks.and hd
  apply Checks.all k
  have e := (Reads.self (α := α × ℕ × ℕ)).snd
  exact (Checks.lt e.fst h.lift).and ((Checks.lt e.snd h.lift).and
    ((Checks.eq e.fst e.snd).not.and (Checks.edge k.lift e.snd e.fst).not))

end Readers

private abbrev Context := GraphContractabilityInstance × Cert

private theorem testRows : Checks (fun q : Context =>
    rowsOk q.1.1 q.1.2.2.1 q.1.2.1 q.2.2.1 q.2.2.2) := by
  have i := (Reads.self (α := Context)).fst
  have L := (Reads.self (α := Context)).snd.snd.fst
  have R := (Reads.self (α := Context)).snd.snd.snd
  have a := (Reads.self (α := Context × Row)).snd
  have b := (Reads.self (α := (Context × Row) × Row)).snd
  have t := a.lift (γ := Row)
  unfold rowsOk
  refine Checks.and ?_ ?_
  · apply Checks.all L
    apply Checks.any R.lift
    exact Checks.eq Reads.self.snd.fst Reads.self.fst.snd
  apply Checks.all R
  apply Checks.and (Checks.lt a.fst i.fst.lift)
  apply Checks.and (Checks.lt a.snd.fst i.snd.snd.fst.lift)
  refine Checks.and ?_ ?_
  · apply Checks.all R.lift
    have func := (Checks.eq t.fst b.fst).imp (Checks.eq t.snd.fst b.snd.fst)
    exact func.and ((Checks.mem t.fst L.lift.lift).not.imp
      ((Checks.mem b.fst L.lift.lift).not.imp ((Checks.eq t.snd.fst b.snd.fst).imp
        (Checks.eq t.fst b.fst))))
  · apply Checks.imp (Checks.mem a.fst L.lift)
    apply Checks.any R.lift
    exact (Checks.eq t.snd.fst b.snd.fst).and ((Checks.lt b.snd.snd t.snd.snd).and
      (Checks.link i.snd.fst.lift.lift t.fst b.fst))

private theorem testEdges : Checks (fun q : Context => edgesOk q.1.2.1 q.1.2.2.2 q.2.2.2) := by
  have E := (Reads.self (α := Context)).fst.snd.fst
  have F := (Reads.self (α := Context)).fst.snd.snd.snd
  have R := (Reads.self (α := Context)).snd.snd.snd
  have z := Reads.self (α := ((Context × ℕ × ℕ) × Row) × Row)
  have e := z.fst.fst.snd
  have a := z.fst.snd
  have b := z.snd
  unfold edgesOk
  refine Checks.and ?_ ?_
  · apply Checks.all E
    apply Checks.any R.lift
    apply Checks.any R.lift.lift
    exact (Checks.eq a.fst e.fst).and ((Checks.eq b.fst e.snd).and
      ((Checks.eq a.snd.fst b.snd.fst).or (Checks.link F.lift.lift.lift a.snd.fst b.snd.fst)))
  · apply Checks.all F
    apply Checks.any R.lift
    apply Checks.any R.lift.lift
    exact (Checks.eq a.snd.fst e.fst).and ((Checks.eq b.snd.fst e.snd).and
      (Checks.link E.lift.lift.lift a.fst b.fst))

private theorem testCheck : Checks (fun q : Context => check q.1 q.2) := by
  have i := (Reads.self (α := Context)).fst
  have c := (Reads.self (α := Context)).snd
  have hG := Checks.graph i.fst i.snd.fst
  have hH := Checks.graph i.snd.snd.fst i.snd.snd.snd
  have wf : Checks (fun q : Context => WellFormed q.1) := by
    simpa only [GraphColoring.WellFormed, WellFormed, and_assoc] using hG.and hH
  exact wf.and ((Checks.lengthEq c.snd.fst c.fst).and
    ((Checks.eq (Decoded.Readable.add i.snd.snd.fst c.fst) i.fst).and
      ((Checks.sorted c.snd.fst i.fst).and (testRows.and testEdges))))

/-! ### Soundness -/

open Cslib.Complexity.Karp (edgeGraph)

private abbrev Roots (n : ℕ) (L : List ℕ) := {v : Fin n // v.val ∉ L}

variable {n m : ℕ} {E F : Edges} {L : List ℕ} {R : List Row}

private theorem root_count (hs : (L ++ [n]).Pairwise (· < ·)) :
    Fintype.card (Roots n L) + L.length = n := by
  obtain ⟨hp, -, hb⟩ := List.pairwise_append.mp hs
  let e : {v : Fin n // v.val ∈ L} ≃ ↥L.toFinset :=
    { toFun := fun v => ⟨v.1.val, List.mem_toFinset.mpr v.2⟩
      invFun := fun v =>
        ⟨⟨v, hb _ (List.mem_toFinset.mp v.2) n (by simp)⟩, List.mem_toFinset.mp v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, List.toFinset_card_of_nodup (hp.imp ne_of_lt)] at hc
  have hle := Fintype.card_subtype_le (fun v : Fin n => v.val ∈ L)
  unfold Roots
  rw [Fintype.card_subtype_compl (fun v : Fin n => v.val ∈ L), ← hc, Nat.sub_add_cancel hle,
    Fintype.card_fin]

-- Extend the partial injection on the roots. This also works when the target is empty:
-- a non-root would still need a row with a valid image.
private theorem extendRows (hr : rowsOk n m E L R) (hc : Fintype.card (Roots n L) = m) :
    ∃ f : Fin n → Fin m, Function.Bijective (fun v : Roots n L => f v.1) ∧
      ∀ a ∈ R, ∀ v : Fin n, v.val = a.1 → (f v).val = a.2.1 := by
  classical
  let known := fun v : ℕ => ∃ a ∈ R, a.1 = v
  let label := fun v => if h : known v then h.choose.2.1 else 0
  have read : ∀ a ∈ R, label a.1 = a.2.1 := by
    intro a ha
    have h : known a.1 := ⟨a, ha, rfl⟩
    rw [show label a.1 = h.choose.2.1 by simp [label, h]]
    exact ((hr.2 _ h.choose_spec.1).2.2.1 a ha).1 h.choose_spec.2
  have bound : ∀ v, known v → label v < m := by
    rintro _ ⟨a, ha, rfl⟩
    rw [read a ha]
    exact (hr.2 a ha).2.1
  let S : Set (Roots n L) := {v | known v.1.val}
  let p := fun v : Roots n L => label v.1.val
  have maps : Set.MapsTo p S (Finset.range m) := fun v hv => Finset.mem_range.mpr (bound _ hv)
  have inj : Set.InjOn p S := by
    intro v hv w hw h
    obtain ⟨a, ha, ea⟩ := hv
    obtain ⟨b, hb, eb⟩ := hw
    change label v.1.val = label w.1.val at h
    rw [← ea, ← eb, read a ha, read b hb] at h
    refine Subtype.ext (Fin.ext ?_)
    rw [← ea, ← eb]
    exact ((hr.2 a ha).2.2.1 b hb).2 (ea.symm ▸ v.2) (eb.symm ▸ w.2) h
  obtain ⟨g, hg⟩ := maps.exists_equiv_extend_of_card_eq (by simpa using hc) inj
  let f : Fin n → Fin m := fun v => if h : v.val ∈ L then ⟨label v, bound v (hr.1 v h)⟩
    else ⟨(g ⟨v, h⟩).1, Finset.mem_range.mp (g ⟨v, h⟩).2⟩
  have root (v : Roots n L) : (f v.1).val = (g v).1 := by simp [f, v.2]
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro v w h
    exact g.injective (Subtype.ext ((root v).symm.trans ((congrArg Fin.val h).trans (root w))))
  · intro x
    obtain ⟨v, hv⟩ := g.surjective ⟨x.val, Finset.mem_range.mpr x.isLt⟩
    exact ⟨v, Fin.ext ((root v).trans (congrArg Subtype.val hv))⟩
  · intro a ha v hv
    rw [← read a ha, ← hv]
    by_cases h : v.val ∈ L
    · simp [f, h]
    · exact (root ⟨v, h⟩).trans (hg _ ⟨a, ha, hv.symm⟩)

private theorem adj_linked (hw : GraphColoring.WellFormed (n, E, n)) (u v : Fin n) :
    (edgeGraph n E).Adj u v ↔ linked E u v := by
  change (u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E)) ↔ _
  constructor
  · rintro ⟨-, h | h⟩
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨⟨a, b⟩, he, h⟩
    have hne : a ≠ b := (hw.2 _ he).2.2.1
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    · exact ⟨fun h => hne (congrArg Fin.val h.symm), Or.inr he⟩

private theorem connectedRows (hw : GraphColoring.WellFormed (n, E, n))
    (hr : rowsOk n m E L R) {f : Fin n → Fin m}
    (hb : Function.Bijective (fun v : Roots n L => f v.1))
    (hf : ∀ a ∈ R, ∀ v : Fin n, v.val = a.1 → (f v).val = a.2.1) (x : Fin m) :
    ((edgeGraph n E).induce {v | f v = x}).Connected := by
  obtain ⟨r, hrx⟩ := hb.2 x
  let V := {v : Fin n // f v = x}
  let G := (edgeGraph n E).induce {v | f v = x}
  let s : V := ⟨r.1, hrx⟩
  have base (v : V) (h : v.1.val ∉ L) : v = s :=
    Subtype.ext (congrArg (fun z : Roots n L => z.1)
      (hb.1 (a₁ := ⟨v.1, h⟩) (a₂ := r) (v.2.trans hrx.symm)))
  have step : ∀ d, ∀ a ∈ R, a.2.2 = d → ∀ v : V, v.1.val = a.1 → G.Reachable v s := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a ha hd v hv
      by_cases h : a.1 ∈ L
      · obtain ⟨b, hb, he, hl, hadj⟩ := (hr.2 a ha).2.2.2 h
        let w : Fin n := ⟨b.1, (hr.2 b hb).1⟩
        have hwx : f w = x := (Fin.ext ((hf b hb w rfl).trans
          (he.symm.trans (hf a ha v.1 hv).symm))).trans v.2
        have edge : G.Adj v ⟨w, hwx⟩ := (adj_linked hw v.1 w).mpr (hv.symm ▸ hadj)
        exact edge.reachable.trans (ih _ (hd ▸ hl) b hb rfl ⟨w, hwx⟩ rfl)
      · rw [base v (hv.symm ▸ h)]
  have reach (v : V) : G.Reachable v s := by
    by_cases h : v.1.val ∈ L
    · obtain ⟨a, ha, he⟩ := hr.1 _ h
      exact step _ a ha rfl v he.symm
    · rw [base v h]
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨s, fun v => (reach v).symm⟩

private theorem imageRows (hw : GraphColoring.WellFormed (n, E, n))
    (ht : GraphColoring.WellFormed (m, F, m)) (hr : rowsOk n m E L R) (he : edgesOk E F R)
    {f : Fin n → Fin m} (hf : ∀ a ∈ R, ∀ v : Fin n, v.val = a.1 → (f v).val = a.2.1) :
    (edgeGraph n E).map f = edgeGraph m F := by
  have forward (u v : Fin n) (h : (u.val, v.val) ∈ E) (hne : f u ≠ f v) :
      (edgeGraph m F).Adj (f u) (f v) := by
    obtain ⟨a, ha, b, hb, ea, eb, h⟩ := he.1 _ h
    rw [adj_linked ht, hf a ha u ea.symm, hf b hb v eb.symm]
    exact h.resolve_left fun e => hne (Fin.ext ((hf a ha u ea.symm).trans
      (e.trans (hf b hb v eb.symm).symm)))
  have backward (x y : Fin m) (h : (x.val, y.val) ∈ F) (hne : x ≠ y) :
      ((edgeGraph n E).map f).Adj x y := by
    obtain ⟨a, ha, b, hb, ea, eb, h⟩ := he.2 _ h
    let u : Fin n := ⟨a.1, (hr.2 a ha).1⟩
    let v : Fin n := ⟨b.1, (hr.2 b hb).1⟩
    exact ⟨hne, u, v, (adj_linked hw u v).mpr h, Fin.ext ((hf a ha u rfl).trans ea),
      Fin.ext ((hf b hb v rfl).trans eb)⟩
  ext x y
  constructor
  · rintro ⟨hne, u, v, hadj, rfl, rfl⟩
    exact hadj.2.elim (fun h => forward u v h hne) (fun h => (forward v u h hne.symm).symm)
  · intro h
    exact h.2.elim (fun e => backward x y e h.ne) (fun e => (backward y x e h.ne.symm).symm)

private theorem sound {i : GraphContractabilityInstance} {c : Cert} (h : check i c) :
    WellFormed i ∧ GraphContractabilityFeasible i := by
  obtain ⟨n, E, m, F⟩ := i
  obtain ⟨k, L, R⟩ := c
  obtain ⟨hw, hl, hm, hs, hr, he⟩ := h
  have hc := root_count hs
  dsimp only at hc hl hm
  obtain ⟨f, hb, hf⟩ := extendRows hr (by dsimp only; omega)
  exact ⟨hw, f, connectedRows ⟨hw.1, hw.2.1⟩ hr hb hf,
    imageRows ⟨hw.1, hw.2.1⟩ hw.2.2 hr he hf⟩

/-! ### Completeness -/

-- Choose a root in each fibre and use distances inside that fibre for depths.
private theorem depths {f : Fin n → Fin m}
    (hc : ∀ x, ((edgeGraph n E).induce {v | f v = x}).Connected) :
    ∃ (r : Fin m → Fin n) (d : Fin n → ℕ), (∀ x, f (r x) = x) ∧ (∀ v, d v < n) ∧
      ∀ v, v ≠ r (f v) → ∃ w, (edgeGraph n E).Adj v w ∧ f v = f w ∧ d w < d v := by
  classical
  let V := fun x => {v : Fin n // f v = x}
  let G := fun x => (edgeGraph n E).induce {v | f v = x}
  let s : ∀ x, V x := fun x => (hc x).nonempty.some
  let d := fun v => (G (f v)).dist (s (f v)) ⟨v, rfl⟩
  have hd (x) (w : V x) : d w.1 = (G x).dist (s x) w := by
    obtain ⟨w, rfl⟩ := w
    rfl
  refine ⟨fun x => (s x).1, d, fun x => (s x).2, fun v => ?_, fun v hv => ?_⟩
  · obtain ⟨p, hp, he⟩ := (hc (f v)).exists_path_of_dist (s (f v)) ⟨v, rfl⟩
    have h := hp.length_lt
    rw [he] at h
    exact lt_of_lt_of_le h ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
  · have h : (⟨v, rfl⟩ : V (f v)) ≠ s (f v) := fun he => hv (congrArg Subtype.val he)
    obtain ⟨w, hadj, he⟩ := SimpleGraph.exists_parent (hc (f v)) h
    exact ⟨w.1, hadj, w.2.symm, (hd _ w).trans_lt (Nat.lt_of_succ_le he.le)⟩

private theorem endpoint_bound (S : Finset (Fin n))
    (hs : ∀ v ∈ S, ∃ w, (edgeGraph n E).Adj v w) : S.card ≤ 2 * E.length := by
  have sub : S.image Fin.val ⊆ (E.map Prod.fst ++ E.map Prod.snd).toFinset := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, h⟩ := hs v hv
    rw [List.mem_toFinset, List.mem_append]
    exact h.2.elim (fun e => Or.inl (List.mem_map.mpr ⟨_, e, rfl⟩))
      (fun e => Or.inr (List.mem_map.mpr ⟨_, e, rfl⟩))
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ Fin.val_injective, List.length_append,
    List.length_map, List.length_map, ← two_mul] at h
  exact h

private theorem recordEdges (hw : GraphColoring.WellFormed (n, E, n))
    (ht : GraphColoring.WellFormed (m, F, m)) {f : Fin n → Fin m}
    (he : (edgeGraph n E).map f = edgeGraph m F) (d : Fin n → ℕ)
    (hR : ∀ u v, (edgeGraph n E).Adj u v → (u.val, (f u).val, d u) ∈ R) :
    edgesOk E F R := by
  constructor
  · intro e h
    let u : Fin n := ⟨e.1, (hw.2 e h).1⟩
    let v : Fin n := ⟨e.2, (hw.2 e h).2.1⟩
    have hadj : (edgeGraph n E).Adj u v := (adj_linked hw u v).mpr ⟨e, h, Or.inl ⟨rfl, rfl⟩⟩
    refine ⟨_, hR u v hadj, _, hR v u hadj.symm, rfl, rfl, ?_⟩
    by_cases hne : f u = f v
    · exact Or.inl (congrArg Fin.val hne)
    · refine Or.inr ((adj_linked ht (f u) (f v)).mp ?_)
      rw [← he]
      exact SimpleGraph.map_adj_apply' hadj hne
  · intro e h
    let x : Fin m := ⟨e.1, (ht.2 e h).1⟩
    let y : Fin m := ⟨e.2, (ht.2 e h).2.1⟩
    have hxy := (adj_linked ht x y).mpr ⟨e, h, Or.inl ⟨rfl, rfl⟩⟩
    rw [← he, SimpleGraph.map_adj'] at hxy
    obtain ⟨-, u, v, hadj, hu, hv⟩ := hxy
    exact ⟨_, hR u v hadj, _, hR v u hadj.symm, congrArg Fin.val hu, congrArg Fin.val hv,
      (adj_linked hw u v).mp hadj⟩

private theorem complete (hw : WellFormed (n, E, m, F))
    (h : GraphContractabilityFeasible (n, E, m, F)) :
    ∃ L R, check (n, E, m, F) (L.length, L, R) ∧ L.length ≤ 2 * E.length ∧
      R.length ≤ 2 * E.length ∧ ∀ a ∈ R, a.2.2 < n := by
  classical
  obtain ⟨f, hc, he⟩ := h
  change Fin n → Fin m at f
  obtain ⟨r, d, hfr, hd, parent⟩ := depths (E := E) (f := f) hc
  let S := Finset.univ.filter fun v => ∃ w, (edgeGraph n E).Adj v w
  have hs (v) : v ∈ S ↔ ∃ w, (edgeGraph n E).Adj v w := by simp [S]
  have hsize := endpoint_bound S (fun v hv => (hs v).mp hv)
  let T := S.filter fun v => v ≠ r (f v)
  let L := (T.image Fin.val).sort
  have memL (v : Fin n) : v.val ∈ L ↔ v ≠ r (f v) := by
    simp only [L, Finset.mem_sort, Finset.mem_image, Fin.val_inj, exists_eq_right, T,
      Finset.mem_filter]
    exact and_iff_right_of_imp fun h => (hs v).mpr (by
      obtain ⟨w, hw, -⟩ := parent v h
      exact ⟨w, hw⟩)
  have listed (x) (hx : x ∈ L) : ∃ v ∈ S, v.val = x := by
    rw [show L = (T.image Fin.val).sort from rfl, Finset.mem_sort] at hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨v, (Finset.mem_filter.mp hv).1, rfl⟩
  have hsort : (L ++ [n]).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨(T.image Fin.val).sortedLT_sort.pairwise,
      List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    obtain ⟨v, -, rfl⟩ := listed x hx
    rw [List.mem_singleton.mp hy]
    exact v.isLt
  let e : Roots n L ≃ Fin m :=
    { toFun := fun v => f v.1
      invFun := fun x => ⟨r x, fun h => (memL _).mp h (by rw [hfr])⟩
      left_inv := fun v => Subtype.ext (not_ne_iff.mp (mt (memL _).mpr v.2)).symm
      right_inv := hfr }
  have hcount := root_count hsort
  rw [Fintype.card_congr e, Fintype.card_fin] at hcount
  let row := fun v : Fin n => (v.val, (f v).val, d v)
  let R := S.toList.map row
  have memR (v) (hv : v ∈ S) : row v ∈ R := List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩
  have repr (a) (ha : a ∈ R) : ∃ v, row v = a := by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨v, rfl⟩
  have hg : GraphColoring.WellFormed (n, E, n) := ⟨hw.1, hw.2.1⟩
  have hedges := recordEdges hg (F := F) hw.2.2 (f := f) he d (R := R)
    (fun u v huv => memR u ((hs u).mpr ⟨v, huv⟩))
  refine ⟨L, R, ⟨hw, rfl, hcount, hsort, ⟨?_, ?_⟩, hedges⟩, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := listed x hx
    exact ⟨_, memR v hv, rfl⟩
  · intro a ha
    obtain ⟨v, rfl⟩ := repr a ha
    refine ⟨v.isLt, (f v).isLt, ?_, ?_⟩
    · intro b hb
      obtain ⟨w, rfl⟩ := repr b hb
      dsimp only [row]
      refine ⟨fun h => congrArg (fun u => (f u).val) (Fin.ext h), fun hv hw h => ?_⟩
      have ev : v = r (f v) := not_ne_iff.mp (mt (memL v).mpr hv)
      have ew : w = r (f w) := not_ne_iff.mp (mt (memL w).mpr hw)
      exact congrArg Fin.val (ev.trans ((congrArg r (Fin.ext h)).trans ew.symm))
    · intro hv
      obtain ⟨w, hw, hfw, hlt⟩ := parent v ((memL v).mp hv)
      exact ⟨_, memR w ((hs w).mpr ⟨v, hw.symm⟩), congrArg Fin.val hfw, hlt,
        (adj_linked hg v w).mp hw⟩
  · rw [Finset.length_sort]
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hsize)
  · simpa [R] using hsize
  · intro a ha
    obtain ⟨v, rfl⟩ := repr a ha
    exact hd v

/-! ### Certificate size and NP membership -/

private theorem short {x : List Bool} (hx : bitDecode x = some (n, E, m, F))
    (hc : check (n, E, m, F) (L.length, L, R)) (hl : L.length ≤ 2 * E.length)
    (hr : R.length ≤ 2 * E.length) (hd : ∀ a ∈ R, a.2.2 < n) :
    (bitEncode (L.length, L, R)).length ≤ 50 * (x.length + 1) ^ 2 := by
  have hs : n.size ≤ x.length + 1 := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    rw [← Option.some.inj hp, List.length_append, length_delimit]
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] at h
    omega
  have he := decoded_middle_list_length_le hx
  have hm : m + L.length = n := hc.2.2.1
  have hb (v : ℕ) (hv : v ≤ n) : v.size ≤ x.length + 1 := (Nat.size_le_size hv).trans hs
  have hk := hb L.length (by omega)
  have el := list_nat_encode_length_le L (x.length + 1) fun v hv =>
    hb v ((List.pairwise_append.mp hc.2.2.2.1).2.2 v hv n (by simp)).le
  have er : (bitEncode R).length ≤ R.length * (2 * (5 * (x.length + 1) + 2) + 1) := by
    refine length_bitEncode_list_le fun a ha => ?_
    have hv : a.1 < n := (hc.2.2.2.2.1.2 a ha).1
    have hw : a.2.1 < m := (hc.2.2.2.2.1.2 a ha).2.1
    have h₁ := hb a.1 hv.le
    have h₂ := hb a.2.1 (by omega)
    have h₃ := hb a.2.2 (hd a ha).le
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have el' := el.trans (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left 2 he)))
  have er' := er.trans (Nat.mul_le_mul_right _ (hr.trans (Nat.mul_le_mul_left 2 he)))
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **GRAPH CONTRACTABILITY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphContractability_mem_NP :
    graphContractabilityDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have he := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable GraphContractabilityInstance :=
    polyDecodable_prod hn (polyDecodable_prod he (polyDecodable_prod hn he))
  have hc : PolyDecodable Cert := polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hn)
    (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn))))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ GraphContractabilityFeasible i)
    hi hc (Polynomial.C 50 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    testCheck (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := GraphContractabilityInstance) x <;>
      simp [graphContractabilityDec, hx]
  · obtain ⟨n, E, m, F⟩ := i
    obtain ⟨L, R, h, hl, hr, hd⟩ := complete hg.1 hg.2
    exact ⟨(L.length, L, R), h, by simpa using short hx h hl hr hd⟩

end MetaMathlibExt.Complexity.NPComplete.GraphContractability
