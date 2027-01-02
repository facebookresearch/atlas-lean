/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Prod.Lex.Basic
import MathlibExt.Computability.TuringMachine.Composition

/-!
# FEEDBACK VERTEX SET on edge digraphs belongs to NP

Only vertices mentioned by the arc list need certificate rows. Each row gives a vertex, two
endpoint labels in a root digraph and a topological rank. A separate list names the deletions.
Pairs of rows certify the line digraph property and strict increase on surviving arcs. Isolated
vertices can be restored as arcs on fresh endpoints. A sorted copy of the arcs certifies that the
input has no repetitions, even if equal numbers have different binary representations.

`Pass` checks only the three explicit lists in a certificate `(sorted arcs, deletions, rows)`
and the input arc list. It need not require unique rows: `sound` chooses any row for each
covered vertex, since `Compatible` holds for every pair. In the other direction `complete`
uses at most twice the arc count in rows. Even labels bounded by twice the binary vertex
count take only linearly many bits, giving the quadratic certificate bound in `short`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DecodedInputTests

private abbrev Edge := ℕ × ℕ
private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Cert := List Edge × List ℕ × List Row
private abbrev Input := FeedbackVertexSetEdgeDigraphInstance × Cert

/-! ### Checking distinctness by a sorted witness -/

private def Next (a b : Edge) : Prop := a.1 = a.2 ∨ b.1 = b.2 ∨ toLex a < toLex b

private def Ordered (s : List Edge) : Prop :=
  ∀ p ∈ ((0, 0) :: s).zip (s ++ [(0, 0)]), Next p.1 p.2

private theorem ordered_iff (s : List Edge) (hs : ∀ a ∈ s, a.1 ≠ a.2) :
    Ordered s ↔ s.Pairwise (fun a b => toLex a < toLex b) := by
  have aux (a : Edge) (l : List Edge) (h : ∀ b ∈ l, b.1 ≠ b.2) :
      (∀ p ∈ (a :: l).zip (l ++ [(0, 0)]), Next p.1 p.2) ↔
        (a.1 = a.2 ∨ ∀ b ∈ l, toLex a < toLex b) ∧ l.Pairwise (fun x y => toLex x < toLex y) := by
    induction l generalizing a with
    | nil => simp [Next]
    | cons b l ih =>
      have hb := h b (by simp)
      simp only [List.cons_append, List.zip_cons_cons, List.forall_mem_cons,
        ih b (fun c hc => h c (by simp [hc])), List.pairwise_cons, hb, false_or]
      unfold Next
      simp only [hb, false_or]
      constructor
      · rintro ⟨ha | ha, hall, hp⟩
        · exact ⟨.inl ha, hall, hp⟩
        · exact ⟨.inr ⟨ha, fun c hc => ha.trans (hall c hc)⟩, hall, hp⟩
      · rintro ⟨ha | ha, hall, hp⟩
        · exact ⟨.inl ha, hall, hp⟩
        · exact ⟨.inr ha.1, hall, hp⟩
  simpa only [Ordered, true_or, true_and, eq_self] using aux (0, 0) s hs

private theorem sorted_copy (A : List Edge) (h : A.Nodup) (ha : ∀ a ∈ A, a.1 ≠ a.2) :
    ∃ s, List.Perm s A ∧ Ordered s := by
  let t := (A.map toLex).toFinset
  let s := (t.sort (· ≤ ·)).map ofLex
  have hp : s.Perm A := by
    have hperm := t.sort_perm_toList (· ≤ ·)
    have hn := h.map (show Function.Injective (toLex : Edge → Lex Edge) from fun _ _ e => e)
    have h' := hperm.trans (List.toFinset_toList hn)
    simpa [s, List.map_map, Function.comp_def] using h'.map ofLex
  refine ⟨s, hp, (ordered_iff _ fun a hm => ha a (hp.subset hm)).mpr ?_⟩
  exact List.pairwise_map.mpr t.sortedLT_sort.pairwise

private def Covers (rows : List Row) (v : ℕ) : Prop := ∃ r ∈ rows, r.1 = v

private def Compatible (A : List Edge) (D : List ℕ) (r s : Row) : Prop :=
  (r.2.1 = s.2.1 ∧ r.2.2.1 = s.2.2.1 → r.1 = s.1) ∧
  ((r.1, s.1) ∈ A ↔ r.2.2.1 = s.2.1) ∧
  (r.2.2.1 = s.2.1 → r.1 ∈ D ∨ s.1 ∈ D ∨ r.2.2.2 < s.2.2.2)

private def Pass (q : Input) : Prop :=
  0 < q.1.2.2 ∧ q.1.2.2 ≤ q.1.1 ∧ q.2.2.1.length ≤ q.1.2.2 ∧
  q.2.1.length = q.1.2.1.length ∧ Ordered q.2.1 ∧ (∀ a ∈ q.2.1, a ∈ q.1.2.1) ∧
  (∀ a ∈ q.1.2.1, a.1 < q.1.1 ∧ a.2 < q.1.1 ∧ a.1 ≠ a.2 ∧
    Covers q.2.2.2 a.1 ∧ Covers q.2.2.2 a.2) ∧
  ∀ r ∈ q.2.2.2, ∀ s ∈ q.2.2.2, Compatible q.1.2.1 q.2.2.1 r s

/-! ### Finite representations and ranks -/

/-- Relabel just the values used by the two endpoint maps. -/
private theorem compress {n : ℕ} {α : Type} (t h : Fin n → α) :
    ∃ (m : ℕ) (f : Fin n → Fin m) (g : Fin n → Fin m), m ≤ 2 * n ∧
      (∀ a b, f a = f b ↔ t a = t b) ∧ (∀ a b, g a = g b ↔ h a = h b) ∧
      (∀ a b, g a = f b ↔ h a = t b) := by
  classical
  let u : Bool × Fin n → α := fun p => if p.1 then h p.2 else t p.2
  let e := Fintype.equivFin (Set.range u)
  let k (b : Bool) (a : Fin n) := e ⟨u (b, a), ⟨(b, a), rfl⟩⟩
  refine ⟨_, k false, k true, ?_, ?_, ?_, ?_⟩
  · simpa using Fintype.card_range_le u
  all_goals intro a b; simp [k, e.injective.eq_iff, Subtype.ext_iff, u]

private theorem walk {V : Type} {R : V → V → Prop} {a b : V} (h : Relation.TransGen R a b) :
    ∃ m : ℕ, ∃ f : Fin (m + 2) → V, f 0 = a ∧ f (Fin.last (m + 1)) = b ∧
      ∀ j : Fin (m + 1), R (f j.castSucc) (f j.succ) := by
  induction h with
  | single h =>
    refine ⟨0, ![a, _], rfl, rfl, ?_⟩
    intro j
    fin_cases j
    exact h
  | @tail b c _ h ih =>
    obtain ⟨m, f, ha, hb, hf⟩ := ih
    let g : Fin (m + 3) → V := Fin.snoc f c
    refine ⟨m + 1, g, ?_, Fin.snoc_last _ _, ?_⟩
    · exact (Fin.snoc_castSucc (α := fun _ => V) c f 0).trans ha
    · intro j
      induction j using Fin.lastCases with
      | last => simpa [g, hb] using h
      | cast j => simpa [g, ← Fin.castSucc_succ] using hf j

/-- Count strict predecessors under surviving reachability. On an arc `a → b`, the predecessor
set grows strictly because it gains `a`, which cannot reach itself. -/
private theorem ranks {i : FeedbackVertexSetEdgeDigraphInstance} {S : Finset (Fin i.1)}
    (hit : ∀ (m : ℕ) (f : Fin (m + 2) → Fin i.1),
      SimpleGraph.IsDirectedCycle (Arc i) m f → ∃ j, f j ∈ S) :
    ∃ d : Fin i.1 → ℕ, (∀ v, d v ≤ i.1) ∧
      ∀ a b, Arc i a b → a ∉ S → b ∉ S → d a < d b := by
  classical
  let R (a b : Fin i.1) := Arc i a b ∧ a ∉ S ∧ b ∉ S
  have ac (a) (ha : Relation.TransGen R a a) : False := by
    obtain ⟨m, f, h₀, h₁, hf⟩ := walk ha
    obtain ⟨j, hj⟩ := hit m f ⟨h₀.trans h₁.symm, fun j => (hf j).1⟩
    induction j using Fin.cases with
    | zero => exact (hf 0).2.1 hj
    | succ j => exact (hf j).2.2 hj
  let pred (v) := Finset.univ.filter fun u => Relation.TransGen R u v
  refine ⟨fun v => (pred v).card, fun v => by simpa using (pred v).card_le_univ, ?_⟩
  intro a b hab ha hb
  have hr : R a b := ⟨hab, ha, hb⟩
  apply Finset.card_lt_card
  refine ⟨fun u hu => ?_, fun h => ac a (Finset.mem_filter.mp (h ?_)).2⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.tail hr⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single hr⟩

/-! ### Certificates and solutions -/

private theorem sound {i : FeedbackVertexSetEdgeDigraphInstance} {c : Cert} (hc : Pass (i, c)) :
    WellFormed i ∧ FeedbackVertexSetEdgeDigraphFeasible i := by
  classical
  obtain ⟨s, D, L⟩ := c
  unfold Pass at hc
  dsimp only at hc
  obtain ⟨hk, hn, hd, hl, ho, hs, ha, hh⟩ := hc
  have hnd : s.Nodup := by
    have hp := (ordered_iff s fun e he => (ha e (hs e he)).2.2.1).mp ho
    exact hp.imp fun hab he => (ne_of_lt hab) (congrArg toLex he)
  have hperm := hnd.subperm (show s ⊆ i.2.1 from fun _ he => hs _ he)
  obtain ⟨l, hp, hsub⟩ := hperm
  have heq := hsub.eq_of_length (hp.length_eq.trans hl)
  have pick (v : Fin i.1) : ∃ r : Row, Covers L v.val → r ∈ L ∧ r.1 = v.val := by
    by_cases hv : Covers L v.val
    · obtain ⟨r, hr⟩ := hv
      exact ⟨r, fun _ => hr⟩
    · exact ⟨default, fun h => (hv h).elim⟩
  choose row hrow using pick
  have pair (a b : Fin i.1) (h₁ : Covers L a.val) (h₂ : Covers L b.val) :
      ((row a).2.1 = (row b).2.1 ∧ (row a).2.2.1 = (row b).2.2.1 → a.val = b.val) ∧
      (Arc i a b ↔ (row a).2.2.1 = (row b).2.1) ∧
      ((row a).2.2.1 = (row b).2.1 → a.val ∈ D ∨ b.val ∈ D ∨
        (row a).2.2.2 < (row b).2.2.2) := by
    simpa only [Compatible, Arc, (hrow a h₁).2, (hrow b h₂).2] using
      hh _ (hrow a h₁).1 _ (hrow b h₂).1
  let t (v : Fin i.1) : ℕ ⊕ (Bool × Fin i.1) :=
    if Covers L v.val then .inl (row v).2.1 else .inr (false, v)
  let h (v : Fin i.1) : ℕ ⊕ (Bool × Fin i.1) :=
    if Covers L v.val then .inl (row v).2.2.1 else .inr (true, v)
  obtain ⟨m, f, g, -, ht, he, hc⟩ := compress t h
  have root : IsEdgeDigraph i.1 i.2.1 := by
    refine ⟨m, f, g, ?_, ?_⟩
    · intro a b hab
      rw [Prod.mk.injEq, ht, he] at hab
      by_cases h₁ : Covers L a.val <;> by_cases h₂ : Covers L b.val <;>
        simp only [t, h, h₁, h₂, ite_true, ite_false, Sum.inl.injEq, Sum.inr.injEq,
          Prod.mk.injEq, reduceCtorEq, and_self, true_and] at hab
      · exact Fin.ext ((pair a b h₁ h₂).1 hab)
      · exact hab
    · intro a b
      rw [hc]
      constructor
      · intro hab
        obtain ⟨h₁, h₂⟩ := (ha _ hab).2.2.2
        simpa only [t, h, h₁, h₂, ite_true, Sum.inl.injEq] using (pair a b h₁ h₂).2.1.mp hab
      · intro hab
        by_cases h₁ : Covers L a.val <;> by_cases h₂ : Covers L b.val <;>
          simp only [t, h, h₁, h₂, ite_true, ite_false, Sum.inl.injEq, Sum.inr.injEq,
            Prod.mk.injEq, reduceCtorEq, false_and] at hab
        exact (pair a b h₁ h₂).2.1.mpr hab
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∈ D
  refine ⟨⟨⟨heq ▸ hp.nodup_iff.mpr hnd, fun e hmem => ?_⟩, root, hk, hn⟩,
    S, ?_, ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := ha e hmem
    exact ⟨h₁, h₂, h₃⟩
  · rw [← Finset.card_image_of_injective S Fin.val_injective]
    refine (Finset.card_le_card ?_).trans (D.toFinset_card_le.trans hd)
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
  · intro k p cyc
    by_contra! miss
    have inc : StrictMono (fun j => (row (p j)).2.2.2) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro j
      obtain ⟨h₁, h₂⟩ := (ha _ (cyc.2 j)).2.2.2
      have H := (pair _ _ h₁ h₂).2
      have out (u) (hu : (p u).val ∈ D) := miss u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      exact ((H.2 (H.1.mp (cyc.2 j))).resolve_left (out _)).resolve_left (out _)
    exact (show (0 : Fin (k + 2)) ≠ Fin.last (k + 1) by simp) (inc.injective
      (congrArg (fun v => (row v).2.2.2) cyc.1))

private def Small (n l : ℕ) (c : Cert) : Prop :=
  c.1.length ≤ l ∧ c.2.1.length ≤ 2 * l ∧ c.2.2.length ≤ 2 * l ∧
  (∀ e ∈ c.1, e.1 ≤ n ∧ e.2 ≤ n) ∧ (∀ v ∈ c.2.1, v ≤ n) ∧
  ∀ r ∈ c.2.2, r.1 ≤ n ∧ r.2.1 ≤ 2 * n ∧ r.2.2.1 ≤ 2 * n ∧ r.2.2.2 ≤ n

private theorem complete {i : FeedbackVertexSetEdgeDigraphInstance} (hw : WellFormed i)
    (hf : FeedbackVertexSetEdgeDigraphFeasible i) :
    ∃ c, Pass (i, c) ∧ Small i.1 i.2.1.length c := by
  classical
  obtain ⟨⟨hnd, ha⟩, ⟨_, t, h, hinj, hadj⟩, hk, hn⟩ := hw
  obtain ⟨S, hs, hhit⟩ := hf
  obtain ⟨d, hd, hr⟩ := ranks hhit
  obtain ⟨m, f, g, hm, ht, he, hc⟩ := compress t h
  obtain ⟨s, hp, ho⟩ := sorted_copy i.2.1 hnd fun a h => (ha a h).2.2
  let V := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  let U := Finset.univ.filter fun v : Fin i.1 => v.val ∈ V
  have hu : U.card ≤ 2 * i.2.1.length := by
    rw [← Finset.card_image_of_injective U Fin.val_injective]
    refine (Finset.card_le_card ?_).trans (V.toFinset_card_le.trans ?_)
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    · simp [V, two_mul]
  let row (v : Fin i.1) : Row := (v.val, (f v).val, (g v).val, d v)
  let L := U.toList.map row
  let D := (U ∩ S).toList.map Fin.val
  have cov (v : ℕ) (hv : v < i.1) (hm : v ∈ V) : Covers L v := by
    let a : Fin i.1 := ⟨v, hv⟩
    have hmem : a ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
    exact ⟨row a, List.mem_map.mpr ⟨a, Finset.mem_toList.mpr hmem, rfl⟩, rfl⟩
  have del (a : Fin i.1) (h₁ : a ∈ U.toList) (h₂ : a ∈ S) : a.val ∈ D :=
    List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_inter.mpr
      ⟨Finset.mem_toList.mp h₁, h₂⟩), rfl⟩
  have dl : D.length = (U ∩ S).card := by simp [D]
  refine ⟨(s, D, L), ⟨hk, hn,
    dl.le.trans ((Finset.card_le_card Finset.inter_subset_right).trans hs),
    hp.length_eq, ho, fun _ he => hp.subset he, ?_, ?_⟩, hp.length_eq.le,
    dl.le.trans ((Finset.card_le_card Finset.inter_subset_left).trans hu), ?_, ?_, ?_, ?_⟩
  · intro a ha'
    obtain ⟨h₁, h₂, h₃⟩ := ha a ha'
    exact ⟨h₁, h₂, h₃, cov _ h₁ (List.mem_append_left _ (List.mem_map_of_mem ha')),
      cov _ h₂ (List.mem_append_right _ (List.mem_map_of_mem ha'))⟩
  · intro r hr' q hq'
    obtain ⟨a, h₁, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨b, h₂, rfl⟩ := List.mem_map.mp hq'
    simp only [Compatible, row, Fin.val_inj, ht, he, hc, hadj, iff_self, true_and]
    refine ⟨fun h => hinj (Prod.ext h.1 h.2), fun hab => ?_⟩
    by_cases h₃ : a ∈ S
    · exact .inl (del a h₁ h₃)
    by_cases h₄ : b ∈ S
    · exact .inr (.inl (del b h₂ h₄))
    exact .inr (.inr (hr a b ((hadj a b).mpr hab) h₃ h₄))
  · simpa [L] using hu
  · intro e he'
    exact ⟨(ha e (hp.subset he')).1.le, (ha e (hp.subset he')).2.1.le⟩
  · intro v hv
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hv
    exact a.isLt.le
  · intro r h₁
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp h₁
    exact ⟨a.isLt.le, (f a).isLt.le.trans hm, (g a).isLt.le.trans hm, hd a⟩

/-! ### Reading the certificate on raw bit strings

`Reads` tracks a raw projection by what it decodes to, not by a canonical encoding. `Checks`
tracks tests on successful decodes. Both require polynomial running time on *all* strings.
-/

/-- The two shifted copies of the sorted witness have a loop as a boundary marker. -/
private theorem checkOrdered : Checks fun q : Input => Ordered q.2.1 := by
  let z : Edge := (0, 0)
  have shift : PolyRaw (fun s : List Edge => (z :: s).zip (s ++ [z])) :=
    (((PolyRaw.const z).cons PolyRaw.id).pair (PolyRaw.id.append (PolyRaw.const [z]))).comp
      PolyRaw.zip
  have pairs : Reads fun q : Input => (z :: q.2.1).zip (q.2.1 ++ [z]) := by
    obtain ⟨f, hf, ef⟩ := (Reads.self (α := Input)).snd.fst
    have edge := polyCanonical_prod polyCanonical_nat polyCanonical_nat
    obtain ⟨c, hc, ec⟩ := polyCanonical_list edge
    obtain ⟨g, hg, eg⟩ := shift
    refine ⟨_, (hf.comp hc).comp hg, fun h => ?_⟩
    rw [Function.comp_apply, Function.comp_apply, ec _ _ (ef h), eg, bitDecode_bitEncode]
  unfold Ordered
  apply Checks.all pairs
  simp only [Next, Prod.Lex.toLex_lt_toLex]
  have e := (Reads.self (α := Input × Edge × Edge)).snd
  exact (Checks.eq e.fst.fst e.fst.snd).or ((Checks.eq e.snd.fst e.snd.snd).or
    ((Checks.lt e.fst.fst e.snd.fst).or ((Checks.eq e.fst.fst e.snd.fst).and
      (Checks.lt e.fst.snd e.snd.snd))))

private theorem checkRows : Checks fun q : Input => ∀ r ∈ q.2.2.2, ∀ s ∈ q.2.2.2,
    Compatible q.1.2.1 q.2.2.1 r s := by
  have rows := (Reads.self (α := Input)).snd.snd.snd
  apply Checks.all rows
  apply Checks.all rows.lift
  have q := Reads.self (α := (Input × Row) × Row)
  have a := q.fst.snd
  have b := q.snd
  have D := q.fst.fst.snd.snd.fst
  have h := Checks.eq a.snd.snd.fst b.snd.fst
  have arc := Checks.edge q.fst.fst.fst.snd.fst a.fst b.fst
  simp only [Compatible, iff_def]
  exact (((Checks.eq a.snd.fst b.snd.fst).and (Checks.eq a.snd.snd.fst b.snd.snd.fst)).imp
    (Checks.eq a.fst b.fst)).and (((arc.imp h).and (h.imp arc)).and
      (h.imp ((Checks.mem a.fst D).or ((Checks.mem b.fst D).or
        (Checks.lt a.snd.snd.snd b.snd.snd.snd)))))

private theorem checkPass : Checks Pass := by
  have q := Reads.self (α := Input)
  have n := q.fst.fst
  have k := q.fst.snd.snd
  have A := q.fst.snd.fst
  have s := q.snd.fst
  have D := q.snd.snd.fst
  have L := q.snd.snd.snd
  have len : Reads fun x : Input => x.1.2.1.length := Decoded.Readable.len A
  unfold Pass Covers
  apply Checks.and (Checks.lt (Reads.const 0) k)
  apply Checks.and (by simpa only [not_lt] using (Checks.lt n k).not)
  apply Checks.and (Checks.lengthLe D k)
  apply Checks.and (Checks.lengthEq s len)
  apply Checks.and checkOrdered
  have e := (Reads.self (α := Input × Edge)).snd
  apply Checks.and
  · apply Checks.all s
    exact Checks.edge A.lift e.fst e.snd
  refine Checks.and ?_ checkRows
  apply Checks.all A
  apply Checks.and (Checks.lt e.fst n.lift)
  apply Checks.and (Checks.lt e.snd n.lift)
  apply Checks.and (Checks.eq e.fst e.snd).not
  exact (Checks.any L.lift (Checks.eq Reads.self.snd.fst e.fst.lift)).and
    (Checks.any L.lift (Checks.eq Reads.self.snd.fst e.snd.lift))

/-! ### A quadratic bound in the input length -/

private theorem short {x : List Bool} {i : FeedbackVertexSetEdgeDigraphInstance} {c : Cert}
    (hx : bitDecode x = some i) (h : Small i.1 i.2.1.length c) :
    (bitEncode c).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨n, A, K⟩ := i
  obtain ⟨s, D, L⟩ := c
  obtain ⟨hs, hd, hr, he, hv, hl⟩ := h
  dsimp only at hs hd hr he hv hl
  have len : A.length ≤ x.length := decoded_middle_list_length_le hx
  have size : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, hx', hp, -⟩ := decoded_pair_parts hx
    have hn : decodeNat p = n := Option.some.inj hp
    rw [← hn, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hx', List.length_append,
      length_delimit]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le p).trans (by omega)
  have bound (v : ℕ) (h : v ≤ 2 * n) : v.size ≤ x.length + 2 := by
    have := Nat.size_le.mp size
    rw [Nat.size_le, show x.length + 2 = (x.length + 1) + 1 by rfl, pow_succ]
    omega
  have edges : (bitEncode s).length ≤ x.length * (2 * (3 * (x.length + 2) + 1) + 1) := by
    apply Decoded.list_bound (a := 3 * (x.length + 2) + 1) (hs.trans len)
    intro e hmem
    obtain ⟨h₁, h₂⟩ := he e hmem
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := Nat.size_le_size h₁
    have := Nat.size_le_size h₂
    omega
  have deleted : (bitEncode D).length ≤ 2 * x.length * (2 * (x.length + 2) + 1) := by
    refine (list_nat_encode_length_le D (x.length + 2) ?_).trans
      (Nat.mul_le_mul_right _ (hd.trans (Nat.mul_le_mul_left _ len)))
    exact fun v hmem => bound v ((hv v hmem).trans (by omega))
  have rows : (bitEncode L).length ≤ 2 * x.length * (2 * (7 * (x.length + 2) + 3) + 1) := by
    apply Decoded.list_bound (a := 7 * (x.length + 2) + 3) (hr.trans (Nat.mul_le_mul_left _ len))
    intro r hmem
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hl r hmem
    have := Nat.size_le_size h₁
    have := bound _ h₂
    have := bound _ h₃
    have := Nat.size_le_size h₄
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
      bitEncode r.2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  change (delimit (bitEncode s) ++ (delimit (bitEncode D) ++ bitEncode L)).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **FEEDBACK VERTEX SET on edge digraphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetEdgeDigraph_mem_NP :
    feedbackVertexSetEdgeDigraphDec ∈ Cslib.Complexity.NP := by
  classical
  have p := polyDecodable_nat
  have pe := polyDecodable_prod p p
  have pl := polyDecodable_list pe
  have hi : PolyDecodable FeedbackVertexSetEdgeDigraphInstance :=
    polyDecodable_prod p (polyDecodable_prod pl p)
  have hc : PolyDecodable Cert := polyDecodable_prod pl (polyDecodable_prod (polyDecodable_list p)
    (polyDecodable_list (polyDecodable_prod p (polyDecodable_prod p pe))))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ FeedbackVertexSetEdgeDigraphFeasible i)
    (check := fun i c => Pass (i, c)) hi hc (Polynomial.C 100 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPass (fun _ _ h => sound h) (fun _ _ hx hg => ?_)
  · cases h : bitDecode (α := FeedbackVertexSetEdgeDigraphInstance) x <;>
      simp [feedbackVertexSetEdgeDigraphDec, h]
  · obtain ⟨c, hp, hsmall⟩ := complete hg.1 hg.2
    exact ⟨c, hp, by simpa using short hx hsmall⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraph
