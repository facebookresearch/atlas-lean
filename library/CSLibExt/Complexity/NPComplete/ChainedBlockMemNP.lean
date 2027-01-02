/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainedBlockDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.EquivFin

/-!
# CHAINED BLOCK belongs to NP

The witness is a shading annotated with block and chain labels and flood-fill depths from
clues. Orthogonal edges preserve block labels and every non-clue black cell has a neighbour of
smaller depth in its block. Chain labels need only be constant along edges: identifying extra
chains makes the distinct-shape test stricter. The size of a block is a count over the cells.

To compare shapes, try the eight orientations and align one pair of cells. It remains to
compare signed displacements in both directions, using binary addition on natural numbers.
The verifier ranges over the rows of the grid, the entries of a row and the eight orientations;
it never iterates up to an unrestricted binary clue.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainedBlock

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open SimpleGraph

private abbrev Mark := Bool × ℕ × ℕ × ℕ

variable {i : ChainedBlockInstance}

private def black (f : Cell i → Mark) : Set (Cell i) := {p | (f p).1 = true}
private def label (f : Cell i → Mark) (p : Cell i) := (f p).2.1
private def chain (f : Cell i → Mark) (p : Cell i) := (f p).2.2.1
private def depth (f : Cell i → Mark) (p : Cell i) := (f p).2.2.2

private def region (f : Cell i → Mark) (p : Cell i) : Set (Cell i) :=
  {q | q ∈ black f ∧ label f q = label f p}

private def Flood (f : Cell i → Mark) : Prop :=
  (∀ p, IsClue i p → p ∈ black f) ∧
  (∀ p ∈ black f, IsClue i p ∨
    ∃ q ∈ region f p, (gridGraph i).Adj p q ∧ depth f q < depth f p) ∧
  (∀ p ∈ black f, ∀ q ∈ black f, (gridGraph i).Adj p q → label f p = label f q) ∧
  ∀ p ∈ black f, ∀ q ∈ region f p, IsClue i p → IsClue i q → p = q

private def Rules (f : Cell i → Mark) : Prop :=
  Flood f ∧
  (∀ p, IsClue i p → 0 < (entry i p).2 → (region f p).ncard = (entry i p).2) ∧
  (∀ p ∈ black f, ∀ q ∈ black f, label f p = label f q ∨ CornerAdj p q →
    chain f p = chain f q) ∧
  (∀ p ∈ black f, ∃ u ∈ region f p, ∃ v ∈ black f, label f u ≠ label f v ∧ CornerAdj u v) ∧
  ∀ p ∈ black f, ∀ q ∈ black f, label f p ≠ label f q → chain f p = chain f q →
    ¬ SameShape (coords (region f p)) (coords (region f q))

private theorem constant_on_path {V : Type} {G : SimpleGraph V} (g : V → ℕ)
    (h : ∀ x y, G.Adj x y → g x = g y) {x y : V} (hr : G.Reachable x y) : g x = g y := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | tail _ e ih => exact ih.trans (h _ _ e)

private abbrev component {B : Set (Cell i)} (p : B) : Block i B :=
  ((gridGraph i).induce B).connectedComponentMk p

private theorem mem_block {B : Set (Cell i)} (p : B) (c : Block i B) :
    p.val ∈ blockCells c ↔ component p = c := by
  constructor
  · rintro ⟨q, hq, e⟩
    exact (Subtype.ext e : q = p) ▸ (c.mem_supp_iff q).mp hq
  · exact fun h => ⟨p, (c.mem_supp_iff p).mpr h, rfl⟩

variable {f : Cell i → Mark}

private theorem Flood.toClue (h : Flood f) (p : black f) :
    ∃ q : black f, IsClue i q.val ∧ label f q.val = label f p.val ∧ component q = component p := by
  induction p using WellFounded.induction (measure (fun v : black f => depth f v.val)).wf with
  | h p ih =>
    rcases h.2.1 _ p.property with hc | ⟨v, hv, hadj, hd⟩
    · exact ⟨p, hc, rfl, rfl⟩
    let u : black f := ⟨v, hv.1⟩
    obtain ⟨q, hq, hl, he⟩ := ih u hd
    have ha : ((gridGraph i).induce (black f)).Adj p u := hadj
    exact ⟨q, hq, hl.trans hv.2, he.trans (ConnectedComponent.sound ha.reachable).symm⟩

private theorem Flood.eq_iff (h : Flood f) (p q : black f) :
    label f p.val = label f q.val ↔ component p = component q := by
  constructor
  · intro e
    obtain ⟨a, ha, la, ea⟩ := h.toClue p
    obtain ⟨b, hb, lb, eb⟩ := h.toClue q
    have ab : a = b := Subtype.ext (h.2.2.2 _ a.property _
      ⟨b.property, lb.trans (la.trans e).symm⟩ ha hb)
    exact ea.symm.trans ((congrArg component ab).trans eb)
  · exact fun e => constant_on_path (fun v : black f => label f v.val)
      (fun a b => h.2.2.1 _ a.property _ b.property) (ConnectedComponent.exact e)

private theorem Flood.cells (h : Flood f) (p : black f) :
    region f p.val = blockCells (component p) := by
  ext q
  constructor
  · intro hq
    exact (mem_block (⟨q, hq.1⟩ : black f) _).mpr ((h.eq_iff _ p).mp hq.2)
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.property, (h.eq_iff u p).mpr ((ConnectedComponent.mem_supp_iff _ _).mp hu)⟩

private theorem Rules.sound (h : Rules f) : ChainedBlockFeasible i := by
  have hf := h.1
  have hc := h.2.2.1
  have step : ∀ a b : black f, CornerAdj a.val b.val → chain f a.val = chain f b.val :=
    fun a b e => hc _ a.property _ b.property (.inr e)
  choose rep hr using fun c : Block i (black f) => c.exists_rep
  let g := fun c => chain f (rep c).val
  have hg (p : black f) : g (component p) = chain f p.val :=
    hc _ (rep _).property _ p.property (.inl ((hf.eq_iff _ p).mpr (hr _)))
  have touch : ∀ c d : Block i (black f), Touch c d → g c = g d := by
    rintro c d ⟨-, _, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, e⟩
    rw [← (c.mem_supp_iff p).mp hp, ← (d.mem_supp_iff q).mp hq, hg, hg]
    exact step p q e
  refine ⟨black f, hf.1, ?_, ?_, ?_, ?_⟩
  · intro c
    obtain ⟨p, hp, -, he⟩ := hf.toClue (rep c)
    have ep : component p = c := he.trans (hr c)
    refine ⟨p.val, ⟨(mem_block p _).mpr ep, hp⟩, ?_⟩
    rintro q ⟨hq, hcl⟩
    rw [← ep, ← hf.cells] at hq
    exact (hf.2.2.2 _ p.property _ hq hp hcl).symm
  · rintro c _ ⟨p, hp, rfl⟩ hcl hn
    rw [← (c.mem_supp_iff p).mp hp, ← hf.cells]
    exact h.2.1 _ hcl hn
  · intro c
    obtain ⟨u, hu, v, hv, hne, e⟩ := h.2.2.2.1 _ (rep c).property
    let q : black f := ⟨v, hv⟩
    have eu : component (⟨u, hu.1⟩ : black f) = c :=
      ((hf.eq_iff _ (rep c)).mp hu.2).trans (hr c)
    exact ⟨component q, fun eq => hne ((hf.eq_iff _ q).mpr (eu.trans eq)),
      u, (mem_block _ _).mpr eu, v, (mem_block q _).mpr rfl, e⟩
  · intro c d hne path
    have eg : g c = g d := constant_on_path (G := chainGraph i (black f)) g (fun a b e =>
      e.2.elim (touch a b) (fun t => (touch b a t).symm)) path
    have el : label f (rep c).val ≠ label f (rep d).val := fun e =>
      hne ((hr c).symm.trans (((hf.eq_iff _ _).mp e).trans (hr d)))
    have hs := h.2.2.2.2 _ (rep c).property _ (rep d).property el eg
    rw [hf.cells, hf.cells, show component (rep c) = c from hr c,
      show component (rep d) = d from hr d] at hs
    exact hs

/-! ### Constructing the annotations -/

private def Bounded (n : ℕ) (m : Mark) : Prop :=
  m.2.1 ≤ n ∧ m.2.2.1 ≤ n ∧ m.2.2.2 ≤ n

private theorem annotate (sol : ChainedBlockFeasible i) :
    ∃ f : Cell i → Mark, Rules f ∧ ∀ p, Bounded (Nat.card (Cell i)) (f p) := by
  classical
  obtain ⟨B, clues, unique, sizes, touches, shapes⟩ := sol
  let G := (gridGraph i).induce B
  let H := chainGraph i B
  let C := fun p : B => component p
  let K := fun p : B => H.connectedComponentMk (C p)
  have root_exists (c : Block i B) : ∃ p : B, C p = c ∧ IsClue i p.val := by
    obtain ⟨_, ⟨⟨p, hp, rfl⟩, hcl⟩, -⟩ := unique c
    exact ⟨p, (c.mem_supp_iff _).mp hp, hcl⟩
  choose root rootC rootClue using root_exists
  let d := fun p : B => G.dist p (root (C p))
  let f : Cell i → Mark := fun p => if hp : p ∈ B then
    let u : B := ⟨p, hp⟩
    (true, (Finite.equivFin _ (C u)).val, (Finite.equivFin _ (K u)).val, d u)
    else (false, 0, 0, 0)
  have shade {p : Cell i} : p ∈ black f ↔ p ∈ B := by
    by_cases hp : p ∈ B <;> simp [black, f, hp]
  have lab (p q : B) : label f p.val = label f q.val ↔ C p = C q := by
    simp [label, f, p.property, q.property, Fin.val_inj]
  have ch (p q : B) : chain f p.val = chain f q.val ↔ K p = K q := by
    simp [chain, f, p.property, q.property, Fin.val_inj]
  have cells (p : B) : region f p.val = blockCells (C p) := by
    ext q
    constructor
    · intro hq
      let u : B := ⟨q, shade.mp hq.1⟩
      exact (mem_block u _).mpr ((lab u p).mp hq.2)
    · rintro ⟨u, hu, rfl⟩
      exact ⟨shade.mpr u.property, (lab u p).mpr (((C p).mem_supp_iff u).mp hu)⟩
  have reach (p : B) : G.Reachable p (root (C p)) :=
    ConnectedComponent.exact (rootC _).symm
  refine ⟨f, ⟨⟨fun p hp => shade.mpr (clues p hp), ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    let u : B := ⟨p, shade.mp hp⟩
    by_cases h : u = root (C u)
    · exact .inl (show IsClue i u.val from h.symm ▸ rootClue (C u))
    right
    obtain ⟨w, hw⟩ := (reach u).exists_walk_length_eq_dist
    generalize he : root (C u) = z at w hw h
    cases w with
    | nil => exact (h rfl).elim
    | @cons _ v _ ha w =>
      have e : C v = C u := ConnectedComponent.sound (G := G) ha.reachable.symm
      refine ⟨v.val, ⟨shade.mpr v.property, (lab v u).mpr e⟩, ha, ?_⟩
      change depth f v.val < depth f u.val
      simp only [depth, f, v.property, u.property, ↓reduceDIte, Subtype.coe_eta, d, e, he]
      rw [Walk.length_cons] at hw
      exact lt_of_le_of_lt (dist_le w) (by omega)
  · intro p hp q hq a
    exact (lab ⟨p, shade.mp hp⟩ ⟨q, shade.mp hq⟩).mpr
      (ConnectedComponent.sound (G := G) (Adj.reachable a))
  · intro p hp q hq a b
    let u : B := ⟨p, shade.mp hp⟩
    exact (unique (C u)).unique ⟨(mem_block u _).mpr rfl, a⟩ ⟨cells u ▸ hq, b⟩
  · intro p hp hn
    let u : B := ⟨p, clues p hp⟩
    have hu : p ∈ blockCells (C u) := (mem_block u _).mpr rfl
    rw [← sizes _ p hu hp hn, show region f p = _ from cells u]
  · intro p hp q hq a
    let u : B := ⟨p, shade.mp hp⟩
    let v : B := ⟨q, shade.mp hq⟩
    apply (ch u v).mpr
    by_cases eq : C u = C v
    · exact congrArg H.connectedComponentMk eq
    have ht : Touch (C u) (C v) := ⟨eq, p, (mem_block u _).mpr rfl, q,
      (mem_block v _).mpr rfl, a.resolve_left (mt (lab u v).mp eq)⟩
    exact ConnectedComponent.sound (G := H) (Adj.reachable ⟨eq, .inl ht⟩)
  · intro p hp
    let u : B := ⟨p, shade.mp hp⟩
    obtain ⟨c, ne, _, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, a⟩ := touches (C u)
    have ev : C v = C u := ((C u).mem_supp_iff v).mp hv
    have ew : C w = c := (c.mem_supp_iff w).mp hw
    exact ⟨v.val, ⟨shade.mpr v.property, (lab v u).mpr ev⟩, w.val, shade.mpr w.property,
      fun e => ne (ev.symm.trans (((lab v w).mp e).trans ew)), a⟩
  · intro p hp q hq ne e
    let u : B := ⟨p, shade.mp hp⟩
    let v : B := ⟨q, shade.mp hq⟩
    rw [show region f p = _ from cells u, show region f q = _ from cells v]
    exact shapes _ _ (mt (lab u v).mpr ne) (ConnectedComponent.exact ((ch u v).mp e))
  · intro p
    by_cases hp : p ∈ B
    · let u : B := ⟨p, hp⟩
      have hB := Nat.card_le_card_of_injective (Subtype.val : B → Cell i) Subtype.val_injective
      have hC := (Nat.card_le_card_of_surjective C (fun c => c.exists_rep)).trans hB
      have hK := (Nat.card_le_card_of_surjective H.connectedComponentMk
        (fun c => c.exists_rep)).trans hC
      obtain ⟨w, hw⟩ := (reach u).exists_isPath
      simp only [Bounded, f, hp, ↓reduceDIte]
      exact ⟨(Finite.equivFin _ (C u)).isLt.le.trans hC,
        (Finite.equivFin _ (K u)).isLt.le.trans hK,
        (dist_le w).trans (hw.length_lt_natCard.le.trans hB)⟩
    · simp [Bounded, f, hp]

/-! ### Eliminating the unbounded translation in `SameShape` -/

private abbrev Orientation := Bool × Bool × Bool
private def xy (p : Cell i) : ℤ × ℤ := (p.1.val, p.2.val)

private def MatchAt (s : Orientation) (p v r u : Cell i) : Prop :=
  latticeSymm s (xy r) + (xy v - latticeSymm s (xy p)) = xy u

private def Aligned (p : Cell i) (S T : Set (Cell i)) : Prop :=
  ∃ s ∈ (Finset.univ : Finset Orientation).toList, ∃ v ∈ T,
    (∀ r ∈ S, ∃ u ∈ T, MatchAt s p v r u) ∧ (∀ u ∈ T, ∃ r ∈ S, MatchAt s p v r u)

private theorem aligned_iff {p : Cell i} {S T : Set (Cell i)} (hp : p ∈ S) :
    Aligned p S T ↔ SameShape (coords S) (coords T) := by
  change Aligned p S T ↔ SameShape (xy '' S) (xy '' T)
  simp only [Aligned, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, v, -, forward, backward⟩
    refine ⟨s, xy v - latticeSymm s (xy p), Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨r, hr, he⟩ := backward u hu
      exact ⟨xy r, ⟨r, hr, rfl⟩, he⟩
    · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      obtain ⟨u, hu, he⟩ := forward r hr
      exact ⟨u, hu, he.symm⟩
  · rintro ⟨s, t, eq⟩
    have move (r : Cell i) (hr : r ∈ S) : latticeSymm s (xy r) + t ∈ xy '' T :=
      eq.symm ▸ (show latticeSymm s (xy r) + t ∈ (fun z => latticeSymm s z + t) '' (xy '' S)
        from ⟨xy r, ⟨r, hr, rfl⟩, rfl⟩)
    obtain ⟨v, hv, e⟩ := move p hp
    have ht : xy v - latticeSymm s (xy p) = t := by rw [e, add_comm, add_sub_cancel_right]
    refine ⟨s, v, hv, ?_, ?_⟩
    · intro r hr
      obtain ⟨u, hu, hu'⟩ := move r hr
      exact ⟨u, hu, by rw [MatchAt, ht, hu']⟩
    · intro u hu
      have h : xy u ∈ xy '' T := ⟨u, hu, rfl⟩
      rw [eq] at h
      obtain ⟨_, ⟨r, hr, rfl⟩, he⟩ := h
      exact ⟨r, hr, by rw [MatchAt, ht]; exact he⟩

private theorem sameShape_iff {f : Cell i → Mark} {p : Cell i} (hp : p ∈ black f)
    {T : Set (Cell i)} :
    SameShape (coords (region f p)) (coords T) ↔ Aligned p (region f p) T :=
  (aligned_iff (show p ∈ region f p from ⟨hp, rfl⟩)).symm

-- The displacement equation without subtraction, one coordinate at a time.
private theorem matchAt_iff {s : Orientation} {p v r u : Cell i} : MatchAt s p v r u ↔
    let a : ℕ × ℕ := if s.1 = true then (p.2, p.1) else (p.1, p.2)
    let b : ℕ × ℕ := if s.1 = true then (r.2, r.1) else (r.1, r.2)
    ((if s.2.1 = true then a.1 else b.1) + v.1 = u.1 + if s.2.1 = true then b.1 else a.1) ∧
      (if s.2.2 = true then a.2 else b.2) + v.2 = u.2 + if s.2.2 = true then b.2 else a.2 := by
  obtain ⟨_ | _, _ | _, _ | _⟩ := s <;>
    simp only [MatchAt, latticeSymm, xy, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ### The verifier -/

private abbrev Certificate := List (List Mark)

-- The mark of the cell `p`. A missing entry reads as a white cell.
private def marks (c : Certificate) (p : Cell i) : Mark :=
  (c.getD p.1 []).getD p.2 (false, 0, 0, 0)

-- The condition of the verifier on a decoded instance and a decoded table of marks.
private def Accept (w : ChainedBlockInstance × Certificate) : Prop :=
  WellFormed w.1 ∧ Rules (marks (i := w.1) w.2)

-- The number of cells that pass a test, by a count over the positions of the grid.
private theorem ncard_cells (P : ℕ × ℕ → Bool) : {p : Cell i | P (p.1, p.2) = true}.ncard =
    (((List.range (rows i)).flatMap fun r => (List.range (cols i)).map fun c => (r, c)).filter
      P).length := by
  have hn : ((List.range (rows i)).flatMap fun r => (List.range (cols i)).map fun c =>
      (r, c)).Nodup := List.nodup_range.product List.nodup_range
  rw [← List.toFinset_card_of_nodup (hn.filter P), ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ (Fin.val_injective.prodMap Fin.val_injective)]
  congr 1
  ext ⟨r, c⟩
  simp [Fin.exists_iff, and_assoc, and_left_comm]

private theorem ncard_region (c : Certificate) (p : Cell i) : (region (marks c) p).ncard =
    (((List.range (rows i)).flatMap fun r => (List.range (cols i)).map fun k => (r, k)).filter
      fun q => ((c.getD q.1 []).getD q.2 (false, 0, 0, 0)).1 &&
        ((c.getD q.1 []).getD q.2 (false, 0, 0, 0)).2.1 == label (marks c) p).length := by
  rw [← ncard_cells]
  congr 1
  ext q
  simp [region, black, label, marks]

-- With the classical instance first, the rules below need no search for decidability instances.
attribute [local instance high] Classical.propDecidable in
private theorem polyAccept : PolyRaw fun w => decide (Accept w) := by
  have conj (p q : Prop) : decide (p ∧ q) = (decide p && decide q) := Bool.decide_and p q
  have disj (p q : Prop) : decide (p ∨ q) = (decide p || decide q) := Bool.decide_or p q
  have imp (p q : Prop) : decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  have lt (a b : ℕ) : decide (a < b) = @decide (a < b) (Nat.decLt a b) := by congr
  have ball {α : Type} (l : List α) (p : α → Prop) :
      decide (∀ x ∈ l, p x) = l.all fun x => decide (p x) := by rw [Bool.eq_iff_iff]; simp
  have bex {α : Type} (l : List α) (p : α → Prop) :
      decide (∃ x ∈ l, p x) = l.any fun x => decide (p x) := by rw [Bool.eq_iff_iff]; simp
  have all {m n : ℕ} (P : Fin m × Fin n → Prop) := Prod.forall (p := P)
  have ex {m n : ℕ} (P : Fin m × Fin n → Prop) := Prod.exists (p := P)
  -- The context supplies the black cell that `sameShape_iff` needs.
  simp +contextual only [Accept, WellFormed, Rules, Flood, ncard_region, sameShape_iff]
  simp only [IsClue, Aligned, matchAt_iff, region, black, label, chain, depth, CornerAdj,
    Set.mem_ofPred_eq, boxProd_adj, pathGraph_adj, Prod.ext_iff, Fin.ext_iff, ne_eq]
  -- Range over the row and column lengths, never over the value of a binary clue.
  simp only [marks, entry, all, ex, Fin.forall_iff, Fin.exists_iff, exists_prop, rows, cols,
    ← List.mem_range (n := List.length _)]
  simp only [conj, disj, imp, lt, ball, bex, beq_eq_decide]
  fun_prop

/-! ### A polynomial bound on the certificate that completeness builds -/

private def certificate (f : Cell i → Mark) : Certificate :=
  List.ofFn fun r => List.ofFn fun c => f (r, c)

private theorem marks_certificate (f : Cell i → Mark) : marks (certificate f) = f := by
  funext p
  simp [marks, certificate, List.getD_eq_getElem?_getD]

private theorem certificate_bound (hf : ∀ p, Bounded (Nat.card (Cell i)) (f p)) {n : ℕ}
    (hn : (bitEncode i).length = n) :
    (bitEncode (certificate f)).length ≤ n * (2 * (n * (10 * n ^ 2 + 11)) + 1) := by
  have hr : rows i ≤ n := hn ▸ PolyRaw.length_le_encode_list i
  have hc : cols i ≤ n := by
    cases i with
    | nil => exact Nat.zero_le _
    | cons r l =>
      subst hn
      exact (PolyRaw.length_le_encode_list r).trans
        (PolyRaw.length_encode_mem_le List.mem_cons_self)
  have hk : Nat.card (Cell i) ≤ n ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hr hc
  have hm (p : Cell i) : (bitEncode (f p)).length ≤ 5 * n ^ 2 + 5 := by
    obtain ⟨ha, hb, hd⟩ := hf p
    have size {k : ℕ} (h : k ≤ Nat.card (Cell i)) : k.size ≤ n ^ 2 :=
      Nat.size_le.mpr ((h.trans hk).trans_lt Nat.lt_two_pow_self)
    simp only [PolyRaw.length_encode_prod, PolyRaw.encode_bool, List.length_singleton,
      BinaryNatEncoding.length_bitEncode]
    have := size ha
    have := size hb
    have := size hd
    omega
  refine (PolyRaw.length_encode_list_le _ (n * (10 * n ^ 2 + 11)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [certificate] using hr))
  intro l hl
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hl
  refine (PolyRaw.length_encode_list_le _ (5 * n ^ 2 + 5) ?_).trans
    (Nat.mul_le_mul (by simpa using hc) (by omega))
  intro m hm'
  obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hm'
  exact hm (r, c)

/-- **CHAINED BLOCK belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem chainedBlock_mem_NP :
    chainedBlockDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ChainedBlockFeasible i)
    (polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_bool cn)))
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_bool dn)))
    (polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_bool
      (polyCanonical_prod cn (polyCanonical_prod cn cn)))))
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_bool
      (polyDecodable_prod dn (polyDecodable_prod dn dn)))))
    (fun x => ?_) polyAccept (fun i c h => (of_decide_eq_true h).imp_right Rules.sound)
    (.X * (2 * (.X * (10 * .X ^ 2 + 11)) + 1)) ?_
  · cases hx : bitDecode (α := ChainedBlockInstance) x <;> simp [chainedBlockDec, hx]
  · rintro i ⟨hw, sol⟩
    obtain ⟨f, hr, hf⟩ := annotate sol
    refine ⟨certificate f, decide_eq_true ⟨hw, (marks_certificate f).symm ▸ hr⟩, ?_⟩
    simpa using certificate_bound hf rfl

end MetaMathlibExt.Complexity.NPComplete.ChainedBlock
