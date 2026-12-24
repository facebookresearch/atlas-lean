/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainedBlockDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.EquivFin

/-!
# CHAINED BLOCK belongs to NP

The witness is a shading annotated with block and chain labels, flood-fill depths from
clues, and ranks within blocks. Orthogonal edges preserve block labels and every non-clue
black cell has a neighbour of smaller depth in its block. Chain labels need only be constant
along edges: identifying extra chains makes the distinct-shape test stricter.

To compare shapes, try the eight orientations and align one pair of cells. It remains to
compare signed displacements in both directions, using binary addition on natural numbers.
The verifier ranges over a supplied list of indices whose coverage it checks by succession;
it never iterates up to an unrestricted binary clue.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainedBlock

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open SimpleGraph

private abbrev Mark := Bool × ℕ × ℕ × ℕ × ℕ

variable {i : ChainedBlockInstance}

private def black (f : Cell i → Mark) : Set (Cell i) := {p | (f p).1 = true}
private def label (f : Cell i → Mark) (p : Cell i) := (f p).2.1
private def chain (f : Cell i → Mark) (p : Cell i) := (f p).2.2.1
private def depth (f : Cell i → Mark) (p : Cell i) := (f p).2.2.2.1
private def rank (f : Cell i → Mark) (p : Cell i) := (f p).2.2.2.2

private def region (f : Cell i → Mark) (p : Cell i) : Set (Cell i) :=
  {q | q ∈ black f ∧ label f q = label f p}

-- A bijection onto [0,k), checked without enumerating [0,k).
private def Numbered {V : Type} (r : V → ℕ) (S : Set V) (k : ℕ) : Prop :=
  (∃ p ∈ S, r p = 0) ∧
  (∀ p ∈ S, r p < k ∧ (r p + 1 = k ∨ ∃ q ∈ S, r p + 1 = r q)) ∧
  ∀ p ∈ S, ∀ q ∈ S, r p = r q → p = q

private theorem Numbered.size {V : Type} {r : V → ℕ} {S : Set V} {k : ℕ}
    (h : Numbered r S k) : S.ncard = k := by
  have he : r '' S = Set.Iio k := by
    ext n
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (h.2.1 p hp).1
    · change n < k → ∃ p ∈ S, r p = n
      induction n with
      | zero => exact fun _ => h.1
      | succ n ih =>
        intro hn
        obtain ⟨p, hp, e⟩ := ih (by omega)
        rcases (h.2.1 p hp).2 with he | ⟨q, hq, he⟩
        · omega
        exact ⟨q, hq, by omega⟩
  have hinj : Set.InjOn r S := fun p hp q hq => h.2.2 p hp q hq
  rw [← hinj.ncard_image, he]
  change {n : ℕ | n < k}.encard.toNat = k
  rw [Set.Nat.encard_range, ENat.toNat_natCast]

private def Flood (f : Cell i → Mark) : Prop :=
  (∀ p, IsClue i p → p ∈ black f) ∧
  (∀ p ∈ black f, IsClue i p ∨
    ∃ q ∈ region f p, (gridGraph i).Adj p q ∧ depth f q < depth f p) ∧
  (∀ p ∈ black f, ∀ q ∈ black f, (gridGraph i).Adj p q → label f p = label f q) ∧
  ∀ p ∈ black f, ∀ q ∈ region f p, IsClue i p → IsClue i q → p = q

private def Rules (f : Cell i → Mark) : Prop :=
  Flood f ∧
  (∀ p, IsClue i p → 0 < (entry i p).2 → Numbered (rank f) (region f p) (entry i p).2) ∧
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
    exact (h.2.1 _ hcl hn).size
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

private theorem numbered_of_equiv {V : Type} {r : V → ℕ} {S : Set V} [Finite S]
    (hne : S.Nonempty) (hr : ∀ p : S, r p.val = (Finite.equivFin S p).val) :
    Numbered r S S.ncard := by
  let e := Finite.equivFin S
  have onto (n : ℕ) (hn : n < S.ncard) : ∃ p ∈ S, r p = n := by
    rw [← Nat.card_coe_set_eq] at hn
    obtain ⟨p, hp⟩ := e.surjective ⟨n, hn⟩
    exact ⟨_, p.property, (hr p).trans (congrArg Fin.val hp)⟩
  refine ⟨onto 0 (hne.ncard_pos), ?_, ?_⟩
  · intro p hp
    have lt : r p < S.ncard := by
      rw [← Nat.card_coe_set_eq, show r p = _ from hr ⟨p, hp⟩]
      exact (e ⟨p, hp⟩).isLt
    exact ⟨lt, (Nat.eq_or_lt_of_le lt).imp_right fun h => by
      obtain ⟨q, hq, eq⟩ := onto _ h
      exact ⟨q, hq, eq.symm⟩⟩
  · intro p hp q hq eq
    exact congrArg Subtype.val (e.injective (Fin.ext
      ((hr ⟨p, hp⟩).symm.trans (eq.trans (hr ⟨q, hq⟩)))))

private def Bounded (n : ℕ) (m : Mark) : Prop :=
  m.2.1 ≤ n ∧ m.2.2.1 ≤ n ∧ m.2.2.2.1 ≤ n ∧ m.2.2.2.2 ≤ n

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
  let idx := fun p : B => (Finite.equivFin (blockCells (C p))
    ⟨p.val, (mem_block p _).mpr rfl⟩).val
  let f : Cell i → Mark := fun p => if hp : p ∈ B then
    let u : B := ⟨p, hp⟩
    (true, (Finite.equivFin _ (C u)).val, (Finite.equivFin _ (K u)).val, d u, idx u)
    else (false, 0, 0, 0, 0)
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
    apply numbered_of_equiv ⟨p, hu⟩
    rintro ⟨q, hq⟩
    obtain ⟨v, hv, rfl⟩ := hq
    have e : C v = C u := ((C u).mem_supp_iff _).mp hv
    simp only [rank, f, v.property, ↓reduceDIte, Subtype.coe_eta, idx]
    have aux (S T : Set (Cell i)) (eq : S = T) (hs : v.val ∈ S) (ht : v.val ∈ T) :
        (Finite.equivFin S ⟨v.val, hs⟩).val = (Finite.equivFin T ⟨v.val, ht⟩).val := by
      subst T
      rfl
    exact aux _ _ (congrArg blockCells e) _ _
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
        (dist_le w).trans (hw.length_lt_natCard.le.trans hB),
        (Finite.equivFin (blockCells (C u)) ⟨u.val, (mem_block u _).mpr rfl⟩).isLt.le.trans
          (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)⟩
    · simp [Bounded, f, hp]

/-! ### Composing tests on framed data

`R s a` describes a raw context `s` holding the current board and bound variables `a`.
The context relation need not be functional or total. In particular, we can restrict it
once a preceding guard has established the validity of the index list.
-/

private abbrev Bits := List Bool

variable {A X Y : Type} {R : Bits → A → Prop} {P Q : A → Prop}

private def Test (R : Bits → A → Prop) (P : A → Prop) : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ s a, R s a → (t s = true ↔ P a)

private def Readable [BitstringEncoding X] (R : Bits → A → Prop) (x : A → X) : Prop :=
  ∃ t : Bits → Bits, IsPolyTime t ∧ ∀ s a, R s a → bitDecode (t s) = some (x a)

private theorem Test.congr (hp : Test R P) (h : ∀ a, P a ↔ Q a) : Test R Q :=
  (show P = Q from funext fun a => propext (h a)) ▸ hp

private theorem Test.neg (hp : Test R P) : Test R (fun a => ¬ P a) := by
  obtain ⟨t, ht, he⟩ := hp
  exact ⟨_, polyNotB ht, fun s a h => by simp [← he s a h]⟩

private theorem Test.both (hp : Test R P) (hq : Test R Q) : Test R (fun a => P a ∧ Q a) := by
  obtain ⟨t, ht, he⟩ := hp
  obtain ⟨u, hu, hd⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and ht hu, fun s a h => by simp [he s a h, hd s a h]⟩

private theorem Test.either (hp : Test R P) (hq : Test R Q) : Test R (fun a => P a ∨ Q a) := by
  obtain ⟨t, ht, he⟩ := hp
  obtain ⟨u, hu, hd⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or ht hu, fun s a h => by simp [he s a h, hd s a h]⟩

private theorem Test.imp (hp : Test R P) (hq : Test R Q) : Test R (fun a => P a → Q a) :=
  (hp.neg.either hq).congr fun _ => or_iff_not_imp_left.trans (by simp)

private theorem Readable.const [BitstringEncoding X] (x : X) : Readable R (fun _ => x) :=
  ⟨_, polyConst (bitEncode x), fun _ _ _ => bitDecode_bitEncode x⟩

private theorem Readable.fst [BitstringEncoding X] [BitstringEncoding Y] {p : A → X × Y}
    (h : Readable R p) : Readable R (fun a => (p a).1) := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨_, ht.comp polyFirstFrame, fun s a hr => (decode_pair_fields (he s a hr)).1⟩

private theorem Readable.snd [BitstringEncoding X] [BitstringEncoding Y] {p : A → X × Y}
    (h : Readable R p) : Readable R (fun a => (p a).2) := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨_, ht.comp polyAfterFrame, fun s a hr => (decode_pair_fields (he s a hr)).2⟩

private theorem Readable.flag {x : A → Bool} (h : Readable R x) : Test R (fun a => x a = true) := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨_, polyHead ht, fun s a hr => by rw [bool_eq_of_decode (he s a hr)]; rfl⟩

variable {x y z : A → ℕ}

private theorem Readable.nat (h : Readable R x) :
    ∃ t : Bits → Bits, IsPolyTime t ∧ ∀ s a, R s a → decodeNat (t s) = x a := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨t, ht, fun s a hr => Option.some.inj (he s a hr)⟩

private theorem Readable.eq (hx : Readable R x) (hy : Readable R y) :
    Test R (fun a => x a = y a) := by
  obtain ⟨_, ht, he⟩ := hx.nat
  obtain ⟨_, hu, hd⟩ := hy.nat
  exact ⟨_, polyNatEq ht hu, fun s a h => by simp [he s a h, hd s a h]⟩

private theorem Readable.lt (hx : Readable R x) (hy : Readable R y) :
    Test R (fun a => x a < y a) := by
  obtain ⟨_, ht, he⟩ := hx.nat
  obtain ⟨_, hu, hd⟩ := hy.nat
  exact ⟨_, polyNatLt ht hu, fun s a h => by simp [he s a h, hd s a h]⟩

open Cslib.Complexity.FramedCNF Cslib.Complexity.Karp in
-- Select both entries of a two-item SUBSET-SUM instance. Normalisation matters for
-- noncanonical natural-number payloads, even inside a successfully decoded list.
private theorem Readable.addEq (hx : Readable R x) (hy : Readable R y) (hz : Readable R z) :
    Test R (fun a => x a + y a = z a) := by
  obtain ⟨u, hu, eu⟩ := hx.nat
  obtain ⟨v, hv, ev⟩ := hy.nat
  obtain ⟨w, hw, ew⟩ := hz.nat
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have enc : IsPolyTime (fun s =>
      encodeSS [decodeNat (u s), decodeNat (v s)] (decodeNat (w s))) := by
    simpa [Function.comp_def, normalizeNat_eq_encode_decode, encodeSS] using
      polyPack (hw.comp hn) (polyPack (hu.comp hn) ((hv.comp hn).comp polyDelimit))
  refine ⟨_, (polyPair enc (polyConst [true, true])).comp isPolyTime_ssCheck, ?_⟩
  intro s a h
  simp [SSVerify.ssCheck_encode, SSVerify.pick, eu s a h, ev s a h, ew s a h]

private theorem Readable.succEq (hx : Readable R x) (hy : Readable R y) :
    Test R (fun a => x a + 1 = y a) := hx.addEq (.const 1) hy

variable {l : A → List X}

private theorem Readable.count [BitstringEncoding X] (hl : Readable R l) (hx : Readable R x) :
    Test R (fun a => (l a).length = x a) := by
  obtain ⟨_, ht, he⟩ := hl
  obtain ⟨_, hu, hd⟩ := hx.nat
  exact ⟨_, polyFrameCountEq hu ht, fun s a h => by
    rw [frameCountEq_decode (he s a h), hd s a h, decide_eq_true_iff]⟩

private theorem Readable.below [BitstringEncoding X] (hl : Readable R l) (hx : Readable R x) :
    Test R (fun a => x a < (l a).length) := by
  obtain ⟨_, ht, he⟩ := hl
  obtain ⟨_, hu, hd⟩ := hx.nat
  exact ⟨_, polyFrameLt hu ht, fun s a h => by
    rw [frameLt_decode (he s a h), hd s a h, decide_eq_true_iff]⟩

private theorem Readable.get [BitstringEncoding X] (hl : Readable R l) (hx : Readable R x)
    (d : X) : Readable R (fun a => (l a).getD (x a) d) := by
  obtain ⟨_, ht, he⟩ := hl
  obtain ⟨u, hu, hd⟩ := hx.nat
  refine ⟨_, polyIte (polyFrameLt hu ht) (polyFrameAt hu ht) (polyConst (bitEncode d)), ?_⟩
  intro s a h
  simp only [frameLt_decode (he s a h), decide_eq_true_eq, ← hd s a h]
  split
  · rename_i hlt
    rw [List.getD_eq_getElem _ _ hlt]
    exact frameAt_decode (he s a h) hlt
  · rename_i hn
    rw [List.getD_eq_default _ _ (not_lt.mp hn), bitDecode_bitEncode]

private def extend (R : Bits → A → Prop) (X : Type) [BitstringEncoding X] (s : Bits)
    (u : A × X) : Prop := R (firstFrame s) u.1 ∧ bitDecode (afterFrame s) = some u.2

private theorem Readable.up [BitstringEncoding X] [BitstringEncoding Y] {v : A → Y}
    (h : Readable R v) : Readable (extend R X) (fun a => v a.1) := by
  obtain ⟨_, ht, he⟩ := h
  exact ⟨_, polyFirstFrame.comp ht, fun _ _ hr => he _ _ hr.1⟩

private theorem arg [BitstringEncoding X] : Readable (extend R X) Prod.snd :=
  ⟨_, polyAfterFrame, fun _ _ h => h.2⟩

private theorem Readable.someMem [BitstringEncoding X] {p : A → X → Prop} (hl : Readable R l)
    (hp : Test (extend R X) (fun u => p u.1 u.2)) : Test R (fun a => ∃ v ∈ l a, p a v) := by
  classical
  obtain ⟨_, ht, he⟩ := hl
  obtain ⟨g, hg, hd⟩ := hp
  have hid : IsPolyTime (fun s : Bits => s) := isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  refine ⟨_, polyAnyF (P := fun c b => g (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hg) hid ht, ?_⟩
  intro s a h
  rw [anyF_decode (Q := fun v => decide (p a v)) (he s a h), List.any_eq_true]
  · simp
  · intro b v hb
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hd _ (a, v) (by simp [extend, h, hb])

private theorem Readable.allMem [BitstringEncoding X] {p : A → X → Prop} (hl : Readable R l)
    (hp : Test (extend R X) (fun u => p u.1 u.2)) : Test R (fun a => ∀ v ∈ l a, p a v) :=
  (hl.someMem (p := fun a v => ¬ p a v) hp.neg).neg.congr fun _ => by simp

/-! ### The grid and its bounded quantifiers -/

private abbrev Certificate := ℕ × List ℕ × List (List Mark)
private abbrev Input := ChainedBlockInstance × Certificate

private def Ready (w : Input) : Prop :=
  cols w.1 = w.2.1 ∧ (∀ r ∈ w.1, r.length = w.2.1) ∧
  (∀ r ∈ w.1, ∀ e ∈ r, e.1 = false → e.2 = 0) ∧
  (∃ n ∈ w.2.2.1, n = 0) ∧
  ∀ n ∈ w.2.2.1, n < rows w.1 ∨ n < w.2.1 → ∃ m ∈ w.2.2.1, n + 1 = m

private theorem Readable.cols {j : A → ChainedBlockInstance} (h : Readable R j) :
    Readable R (fun a => (j a).headD []) := by
  have he : (fun a => (j a).headD []) = fun a => (j a).getD 0 [] := by
    funext a
    cases j a <;> rfl
  rw [he]
  exact h.get (.const 0) []

private theorem testReady {w : A → Input} (h : Readable R w) : Test R (fun a => Ready (w a)) := by
  have hi := h.fst
  have hw := h.snd.fst
  have hl := h.snd.snd.fst
  unfold Ready
  refine (hi.cols.count hw).both (.both ?_ (.both ?_ (.both ?_ ?_)))
  · apply hi.allMem
    exact arg.count hw.up
  · apply hi.allMem
    apply arg.allMem
    refine .imp ?_ (arg.snd.eq (.const 0))
    exact arg.fst.flag.neg.congr fun _ => by simp
  · apply hl.someMem
    exact arg.eq (.const 0)
  · apply hl.allMem
    refine ((hi.up.below arg).either (arg.lt hw.up)).imp ?_
    apply hl.up.someMem
    exact arg.up.succEq arg

private abbrev Board := {w : Input // Ready w}
private abbrev puzzle (b : Board) := b.val.1
private abbrev indices (b : Board) := b.val.2.2.1
private abbrev Pos (b : Board) := Cell (puzzle b)
private def marks (b : Board) (p : Pos b) : Mark :=
  ((b.val.2.2.2).getD p.1 []).getD p.2 (false, 0, 0, 0, 0)

private theorem covered (b : Board) {n : ℕ} (h : n ≤ max (rows (puzzle b)) (cols (puzzle b))) :
    n ∈ indices b := by
  induction n with
  | zero =>
    obtain ⟨_, hn, rfl⟩ := b.property.2.2.2.1
    exact hn
  | succ n ih =>
    have hn : n < rows (puzzle b) ∨ n < b.val.2.1 := by
      rw [← b.property.1]
      exact lt_max_iff.mp h
    obtain ⟨_, hm, rfl⟩ := b.property.2.2.2.2 _ (ih (by omega)) hn
    exact hm

variable {b : A → Board} {p q : (a : A) → Pos (b a)}

private def Grid (R : Bits → A → Prop) (b : A → Board) := Readable R (fun a => (b a).val)
private def Point (R : Bits → A → Prop) (b : A → Board) (p : (a : A) → Pos (b a)) :=
  Readable R (fun a => (p a).1.val) ∧ Readable R (fun a => (p a).2.val)

private abbrev WithCell (b : A → Board) := (a : A) × Pos (b a)
private def bindCell (R : Bits → A → Prop) (b : A → Board) (s : Bits) (u : WithCell b) :=
  extend (extend R ℕ) ℕ s ((u.1, u.2.1.val), u.2.2.val)

private theorem Grid.up (h : Grid R b) : Grid (bindCell R b) (fun u => b u.1) := by
  obtain ⟨_, ht, he⟩ := h
  exact ⟨_, polyFirstFrame.comp (polyFirstFrame.comp ht), fun _ _ hr => he _ _ hr.1.1⟩

private theorem Point.up (hp : Point R b p) :
    Point (bindCell R b) (fun u => b u.1) (fun u => p u.1) := by
  obtain ⟨⟨_, ht, he⟩, ⟨_, hu, hd⟩⟩ := hp
  exact ⟨⟨_, polyFirstFrame.comp (polyFirstFrame.comp ht), fun _ _ h => he _ _ h.1.1⟩,
    ⟨_, polyFirstFrame.comp (polyFirstFrame.comp hu), fun _ _ h => hd _ _ h.1.1⟩⟩

private theorem here : Point (bindCell R b) (fun u => b u.1) (fun u => u.2) :=
  ⟨⟨_, polyFirstFrame.comp polyAfterFrame, fun _ _ h => h.1.2⟩,
    ⟨_, polyAfterFrame, fun _ _ h => h.2⟩⟩

private theorem Grid.someCell (h : Grid R b) {F : (a : A) → Pos (b a) → Prop}
    (ht : Test (bindCell R b) (fun u => F u.1 u.2)) : Test R (fun a => ∃ v, F a v) := by
  let good := fun u : (A × ℕ) × ℕ =>
    u.1.2 < rows (puzzle (b u.1.1)) ∧ u.2 < cols (puzzle (b u.1.1))
  let T := fun u : (A × ℕ) × ℕ => ∃ e : good u, F u.1.1 (⟨u.1.2, e.1⟩, ⟨u.2, e.2⟩)
  have hi := Readable.fst h
  have hl := (Readable.snd h).snd.fst
  have hg : Test (extend (extend R ℕ) ℕ) good :=
    (hi.up.up.below arg.up).both (hi.cols.up.up.below arg)
  have check : Test (extend (extend R ℕ) ℕ) T := by
    obtain ⟨_, hu, eu⟩ := hg
    obtain ⟨_, hv, ev⟩ := ht
    refine ⟨_, IsPolyTime.combine Bool.and hu hv, fun s u hr => ?_⟩
    rw [Bool.and_eq_true, eu s u hr]
    exact ⟨fun ⟨e, he⟩ => ⟨e, (ev s ⟨u.1.1, ⟨u.1.2, e.1⟩, ⟨u.2, e.2⟩⟩ hr).mp he⟩,
      fun ⟨e, he⟩ => ⟨e, (ev s ⟨u.1.1, ⟨u.1.2, e.1⟩, ⟨u.2, e.2⟩⟩ hr).mpr he⟩⟩
  have inner := hl.up.someMem (p := fun u n => T (u, n)) check
  refine (hl.someMem (p := fun a m => ∃ n ∈ indices (b a), T ((a, m), n)) inner).congr ?_
  intro a
  constructor
  · rintro ⟨m, -, n, -, e, hf⟩
    exact ⟨_, hf⟩
  · rintro ⟨⟨m, n⟩, hf⟩
    exact ⟨m.val, covered _ (m.isLt.le.trans (le_max_left _ _)), n.val,
      covered _ (n.isLt.le.trans (le_max_right _ _)), ⟨m.isLt, n.isLt⟩, hf⟩

private theorem Grid.allCell (h : Grid R b) {F : (a : A) → Pos (b a) → Prop}
    (ht : Test (bindCell R b) (fun u => F u.1 u.2)) : Test R (fun a => ∀ v, F a v) :=
  (h.someCell (F := fun a v => ¬ F a v) ht.neg).neg.congr fun _ => by simp

private theorem Point.mark (hp : Point R b p) (h : Grid R b) :
    Readable R (fun a => marks (b a) (p a)) :=
  (((Readable.snd h).snd.snd.get hp.1 []).get hp.2 (false, 0, 0, 0, 0))

private theorem Point.clue (hp : Point R b p) (h : Grid R b) :
    Readable R (fun a => entry (puzzle (b a)) (p a)) :=
  ((Readable.fst h).get hp.1 []).get hp.2 (false, 0)

private theorem Point.equal (hp : Point R b p) (hq : Point R b q) :
    Test R (fun a => p a = q a) :=
  ((hp.1.eq hq.1).both (hp.2.eq hq.2)).congr fun _ => by simp [Prod.ext_iff, Fin.val_inj]

private theorem Point.inside (hp : Point R b p) (hq : Point R b q) (h : Grid R b) :
    Test R (fun a => p a ∈ region (marks (b a)) (q a)) :=
  (hp.mark h).fst.flag.both ((hp.mark h).snd.fst.eq (hq.mark h).snd.fst)

private theorem Point.corner (hp : Point R b p) (hq : Point R b q) :
    Test R (fun a => CornerAdj (p a) (q a)) :=
  ((hp.1.succEq hq.1).either (hq.1.succEq hp.1)).both
    ((hp.2.succEq hq.2).either (hq.2.succEq hp.2))

private theorem Point.adj (hp : Point R b p) (hq : Point R b q) :
    Test R (fun a => (gridGraph (puzzle (b a))).Adj (p a) (q a)) := by
  refine (((hp.1.succEq hq.1).either (hq.1.succEq hp.1)).both (hp.2.eq hq.2) |>.either
    (((hp.2.succEq hq.2).either (hq.2.succEq hp.2)).both (hp.1.eq hq.1))).congr ?_
  intro a
  simp [gridGraph, boxProd_adj, pathGraph_adj, Fin.val_inj]

/-! ### Eliminating the unbounded translation in `SameShape` -/

private abbrev Orientation := Bool × Bool × Bool
private def xy (p : Cell i) : ℤ × ℤ := (p.1.val, p.2.val)

private def MatchAt (s : Orientation) (p v r u : Cell i) : Prop :=
  latticeSymm s (xy r) + (xy v - latticeSymm s (xy p)) = xy u

private def Aligned (p : Cell i) (S T : Set (Cell i)) : Prop :=
  ∃ s : Orientation, ∃ v ∈ T,
    (∀ r ∈ S, ∃ u ∈ T, MatchAt s p v r u) ∧ (∀ u ∈ T, ∃ r ∈ S, MatchAt s p v r u)

private theorem aligned_iff {p : Cell i} {S T : Set (Cell i)} (hp : p ∈ S) :
    Aligned p S T ↔ SameShape (coords S) (coords T) := by
  change Aligned p S T ↔ SameShape (xy '' S) (xy '' T)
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

private theorem Grid.offset (h : Grid R b) {w : A → ℕ}
    (hx : Readable R x) (hy : Readable R y) (hz : Readable R z) (hw : Readable R w)
    (hz' : ∀ a, z a ≤ max (rows (puzzle (b a))) (cols (puzzle (b a))))
    (hw' : ∀ a, w a ≤ max (rows (puzzle (b a))) (cols (puzzle (b a)))) :
    Test R (fun a => (x a : ℤ) - y a = (z a : ℤ) - w a) := by
  let F := fun a n => (y a + n = x a ∧ w a + n = z a) ∨ (x a + n = y a ∧ z a + n = w a)
  have ht : Test (extend R ℕ) (fun u => F u.1 u.2) :=
    ((hy.up.addEq arg hx.up).both (hw.up.addEq arg hz.up)).either
      ((hx.up.addEq arg hy.up).both (hz.up.addEq arg hw.up))
  refine ((Readable.snd h).snd.fst.someMem (p := F) ht).congr ?_
  intro a
  constructor
  · rintro ⟨n, -, hn⟩
    unfold F at hn
    omega
  · intro he
    by_cases hle : w a ≤ z a
    · exact ⟨z a - w a, covered _ ((Nat.sub_le _ _).trans (hz' a)), .inl ⟨by omega, by omega⟩⟩
    · exact ⟨w a - z a, covered _ ((Nat.sub_le _ _).trans (hw' a)), .inr ⟨by omega, by omega⟩⟩

private theorem Grid.axis (h : Grid R b) (sign : Bool) {w : A → ℕ}
    (hx : Readable R x) (hy : Readable R y) (hz : Readable R z) (hw : Readable R w)
    (hz' : ∀ a, z a ≤ max (rows (puzzle (b a))) (cols (puzzle (b a))))
    (hw' : ∀ a, w a ≤ max (rows (puzzle (b a))) (cols (puzzle (b a)))) :
    Test R (fun a => (if sign then -(x a : ℤ) else x a) +
      ((w a : ℤ) - (if sign then -(y a : ℤ) else y a)) = z a) := by
  cases sign
  · refine (h.offset hx hy hz hw hz' hw').congr ?_
    intro a
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · refine (h.offset hy hx hz hw hz' hw').congr ?_
    intro a
    simp only [↓reduceIte]
    omega

private theorem testMatch (h : Grid R b) (s : Orientation) {r u : (a : A) → Pos (b a)}
    (hp : Point R b p) (hv : Point R b q) (hr : Point R b r) (hu : Point R b u) :
    Test R (fun a => MatchAt s (p a) (q a) (r a) (u a)) := by
  have row (v : (a : A) → Pos (b a)) (a : A) := (v a).1.isLt.le.trans
    (le_max_left (rows (puzzle (b a))) (cols (puzzle (b a))))
  have col (v : (a : A) → Pos (b a)) (a : A) := (v a).2.isLt.le.trans
    (le_max_right (rows (puzzle (b a))) (cols (puzzle (b a))))
  obtain ⟨swap, sx, sy⟩ := s
  cases swap <;> simp only [MatchAt, latticeSymm, xy, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Bool.false_eq_true, ↓reduceIte]
  · exact (h.axis sx hr.1 hp.1 hu.1 hv.1 (row u) (row q)).both
      (h.axis sy hr.2 hp.2 hu.2 hv.2 (col u) (col q))
  · exact (h.axis sx hr.2 hp.2 hu.1 hv.1 (row u) (row q)).both
      (h.axis sy hr.1 hp.1 hu.2 hv.2 (col u) (col q))

private theorem testBool {F : A → Bool → Prop} (ht : ∀ v, Test R (fun a => F a v)) :
    Test R (fun a => ∃ v, F a v) :=
  ((ht false).either (ht true)).congr fun _ => by simp [Bool.exists_bool]

private theorem testOrientation {F : A → Orientation → Prop}
    (ht : ∀ v, Test R (fun a => F a v)) : Test R (fun a => ∃ v, F a v) := by
  simp only [Prod.exists]
  apply testBool
  intro x
  apply testBool
  intro y
  apply testBool
  exact fun z => ht (x, y, z)

private theorem testAligned (h : Grid R b) (hp : Point R b p) (hq : Point R b q) :
    Test R (fun a => Aligned (p a) (region (marks (b a)) (p a)) (region (marks (b a)) (q a))) := by
  unfold Aligned
  apply testOrientation
  rintro ⟨swap, sx, sy⟩
  apply h.someCell
  refine (here.inside hq.up h.up).both (.both ?_ ?_)
  · apply h.up.allCell
    refine (here.inside hp.up.up h.up.up).imp ?_
    apply h.up.up.someCell
    exact (here.inside hq.up.up.up h.up.up.up).both
      (testMatch h.up.up.up (swap, sx, sy) hp.up.up.up here.up.up here.up here)
  · apply h.up.allCell
    refine (here.inside hq.up.up h.up.up).imp ?_
    apply h.up.up.someCell
    exact (here.inside hp.up.up.up h.up.up.up).both
      (testMatch h.up.up.up (swap, sx, sy) hp.up.up.up here.up.up here here.up)

/-! ### Testing the rules -/

private theorem testFlood (h : Grid R b) : Test R (fun a => Flood (marks (b a))) := by
  unfold Flood
  refine .both ?_ (.both ?_ (.both ?_ ?_))
  · apply h.allCell
    exact (here.clue h.up).fst.flag.imp (here.mark h.up).fst.flag
  · apply h.allCell
    refine (here.mark h.up).fst.flag.imp ((here.clue h.up).fst.flag.either ?_)
    apply h.up.someCell
    exact (here.inside here.up h.up.up).both ((here.up.adj here).both
      ((here.mark h.up.up).snd.snd.snd.fst.lt (here.up.mark h.up.up).snd.snd.snd.fst))
  · apply h.allCell
    refine (here.mark h.up).fst.flag.imp ?_
    apply h.up.allCell
    exact (here.mark h.up.up).fst.flag.imp ((here.up.adj here).imp
      ((here.up.mark h.up.up).snd.fst.eq (here.mark h.up.up).snd.fst))
  · apply h.allCell
    refine (here.mark h.up).fst.flag.imp ?_
    apply h.up.allCell
    exact (here.inside here.up h.up.up).imp ((here.up.clue h.up.up).fst.flag.imp
      ((here.clue h.up.up).fst.flag.imp (here.up.equal here)))

private theorem testNumbered (h : Grid R b) (hp : Point R b p) :
    Test R (fun a => Numbered (rank (marks (b a))) (region (marks (b a)) (p a))
      (entry (puzzle (b a)) (p a)).2) := by
  unfold Numbered
  refine .both ?_ (.both ?_ ?_)
  · apply h.someCell
    exact (here.inside hp.up h.up).both ((here.mark h.up).snd.snd.snd.snd.eq (.const 0))
  · apply h.allCell
    have r := (here.mark h.up).snd.snd.snd.snd
    have n := (hp.up.clue h.up).snd
    refine (here.inside hp.up h.up).imp ((r.lt n).both ((r.succEq n).either ?_))
    apply h.up.someCell
    exact (here.inside hp.up.up h.up.up).both
      ((here.up.mark h.up.up).snd.snd.snd.snd.succEq (here.mark h.up.up).snd.snd.snd.snd)
  · apply h.allCell
    refine (here.inside hp.up h.up).imp ?_
    apply h.up.allCell
    exact (here.inside hp.up.up h.up.up).imp
      (((here.up.mark h.up.up).snd.snd.snd.snd.eq (here.mark h.up.up).snd.snd.snd.snd).imp
        (here.up.equal here))

private theorem testRules (h : Grid R b) : Test R (fun a => Rules (marks (b a))) := by
  unfold Rules
  refine (testFlood h).both (.both ?_ (.both ?_ (.both ?_ ?_)))
  · apply h.allCell
    have e := here.clue h.up
    exact e.fst.flag.imp (((Readable.const 0).lt e.snd).imp (testNumbered h.up here))
  · apply h.allCell
    refine (here.mark h.up).fst.flag.imp ?_
    apply h.up.allCell
    have m := here.up.mark h.up.up
    have n := here.mark h.up.up
    exact n.fst.flag.imp (((m.snd.fst.eq n.snd.fst).either (here.up.corner here)).imp
      (m.snd.snd.fst.eq n.snd.snd.fst))
  · apply h.allCell
    refine (here.mark h.up).fst.flag.imp ?_
    apply h.up.someCell
    refine (here.inside here.up h.up.up).both ?_
    apply h.up.up.someCell
    exact (here.mark h.up.up.up).fst.flag.both
      (((here.up.mark h.up.up.up).snd.fst.eq (here.mark h.up.up.up).snd.fst).neg.both
        (here.up.corner here))
  · apply h.allCell
    refine Test.congr (P := fun u : WithCell b => u.2 ∈ black (marks (b u.1)) →
      ∀ q ∈ black (marks (b u.1)), label (marks (b u.1)) u.2 ≠ label (marks (b u.1)) q →
        chain (marks (b u.1)) u.2 = chain (marks (b u.1)) q →
        ¬ Aligned u.2 (region (marks (b u.1)) u.2) (region (marks (b u.1)) q)) ?_ ?_
    · refine (here.mark h.up).fst.flag.imp ?_
      apply h.up.allCell
      have m := here.up.mark h.up.up
      have n := here.mark h.up.up
      exact n.fst.flag.imp ((m.snd.fst.eq n.snd.fst).neg.imp
        ((m.snd.snd.fst.eq n.snd.snd.fst).imp (testAligned h.up.up here.up here).neg))
    · intro u
      apply forall_congr'
      intro hp
      have hr : u.2 ∈ region (marks (b u.1)) u.2 := ⟨hp, rfl⟩
      simp only [aligned_iff hr]

/-! ### Verifying an encoded board and certificate -/

private def Accept (w : Input) : Prop := ∃ hw : Ready w, Rules (marks ⟨w, hw⟩)

private theorem testAccept {D : Bits → Input → Prop} (h : Readable D id) : Test D Accept := by
  let onBoard := fun s (v : Board) => D s v.val
  have grid : Grid onBoard id := by
    obtain ⟨t, ht, he⟩ := h
    exact ⟨t, ht, fun s v hr => he s v.val hr⟩
  obtain ⟨_, ht, et⟩ := testReady h
  obtain ⟨_, hu, eu⟩ := testRules grid
  refine ⟨_, IsPolyTime.combine Bool.and ht hu, fun s w hr => ?_⟩
  rw [Bool.and_eq_true, et s w hr]
  exact ⟨fun ⟨hw, e⟩ => ⟨hw, (eu s ⟨w, hw⟩ hr).mp e⟩,
    fun ⟨hw, e⟩ => ⟨hw, (eu s ⟨w, hw⟩ hr).mpr e⟩⟩

private def Valid (x w : Bits) : Prop :=
  ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept (i, c)

open Classical in
private noncomputable def verify (q : Bits × Bits) : Bool := decide (Valid q.1 q.2)

private theorem verify_poly : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  let X := fun s => unframeBits (firstFrame s)
  let W := fun s => unframeBits (afterFrame s)
  have hx : IsPolyTime X := polyFirstFrame.comp hu
  have hw : IsPolyTime W := polyAfterFrame.comp hu
  let D := fun s (u : Input) => bitDecode (X s) = some u.1 ∧ bitDecode (W s) = some u.2
  have readInput : Readable D id := by
    refine ⟨_, polyPack hx hw, ?_⟩
    rintro s ⟨i, c⟩ ⟨hi, hc⟩
    have somePair : (bitDecode (α := Input) (delimit (X s) ++ W s)).isSome = true := by
      rw [decode_pair_isSome, firstFrame_delimit, afterFrame_delimit, hi, hc, undelimit_delimit]
      rfl
    obtain ⟨⟨a, d⟩, he⟩ := Option.isSome_iff_exists.mp somePair
    have hh := decode_pair_fields he
    simp only [firstFrame_delimit, afterFrame_delimit, hi, hc, Option.some.injEq] at hh
    exact hh.1.symm ▸ hh.2.symm ▸ he
  obtain ⟨g, hg, eg⟩ := testAccept readInput
  have hn := polyDecodable_nat
  have hi : PolyDecodable ChainedBlockInstance :=
    polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_bool hn))
  have hm : PolyDecodable Mark := polyDecodable_prod polyDecodable_bool
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn)))
  have hc : PolyDecodable Certificate := polyDecodable_prod hn
    (polyDecodable_prod (polyDecodable_list hn) (polyDecodable_list (polyDecodable_list hm)))
  have check := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hi _ hx) (hc _ hw)) hg
  refine polyFromRaw check ?_
  rintro ⟨x, w⟩
  have ex : X (bitEncode (x, w)) = x := by
    change unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)) = x
    rw [firstFrame_delimit, unframeBits_encode]
  have ew : W (bitEncode (x, w)) = w := by
    change unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)) = w
    rw [afterFrame_delimit, unframeBits_encode]
  rw [Bool.eq_iff_iff]
  cases h₁ : bitDecode (α := ChainedBlockInstance) x with
  | none => simp [ex, ew, verify, Valid, h₁]
  | some i =>
    cases h₂ : bitDecode (α := Certificate) w with
    | none => simp [ex, ew, verify, Valid, h₂]
    | some c =>
      have hd : D (bitEncode (x, w)) (i, c) := by simp [D, ex, ew, h₁, h₂]
      simp only [verify, decide_eq_true_eq, Bool.and_eq_true]
      simpa [ex, ew, Valid, h₁, h₂] using eg _ _ hd

/-! ### A polynomial bound on the witness -/

private def certificate (n : ℕ) (f : Cell i → Mark) : Certificate :=
  (cols i, List.range n, List.ofFn fun r => List.ofFn fun c => f (r, c))

private theorem accepts (hw : WellFormed i) (hr : Rules f) {n : ℕ}
    (hrows : rows i < n) (hcols : cols i < n) : Accept (i, certificate n f) := by
  have ready : Ready (i, certificate n f) := by
    refine ⟨rfl, hw.1, hw.2, ⟨0, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    intro k _ hk
    change k < rows i ∨ k < cols i at hk
    exact ⟨k + 1, List.mem_range.mpr (by omega), rfl⟩
  refine ⟨ready, ?_⟩
  have he : marks ⟨(i, certificate n f), ready⟩ = f := by
    funext p
    simp [marks, certificate, List.getD_eq_getElem?_getD, p.1.isLt, p.2.isLt]
  exact he.symm ▸ hr

private theorem matrix_bound [BitstringEncoding X] {m n k : ℕ} (v : Fin m → X)
    (hm : m ≤ n) (hv : ∀ j, (bitEncode (v j)).length ≤ k) :
    (bitEncode (List.ofFn v)).length ≤ n * (2 * k + 1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right (2 * k + 1) hm)
  clear hm
  induction m with
  | zero => simp only [List.ofFn_zero, zero_mul]; exact le_rfl
  | succ m ih =>
    have ht := ih (fun j => v j.succ) (fun j => hv j.succ)
    rw [List.ofFn_succ]
    change (delimit (bitEncode (v 0)) ++ bitEncode (List.ofFn fun j : Fin m => v j.succ)).length ≤ _
    rw [List.length_append, length_delimit, Nat.succ_mul m]
    have := hv 0
    omega

private theorem mark_bound {m : Mark} {k : ℕ} (h : Bounded k m) :
    (bitEncode m).length ≤ 7 * k + 6 := by
  obtain ⟨a, b, c, d, e⟩ := m
  obtain ⟨hb, hc, hd, he⟩ := h
  have aux (u : ℕ) (hu : u ≤ k) : u.size ≤ k := Nat.size_le.mpr (hu.trans_lt Nat.lt_two_pow_self)
  change (delimit [a] ++ (delimit (bitEncode b) ++ (delimit (bitEncode c) ++
    (delimit (bitEncode d) ++ bitEncode e)))).length ≤ _
  simp only [List.length_append, length_delimit, List.length_cons, List.length_nil,
    BinaryNatEncoding.length_bitEncode]
  have := aux b hb
  have := aux c hc
  have := aux d hd
  have := aux e he
  omega

private noncomputable def bound : Polynomial ℕ :=
  let n := Polynomial.X + 1
  2 * n + 1 + (2 * (n * (2 * n + 1)) + 1 + n * (2 * (n * (2 * (7 * (n * n) + 6) + 1)) + 1))

private theorem certificate_bound {x : Bits} (hx : bitDecode x = some i)
    (hf : ∀ p, Bounded (Nat.card (Cell i)) (f p)) :
    (bitEncode (certificate (x.length + 1) f)).length ≤ bound.eval x.length ∧
      rows i < x.length + 1 ∧ cols i < x.length + 1 := by
  let n := x.length + 1
  have hrows : rows i ≤ x.length := decoded_list_length_le hx
  have hcols : cols i ≤ x.length := by
    have ht := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hx
    cases i with
    | nil => exact Nat.zero_le _
    | cons r rs =>
      simp only [List.map_cons, List.sum_cons] at ht
      exact (Nat.le_add_right _ _).trans ht
  have hc : Nat.card (Cell i) ≤ n * n := by
    rw [Cell, Nat.card_prod, Nat.card_fin, Nat.card_fin]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hm (p : Cell i) : (bitEncode (f p)).length ≤ 7 * (n * n) + 6 :=
    (mark_bound (hf p)).trans (by omega)
  have ht := matrix_bound (fun r => List.ofFn fun c => f (r, c)) (show rows i ≤ n by omega)
    (fun r => matrix_bound (fun c => f (r, c)) (show cols i ≤ n by omega) (fun c => hm (r, c)))
  have hl := bounded_nat_list_encode_length_le (List.range n) n (by simp)
    (fun _ h => List.mem_range.mp h)
  have hw : (cols i).size ≤ n := Nat.size_le.mpr (lt_trans (by omega : cols i < n)
    Nat.lt_two_pow_self)
  refine ⟨?_, by omega, by omega⟩
  change (delimit (bitEncode (cols i)) ++ (delimit (bitEncode (List.range n)) ++
    bitEncode (List.ofFn fun r => List.ofFn fun c => f (r, c)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, bound,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _) ht)

/-- **CHAINED BLOCK belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem chainedBlock_mem_NP :
    chainedBlockDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound, verify, verify_poly, fun x => ?_⟩
  have hv (w : Bits) : verify (x, w) = true ↔ Valid x w := by
    unfold verify
    exact decide_eq_true_iff
  simp only [hv, Valid]
  cases hx : bitDecode (α := ChainedBlockInstance) x with
  | none => simp [chainedBlockDec, hx]
  | some i =>
    simp only [chainedBlockDec, hx, decide_eq_true_eq, Option.some.injEq]
    constructor
    · rintro ⟨hw, sol⟩
      obtain ⟨f, hr, hf⟩ := annotate sol
      obtain ⟨hb, hrows, hcols⟩ := certificate_bound hx hf
      exact ⟨_, hb, i, certificate (x.length + 1) f, rfl, bitDecode_bitEncode _,
        accepts hw hr hrows hcols⟩
    · rintro ⟨_, -, _, c, rfl, -, hc, hr⟩
      exact ⟨⟨fun r h => (hc.2.1 r h).trans hc.1.symm, hc.2.2.1⟩, hr.sound⟩

end MetaMathlibExt.Complexity.NPComplete.ChainedBlock
