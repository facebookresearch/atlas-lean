/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition.Assembly
public import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition.Enumeration

/-!
# RNA shape decomposition: stacks

Two successive parallel arcs form a physical ladder step exactly when neither side contains
a separating interval. Test the minimum length at each maximal ladder start.

## References

* [T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*
  (§3, Theorem 7 and Corollaries 1–2; §9, equation (18))][LiReidys2016Statistics].
-/

@[expose] public section

/-! ### Minimum ladder length as a condition on successor arcs -/

open MetaMathlibExt
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Slots
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures
namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Stacks
variable {n : ℕ} {A B : Type}

/-- One inward step of a physical ladder. -/
def Step (s : PartialChordDiagram n) (a b : Arc s) :=
  (a.val : ℕ) + 1 = b.val ∧ (s.val b.val : ℕ) + 1 = s.val a.val

/-- A directed chain covering at least `r` vertices, counting its start. -/
def Chain (R : A → A → Prop) : ℕ → A → Prop
  | 0, _ => True
  | 1, _ => True
  | k + 2, a => ∃ b, R a b ∧ Chain R (k + 1) b

/-- Each maximal ladder starting here has at least `r` vertices. -/
def Minimum (R : A → A → Prop) (r : ℕ) := ∀ a, (¬ ∃ b, R b a) → Chain R r a

private lemma arc_at {s : PartialChordDiagram n} {i j : ℕ} : IsArcAt s i j ↔
    ∃ a : Arc s, a.val.val = i ∧ (s.val a.val).val = j := by
  constructor
  · rintro ⟨hi, hj, h, hp⟩
    exact ⟨⟨⟨i, hi⟩, by rw [hp]; exact h⟩, rfl, congrArg Fin.val hp⟩
  · rintro ⟨a, rfl, rfl⟩; exact ⟨a.val.isLt, (s.val a.val).isLt, a.2, rfl⟩

private lemma pred_iff {s : PartialChordDiagram n} {a : Arc s} :
    (∃ b, Step s b a) ↔ 1 ≤ a.val.val ∧ IsArcAt s (a.val - 1) (s.val a.val + 1) := by
  rw [arc_at]
  constructor
  · rintro ⟨b, h₁, h₂⟩; exact ⟨by omega, b, by omega, h₂.symm⟩
  · rintro ⟨hle, b, hb, hb'⟩; exact ⟨b, by omega, hb'.symm⟩

private lemma chain_iff {s : PartialChordDiagram n} {r : ℕ} {a : Arc s} :
    Chain (Step s) r a ↔ ∀ t < r, IsArcAt s (a.val + t) (s.val a.val - t) := by
  induction r generalizing a with
  | zero => simp [Chain]
  | succ k ih =>
    cases k with
    | zero =>
      constructor
      · intro _ t ht
        obtain rfl : t = 0 := by omega
        exact arc_at.mpr ⟨a, by simp, by simp⟩
      · intro _; trivial
    | succ k =>
      constructor
      · rintro ⟨b, ⟨h₁, h₂⟩, hb⟩ t ht
        cases t with
        | zero => exact arc_at.mpr ⟨a, by simp, by simp⟩
        | succ t =>
          have hh := (ih (a := b)).mp hb t (by omega)
          rwa [show a.val.val + (t + 1) = b.val.val + t by omega,
            show (s.val a.val : ℕ) - (t + 1) = (s.val b.val : ℕ) - t by omega]
      · intro h
        obtain ⟨b, h₁, h₂⟩ := arc_at.mp (h 1 (by omega))
        have hab := a.property
        have hpos : 0 < (s.val a.val : ℕ) := by omega
        refine ⟨b, ⟨h₁.symm, by omega⟩, (ih (a := b)).mpr ?_⟩
        intro t ht
        have hh := h (t + 1) (by omega)
        rwa [show b.val.val + t = a.val.val + (t + 1) by omega,
          show (s.val b.val : ℕ) - t = (s.val a.val : ℕ) - (t + 1) by omega]

/-- The physical minimum-stack predicate is exactly a minimum path length in the graph of
inward steps on actual arcs. -/
theorem stack_iff {s : PartialChordDiagram n} {r : ℕ} : HasMinStackLength r s ↔ Minimum (Step s) r
    := by
  constructor
  · intro h a ha
    exact chain_iff.mpr (h _ a.property (mt (pred_iff (s := s) (a := a)).mpr ha))
  · intro h i hi hn
    let a : Arc s := ⟨i, hi⟩
    exact (chain_iff (s := s) (r := r) (a := a)).mp (h a (mt (pred_iff (s := s) (a := a)).mp hn))

/-- An isolated piece of the successor graph reflects both an incoming edge and an outgoing
edge, even when a vertex on the other end is initially supplied only in the larger graph. -/
structure Piece (R : A → A → Prop) (S : B → B → Prop) (f : A → B) : Prop where
  /-- Edges within this piece have the indicated relation. -/
  edge : ∀ {a b}, S (f a) (f b) ↔ R a b
  /-- No edge leaves the piece. -/
  succ : ∀ a b, S (f a) b → ∃ c, f c = b
  /-- No edge enters the piece. -/
  pred : ∀ a b, S b (f a) → ∃ c, f c = b

/-- Chains in an isolated piece are exactly chains in the full relation starting in that piece. -/
lemma Piece.chain {R : A → A → Prop} {S : B → B → Prop} {f : A → B} (p : Piece R S f) {r a} :
    Chain S r (f a) ↔ Chain R r a := by
  induction r generalizing a with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      refine ⟨?_, ?_⟩
      · rintro ⟨b, h, hb⟩
        obtain ⟨c, rfl⟩ := p.succ a b h
        exact ⟨c, p.edge.mp h, ih.mp hb⟩
      · rintro ⟨b, h, hb⟩
        exact ⟨f b, p.edge.mpr h, ih.mpr hb⟩

/-- A vertex in an isolated piece has a predecessor locally exactly when it has one globally. -/
lemma Piece.start {R : A → A → Prop} {S : B → B → Prop} {f : A → B} (p : Piece R S f) {a : A} :
    (∃ b, S b (f a)) ↔ ∃ c, R c a := by
  refine ⟨?_, fun ⟨b, h⟩ => ⟨f b, p.edge.mpr h⟩⟩
  rintro ⟨b, h⟩
  obtain ⟨c, rfl⟩ := p.pred a b h
  exact ⟨c, p.edge.mp h⟩

/-- The vertices are physical arcs within one stem; an empty separator allows a step. -/
def WordEdge {α : Type} (w : List (Option α)) (a b : Fin (w.length + 1)) :=
  a.val + 1 = b.val ∧ w[a.val]? = some none

private lemma prefix_succ {α : Type} {w : List (Option α)} {i k : ℕ} :
    List.replicate (k + 1) none <+: w.drop i ↔
    w[i]? = some none ∧ List.replicate k none <+: w.drop (i + 1) := by
  by_cases h : i < w.length
  · rw [List.drop_eq_getElem_cons h, List.replicate_succ, List.getElem?_eq_getElem h]
    cases he : w[i] <;> simp
  · simp [List.drop_of_length_le (by omega : w.length ≤ i), List.getElem?_eq_none (by omega
      : w.length ≤ i), List.replicate_succ]

private lemma word_chain {α : Type} {w : List (Option α)} {k : ℕ} {i : Fin (w.length + 1)} :
    Chain (WordEdge w) (k + 1) i ↔ List.replicate k none <+: w.drop i := by
  induction k generalizing i with
  | zero => simp [Chain]
  | succ k ih =>
    rw [prefix_succ]
    constructor
    · rintro ⟨j, ⟨h₁, h₂⟩, hj⟩; exact ⟨h₂, h₁ ▸ (ih (i := j)).mp hj⟩
    · rintro ⟨h₁, h₂⟩
      have h : i.val < w.length := by by_contra! hh; simp [List.getElem?_eq_none hh] at h₁
      exact ⟨⟨i.val + 1, by omega⟩, ⟨rfl, h₁⟩, ih.mpr h₂⟩

/-- The path-length criterion on a stem word agrees with its condition on the prefix and on
every suffix following a separator. -/
theorem word_minimum {α : Type} {w : List (Option α)} {k : ℕ} :
    Minimum (WordEdge w) (k + 1) ↔ StemWord.Long k w := by
  constructor
  · intro h
    constructor
    · have hz := (word_chain (w := w) (k := k) (i := 0)).mp (h 0 (by
        rintro ⟨b, hb, _⟩
        change b.val + 1 = 0 at hb
        omega))
      simpa using hz
    · rintro p s a rfl
      let j : Fin ((p ++ some a :: s).length + 1) := ⟨p.length + 1, by simp⟩
      have hj : ¬ ∃ b, WordEdge (p ++ some a :: s) b j := by
        rintro ⟨b, hb, hv⟩
        have hval : b.val = p.length := Nat.succ.inj hb
        rw [hval, List.getElem?_append_right le_rfl, Nat.sub_self] at hv
        simp at hv
      have hdrop := (word_chain (k := k) (i := j)).mp (h j hj)
      simpa [j, List.drop_append, List.drop_of_length_le (Nat.le_succ p.length)] using hdrop
  · rintro ⟨hi, hs⟩ a ha
    apply (word_chain (w := w) (k := k) (i := a)).mpr
    cases hj : a.val with
    | zero => simpa using hi
    | succ j =>
      have hlt : j < w.length := by have h := a.isLt; omega
      have hn : w[j] ≠ none := by
        intro he
        exact ha ⟨⟨j, by omega⟩, hj.symm, by simpa [List.getElem?_eq_getElem hlt] using he⟩
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hn
      apply hs (w.take j) _ x
      rw [← hx, List.getElem_cons_drop hlt, List.take_append_drop]

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Stacks

/-! ### Length and stack constraints on a physical gap frame -/

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Physical
open MetaMathlibExt Slots Stacks Split Pruning
open ShapeDecomposition.Frame
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures
variable {n : ℕ}
noncomputable section

/-- An admissible collection of numbered pieces for a fixed position layout. -/
abbrev Data (c : Composition (n + 1)) := {D : Fields c // Admissible c D}

private lemma C_eq (c : Composition (n + 1)) (D : Data c) : coreSet (assembled c D) = cuts n c :=
    ((splitAt c).symm D).property

/-- The secondary interval immediately before a retained vertex. -/
def before (c : Composition (n + 1)) (i : Fin (c.length - 1)) :=
  c.blocksFun ⟨i, by have h := i.isLt; omega⟩ - 1

private lemma diff_succ (c : Composition (n + 1)) (i j : Fin (c.length - 1)) (h : i.val + 1 =
    j.val) :
    (coreEmb c i : ℕ) + 1 + before c j = coreEmb c j := by
  have hi := i.isLt; have hj := j.isLt
  have pos := c.sizeUpTo_strict_mono (i := 0) (by omega)
  rw [c.sizeUpTo_zero] at pos
  have hle := c.monotone_sizeUpTo (show 0 + 1 ≤ i.val + 1 by omega)
  let j' : Fin c.length := ⟨j, by omega⟩
  have hsz : c.sizeUpTo (j.val + 1) = c.sizeUpTo j.val + c.blocksFun j' := c.sizeUpTo_succ' j'
  have hz := c.one_le_blocksFun j'
  change c.sizeUpTo (i.val + 1) - 1 + 1 + (c.blocksFun j'-1) = c.sizeUpTo (j.val + 1) - 1
  rw [h, hsz]; rw [h] at hle; omega

private lemma neighbor {c : Composition (n + 1)} {i j : Fin (c.length - 1)} :
    (coreEmb c i : ℕ) + 1 = coreEmb c j ↔ i.val + 1 = j.val ∧ before c j = 0 := by
  constructor
  · intro he
    have hlt : coreEmb c i < coreEmb c j := by omega
    have hij := (coreEmb c).lt_iff_lt.mp hlt
    have hh := Stretch.span_le_embedded (coreEmb c) i j hij.le
    have hs : i.val + 1 = j.val := by omega
    have hd := diff_succ c i j hs
    exact ⟨hs, by omega⟩
  · rintro ⟨h, hz⟩
    simpa only [hz, Nat.add_zero] using diff_succ c i j h

/-- A core ladder step that is not separated on either side by a nonempty interval. -/
def CoreEdge (c : Composition (n + 1)) (s : PartialChordDiagram (c.length - 1)) (x y : Arc s) :=
  Step s x y ∧ before c y.val = 0 ∧ before c (s.val x.val) = 0

/-- Embed an arc of the core in the assembled diagram. -/
def kArc (c : Composition (n + 1)) (D : Data c) (a : Arc D.val.1) : Arc (assembled c D) :=
  ⟨coreEmb c a.val, by rw [assembled_core]; exact (coreEmb c).strictMono a.property⟩
/-- Embed an arc of one secondary interval in the assembled diagram. -/
def gArc (c : Composition (n + 1)) (D : Data c) (j : Fin c.length) (a : Arc (D.val.2 j))
    : Arc (assembled c D) :=
  ⟨gapEmb c j a.val, by rw [assembled_gap]; exact (gapEmb c j).strictMono a.property⟩

private lemma k_range {c : Composition (n + 1)} {D : Data c} {a : Arc (assembled c D)}
    (h : tag (cuts n c) a.val = none) : ∃ x, kArc c D x = a := by
  have hm : a.val ∈ cuts n c := by simpa [tag] using h
  obtain ⟨i, hi⟩ := mem_iff_core.mp hm
  have he := a.property
  rw [← hi, assembled_core] at he
  exact ⟨⟨i, (coreEmb c).lt_iff_lt.mp he⟩, Subtype.ext hi⟩

private lemma g_range {c : Composition (n + 1)} {D : Data c} {a : Arc (assembled c D)} {j
    : Fin c.length}
    (h : tag (cuts n c) a.val = some j.val) : ∃ x, gArc c D j x = a := by
  let z : Pruning.V (cuts n c) (some j.val) := ⟨a.val, h⟩
  let i := (gapIso c j).symm z
  have hi : gapEmb c j i = a.val := congrArg Subtype.val ((gapIso c j).apply_symm_apply z)
  have he := a.property
  rw [← hi, assembled_gap] at he
  exact ⟨⟨i, (gapEmb c j).lt_iff_lt.mp he⟩, Subtype.ext hi⟩

private lemma cover (c : Composition (n + 1)) (D : Data c) (a : Arc (assembled c D)) :
    (∃ x, kArc c D x = a) ∨ ∃ j x, gArc c D j x = a := by
  rcases split_positions c a.val with ⟨i, hi⟩ | ⟨j, t, ht⟩
  · exact Or.inl (k_range (hi ▸ core_tag c i))
  · exact Or.inr ⟨j, g_range (ht ▸ gap_tag c j t)⟩

private lemma tag_step {c : Composition (n + 1)} {D : Data c} {a b : Arc (assembled c D)} (h : Step
    (assembled c D) a b) :
    tag (cuts n c) a.val = tag (cuts n c) b.val := by
  rw [← C_eq c D]
  exact tag_parallel (s := assembled c D) rfl rfl h.1 h.2 b.property

private lemma k_piece (c : Composition (n + 1)) (D : Data c) : Piece (CoreEdge c D.val.1) (Step
    (assembled c D)) (kArc c D) where
  edge {a b} := by
    simp only [Step, kArc, assembled_core, neighbor, CoreEdge]; tauto
  succ a b h := k_range ((tag_step h).symm.trans (core_tag c a.val))
  pred a b h := k_range ((tag_step h).trans (core_tag c a.val))

private lemma g_piece (c : Composition (n + 1)) (D : Data c) (j : Fin c.length) : Piece (Step
    (D.val.2 j)) (Step (assembled c D)) (gArc c D j) where
  edge {a b} := by
    simp only [Step, gArc, assembled_gap]
    change _ + a.val.val + 1 = _ + b.val.val ∧ _ + ((D.val.2 j).val b.val : ℕ) + 1 = _ + ((D.val.2
      j).val a.val : ℕ) ↔ _
    omega
  succ a b h := g_range ((tag_step h).symm.trans (gap_tag c j a.val))
  pred a b h := g_range ((tag_step h).trans (gap_tag c j a.val))

/-- Canonicity splits into canonicity of the numbered gaps and minimum lengths of uninterrupted
core ladders. -/
theorem minimum_split {c : Composition (n + 1)} {D : Data c} {r : ℕ} : HasMinStackLength r
    (assembled c D) ↔
    Minimum (CoreEdge c D.val.1) r ∧ ∀ j, HasMinStackLength r (D.val.2 j) := by
  simp only [stack_iff]
  constructor
  · intro h
    exact ⟨fun a ha => (k_piece c D).chain.mp (h _ (mt (k_piece c D).start.mp ha)),
      fun j a ha => (g_piece c D j).chain.mp (h _ (mt (g_piece c D j).start.mp ha))⟩
  · rintro ⟨hk, hg⟩ a ha
    rcases cover c D a with ⟨a, rfl⟩ | ⟨j, a, rfl⟩
    · exact (k_piece c D).chain.mpr (hk a (mt (k_piece c D).start.mpr ha))
    · exact (g_piece c D j).chain.mpr (hg j a (mt (g_piece c D j).start.mpr ha))

/-- Arc lengths in the gaps are unchanged, and each retained span is measured between its
physical endpoint positions. -/
theorem minArc_split {c : Composition (n + 1)} {D : Data c} {lam : ℕ} : HasMinArcLength lam
    (assembled c D) ↔
    (∀ a : Arc D.val.1, lam ≤ (coreEmb c (D.val.1.val a.val) : ℕ) - (coreEmb c a.val : ℕ)) ∧
    ∀ j, HasMinArcLength lam (D.val.2 j) := by
  have kg (a : Arc D.val.1) : ((assembled c D).val (kArc c D a).val : ℕ) - (kArc c D a).val = _ :=
    congrArg (fun (i : Fin n) => (i : ℕ) - (coreEmb c a.val : ℕ)) (assembled_core c D a.val)
  have gg (j) (a : Arc (D.val.2 j)) : ((assembled c D).val (gArc c D j a).val : ℕ) - (gArc c D j
    a).val =
      ((D.val.2 j).val a.val : ℕ) - a.val := by
    change ((assembled c D).val (gapEmb c j a.val) : ℕ) - (gapEmb c j a.val : ℕ) = _
    rw [assembled_gap]; exact Nat.add_sub_add_left ..
  constructor
  · intro h
    refine ⟨fun a => (kg a) ▸ h _ (kArc c D a).property, fun j i hi => ?_⟩
    exact (gg j ⟨i, hi⟩) ▸ h _ (gArc c D j ⟨i, hi⟩).property
  · rintro ⟨hk, hg⟩ i hi
    let a : Arc (assembled c D) := ⟨i, hi⟩
    change lam ≤ ((assembled c D).val a.val : ℕ) - a.val
    rcases cover c D a with ⟨x, hx⟩ | ⟨j, x, hx⟩
    · rw [← hx, kg]; exact hk x
    · rw [← hx, gg]; exact hg j x.val x.property

private lemma card_arcs {m : ℕ} (s : PartialChordDiagram m) : Nat.card (Arc s) = s.arcCount := by
  classical
  let f : Fintype (Arc s) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- The arc count is additive over the retained core and the secondary intervals. -/
lemma arcCount_split (c : Composition (n + 1)) (D : Data c) :
    (assembled c D).arcCount = D.val.1.arcCount + ∑ j, (D.val.2 j).arcCount := by
  classical
  let f : Arc D.val.1 ⊕ (Σ j, Arc (D.val.2 j)) → Arc (assembled c D) :=
    Sum.elim (kArc c D) (fun ⟨j, a⟩ => gArc c D j a)
  have hk (a) : tag (cuts n c) (kArc c D a).val = none := core_tag ..
  have hg (j a) : tag (cuts n c) (gArc c D j a).val = some j.val := gap_tag ..
  have he : Function.Bijective f := by
    constructor
    · rintro (a|⟨j, a⟩) (b|⟨l, b⟩) hh
      · exact congrArg Sum.inl (Subtype.ext ((coreEmb c).injective (congrArg Subtype.val hh)))
      · have h := congrArg (fun u : Arc (assembled c D) => tag (cuts n c) u.val) hh
        change tag _ (kArc c D _).val = tag _ (gArc c D _ _).val at h
        rw [hk, hg] at h; contradiction
      · have h := congrArg (fun u : Arc (assembled c D) => tag (cuts n c) u.val) hh
        change tag _ (gArc c D _ _).val = tag _ (kArc c D _).val at h
        rw [hg, hk] at h; contradiction
      · have h := congrArg (fun u : Arc (assembled c D) => tag (cuts n c) u.val) hh
        change tag _ (gArc c D _ _).val = tag _ (gArc c D _ _).val at h
        rw [hg, hg, Option.some.injEq] at h
        obtain rfl : j = l := Fin.ext h
        have hab : a = b := Subtype.ext ((gapEmb c j).injective (congrArg Subtype.val hh))
        subst b; rfl
    · intro a
      rcases cover c D a with ⟨x, h⟩|⟨j, x, h⟩
      · exact ⟨Sum.inl x, h⟩
      · exact ⟨Sum.inr ⟨j, x⟩, h⟩
  have hh := Nat.card_congr (Equiv.ofBijective f he)
  rw [Nat.card_sum, Nat.card_sigma, card_arcs, card_arcs] at hh
  simpa only [card_arcs] using hh.symm

end
end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Physical

/-! ### Separators record precisely the breaks in the physical ladders -/

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.CoreWords
open MetaMathlibExt Slots Stacks Stretch Recovery
variable {n : ℕ}
noncomputable section

/-- An interrupted pair of parallel arcs cannot be consecutive in a physical ladder. -/
def Rel (s : PartialChordDiagram n) (gap : Fin n → ℕ) (a b : Arc s) := Step s a b ∧ gap b.val = 0 ∧
    gap (s.val a.val) = 0

/-- The physical arc occupying a specified slot of a shape arc's expanded block. -/
def onArc (b : BlockData n) (a : Arc b.base) (i : Fin (b.c.blocksFun a.val)) : Arc (inflate b.c
    b.base b.compat) :=
  ⟨b.c.embedding a.val i, by
    rw [inflate_embedding]
    by_contra! h
    have hh := index_mono b.c h
    rw [b.c.index_embedding, b.c.index_embedding] at hh
    exact a.property.not_ge hh⟩

private lemma cover (b : BlockData n) (hf : ∀ i, b.base.val i ≠ i) (x : Arc (inflate b.c b.base
    b.compat)) :
    ∃ a i, onArc b a i = x := by
  let j := b.c.index x.val
  let i := b.c.invEmbedding x.val
  have h := index_mono b.c x.property.le
  change j ≤ b.c.index (mate b.c b.base b.compat x.val) at h
  unfold mate at h
  rw [b.c.index_embedding] at h
  exact ⟨⟨j, lt_of_le_of_ne h (hf j).symm⟩, i, Subtype.ext (b.c.embedding_comp_inv _)⟩

private lemma same_arc {b : BlockData n} {a a' : Arc b.base} {i j}
    (hs : Step (inflate b.c b.base b.compat) (onArc b a i) (onArc b a' j)) : a = a' := by
  let z := inflate b.c b.base b.compat
  let x := b.c.embedding a.val i
  let y := b.c.embedding a'.val j
  have hx : (x : ℕ) + 1 = y := hs.1
  have hxy : (z.val y : ℕ) + 1 = z.val x := hs.2
  have he : Runs.level z y = Runs.level z x := by unfold Runs.level; omega
  have hr : Runs.Run z x y := by
    intro u hu
    have h' : u = x ∨ u = y := by unfold Runs.segment at hu; omega
    rcases h' with rfl | rfl <;> first | rfl | exact he
  have hidx := (run_iff_index b.reduced).mp hr
  exact Subtype.ext (by simpa only [x, y, Composition.index_embedding] using hidx)

/-- A raw word for one arc in the physical gap layout; a marker is present exactly when one
of the two gaps between successive parallel arcs has positive length. -/
def mark (b : BlockData n) (a : Arc b.base) (gap : Fin n → ℕ) (t : Fin (b.c.blocksFun a.val - 1))
    : Option Unit :=
  let i : Fin (b.c.blocksFun a.val) := ⟨t, by have h := t.isLt; omega⟩
  let j : Fin (b.c.blocksFun a.val) := ⟨t.val + 1, by have h := t.isLt; omega⟩
  if gap (b.c.embedding a.val j) = 0 ∧ gap (b.c.embedding (b.base.val a.val) (Fin.cast (b.compat _)
    i.rev)) = 0 then none else some ()

/-- Read all separator markers from outside to inside along one stem. -/
def word (b : BlockData n) (a : Arc b.base) (gap : Fin n → ℕ) := List.ofFn (mark b a gap)

/-- A stem has one more arc than internal separator slots. -/
lemma widthEq (b : BlockData n) (a : Arc b.base) (gap : Fin n → ℕ) :
    (word b a gap).length + 1 = b.c.blocksFun a.val := by
  rw [word, List.length_ofFn]; exact Nat.sub_add_cancel (b.c.one_le_blocksFun _)

/-- The physical arc at a particular index in a stem word. -/
def cell (b : BlockData n) (a : Arc b.base) (gap : Fin n → ℕ) (i : Fin ((word b a gap).length + 1))
    :=
  onArc b a (Fin.cast (widthEq b a gap) i)

private lemma cell_edge {b : BlockData n} {a : Arc b.base} {g : Fin n → ℕ} {i j} :
    Rel (inflate b.c b.base b.compat) g (cell b a g i) (cell b a g j) ↔ WordEdge (word b a g) i j
      := by
  let I := Fin.cast (widthEq b a g) i
  let J := Fin.cast (widthEq b a g) j
  have hI : I.val = i.val := rfl
  have hJ : J.val = j.val := rfl
  have hstep : Step (inflate b.c b.base b.compat) (onArc b a I) (onArc b a J) ↔ i.val + 1 = j.val
    := by
    simp only [Step, onArc, inflate_embedding, Composition.coe_embedding, Fin.val_cast, Fin.val_rev]
    have hi := I.isLt; have hj := J.isLt; omega
  change Step _ (onArc b a I) (onArc b a J) ∧ _ ↔ _
  rw [hstep]
  apply and_congr_right
  intro he
  have hsmall : i.val < (word b a g).length := by have hj := j.isLt; omega
  rw [List.getElem?_eq_getElem hsmall, Option.some.injEq]
  simp only [word, List.getElem_ofFn, mark]
  change g (b.c.embedding a.val J) = 0 ∧ g ((inflate b.c b.base b.compat).val (b.c.embedding a.val
    I)) = 0 ↔ _
  rw [inflate_embedding]
  have hjval : J = ⟨i.val + 1, by have hh := J.isLt; omega⟩ := Fin.ext (hJ.trans he.symm)
  rw [hjval]
  split
  · rename_i hh; exact iff_of_true hh rfl
  · rename_i hh; exact iff_of_false hh (by decide)

private lemma piece (b : BlockData n) (hf : ∀ i, b.base.val i ≠ i) (a : Arc b.base) (gap : Fin n →
    ℕ) :
    Piece (WordEdge (word b a gap)) (Rel (inflate b.c b.base b.compat) gap) (cell b a gap) where
  edge {_ _} := cell_edge
  succ i z h := by
    obtain ⟨a', j, rfl⟩ := cover b hf z
    have ha : a = a' := same_arc h.1
    subst a'
    exact ⟨Fin.cast (widthEq b a gap).symm j, rfl⟩
  pred i z h := by
    obtain ⟨a', j, rfl⟩ := cover b hf z
    have ha : a' = a := same_arc h.1
    subst a'
    exact ⟨Fin.cast (widthEq b a gap).symm j, rfl⟩

/-- The minimum stack length on retained arcs is precisely the separator-prefix condition,
independently for each arc of the contracted pairing. -/
theorem min_core_iff {b : BlockData n} (hf : ∀ i, b.base.val i ≠ i) {gap : Fin n → ℕ} {r : ℕ} :
    Minimum (Rel (inflate b.c b.base b.compat) gap) (r + 1) ↔ ∀ a, StemWord.Long r (word b a gap)
      := by
  simp only [← word_minimum]
  constructor
  · intro h a i hi
    exact (piece b hf a gap).chain.mp (h _ (mt (piece b hf a gap).start.mp hi))
  · intro h a ha
    obtain ⟨x, i, he⟩ := cover b hf a
    let j := Fin.cast (widthEq b x gap).symm i
    change cell b x gap j = a at he
    rw [← he] at ha ⊢
    exact (piece b hf x gap).chain.mpr (h x j (mt (piece b hf x gap).start.mpr ha))

end
end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.CoreWords
