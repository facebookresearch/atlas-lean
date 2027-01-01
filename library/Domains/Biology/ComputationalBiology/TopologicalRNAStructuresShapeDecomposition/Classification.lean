/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition.Stacks

/-!
# RNA shape decomposition: classification

The shape and its gap words determine genus, vertex count and arc count without length bounds.
For `1 ≤ r` and `λ ≤ r + 1`, physical admissibility is equivalent to admissibility of every
secondary interval and the minimum ladder length in every stem word, with no restriction on genus.

## References

* [T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*
  (§3, Theorem 7 and Corollaries 1–2; §9, equation (18))][LiReidys2016Statistics].
-/

@[expose] public section

/-! ### A simultaneously exposed physical frame, run composition, and set of gap diagrams -/

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Middle
open MetaMathlibExt Pack Raw Split Recovery Physical
noncomputable section

/-- The raw data at the step where the physical layout and the contracting shape can both be
read. -/
structure T where
  /-- Number of physical vertices. -/
  n : ℕ
  /-- Gap sizes with a terminal sentinel. -/
  f : Composition (n + 1)
  /-- All contracted runs, including their widths. -/
  b : SignedBlock (f.length - 1)
  /-- Secondary diagrams on their numbered intervals. -/
  gaps : ∀ j : Fin f.length, {s : PartialChordDiagram (f.blocksFun j - 1) // s.genus = 0}

/-- Split locally numbered pieces into their contracted blocks and typed secondary gaps. -/
def DEquiv {n : ℕ} (f : Composition (n + 1)) :
    {D : Fields f // Admissible f D} ≃ (SignedBlock (f.length - 1) × ((j : Fin f.length) →
      {s : PartialChordDiagram (f.blocksFun j - 1) // s.genus = 0})) :=
  let e : {D : Fields f // Admissible f D} ≃ (Core (f.length - 1) × ((j : Fin f.length) →
    {s : PartialChordDiagram (f.blocksFun j - 1) // s.genus = 0})) := {
    toFun := fun d => (⟨d.val.1, d.property.1⟩, fun j => ⟨d.val.2 j, d.property.2 j⟩)
    invFun := fun ⟨c, g⟩ => ⟨(c.val, fun j => (g j).val), c.property, fun j => (g j).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  e.trans (Equiv.prodCongr (coreBlock _) (Equiv.refl _))

/-- Bundle the backbone size, gap frame, expanded core and secondary intervals. -/
def regroup : (Σ n, Σ f : Composition (n + 1), SignedBlock (f.length - 1) × ((j : Fin f.length) →
    {s : PartialChordDiagram (f.blocksFun j - 1) // s.genus = 0})) ≃ T :=
  ⟨fun ⟨n, f, b, g⟩ => ⟨n, f, b, g⟩, fun q => ⟨q.n, q.f, q.b, q.gaps⟩, fun _ => rfl, fun _ => rfl⟩

/-- Read a common frame as the original physical diagram. -/
def source : T ≃ Σ n, PartialChordDiagram n :=
  ((Equiv.sigmaCongrRight (fun n => (splitEquiv n).trans (Equiv.sigmaCongrRight DEquiv))).trans
    regroup).symm

/-- Numbered data reassembled by first inflating the stacks and then inserting the gaps. -/
def fields (q : T) := (DEquiv q.f).symm (q.b, q.gaps)
/-- Physical decoding uses the specified backbone size and assembled diagram. -/
lemma source_eq (q : T) : source q = ⟨q.n, assembled q.f (fields q)⟩ := rfl

/-- Change frame labels from `Fin c.length` to `Fin (k+1)` and pack each gap with its size. -/
def env (q : T) (i : Fin ((q.f.length - 1) + 1)) : Secondary :=
  let j : Fin q.f.length := Fin.cast (Pack.flen ⟨q.n, q.f⟩) i
  ⟨q.f.blocksFun j - 1, q.gaps j⟩

/-- A contracted core and secondary intervals indexed by the given gap lengths. -/
abbrev Fib (w : Lengths) := SignedBlock w.1 × ((j : Fin (w.1 + 1)) → {s : PartialChordDiagram (w.2
    j) // s.genus = 0})
/-- Replace an index into the full frame by the corresponding core-or-exterior slot. -/
def toSizes (i : FrameIndex) :
    (SignedBlock (i.2.length - 1) × ((j : Fin i.2.length) → {s : PartialChordDiagram (i.2.blocksFun
      j - 1) // s.genus = 0})) ≃ Fib (unpackFrame i) where
  toFun q := (q.1, fun j => q.2 (Fin.cast (Pack.flen i) j))
  invFun q := (q.1, fun j => q.2 (Fin.cast (Pack.flen i).symm j))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pair each secondary interval with its own size. -/
def collector : (Σ w : Lengths, Fib w) ≃ BlockGaps Secondary where
  toFun := fun ⟨w, b, d⟩ => ⟨w.1, b, fun j => ⟨w.2 j, d j⟩⟩
  invFun := fun ⟨k, b, g⟩ => ⟨⟨k, fun j => (g j).1⟩, b, fun j => (g j).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Read the common frame as a sequence of expanded blocks with gap labels. -/
def packBlocks : T ≃ BlockGaps Secondary :=
  regroup.symm.trans <| (Equiv.sigmaAssoc (fun n (c : Composition (n + 1)) =>
    SignedBlock (c.length - 1) × ((j : Fin c.length) → {s : PartialChordDiagram (c.blocksFun j - 1)
      // s.genus = 0}))).symm.trans <|
    (Equiv.sigmaCongrRight toSizes).trans <| (Equiv.sigmaCongrLeft (β := Fib) frameSizes).trans
      collector

/-- Route all physical secondary diagrams to their locations on the shape. -/
def F (q : T) := Slots.route Secondary q.b.val.c q.b.val.base q.b.property q.b.val.compat (env q)

/-- Read a common frame as its contracted shape and ordered interval words. -/
def target : T ≃ Raw.Total Secondary := packBlocks.trans (planWords Secondary)

/-- The exterior and two sides of each word come from the corresponding physical slots. -/
lemma target_eq (q : T) : target q = ⟨q.b.val.c.length, ⟨q.b.val.base, q.b.property,
    q.b.val.reduced⟩,
    F q none, fun a => ((F q (some ⟨(a, false), none⟩), F q (some ⟨(a, true), none⟩)),
      List.ofFn fun i => (F q (some ⟨(a, false), some i⟩), F q (some ⟨(a, true), some i⟩)))⟩ := rfl

end
end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Middle

/-! ### Intrinsic genus, size, and admissibility tests for the raw decorations -/

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Semantics
open MetaMathlibExt Finset Raw Middle Pack Slots Physical CoreWords Stacks Stretch Recovery Split
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures
noncomputable section
variable {k : ℕ} {G : Type}

/-- A predicate holds on each secondary interval, including the exterior one. -/
def Every {s : Seed k} (P : G → Prop) (w : Words G s) := P w.1 ∧ ∀ a,
  (P ((w.2 a).1.1) ∧ P ((w.2 a).1.2)) ∧ ∀ p ∈ (w.2 a).2, P p.1 ∧ P p.2

/-- Sum an additive observable of all secondary intervals. -/
def fold {M : Type} [AddCommMonoid M] {s : Seed k} (h : G → M) (w : Words G s) :=
  h w.1 + ∑ a, ((h (w.2 a).1.1 + h (w.2 a).1.2) +
    ((w.2 a).2.map fun p => h p.1 + h p.2).sum)

/-- Number of retained physical arcs, before any secondary diagrams are inserted. -/
def ladders {s : Seed k} (w : Words G s) := ∑ a, ((w.2 a).2.length + 1)

/-- Mark a separating pair exactly when at least one of its intervals is nonempty. -/
def flag (p : Secondary × Secondary) : Option Unit := if p.1.1 = 0 ∧ p.2.1 = 0 then none else some
    ()

/-- All secondary intervals satisfy both bounds and each stem word has long enough ladders. -/
def Good (lam r : ℕ) {s : Seed k} (w : Words Secondary s) :=
  Every (fun z => IsStructure lam r z.2.val) w ∧ ∀ a, StemWord.Long (r - 1) ((w.2 a).2.map flag)

/-- The reduced pairing of a common frame. -/
def shape (q : T) : Seed q.b.val.c.length := ⟨q.b.val.base, q.b.property, q.b.val.reduced⟩

/-- Read the exterior interval and all left and right gap words of a common frame. -/
def words (q : T) : Words Secondary (shape q) :=
  (F q none, fun a => ((F q (some ⟨(a, false), none⟩), F q (some ⟨(a, true), none⟩)),
      List.ofFn fun i => (F q (some ⟨(a, false), some i⟩), F q (some ⟨(a, true), some i⟩))))

/-- Shape and gap words are the raw target coordinates of a frame. -/
lemma target_obs (q : T) : target q = ⟨_, shape q, words q⟩ := rfl

private lemma every_slot {q : T} {P : Secondary → Prop} : Every P (words q) ↔ ∀ p, P (F q p) := by
  constructor
  · rintro ⟨hz, hs⟩ (_|⟨⟨a, b⟩, t⟩)
    · exact hz
    · obtain ⟨hout, hin⟩ := hs a
      change (∀ z : Secondary × Secondary, z ∈ List.ofFn _ → P z.1 ∧ P z.2) at hin
      rw [List.forall_mem_ofFn_iff] at hin
      cases b <;> cases t with
      | none => first | exact hout.1 | exact hout.2
      | some i => first | exact (hin i).1 | exact (hin i).2
  · intro h
    refine ⟨h none, fun a => ⟨⟨h _, h _⟩, ?_⟩⟩
    change ∀ z ∈ List.ofFn _, _
    rw [List.forall_mem_ofFn_iff]; exact fun i => ⟨h _, h _⟩

/-- Testing all routed intervals is equivalent to testing all physical gap labels. -/
lemma every_env {q : T} {P : Secondary → Prop} : Every P (words q) ↔ ∀ i, P (env q i) := by
  rw [every_slot]
  let E := Slots.locate q.b.val.c q.b.val.base q.b.property q.b.val.compat
  change (∀ p, (P ∘ env q) (E p)) ↔ ∀ i, (P ∘ env q) i
  exact E.surjective.forall.symm

/-- Validity of every interval is invariant under reordering the slots. -/
lemma every_gap {q : T} {lam r : ℕ} : Every (fun (z : Secondary) => IsStructure lam r z.2.val)
    (words q) ↔
    ∀ j, IsStructure lam r (q.gaps j).val := by
  rw [every_env]
  let h : q.f.length - 1 + 1 = q.f.length := Pack.flen ⟨q.n, q.f⟩
  let P := fun j => IsStructure lam r (q.gaps j).val
  change (∀ i, P (Fin.cast h i)) ↔ ∀ j, P j
  exact (finCongr h).surjective.forall.symm

private lemma env_before (q : T) (i : Fin (q.f.length - 1)) : (env q i.castSucc).1 = before q.f i
    := rfl

/-- The separator test on routed gaps detects exactly the breaks between ladders. -/
lemma marked_word (q : T) (a : Arc (shape q).val) : ((words q).2 a).2.map flag = word q.b.val a
    (before q.f) := by
  change Arc q.b.val.base at a
  change (List.ofFn _).map flag = List.ofFn _
  rw [List.map_ofFn]
  congr 1
  funext t
  change (if (env q (Slots.locate q.b.val.c q.b.val.base q.b.property q.b.val.compat (some ⟨(a,
    false), some t⟩))).1 = 0 ∧
    (env q (Slots.locate q.b.val.c q.b.val.base q.b.property q.b.val.compat (some ⟨(a, true),
      some t⟩))).1 = 0 then none else some ()) = _
  rw [Slots.left_inner, Slots.right_inner, env_before, env_before]
  rfl

private lemma widths_of_long {q : T} {r : ℕ} (hr : 1 ≤ r)
    (hw : ∀ a, StemWord.Long (r - 1) (word q.b.val a (before q.f))) (i : Fin q.b.val.c.length)
      : r ≤ q.b.val.c.blocksFun i := by
  have hleft (a : Arc q.b.val.base) : r ≤ q.b.val.c.blocksFun a.val := by
    have h := (hw a).1.length_le
    simp only [List.length_replicate, word, List.length_ofFn] at h
    have hp := q.b.val.c.one_le_blocksFun a.val
    omega
  obtain ⟨⟨a, v⟩, rfl⟩ := (endpoint q.b.val.base q.b.property).surjective i
  cases v
  · exact hleft a
  · change r ≤ q.b.val.c.blocksFun (q.b.val.base.1 a.val)
    rw [← q.b.val.compat]; exact hleft a

/-- Length conditions agree on physical structures and raw decorations. -/
theorem good_iff {q : T} {lam r : ℕ} (hr : 1 ≤ r) (hlr : lam ≤ r + 1) :
    IsStructure lam r (assembled q.f (fields q)) ↔ Good lam r (words q) := by
  have hm : HasMinStackLength r (assembled q.f (fields q)) ↔
      (∀ a, StemWord.Long (r - 1) (word q.b.val a (before q.f))) ∧ ∀ j, HasMinStackLength r (q.gaps
        j).val := by
    rw [minimum_split]
    apply and_congr_left'
    change Minimum (Rel (inflate q.b.val.c q.b.val.base q.b.val.compat) (before q.f)) r ↔ _
    conv_lhs => rw [← Nat.sub_add_cancel hr]
    exact min_core_iff q.b.property
  simp only [Good, every_gap, marked_word, IsStructure, hm, minArc_split]
  constructor
  · rintro ⟨⟨_, ha⟩, hl, hs⟩; exact ⟨fun j => ⟨ha j, hs j⟩, hl⟩
  · rintro ⟨hG, hw⟩
    refine ⟨⟨?_, fun j => (hG j).1⟩, hw, fun j => (hG j).2⟩
    intro a
    have h := minArc_inflate q.b.val.c q.b.val.base q.b.val.compat q.b.property
      (Raw.minArc_two q.b.val.reduced) (widths_of_long hr hw) hlr a.val a.property
    exact h.trans (span_le_embedded (Frame.coreEmb q.f) _ _ a.property.le)

/-- An additive observable has the same total before and after routing the gaps. -/
lemma fold_env (q : T) {M : Type} [AddCommMonoid M] (h : Secondary → M) :
    fold h (words q) = ∑ i, h (env q i) := by
  let b := q.b.val
  let f : Slot b.c b.base → M := fun t => h (F q t)
  have H : ∑ t, f t = ∑ i, h (env q i) := Equiv.sum_comp (locate b.c b.base q.b.property b.compat)
    (fun i => h (env q i))
  rw [← H, Fintype.sum_option, Fintype.sum_sigma, Fintype.sum_prod_type]
  unfold fold
  change h (F q none) + ∑ a : Arc b.base, _ = f none + ∑ a : Arc b.base, _
  congr 1
  apply sum_congr rfl
  intro a _
  simp only [Fintype.sum_bool, Fintype.sum_option, words, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, Finset.sum_add_distrib, f]
  ac_rfl

/-- Number of retained arcs counted with their expanded multiplicities. -/
def oldSize (q : T) := ∑ a : Arc q.b.val.base, q.b.val.c.blocksFun a.val

private lemma ladders_eq (q : T) : ladders (words q) = oldSize q := by
  unfold ladders oldSize
  apply sum_congr rfl
  intro a _
  simp only [words, List.length_ofFn]; exact Nat.sub_add_cancel (q.b.val.c.one_le_blocksFun _)

private lemma twice (q : T) : 2 * oldSize q = q.f.length - 1 := by
  let b := q.b.val
  let E := endpoint b.base q.b.property
  have he := E.sum_comp b.c.blocksFun
  rw [Fintype.sum_prod_type, b.c.sum_blocksFun] at he
  simp only [Fintype.sum_bool] at he
  change ∑ a : Arc b.base, (b.c.blocksFun (b.base.val a.val) + b.c.blocksFun a.val) = _ at he
  simp only [← b.compat, Finset.sum_add_distrib] at he
  rw [two_mul]; exact he

/-- Total number of vertices read without physical labels. -/
def vertices {s : Seed k} (w : Words Secondary s) := 2 * ladders w + fold Sigma.fst w
/-- Total number of arcs read without physical labels. -/
def arcs {s : Seed k} (w : Words Secondary s) := ladders w + fold (fun z => z.2.val.arcCount) w

/-- The vertex weight of the words is the original backbone size. -/
lemma vertices_eq (q : T) : vertices (words q) = q.n := by
  rw [vertices, ladders_eq, twice, fold_env]
  have hL : q.f.length - 1 + 1 = q.f.length := Pack.flen ⟨q.n, q.f⟩
  have he := (finCongr hL).sum_comp (fun j => q.f.blocksFun j - 1)
  change ∑ i, (env q i).1 = _ at he
  rw [he]
  have hsum : ∑ j, (q.f.blocksFun j - 1 + 1) = q.n + 1 := by
    simp only [Nat.sub_add_cancel (q.f.one_le_blocksFun _)]; exact q.f.sum_blocksFun
  rw [sum_add_distrib] at hsum
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  omega

/-- The arc weight of the words is the number of physical arcs. -/
lemma arcs_eq (q : T) : arcs (words q) = (assembled q.f (fields q)).arcCount := by
  rw [arcs, ladders_eq, fold_env, arcCount_split]
  have hL : q.f.length - 1 + 1 = q.f.length := Pack.flen ⟨q.n, q.f⟩
  have he := (finCongr hL).sum_comp (fun j => (q.gaps j).val.arcCount)
  change ∑ i, (env q i).2.val.arcCount = _ at he
  rw [he]
  congr 1
  let d := (fields q).val.1
  have hpair := GenusZero.two_mul_arcCount d
  have hf : ∀ i, d.val i ≠ i := by
    intro i h
    have hr : Runs.NoLeaf d := (fields q).property.1
    obtain ⟨j, hj⟩ := hr i; rw [h] at hj; omega
  simp [hf] at hpair
  have h₂ := twice q
  change oldSize q = d.arcCount
  omega

/-- The physical diagram and its contracted seed have the same genus. -/
lemma genus_eq (q : T) : (assembled q.f (fields q)).genus = q.b.val.base.genus := by
  rw [assembled_genus]
  let d := (fields q).val.1
  have hn : Runs.NoLeaf d := (fields q).property.1
  have he := collapse_genus d hn
  obtain ⟨hLen, hback⟩ := collapse_inflate q.b.val.c q.b.val.base q.b.val.compat q.b.val.reduced
  have cast_genus {m l : ℕ} (u : PartialChordDiagram m) (h : m = l) :
      PartialChordDiagram.genus (h ▸ u : PartialChordDiagram l) = u.genus := by subst l; rfl
  exact he.symm.trans ((cast_genus (Runs.collapse d) hLen).symm.trans (congrArg
    PartialChordDiagram.genus hback))

end
end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Semantics
