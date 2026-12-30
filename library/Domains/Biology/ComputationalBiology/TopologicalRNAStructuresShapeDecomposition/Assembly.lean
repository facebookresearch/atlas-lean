/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition.Core
public import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition.Contraction
public import Mathlib.Logic.Equiv.Option

/-!
# RNA shape decomposition: assembly

Use a composition of the backbone with an additional end marker to locate the secondary gaps.
The resulting bijection records the exterior gap and two-sided gap words on the shape arcs.

## References

* [T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*
  (§3, Theorem 7 and Corollaries 1–2; §9, equation (18))][LiReidys2016Statistics].
-/

@[expose] public section

/-! ### Splitting the whole backbone into a numbered core and numbered secondary intervals -/

open MetaMathlibExt Finset
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures
namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Split
open Pruning
open ShapeDecomposition.Frame
variable {n : ℕ}
noncomputable section

/-- Involutive permutations of a given type. -/
abbrev Inv (A : Type) := {s : Equiv.Perm A // s * s = 1}
/-- Transport a pairing along a bijection of its vertices. -/
def move {A B : Type} (e : A ≃ B) (s : Inv A) : Inv B :=
  ⟨e.permCongr s.val, by
    apply Equiv.ext; intro x
    change e (s.val (e.symm (e (s.val (e.symm x))))) = x
    rw [Equiv.symm_apply_apply, show s.val (s.val (e.symm x)) = e.symm x from DFunLike.congr_fun
      s.2 _, Equiv.apply_symm_apply]⟩

private lemma move_inv {A B : Type} (e : A ≃ B) (s : Inv A) : move e.symm (move e s) = s := by
  apply Subtype.ext; ext1 x
  change e.symm (e (s.val (e.symm (e x)))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma absent (c : Composition (n + 1)) {p : ℕ} (hp : ¬ p < c.length) (x : V (cuts n c)
    (some p)) : False := by
  rcases split_positions c x.val with ⟨i, hi⟩ | ⟨j, t, hj⟩
  · have he := x.property; rw [← hi, core_tag] at he; contradiction
  · have he := x.property; rw [← hj, gap_tag, Option.some.injEq] at he; exact hp (he ▸ j.isLt)

/-- The numbered core and the secondary diagrams in the gaps of a physical layout. -/
abbrev Fields (c : Composition (n + 1)) := PartialChordDiagram (c.length - 1) ×
  ((j : Fin c.length) → PartialChordDiagram (c.blocksFun j - 1))

/-- Renumber every piece by its position within its own interval or core. -/
def flatten (c : Composition (n + 1)) (F : Pieces (cuts n c)) : Fields c :=
  (move (coreIso c).toEquiv.symm (F none), fun j => move (gapIso c j).toEquiv.symm (F (some j.val)))

/-- Undo local renumbering, leaving absent gaps empty. -/
def fill (c : Composition (n + 1)) (D : Fields c) : Pieces (cuts n c)
  | none => move (coreIso c).toEquiv D.1
  | some p => if h : p < c.length then move (gapIso c ⟨p, h⟩).toEquiv (D.2 ⟨p, h⟩) else ⟨1,
    one_mul _⟩

/-- Local renumbering is reversible for all parts of a fixed layout. -/
def fieldsEquiv (c : Composition (n + 1)) : Pieces (cuts n c) ≃ Fields c where
  toFun := flatten c
  invFun := fill c
  left_inv F := by
    funext q
    cases q with
    | none => exact move_inv (coreIso c).toEquiv.symm _
    | some p =>
      by_cases h : p < c.length
      · simp only [fill, h, dite_true, flatten]; exact move_inv (gapIso c ⟨p, h⟩).toEquiv.symm _
      · apply Subtype.ext; ext1 x; exact (absent c h x).elim
  right_inv F := by
    apply Prod.ext
    · exact move_inv (coreIso c).toEquiv _
    · funext j; simp only [flatten, fill, j.isLt, dite_true]; exact move_inv ..

private lemma btw_order {m : ℕ} {P : Fin n → Prop} (e : Fin m ≃o {x // P x}) {a b d : Fin m} :
    btw (e a).val (e b).val (e d).val ↔ btw a b d := by
  change (e a < e d ∧ e d < e b ∨ e b < e d ∧ e d < e a) ↔ _
  simp only [e.lt_iff_lt, btw]

private lemma e_mate {m : ℕ} {P : Fin n → Prop} (e : Fin m ≃o {x // P x}) (s : Inv _) (i : Fin m) :
    e ((move e.toEquiv.symm s).val i) = s.val (e i) := e.apply_symm_apply _

private lemma core_iff {m : ℕ} {P : Fin n → Prop} (e : Fin m ≃o {x // P x}) {s : Inv _} :
    (∀ a : {x // P x}, ∃ b : {x // P x}, btw a.val (s.val a).val b.val) ↔ Runs.NoLeaf (move
      e.toEquiv.symm s) := by
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := h (e a)
    use e.symm b
    apply (btw_order e).mp
    rwa [e_mate, e.apply_symm_apply]
  · intro h a
    obtain ⟨i, rfl⟩ := e.surjective a
    obtain ⟨b, hb⟩ := h i
    exact ⟨e b, by rw [← e_mate]; exact (btw_order e).mpr hb⟩

private lemma noncross_zero {s : PartialChordDiagram n} : (∀ i, ¬ crossed s i) ↔ s.genus = 0 := by
  refine ⟨Erasing.genus_zero_of_noncrossing s, ?_⟩
  rintro hz a ⟨b, hb, hb'⟩
  have hn := GenusZero.not_interleaved_of_genus_zero hz
  have inv (i : Fin n) : s.val (s.val i) = i := DFunLike.congr_fun s.2 i
  have h₁ : s.val b ≠ a := by
    rintro he
    have h₂ := congrArg s.val he
    rw [inv] at h₂
    unfold btw at hb
    omega
  have h₂ : s.val b ≠ s.val a := fun h => by have hh := s.val.injective h; unfold btw at hb; omega
  apply hn
  unfold btw at hb hb'
  rcases hb with h | h <;> rcases lt_or_gt_of_ne h₁ with h' | h' <;>
    rcases lt_or_gt_of_ne h₂ with h'' | h''
  all_goals first
    | omega
    | exact ⟨a, b, s.1 a, s.1 b, by omega, by omega, by omega, rfl, rfl⟩
    | exact ⟨s.1 b, a, b, s.1 a, by omega, by omega, by omega, inv _, rfl⟩
    | exact ⟨s.1 a, b, a, s.1 b, by omega, by omega, by omega, inv _, rfl⟩
    | exact ⟨s.1 b, s.1 a, b, a, by omega, by omega, by omega, inv _, inv _⟩

private lemma gap_iff {m : ℕ} {P : Fin n → Prop} (e : Fin m ≃o {x // P x}) {s : Inv _} :
    (∀ a b, btw a.val (s.val a).val b.val → btw a.val (s.val a).val (s.val b).val) ↔
      PartialChordDiagram.genus (move e.toEquiv.symm s : PartialChordDiagram m) = 0 := by
  rw [← noncross_zero]
  constructor
  · rintro h a ⟨b, hb, hb'⟩
    apply hb'; apply (btw_order e).mp; rw [e_mate, e_mate]; apply h
    rw [← e_mate e s a]; exact (btw_order e).mpr hb
  · intro h a b hb
    obtain ⟨i, rfl⟩ := e.surjective a
    obtain ⟨j, rfl⟩ := e.surjective b
    rw [← e_mate e s i] at hb ⊢
    rw [← e_mate e s j, btw_order]
    by_contra hbad
    exact h i ⟨j, (btw_order e).mp hb, hbad⟩

/-- The core has no unpaired vertex and no short arc (one joining consecutive core positions), and
every numbered gap has genus zero. -/
def Admissible (c : Composition (n + 1)) (D : Fields c) := Runs.NoLeaf D.1 ∧ ∀ j, (D.2 j).genus = 0

/-- Reduced pieces are precisely a pruned core and genus-zero gaps. -/
lemma reduced_iff {c : Composition (n + 1)} {F : Pieces (cuts n c)} :
    Reduced F ↔ Admissible c (fieldsEquiv c F) := by
  refine and_congr (core_iff (coreIso c) (s := F none)) ⟨?_, ?_⟩
  · intro h j; exact (gap_iff (gapIso c j)).mp (h j.val)
  · intro h p a
    by_cases hp : p < c.length
    · exact (gap_iff (gapIso c ⟨p, hp⟩)).mpr (h ⟨p, hp⟩) a
    · exact (absent c hp a).elim

/-- At a specified gap layout pruning is equivalent to an ordinary numbered core diagram
and independently numbered genus-zero gap diagrams. -/
def splitAt (c : Composition (n + 1)) : {s : PartialChordDiagram n // coreSet s = cuts n c} ≃
    {D : Fields c // Admissible c D} :=
  (pruneEquiv (cuts n c)).trans ((fieldsEquiv c).subtypeEquiv (fun _ => reduced_iff))

/-- The full inverse pair, recovering the variable layout as well as the core and every gap. -/
def splitEquiv (n : ℕ) : PartialChordDiagram n ≃ Σ c : Composition (n + 1),
    {D : Fields c // Admissible c D} :=
  let key (s : PartialChordDiagram n) := (cuts n).symm (coreSet s)
  let E : PartialChordDiagram n ≃ Σ c, {s : PartialChordDiagram n // coreSet s = cuts n c} := {
    toFun := fun s => ⟨key s, ⟨s, ((cuts n).apply_symm_apply _).symm⟩⟩
    invFun := fun x => x.2.val
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨c, ⟨s, h⟩⟩; have he : key s = c := by simp [key, h]
                    exact Sigma.ext he (by cases he; rfl) }
  E.trans (Equiv.sigmaCongrRight (splitAt (n := n)))

/-- The physical assembly determined by the whole set of local numbered diagrams. -/
def assembled (c : Composition (n + 1)) (D : {D : Fields c // Admissible c D}) := ((splitAt c).symm
    D).val

/-- Assembly pairs retained vertices according to the numbered core. -/
lemma assembled_core (c : Composition (n + 1)) (D : {D : Fields c // Admissible c D}) (i
    : Fin (c.length - 1)) :
    (assembled c D).val (coreEmb c i) = coreEmb c (D.val.1.val i) := by
  let F := (((fieldsEquiv c).subtypeEquiv (fun _ => reduced_iff)).symm D)
  have hh := assemble_apply F (coreIso c i)
  change (assembled c D).val (coreEmb c i) = ((coreIso c) (D.val.1.val ((coreIso c).symm ((coreIso
    c) i)))).val at hh
  rw [OrderIso.symm_apply_apply] at hh
  exact hh

/-- Assembly pairs gap vertices according to their local diagram. -/
lemma assembled_gap (c : Composition (n + 1)) (D : {D : Fields c // Admissible c D}) (j
    : Fin c.length) (i : Fin (c.blocksFun j - 1)) :
    (assembled c D).val (gapEmb c j i) = gapEmb c j ((D.val.2 j).val i) := by
  let F := (((fieldsEquiv c).subtypeEquiv (fun _ => reduced_iff)).symm D)
  have hh := assemble_apply F (gapIso c j i)
  change (assembled c D).val (gapEmb c j i) = (((fill c D.val (some j.val)).val ((gapIso c j)
    i)).val) at hh
  simp only [fill, j.isLt, dite_true] at hh
  change _ = ((gapIso c j) ((D.val.2 j).val ((gapIso c j).symm ((gapIso c j) i)))).val at hh
  rw [OrderIso.symm_apply_apply] at hh
  exact hh

/-- Inserting the secondary gaps does not change the core genus. -/
lemma assembled_genus (c : Composition (n + 1)) (D : {D : Fields c // Admissible c D}) :
    (assembled c D).genus = D.val.1.genus := by
  let s := assembled c D
  let K := coreSet s
  have hK : K = cuts n c := ((splitAt c).symm D).property
  have hi (i) : coreEmb c i ∈ K := hK ▸ mem_iff_core.mpr ⟨i, rfl⟩
  let hs : ∀ i, i ∈ K ↔ s.1 i ∈ K := fun i => by simp [K, keep_partner]
  have hm : s.genus = (Erasing.mask s K hs).genus := Erasing.genus_mask_core _
  refine hm.trans (GenusZero.genus_eq_of_orderEmbedding (coreEmb c) _ _ ?_ ?_)
  · intro i
    change (if coreEmb c i ∈ K then s.val (coreEmb c i) else _) = _
    rw [ite_eq_left (hi i)]; exact assembled_core ..
  · intro j hj
    have hn : j ∉ K := by rw [hK, mem_iff_core]; exact hj
    exact ite_eq_right hn

end
end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Split

/-! ### Layouts with unspecified total backbone size -/

open MetaMathlibExt Finset
namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Pack
noncomputable section

/-- An ungraded secondary diagram, including its length. -/
abbrev Secondary := Σ n, {s : PartialChordDiagram n // s.genus = 0}
/-- A core on its own backbone with no leaf and no unpaired vertex. -/
abbrev Core (k : ℕ) := {s : PartialChordDiagram k // Runs.NoLeaf s}
/-- The sizes of the `k+1` intervals, including the exterior one. -/
abbrev Lengths := Σ k, Fin (k + 1) → ℕ
/-- A physical frame before the secondary pieces have been inserted. -/
abbrev FrameIndex := Σ n, Composition (n + 1)

private lemma length_pos (f : FrameIndex) : 0 < f.2.length := f.2.length_pos_iff.mpr (by omega)
/-- Restoring the terminal block recovers the number of physical intervals. -/
lemma flen (f : FrameIndex) : f.2.length - 1 + 1 = f.2.length := by have h := length_pos f; omega

/-- Record the number of retained positions and the length of each gap. -/
def unpackFrame (f : FrameIndex) : Lengths :=
  ⟨f.2.length - 1, fun i => f.2.blocksFun (Fin.cast (flen f) i) - 1⟩

/-- Recover the layout by adjoining one endpoint or end marker to every gap. -/
def packFrame (w : Lengths) : FrameIndex :=
  ⟨w.1 + ∑ j, w.2 j, ⟨List.ofFn (fun j => w.2 j + 1), by simp,
    by rw [List.sum_ofFn, sum_add_distrib]; simp only [sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]; omega⟩⟩

private lemma packFrame_len (w : Lengths) : (packFrame w).2.length = w.1 + 1 := List.length_ofFn
private lemma packFrame_size (w : Lengths) (i : Fin (packFrame w).2.length) :
    (packFrame w).2.blocksFun i = w.2 (Fin.cast (packFrame_len w) i) + 1 :=
  List.get_ofFn (fun j => w.2 j + 1) i

private lemma frameIndex_ext {a b : FrameIndex} (h : a.2.blocks = b.2.blocks) : a = b := by
  rcases a with ⟨n, c⟩; rcases b with ⟨m, d⟩
  have hs := congrArg List.sum h
  change c.blocks.sum = d.blocks.sum at hs
  rw [c.blocks_sum, d.blocks_sum] at hs
  obtain rfl : n = m := by omega
  exact Sigma.ext rfl (heq_of_eq (Composition.ext h))

private lemma lengths_ext {u v : Lengths} (h : u.1 = v.1)
    (hf : ∀ i, u.2 i = v.2 (Fin.cast (by omega) i)) : u = v := by
  rcases u with ⟨k, u⟩; rcases v with ⟨j, v⟩
  change k = j at h; subst j
  exact Sigma.ext rfl (heq_of_eq (funext hf))

/-- The frame is recovered uniquely from the lengths of its gaps, allowing zero-length gaps. -/
def frameSizes : FrameIndex ≃ Lengths where
  toFun := unpackFrame
  invFun := packFrame
  left_inv f := by
    apply frameIndex_ext
    let w := unpackFrame f
    change (packFrame w).2.blocks = f.2.blocks
    rw [← Composition.ofFn_blocksFun, ← f.2.ofFn_blocksFun]
    have he : (packFrame w).2.length = f.2.length := (packFrame_len w).trans (flen f)
    apply List.ext_getElem (by simpa only [List.length_ofFn] using he)
    intro i h₁ h₂
    simp only [List.getElem_ofFn, packFrame_size]
    change f.2.blocksFun _ - 1 + 1 = f.2.blocksFun _
    exact Nat.sub_add_cancel (f.2.one_le_blocksFun _)
  right_inv w := by
    have hlen : (packFrame w).2.length - 1 = w.1 := by rw [packFrame_len]; omega
    apply lengths_ext hlen
    intro i
    change (packFrame w).2.blocksFun _ - 1 = _
    rw [packFrame_size, Nat.add_sub_cancel]
    rfl

/-- Index the secondary diagrams by the retained positions plus the exterior slot. -/
def numberedFields (f : FrameIndex) : {D : Split.Fields f.2 // Split.Admissible f.2 D} ≃
    (Core (unpackFrame f).1 × (∀ j : Fin ((unpackFrame f).1 + 1),
      {d : PartialChordDiagram ((unpackFrame f).2 j) // d.genus = 0})) where
  toFun x := (⟨x.1.1, x.2.1⟩, fun j => ⟨x.1.2 (Fin.cast (flen f) j), x.2.2 _⟩)
  invFun x := ⟨(x.1.1, fun j => (x.2 (Fin.cast (flen f).symm j)).1), x.1.2, fun j =>
    (x.2 (Fin.cast (flen f).symm j)).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Numbered cores and independent secondary intervals, with no redundant layout indices. -/
abbrev Gapped := Σ k, Core k × (Fin (k + 1) → Secondary)

/-- The locally numbered pieces for a prescribed tuple of gap sizes. -/
abbrev AtSizes (w : Lengths) := Core w.1 × ((j : Fin (w.1 + 1)) → {d : PartialChordDiagram (w.2 j)
    // d.genus = 0})

/-- Attach each gap length to its diagram instead of storing lengths separately. -/
def joinSizes : (Σ w : Lengths, AtSizes w) ≃ Gapped where
  toFun := fun ⟨w, core, ds⟩ => ⟨w.1, core, fun j => ⟨w.2 j, ds j⟩⟩
  invFun := fun ⟨k, c, gs⟩ => ⟨⟨k, fun j => (gs j).1⟩, c, fun j => (gs j).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Split and reassemble across all possible physical backbone sizes. The inverse recovers
the physical frame solely from the `k+1` secondary diagrams' lengths. -/
def gapEquiv : (Σ n, PartialChordDiagram n) ≃ Gapped :=
  (Equiv.sigmaCongrRight Split.splitEquiv).trans <|
  (Equiv.sigmaAssoc (fun n (c : Composition (n + 1)) => {D // Split.Admissible c D})).symm.trans <|
  (Equiv.sigmaCongrRight numberedFields).trans <|
  (Equiv.sigmaCongrLeft (β := AtSizes) frameSizes).trans joinSizes

end
end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Pack

/-! ### Ordering the secondary intervals around the expanded endpoints -/

open MetaMathlibExt Finset
namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Slots
variable {k n : ℕ}

/-- An arc is identified by its left endpoint. -/
abbrev Arc (s : PartialChordDiagram k) := {i : Fin k // i < s.1 i}

/-- Every vertex of a perfect pairing is uniquely a side of an arc. The false side is the left. -/
def endpoint (s : PartialChordDiagram k) (hf : ∀ i, s.val i ≠ i) : Arc s × Bool ≃ Fin k where
  toFun := fun ⟨a, b⟩ => if b then s.1 a.val else a.val
  invFun i := if h : i < s.1 i then (⟨i, h⟩, false) else
    (⟨s.1 i, by
      rw [show s.1 (s.1 i) = i from DFunLike.congr_fun s.2 i]
      exact lt_of_le_of_ne (not_lt.mp h) (hf i)⟩, true)
  left_inv := by
    rintro ⟨⟨i, hi⟩, b⟩
    have hh : s.1 (s.1 i) = i := DFunLike.congr_fun s.2 i
    cases b <;> simp [hi, hh, not_lt_of_gt hi]
  right_inv := by
    intro i
    by_cases h : i < s.1 i <;> simp [h, show s.1 (s.1 i) = i from DFunLike.congr_fun s.2 i]

/-- Place an interval slot on a block, reversing internal slots on the right. -/
def sidePos (d : ℕ) (hd : 0 < d) (right : Bool) : Option (Fin (d - 1)) ≃ Fin d :=
  let flip : Equiv.Perm (Fin (d - 1)) := if right then Fin.revPerm else Equiv.refl _
  ((Equiv.optionCongr flip).trans (finSuccEquiv _).symm).trans (finCongr (by omega))

/-- `none` is the trailing exterior interval. For each shape arc and side, its `none` slot is
the interval before the block and `some j` is the `j`th internal separator from outside to
inside. -/
abbrev Slot (c : Composition n) (s : PartialChordDiagram c.length) :=
  Option (Σ p : Arc s × Bool, Option (Fin (c.blocksFun p.1.val - 1)))

/-- Place every exterior and separating interval in exact backbone order. Internal gap order is
reversed on the right side. -/
def locate (c : Composition n) (s : PartialChordDiagram c.length) (hf : ∀ i, s.val i ≠ i)
    (hc : ∀ i, c.blocksFun i = c.blocksFun (s.1 i)) : Slot c s ≃ Fin (n + 1) :=
  let f := endpoint s hf
  let E (p : Arc s × Bool) : Option (Fin (c.blocksFun p.1.val - 1)) ≃ Fin (c.blocksFun (f p)) :=
    (sidePos _ (c.one_le_blocksFun p.1.val) p.2).trans (finCongr (by
      rcases p with ⟨a, b⟩; cases b
      · rfl
      · exact hc a.val))
  (Equiv.optionCongr ((Equiv.sigmaCongr f E).trans c.blocksFinEquiv)).trans finSuccEquivLast.symm

/-- Routing then un-routing all secondary intervals is the identity in both directions. -/
def route (G : Type) (c : Composition n) (s : PartialChordDiagram c.length) (hf : ∀ i, s.val i ≠ i)
    (hc : ∀ i, c.blocksFun i = c.blocksFun (s.1 i)) :
    (Fin (n + 1) → G) ≃ (Slot c s → G) := Equiv.arrowCongr (locate c s hf hc).symm (Equiv.refl G)

/-- Routing preserves any additive weight of the entire list of gaps, in particular both its
number of vertices and its number of arcs. -/
theorem sum_route {M : Type*} [AddCommMonoid M] (c : Composition n) (s : PartialChordDiagram
    c.length)
    (hf hc) (w : Fin (n + 1) → M) : ∑ j, w (locate c s hf hc j) = ∑ i, w i :=
  Equiv.sum_comp (locate c s hf hc) w

/-- The inner gap on the left precedes the next inner left endpoint. -/
lemma left_inner (c : Composition n) (s : PartialChordDiagram c.length) (hf hc) (a : Arc s) (i
    : Fin (c.blocksFun a.val - 1)) :
    locate c s hf hc (some ⟨(a, false), some i⟩) =
      (c.embedding a.val ⟨i.val + 1, by have h := i.isLt; omega⟩).castSucc := by
  unfold locate sidePos
  simp only [Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_some,
    finSuccEquivLast_symm_some]
  rfl

/-- The opposing inner gap precedes the outer of the two right endpoints. -/
lemma right_inner (c : Composition n) (s : PartialChordDiagram c.length) (hf hc) (a : Arc s) (i
    : Fin (c.blocksFun a.val - 1)) :
    locate c s hf hc (some ⟨(a, true), some i⟩) =
      (c.embedding (s.1 a.val) (Fin.cast (hc a.val) (⟨i, by have h := i.isLt; omega⟩
        : Fin (c.blocksFun a.val)).rev)).castSucc := by
  unfold locate sidePos
  simp only [Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_some,
    finSuccEquivLast_symm_some]
  apply Fin.ext
  change c.sizeUpTo (s.val a.val) + (i.rev.val + 1) = c.sizeUpTo (s.val a.val) + (c.blocksFun a.val
    - (i.val + 1))
  rw [Fin.val_rev]
  have h := i.isLt
  omega

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Slots

/-! ### Ungraded shapes with a pair of exterior slots and an ordered separator word per arc -/

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Raw
open MetaMathlibExt Finset Recovery Stretch Slots Pack
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures
noncomputable section
variable {k n : ℕ}

/-- A contraction-normal pairing: no fixed vertex, no short arc, and no remaining stack. -/
abbrev Seed (m : ℕ) := {s : PartialChordDiagram m // (∀ i, s.1 i ≠ i) ∧ NoBackstep s}

/-- Without reversed adjacent partners there is no short arc. -/
lemma minArc_two {s : PartialChordDiagram k} (h : NoBackstep s) : HasMinArcLength 2 s := by
  intro a ha
  by_contra hbad
  have he : (a : ℕ) + 1 = s.1 a := by omega
  apply h a (s.1 a) he
  rw [show s.1 (s.1 a) = a from DFunLike.congr_fun s.2 a]; exact he

private lemma nonfixed_inflate {c : Composition n} {s : PartialChordDiagram c.length} {hc} (hf :
    ∀ i, s.val i ≠ i)
    (x : Fin n) : (inflate c s hc).val x ≠ x := by
  intro h
  apply hf (c.index x)
  exact ((c.index_embedding ..).symm : s.val (c.index x) = c.index ((inflate c s hc).val x))
    |>.trans (congrArg c.index h)

/-- An expansion has no leaves exactly when its reduced block pairing has no fixed vertex. -/
lemma leaf_inflate_iff {b : BlockData n} : Runs.NoLeaf (inflate b.c b.base b.compat) ↔
    ∀ i, b.base.val i ≠ i := by
  constructor
  · intro h
    let z := inflate b.c b.base b.compat
    obtain ⟨he, hb⟩ := collapse_inflate b.c b.base b.compat b.reduced
    have H {j m : ℕ} (hsize : j = m) (s : PartialChordDiagram j) (t : PartialChordDiagram m)
        (hh : (hsize ▸ s : PartialChordDiagram m) = t) (hfix : ∀ i, s.val i ≠ i) : ∀ i,
          t.val i ≠ i := by
      subst m; subst t; exact hfix
    exact H he (Runs.collapse z) _ hb (Runs.collapse_no_fixed h)
  · intro hf i
    let z := inflate b.c b.base b.compat
    have hn := nonfixed_inflate (hc := b.compat) hf i
    have hmin := minArc_inflate (lam := 2) (r := 1) b.c b.base b.compat hf (minArc_two b.reduced)
      b.c.one_le_blocksFun (by decide)
    have hinv : z.val (z.val i) = i := DFunLike.congr_fun z.2 i
    change ∃ j, i < j ∧ j < z.val i ∨ z.val i < j ∧ j < i
    change HasMinArcLength 2 z at hmin
    change z.val i ≠ i at hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hh := hmin (z.val i) (by rw [hinv]; exact h)
      change 2 ≤ (z.1 (z.1 i) : ℕ) - z.1 i at hh
      rw [hinv] at hh
      exact ⟨⟨(z.val i : ℕ) + 1, by have hi := i.isLt; omega⟩, Or.inr ⟨Nat.lt_succ_self _,
        by change (z.val i : ℕ) + 1 < i; omega⟩⟩
    · have hh := hmin i h
      change 2 ≤ (z.val i : ℕ) - i at hh
      exact ⟨⟨i + 1, by have hi := (z.val i).isLt; omega⟩,
        Or.inl ⟨Nat.lt_succ_self _, by change (i : ℕ) + 1 < z.val i; omega⟩⟩

/-- A pruned core is a sequence of paired equal-width blocks over a perfect reduced pairing. -/
def coreBlock (k : ℕ) : Core k ≃ {b : BlockData k // ∀ i, b.base.1 i ≠ i} :=
  ((blockEquiv k).symm.subtypeEquiv (fun b => (leaf_inflate_iff (b := b)).symm)).symm

/-- Exterior interval and, for every arc, the two exterior slots together with its pairs of
internal gaps; the numbers of internal pairs are the endpoint-block excess lengths. -/
abbrev SlotsFor (G : Type) {k : ℕ} (w : Fin k → ℕ) (s : PartialChordDiagram k) :=
  G × ((a : Arc s) → (G × G) × (Fin (w a.val) → G × G))

/-- Separate the exterior gap and group the remaining slots by shape arc. -/
def uncurrySlots (G : Type) (c : Composition n) (s : PartialChordDiagram c.length) :
    (Slot c s → G) ≃ SlotsFor G (fun i => c.blocksFun i - 1) s where
  toFun f := (f none, fun a => ((f (some ⟨(a, false), none⟩), f (some ⟨(a, true), none⟩)),
    fun i => (f (some ⟨(a, false), some i⟩), f (some ⟨(a, true), some i⟩))))
  invFun d p := match p with
    | none => d.1
    | some ⟨(a, false), none⟩ => (d.2 a).1.1
    | some ⟨(a, true), none⟩ => (d.2 a).1.2
    | some ⟨(a, false), some i⟩ => ((d.2 a).2 i).1
    | some ⟨(a, true), some i⟩ => ((d.2 a).2 i).2
  left_inv f := by
    funext p
    rcases p with _|⟨⟨a, b⟩, o⟩
    · rfl
    · cases b <;> cases o <;> rfl
  right_inv _ := rfl

/-- A finite tuple of excess block lengths, with its arity. -/
abbrev Vec := Σ k, Fin k → ℕ
/-- A composition together with its total length. -/
abbrev CI := Σ k, Composition k

/-- Remove the mandatory vertex from each block length. -/
def excess (i : CI) : Vec := ⟨i.2.length, fun j => i.2.blocksFun j - 1⟩
/-- Restore one vertex per block and form the corresponding composition. -/
def fromExcess (v : Vec) : CI := ⟨∑ j, (v.2 j + 1), ⟨List.ofFn (fun j => v.2 j + 1), by simp,
    List.sum_ofFn ..⟩⟩
private lemma fromLen (v : Vec) : (fromExcess v).2.length = v.1 := List.length_ofFn
private lemma fromSize (v : Vec) (j : Fin (fromExcess v).2.length) :
    (fromExcess v).2.blocksFun j = v.2 (Fin.cast (fromLen v) j) + 1 := List.get_ofFn ..

/-- Compositions of variable total size correspond to tuples of excess lengths. -/
def widthsEquiv : CI ≃ Vec where
  toFun := excess
  invFun := fromExcess
  left_inv i := by
    apply Composition.sigma_eq_iff_blocks_eq.mpr
    let v := excess i
    change (fromExcess v).2.blocks = i.2.blocks
    rw [← Composition.ofFn_blocksFun, ← i.2.ofFn_blocksFun]
    have hl : (fromExcess v).2.length = i.2.length := fromLen v
    apply List.ext_getElem (by simpa only [List.length_ofFn] using hl)
    intro j h₁ h₂
    simp only [List.getElem_ofFn, fromSize]
    exact Nat.sub_add_cancel (i.2.one_le_blocksFun _)
  right_inv v := by
    have hl := fromLen v
    apply Fin.sigma_eq_of_eq_comp_cast hl
    funext i
    change (fromExcess v).2.blocksFun i - 1 = _
    exact (congrArg (· - 1) (fromSize v i)).trans (Nat.add_sub_cancel ..)

/-- The two endpoint blocks of each arc have equal excess length. -/
def Bal {m : ℕ} (w : Fin m → ℕ) (s : PartialChordDiagram m) := ∀ i, w i = w (s.val i)
/-- The shape, compatible lengths and gap data on a specified length tuple. -/
abbrev AtVec (G : Type) (v : Vec) := Σ b : {s : Seed v.1 // Bal v.2 s.val}, SlotsFor G v.2 b.val.val

/-- Equal excess lengths imply equal full lengths for nonempty blocks. -/
lemma unshift (c : Composition n) (s : PartialChordDiagram c.length)
    (h : Bal (fun i => c.blocksFun i - 1) s) (i) : c.blocksFun i = c.blocksFun (s.1 i) := by
  have h₁ := c.one_le_blocksFun i
  have h₂ := c.one_le_blocksFun (s.1 i)
  have hh := h i
  change c.blocksFun i - 1 = c.blocksFun (s.1 i) - 1 at hh
  omega

/-- Separate the physical composition from its labeled slots and block pairing. -/
def separate (G : Type) (k : ℕ) : ({b : BlockData k // ∀ i, b.base.1 i ≠ i} × (Fin (k + 1) → G)) ≃
    Σ c : Composition k, {s : Seed c.length // Bal (fun i => c.blocksFun i - 1) s.val} × (Fin (k +
      1) → G) where
  toFun := fun ⟨⟨b, h⟩, g⟩ => ⟨b.c, ⟨⟨b.base, h, b.reduced⟩, fun i => congrArg (·-1) (b.compat i)⟩,
    g⟩
  invFun := fun ⟨c, ⟨⟨s, hf, hn⟩, hb⟩, g⟩ => ⟨⟨⟨c, s, unshift c s hb, hn⟩, hf⟩, g⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reorder physical gaps into exterior, per-endpoint and internal slots. -/
def layoutSlots (G : Type) (c : Composition n) (s : Seed c.length) (hc : Bal (fun i =>
    c.blocksFun i - 1) s.val) :
    (Fin (n + 1) → G) ≃ SlotsFor G (fun i => c.blocksFun i - 1) s.val :=
  (route G c s.val s.2.1 (unshift c s.val hc)).trans (uncurrySlots G c s.val)

/-- Group all gap data on the arcs of the chosen reduced pairing. -/
def applySlots (G : Type) (c : Composition n) :
    ({s : Seed c.length // Bal (fun i => c.blocksFun i - 1) s.val} × (Fin (n + 1) → G)) ≃
      AtVec G (excess ⟨n, c⟩) where
  toFun := fun ⟨s, g⟩ => ⟨s, layoutSlots G c s.val s.property g⟩
  invFun := fun ⟨s, g⟩ => (s, (layoutSlots G c s.val s.property).symm g)
  left_inv := fun ⟨s, g⟩ => Prod.ext rfl ((layoutSlots G c s.val s.property).symm_apply_apply g)
  right_inv := fun ⟨s, g⟩ => congrArg (Sigma.mk s) ((layoutSlots G c s.val
    s.property).apply_symm_apply g)

/-- A reduced block pairing with no unpaired block. -/
abbrev SignedBlock (n : ℕ) := {b : BlockData n // ∀ i, b.base.val i ≠ i}
/-- A variable-size expanded core with one gap at every interval. -/
abbrev BlockGaps (G : Type) := Σ k, SignedBlock k × (Fin (k + 1) → G)

/-- Replace a block composition by its vector of excess lengths. -/
def blockVec (G : Type) : BlockGaps G ≃ Σ v : Vec, AtVec G v :=
  (Equiv.sigmaCongrRight (fun k => (separate G k).trans (Equiv.sigmaCongrRight (applySlots
    G)))).trans <|
    (Equiv.sigmaAssoc (fun k (c : Composition k) => AtVec G (excess ⟨k, c⟩))).symm.trans
    (Equiv.sigmaCongrLeft (β := AtVec G) widthsEquiv)

/-- The left endpoint of the arc incident to the specified vertex. -/
def owner (s : Seed k) (i : Fin k) : Arc s.val := ((endpoint s.val s.2.1).symm i).1
/-- At a left endpoint the incident arc is the one beginning there. -/
lemma owner_left (s : Seed k) (a : Arc s.val) : owner s a.val = a :=
  congrArg Prod.fst ((endpoint s.val s.2.1).symm_apply_apply (a, false))
private lemma owner_right (s : Seed k) (a : Arc s.val) : owner s (s.val.1 a.val) = a :=
  congrArg Prod.fst ((endpoint s.val s.2.1).symm_apply_apply (a, true))
/-- The two endpoints have the same owner arc. -/
lemma owner_partner (s : Seed k) (i : Fin k) : owner s (s.val.1 i) = owner s i := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (endpoint s.val s.2.1).surjective i
  cases b
  · change owner s (s.val.1 a.val) = owner s a.val
    rw [owner_left, owner_right]
  · change owner s (s.val.1 (s.val.1 a.val)) = owner s (s.val.1 a.val)
    rw [show s.val.1 (s.val.1 a.val) = a.val from DFunLike.congr_fun s.val.2 _, owner_left,
      owner_right]

/-- Store one width per shape arc instead of one per endpoint. -/
def oneWidth (s : Seed k) : {w : Fin k → ℕ // Bal w s.val} ≃ (Arc s.val → ℕ) where
  toFun w a := w.val a.val
  invFun u := ⟨fun i => u (owner s i), fun i => congrArg u (owner_partner s i).symm⟩
  left_inv w := by
    apply Subtype.ext; funext i
    obtain ⟨⟨a, b⟩, rfl⟩ := (endpoint s.val s.2.1).surjective i
    cases b
    · change w.val (owner s a.val).val = w.val a.val; rw [owner_left]
    · change w.val (owner s (s.val.1 a.val)).val = w.val (s.val.1 a.val); rw [owner_right]; exact
        w.property _
  right_inv u := funext fun a => congrArg u (owner_left s a)

/-- The exterior gap and, per arc, its exterior pair and its internal gap pairs read from
outside to inside. -/
abbrev Words (G : Type) (s : Seed k) := G × ((a : Arc s.val) → (G × G) × List (G × G))
/-- Pairs of interval labels on arcs whose excess lengths are already known. -/
abbrev Bundled (G : Type) (s : Seed k) (u : Arc s.val → ℕ) := G × ((a : Arc s.val) →
    (G × G) × (Fin (u a) → G × G))

/-- Encode each vector of internal gap pairs together with its length as a list. -/
def lists (G : Type) (s : Seed k) : (Σ u : Arc s.val → ℕ, Bundled G s u) ≃ Words G s :=
  let reassoc : (Σ u : Arc s.val → ℕ, Bundled G s u) ≃ (G × ((a : Arc s.val) → (G × G) × (Σ m,
    Fin m → G × G))) := {
    toFun := fun ⟨u, z, t⟩ => (z, fun a => ((t a).1, ⟨u a, (t a).2⟩))
    invFun := fun ⟨z, t⟩ => ⟨fun a => (t a).2.1, z, fun a => ((t a).1, (t a).2.2)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  reassoc.trans (Equiv.prodCongr (Equiv.refl G) (Equiv.piCongrRight fun _ => Equiv.prodCongr
    (Equiv.refl _) List.equivSigmaTuple.symm))

/-- Group equal-width pairs under their shape label before encoding them as words. -/
def widthsFirst (G : Type) : (Σ v : Vec, AtVec G v) ≃
    Σ m, Σ s : Seed m, Σ w : {w : Fin m → ℕ // Bal w s.val}, SlotsFor G w.val s.val where
  toFun := fun ⟨⟨m, w⟩, ⟨s, h⟩, xs⟩ => ⟨m, s, ⟨w, h⟩, xs⟩
  invFun := fun ⟨m, s, ⟨w, h⟩, xs⟩ => ⟨⟨m, w⟩, ⟨s, h⟩, xs⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A shape pairing of variable size together with its gap words. -/
abbrev Total (G : Type) := Σ m, Σ s : Seed m, Words G s

/-- Forget the redundant length indices, retaining their content as actual words. -/
def planWords (G : Type) : BlockGaps G ≃ Total G :=
  (blockVec G).trans <| (widthsFirst G).trans <| Equiv.sigmaCongrRight fun _ =>
    Equiv.sigmaCongrRight fun s => (Equiv.sigmaCongrLeft (β := Bundled G s) (oneWidth s)).trans
      (lists G s)

/-- The unrestricted shape and gap-word bijection, with both inverse laws and varying sizes. -/
def rawEquiv : (Σ n, PartialChordDiagram n) ≃ Total Secondary :=
  gapEquiv.trans <| (Equiv.sigmaCongrRight fun k => Equiv.prodCongr (coreBlock k) (Equiv.refl
    _)).trans (planWords Secondary)

end
end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.Raw
