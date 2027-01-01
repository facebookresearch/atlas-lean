/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.Decorations
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic

/-!
# Labelling the positions of a decorated forest

The pairs of child-root positions belonging to different forks are disjoint. A bijective vertex
labelling splits uniquely into an increasing labelling and one flip bit per fork.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation

namespace NormalOrderedLabels

variable {I P V : Type*}

/-- Flip the specified child pairs on their pair indices. -/
def flip (flags : I → Bool) (t : I × Bool) : I × Bool :=
  (t.1, if flags t.1 then !t.2 else t.2)

/-- Applying the same flip bits twice is the identity. -/
theorem flip_invol (flags : I → Bool) : Function.Involutive (flip flags) := by
  rintro ⟨i,b⟩
  cases e : flags i <;> simp [flip,e]

/-- Extend the child flips to a permutation of all vertex positions. -/
noncomputable def toggle (slots : I × Bool ↪ P) (flags : I → Bool) : Equiv.Perm P := by
  classical
  exact (flip_invol flags).toPerm.extendDomain (Equiv.ofInjective slots slots.injective)

private theorem toggle_slot (slots : I × Bool ↪ P) (flags : I → Bool) (i : I) (b : Bool) :
    toggle slots flags (slots (i,b)) = slots (i, if flags i then !b else b) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image (flip_invol flags).toPerm
    (Equiv.ofInjective slots slots.injective) (i,b)

/-- Flipping the same child pairs twice restores the original position. -/
theorem toggle_twice (slots : I × Bool ↪ P) (flags : I → Bool) (p : P) :
    toggle slots flags (toggle slots flags p) = p := by
  exact (toggle slots flags).symm_apply_apply p

variable [LinearOrder V]

/-- The left child's label precedes the right child's label at every fork. -/
def Ordered (slots : I × Bool ↪ P) (lab : P ≃ V) : Prop :=
  ∀ i, lab (slots (i,false)) < lab (slots (i,true))

/-- Choose the flips which put all pairs in increasing label order. -/
def mask (slots : I × Bool ↪ P) (lab : P ≃ V) (i : I) : Bool :=
  decide (lab (slots (i,true)) < lab (slots (i,false)))

/-- Sort the prescribed child pairs of a vertex labelling. -/
noncomputable def sorted (slots : I × Bool ↪ P) (lab : P ≃ V) :=
  (toggle slots (mask slots lab)).trans lab

/-- Sorting by the inversion mask orders every designated child pair. -/
theorem ordered_sorted (slots : I × Bool ↪ P) (lab : P ≃ V) : Ordered slots (sorted
  slots lab) := by
  intro i
  have ne : lab (slots (i,false)) ≠ lab (slots (i,true)) := by
    intro eq
    simpa using slots.injective (lab.injective eq)
  by_cases lt : lab (slots (i,true)) < lab (slots (i,false))
  · simp [sorted,toggle_slot,mask,lt]
  · simpa [sorted,toggle_slot,mask,lt] using lt_of_le_of_ne (le_of_not_gt lt) ne

/-- The sorting mask recovers the flips originally applied to an ordered labelling. -/
theorem mask_toggle (slots : I × Bool ↪ P) (lab : P ≃ V) (ok : Ordered slots lab)
    (flags : I → Bool) : mask slots ((toggle slots flags).trans lab) = flags := by
  funext i
  have lt := ok i
  cases e : flags i <;> simp [mask,toggle_slot,e,lt,lt_asymm lt]

/-- An arbitrary bijective labelling splits uniquely into a canonical labelling and independent
flip bits on the specified pairs of positions. -/
noncomputable def orderEquiv (slots : I × Bool ↪ P) : (P ≃ V) ≃ {lab : P ≃ V // Ordered slots
  lab} × (I → Bool) where
  toFun lab := (⟨sorted slots lab,ordered_sorted slots lab⟩, mask slots lab)
  invFun p := (toggle slots p.2).trans p.1.1
  left_inv lab := by ext p; simp only [sorted,Equiv.trans_apply,toggle_twice]
  right_inv := by
    rintro ⟨⟨lab,ok⟩, flags⟩
    apply Prod.ext
    · apply Subtype.ext
      ext p
      simp only [sorted,mask_toggle slots lab ok, Equiv.trans_apply,toggle_twice]
    · exact mask_toggle slots lab ok flags

/-- If the shape has `n` positions, its canonical labellings use exactly `1/2^f` of the `n!`
permutations, where `f` is the number of disjoint fork pairs. -/
theorem ordered_card [Finite I] [Finite P] [Finite V] (slots : I × Bool ↪ P) (e : P ≃ V) :
    Nat.card {lab : P ≃ V // Ordered slots lab} * 2 ^ Nat.card I = (Nat.card P).factorial := by
  classical
  let fp := Fintype.ofFinite P
  let fv := Fintype.ofFinite V
  have h := Nat.card_congr (orderEquiv (V := V) slots)
  rw [Nat.card_prod,Nat.card_fun,
    show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; decide] at h
  rw [← h, Nat.card_eq_fintype_card, Fintype.card_equiv e, Nat.card_eq_fintype_card]

end NormalOrderedLabels

namespace NormalTreeLabels
open NormalPruning NormalDrawing NormalCoreCensus
variable {V M : Type*}

/-- Vertex positions, independently of the choice of vertex labels. -/
abbrev Pos : Tree Unit M → Type
  | .leaf _ => Unit
  | .mark _ _ t => Unit ⊕ Pos t
  | .fork _ l r => Unit ⊕ (Pos l ⊕ Pos r)

/-- Only the vertices with two ordinary children. -/
abbrev Fork : Tree Unit M → Type
  | .leaf _ => Empty
  | .mark _ _ t => Fork t
  | .fork _ l r => Unit ⊕ (Fork l ⊕ Fork r)

/-- Number of all vertex positions. -/
def size : Tree V M → ℕ
  | .leaf _ => 1
  | .mark _ _ t => 1 + size t
  | .fork _ l r => 1 + (size l + size r)

/-- Number of ordinary binary vertices, including ones which pruning removes. -/
def forks : Tree V M → ℕ
  | .leaf _ => 0
  | .mark _ _ t => forks t
  | .fork _ l r => 1 + (forks l + forks r)

/-- Root vertex position. -/
def head : (t : Tree Unit M) → Pos t
  | .leaf _ => ()
  | .mark _ _ _ | .fork _ _ _ => .inl ()

/-- The positions form a finite type. -/
@[instance_reducible] def posFintype : (t : Tree Unit M) → Fintype (Pos t)
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .mark _ _ t => by let f := posFintype t; exact inferInstanceAs (Fintype (Unit ⊕ Pos t))
  | .fork _ l r => by
    let fl := posFintype l
    let fr := posFintype r
    exact inferInstanceAs (Fintype (Unit ⊕ (Pos l ⊕ Pos r)))

/-- Finite enumeration of the forks whose child-root labels have to be ordered. -/
@[instance_reducible] def forkFintype : (t : Tree Unit M) → Fintype (Fork t)
  | .leaf _ => inferInstanceAs (Fintype Empty)
  | .mark _ _ t => forkFintype t
  | .fork _ l r => by
    let fl := forkFintype l
    let fr := forkFintype r
    exact inferInstanceAs (Fintype (Unit ⊕ (Fork l ⊕ Fork r)))

/-- Cardinalities of the two position types. -/
theorem position_cards (t : Tree Unit M) :
    @Fintype.card (Pos t) (posFintype t) = size t ∧
    @Fintype.card (Fork t) (forkFintype t) = forks t := by
  induction t with
  | leaf => exact ⟨Fintype.card_unit,Fintype.card_empty⟩
  | mark v i t ih =>
    let pt := posFintype t
    change Fintype.card (Unit ⊕ Pos t) = 1+size t ∧ _
    exact ⟨by rw [Fintype.card_sum,Fintype.card_unit,ih.1],ih.2⟩
  | fork v l r hl hr =>
    let pl := posFintype l
    let pr := posFintype r
    let fl := forkFintype l
    let fr := forkFintype r
    change Fintype.card (Unit ⊕ (Pos l ⊕ Pos r)) = _ ∧ Fintype.card (Unit ⊕ (Fork l ⊕ Fork r)) = _
    simp only [Fintype.card_sum,Fintype.card_unit,hl.1,hr.1,hl.2,hr.2,size,forks,and_self]

/-- The left or right child-root position of a binary fork. -/
def child : (t : Tree Unit M) → Fork t → Bool → Pos t
  | .leaf _, h, _ => h.elim
  | .mark _ _ t, h, b => .inr (child t h b)
  | .fork _ l _, .inl _, false => .inr (.inl (head l))
  | .fork _ _ r, .inl _, true => .inr (.inr (head r))
  | .fork _ l _, .inr (.inl h), b => .inr (.inl (child l h b))
  | .fork _ _ r, .inr (.inr h), b => .inr (.inr (child r h b))

private theorem child_ne_head (t : Tree Unit M) (i : Fork t) (b : Bool) : child t i b ≠ head t := by
  cases t with
  | leaf => exact i.elim
  | mark => exact Sum.inr_ne_inl
  | fork => rcases i with _ | (i | i) <;> cases b <;> exact Sum.inr_ne_inl

/-- A child-root position identifies its fork and side uniquely. -/
theorem child_inj (t : Tree Unit M) {a c : Fork t} {b d : Bool}
    (e : child t a b = child t c d) : a = c ∧ b = d := by
  induction t with
  | leaf => exact a.elim
  | mark v m t ih => exact ih (Sum.inr.inj e)
  | fork v l r hl hr =>
    rcases a with ⟨⟩ | (a | a) <;> rcases c with ⟨⟩ | (c | c) <;> cases b <;> cases d <;>
      simp only [child] at e <;> grind [child_ne_head]

/-- Fill each position of a plane shape, keeping marks untouched. -/
def fill : (t : Tree Unit M) → (Pos t → V) → Tree V M
  | .leaf _,f => .leaf (f ())
  | .mark _ i t,f => .mark (f (.inl ())) i (fill t (fun p => f (.inr p)))
  | .fork _ l r,f => .fork (f (.inl ())) (fill l (fun p => f (.inr (.inl p))))
      (fill r (fun p => f (.inr (.inr p))))

/-- Unpack a labelled tree into its shape and function on distinct vertex positions. -/
def strip : Tree V M → Σ t : Tree Unit M, Pos t → V
  | .leaf v => ⟨.leaf (),fun _ => v⟩
  | .mark v i t => match strip t with
    | ⟨s,f⟩ => ⟨.mark () i s,Sum.elim (fun _ => v) f⟩
  | .fork v l r => match strip l,strip r with
    | ⟨s,f⟩,⟨t,g⟩ => ⟨.fork () s t,Sum.elim (fun _ => v) (Sum.elim f g)⟩

/-- Stripping a fully labelled shape recovers its shape and assignment. -/
theorem strip_fill (t : Tree Unit M) (f : Pos t → V) : strip (fill t f) = ⟨t,f⟩ := by
  induction t with
  | leaf v => cases v; rfl
  | mark v i t ih =>
    cases v
    rw [fill,strip,ih (fun p => f (.inr p))]
    apply congrArg (Sigma.mk (β := fun s : Tree Unit M => Pos s → V) (Tree.mark () i t))
    funext p; rcases p with ⟨⟩ | p <;> rfl
  | fork v l r hl hr =>
    cases v
    rw [fill,strip,hl (fun p => f (.inr (.inl p))),hr (fun p => f (.inr (.inr p)))]
    apply congrArg (Sigma.mk (β := fun s : Tree Unit M => Pos s → V) (Tree.fork () l r))
    funext p; rcases p with ⟨⟩ | (p | p) <;> rfl

/-- Filling the positions of a stripped tree recovers all labels. -/
theorem fill_strip (t : Tree V M) : fill (strip t).1 (strip t).2 = t := by
  induction t with
  | leaf => rfl
  | mark v m t ih =>
    rw [strip]; generalize strip t = d at ih ⊢; rcases d with ⟨s,f⟩
    exact congrArg (Tree.mark v m) ih
  | fork v l r hl hr =>
    rw [strip]; generalize strip l = d at hl ⊢; generalize strip r = e at hr ⊢
    rcases d with ⟨l',f⟩; rcases e with ⟨r',g⟩
    exact congrArg₂ (Tree.fork v) hl hr

/-- Forgetting and reinstating all vertex labels are inverse on actual component trees. -/
def labelEquiv : Tree V M ≃ Σ t : Tree Unit M, Pos t → V where
  toFun := strip
  invFun t := fill t.1 t.2
  left_inv := fill_strip
  right_inv := fun ⟨t,f⟩ => strip_fill t f

/-- The paired child positions really are pairwise disjoint in a plane shape. -/
def childSlots (t : Tree Unit M) : Fork t × Bool ↪ Pos t :=
  ⟨fun (i,b) => child t i b, fun ⟨_,_⟩ ⟨_,_⟩ e => Prod.ext (child_inj _ e).1 (child_inj _ e).2⟩

/-- Preorder traversal of shape positions. -/
def walk : (t : Tree Unit M) → List (Pos t)
  | .leaf _ => [()]
  | .mark _ _ t => .inl () :: (walk t).map Sum.inr
  | .fork _ l r => .inl () :: (((walk l).map Sum.inl ++ (walk r).map Sum.inr).map Sum.inr)

private theorem walk_mem (t : Tree Unit M) (p : Pos t) : p ∈ walk t := by
  induction t with
  | leaf => cases p; simp [walk]
  | mark _ _ t ih => rcases p with ⟨⟩ | p <;> simp [walk,ih]
  | fork _ l r hl hr => rcases p with ⟨⟩ | (p | p) <;> simp [walk,hl,hr]

private theorem walk_nodup (t : Tree Unit M) : (walk t).Nodup := by
  induction t with
  | leaf => simp [walk]
  | mark _ _ t ih =>
    exact List.nodup_cons.mpr ⟨by simp, ih.map Sum.inr_injective⟩
  | fork _ l r hl hr =>
    refine List.nodup_cons.mpr ⟨by simp, List.Nodup.map Sum.inr_injective (List.nodup_append.mpr
      ⟨hl.map Sum.inl_injective,hr.map Sum.inr_injective,?_⟩)⟩
    intro a ha b hb
    obtain ⟨u,-,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,-,rfl⟩ := List.mem_map.mp hb
    exact Sum.inl_ne_inr

private theorem vertices_fill (t : Tree Unit M) (f : Pos t → V) :
    vertices (fill t f) = (walk t).map f := by
  induction t with
  | leaf => rfl
  | mark _ _ _ ih => simp only [fill,walk,vertices,List.map_cons,List.map_map,ih]; rfl
  | fork _ l r hl hr => simp only [fill,walk,vertices,List.map_cons,List.map_append,
    List.map_map,hl,hr]; rfl

/-- The tree uses exactly the labels assigned to its positions. -/
theorem mem_fill {t : Tree Unit M} {f : Pos t → V} {v} :
    v ∈ vertices (fill t f) ↔ ∃ p, f p = v := by
  rw [vertices_fill, List.mem_map]
  simp [walk_mem]

/-- No repeated vertex labels is precisely injectivity on the positions. -/
theorem nodup_fill {t : Tree Unit M} {f : Pos t → V} :
    (vertices (fill t f)).Nodup ↔ Function.Injective f := by
  rw [vertices_fill]
  exact ⟨fun h _ _ eq => List.inj_on_of_nodup_map h (walk_mem ..) (walk_mem ..) eq,
    fun h => (walk_nodup _).map h⟩

private theorem root_fill (t : Tree Unit M) (f : Pos t → V) : root (fill t f) = f (head t) := by
  cases t <;> rfl

/-- Sorted binary-child records in a filled tree are the disjoint position-pair inequalities. -/
theorem sorted_iff [LinearOrder V] {t : Tree Unit M} {f : Pos t → V} :
    (∀ v a b, (v,View.fork a b) ∈ records (fill t f) → a < b) ↔
      ∀ i, f (child t i false) < f (child t i true) := by
  induction t with
  | leaf _ => simp [fill,records,Fork]
  | mark _ m t ih =>
    simpa [fill,records,child,Fork] using ih (f := fun p => f (.inr p))
  | fork _ l r hl hr =>
    let fl (p : Pos l) := f (.inr (.inl p))
    let fr (p : Pos r) := f (.inr (.inr p))
    constructor
    · intro h i
      rcases i with ⟨⟩ | (i | i)
      · have lt := h _ (root (fill l fl)) (root (fill r fr)) List.mem_cons_self
        rw [root_fill,root_fill] at lt
        exact lt
      · exact (hl (f := fl)).mp (fun v a b mem => h v a b (List.mem_cons_of_mem _
        (List.mem_append_left _ mem))) i
      · exact (hr (f := fr)).mp (fun v a b mem => h v a b (List.mem_cons_of_mem _
        (List.mem_append_right _ mem))) i
    · intro h v a b mem
      rcases List.mem_cons.mp mem with eq | elem
      · cases eq
        exact (root_fill l fl ▸ root_fill r fr ▸ h (.inl ()))
      · rcases List.mem_append.mp elem with left | right
        · exact (hl (f := fl)).mpr (fun i => h (.inr (.inl i))) v a b left
        · exact (hr (f := fr)).mpr (fun i => h (.inr (.inr i))) v a b right

end NormalTreeLabels

namespace NormalShape
open NormalPruning NormalDrawing NormalReassembly NormalExtraction NormalLayout
open NormalCoreCensus NormalForestCensus NormalDecorSeries NormalTreeLabels

variable {V M : Type*} {k : ℕ}

/-- Ordered, unlabelled component shapes, with the reticulation-parent names still present. -/
abbrev Shape (k : ℕ) := Slot k → Tree Unit (Mark k)

/-- The vertex positions of all components, augmented by the separate reticulation anchors. -/
abbrev Places (s : Shape k) := Fin k ⊕ Σ j, Pos (s j)

/-- The binary forks in the whole forest. -/
abbrev Bif (s : Shape k) := Σ j, Fork (s j)

/-- Place a vertex label at every position, including the separate reticulation anchors. -/
def labelled (s : Shape k) (F : Places s → V) : Payload V k :=
  (fun i => F (.inl i), fun j => pack (fill (s j) (fun p => F (.inr ⟨j,p⟩))))

/-- Unpacking a labelled shape yields its component with exactly the assigned labels. -/
theorem tree_labelled (s : Shape k) (F : Places s → V) (j) :
    tree (labelled s F) j = fill (s j) (fun p => F (.inr ⟨j,p⟩)) := unpack_pack _

/-- Jointly specifying shape and vertex labels is equivalent to specifying a payload. -/
def forestLabelEquiv : (Σ s : Shape k, Places s → V) ≃ Payload V k where
  toFun x := labelled x.1 x.2
  invFun p := ⟨fun j => (labelEquiv (tree p j)).1,
    Sum.elim p.1 (fun ⟨j,i⟩ => (labelEquiv (tree p j)).2 i)⟩
  right_inv p := by
    apply Prod.ext
    · rfl
    · funext j
      apply pruneEquiv.symm.injective
      change unpack (pack (fill _ _)) = tree p j
      rw [unpack_pack]
      exact labelEquiv.left_inv (tree p j)
  left_inv := by
    rintro ⟨s,f⟩
    let glued (ds : (j : Slot k) → Σ t : Tree Unit (Mark k),Pos t → V) : Σ t : Shape k,
      Places t → V :=
      ⟨fun j => (ds j).1, Sum.elim (fun i => f (.inl i)) (fun ⟨j,i⟩ => (ds j).2 i)⟩
    have step : (fun j => labelEquiv (tree (labelled s f) j)) =
        (fun j => ⟨s j, fun p => f (.inr ⟨j,p⟩)⟩) := by
      funext j
      rw [tree_labelled]
      exact (labelEquiv (V := V) (M := Mark k)).apply_symm_apply ⟨s j,fun p => f (.inr ⟨j,p⟩)⟩
    change glued (fun j => labelEquiv (tree (labelled s f) j)) = _
    rw [step]
    apply congrArg (Sigma.mk (β := fun t : Shape k => Places t → V) s)
    funext p; rcases p with i | ⟨j,i⟩ <;> rfl

/-- The left/right pairs in the complete forest occupy disjoint positions. -/
def slots (s : Shape k) : Bif s × Bool ↪ Places s where
  toFun := fun (⟨j,i⟩,b) => .inr ⟨j,child (s j) i b⟩
  inj' := by
    rintro ⟨⟨j,i⟩,b⟩ ⟨⟨l,q⟩,d⟩ eq
    obtain ⟨rfl,e⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj eq)
    have il : (i,b) = (q,d) := (childSlots _).injective (eq_of_heq e)
    cases il; rfl

/-- Read off just the core; all unmarked trees have the empty core. -/
def project : Packed V M → Option (Core M)
  | .inl _ => none
  | .inr ⟨c,_⟩ => some c

/-- The core family of an unlabelled shape. -/
def cores (s : Shape k) : Forest k := fun j => project (pack (s j))

private theorem sig_project (p : Packed V M) : sig (project p) = packedSignature p := by
  rcases p with _ | ⟨c,d⟩ <;> rfl

private theorem signature_fill (t : Tree Unit M) (F : Pos t → V) : (fill t F).signature =
  t.signature := by
  induction t with
  | leaf => rfl
  | mark v m t ih => rw [fill,Tree.signature,ih]; rfl
  | fork v l r hl hr => rw [fill,Tree.signature,hl,hr]; rfl

private theorem signature_same (s : Shape k) (F : Places s → V) (j : Slot k) :
    packedSignature ((labelled s F).2 j) = sig (cores s j) := by
  rw [←unpack_signature]
  change (tree (labelled s F) j).signature = _
  rw [tree_labelled,signature_fill,cores,sig_project,←unpack_signature,unpack_pack]

/-- Occurrence pairs `(mark, vertex label)` before any packing. -/
def pairs : Tree V M → List (M × V)
  | .leaf _ => []
  | .mark v m t => (m,v) :: pairs t
  | .fork _ l r => pairs l ++ pairs r

private theorem pair_record {v : V} {m : M} {t : Tree V M} :
    (m, v) ∈ pairs t ↔ ∃ w, (v, View.unary m w) ∈ records t := by
  induction t with
  | leaf => simp [pairs,records]
  | mark u i t ih =>
    simp only [pairs, records, List.mem_cons, Prod.mk.injEq, View.unary.injEq, ih]
    grind
  | fork u l r hl hr =>
    simp only [pairs, records, List.mem_cons, List.mem_append, Prod.mk.injEq, hl, hr]
    grind

private theorem pair_vertices (t : Tree V M) : ((pairs t).map Prod.snd).Sublist (vertices t) := by
  induction t with
  | leaf => exact List.nil_sublist _
  | mark v m t ih => exact ih.cons_cons _
  | fork v l r hl hr => rw [pairs,List.map_append]; exact (hl.append hr).cons _

/-- Packing does not lose, duplicate, or permute a mark in the preorder of retained marks. -/
theorem packed_names (p : Packed V M) : (pairs (unpack p)).map Prod.fst = componentNames
  (project p) := by
  have freeTree (a : Plain V) : pairs (a.expand : Tree V M) = [] := by
    induction a with
    | leaf => rfl
    | fork v l r hl hr => simp [Plain.expand,pairs,hl,hr]
  have chainPairs (s : List (Step V)) (t : Tree V M) : pairs (chain s t) = pairs t := by
    induction s with
    | nil => rfl
    | cons step s ih => rcases step with ⟨v,b,a⟩; cases b <;> simp [chain,pairs,ih,freeTree]
  rcases p with p | ⟨c,d⟩
  · simp [unpack,freeTree,project,componentNames]
  · change (pairs (inflate c d)).map Prod.fst = names c
    induction c with
    | tip i => rcases d with ⟨s,v,p⟩; simp [inflate,chainPairs,pairs,freeTree,names]
    | mark i c ih => rcases d with ⟨s,v,p⟩; simp [inflate,chainPairs,pairs,ih,names]
    | fork l r hl hr => rcases d with ⟨s,v,dl,dr⟩; simp [inflate,chainPairs,pairs,hl,hr,names]

private theorem names_fill (t : Tree Unit M) (F : Pos t → V) :
    (pairs (fill t F)).map Prod.fst = (pairs t).map Prod.fst := by
  induction t with
  | leaf => rfl
  | mark v i t ih => simp [fill,pairs,ih]
  | fork v l r hl hr => simp [fill,pairs,hl,hr]

private theorem shape_names (s : Shape k) (F : Places s → V) (j) :
    (pairs (tree (labelled s F) j)).map Prod.fst = componentNames (cores s j) := by
  rw [tree_labelled,names_fill,cores,←packed_names,unpack_pack]

private theorem mem_labelled {s : Shape k} {F : Places s → V} {j v} :
    v ∈ vertices (tree (labelled s F) j) ↔ ∃ x, F (.inr ⟨j,x⟩) = v := by
  rw [tree_labelled]; exact mem_fill

private theorem occ_pair {s : Shape k} (F : Places s → V) {j m} :
    (sig (cores s j)).occurs m ↔ ∃ v, (m, v) ∈ pairs (tree (labelled s F) j) := by
  rw [sig_occurs,←shape_names s F j,List.mem_map]; grind

private theorem pair_parent {p : Payload V k} {m v} : ParentAt p m v ↔ ∃ j, (m,
  v) ∈ pairs (tree p j) := by
  simp only [ParentAt,pair_record]

private theorem pair_mem_vertex {t : Tree V M} {m v} (h : (m, v) ∈ pairs t) : v ∈ vertices t :=
  (pair_vertices t).subset (List.mem_map.mpr ⟨_,h,rfl⟩)

private theorem sep_test {S : Slot k → Signature (Mark k)} :
    (∀ i s t, s ≠ t → ¬coreBetween S (i,s) (i,t)) ↔ ∀ m, ¬coreBetween S m (twin m) := by
  constructor
  · rintro h ⟨i,s⟩
    exact h i s (s+1) (by fin_cases s <;> decide)
  · intro h i s t ne
    have eq : twin (i,s) = (i,t) := by fin_cases s <;> fin_cases t <;> simp_all [twin]
    exact eq ▸ h (i,s)

/-- The actual label-layout predicate separates into bijectivity on vertex positions, the
independent ordering inequalities, and admissibility of the unlabelled marked core family. -/
theorem labelled_iff [LinearOrder V] {s : Shape k} {F : Places s → V} :
    (Layout (labelled s F) ∧ CoreDAG (labelled s F) ∧ Separated (labelled s F)) ↔
    Function.Bijective F ∧ (∀ i, F (slots s (i,false)) < F (slots s (i,true))) ∧
      NormalForestCensus.Admissible (cores s) := by
  let p := labelled s F
  have sorted (j) : (∀ v a b, (v,View.fork a b) ∈ records (tree p j) → a < b) ↔
      ∀ i, F (slots s (⟨j,i⟩,false)) < F (slots s (⟨j,i⟩,true)) := by
    rw [show tree p j = _ from tree_labelled s F j]; exact sorted_iff
  have nd (j) : (vertices (tree p j)).Nodup ↔ Function.Injective (fun x => F (.inr ⟨j,x⟩)) := by
    rw [show tree p j = _ from tree_labelled s F j]; exact nodup_fill
  simp only [CoreDAG,Separated,signature_same,sep_test,NormalForestCensus.Admissible]
  constructor
  · rintro ⟨h,dag,sep⟩
    refine ⟨⟨?_,?_⟩,fun ⟨j,i⟩ => (sorted j).mp (fun _ _ _ => h.ordered) i,?_,?_,dag,sep⟩
    · rintro (a | ⟨j,x⟩) (b | ⟨l,y⟩) eq
      · exact congrArg Sum.inl (h.anchors eq)
      · exact (h.nonanchor l a ((mem_labelled (s := s) (F := F)).mpr ⟨y,eq.symm⟩)).elim
      · exact (h.nonanchor j b ((mem_labelled (s := s) (F := F)).mpr ⟨x,eq⟩)).elim
      · have jl := h.disjoint ((mem_labelled (s := s) (F := F) (j := j)).mpr ⟨x,
        rfl⟩) ((mem_labelled (s := s) (F := F) (j := l)).mpr ⟨y,eq.symm⟩)
        subst l
        have xy := (nd j).mp (h.nodup j) eq
        subst y
        rfl
    · intro v
      rcases h.covers v with ⟨i,hi⟩ | ⟨j,mem⟩
      · exact ⟨.inl i,hi⟩
      · obtain ⟨x,hx⟩ := (mem_labelled (s := s) (F := F)).mp mem
        exact ⟨.inr ⟨j,x⟩,hx⟩
    · intro j
      rw [←shape_names s F j]
      have d := (pair_vertices _).nodup (h.nodup j)
      apply List.Nodup.map_on _ (d.of_map Prod.snd)
      rintro ⟨m,a⟩ ha ⟨m',b⟩ hb eq
      change m=m' at eq
      subst m'
      exact Prod.ext rfl ((h.marks m).unique (pair_parent.mpr ⟨j,ha⟩) (pair_parent.mpr ⟨j,hb⟩))
    · intro m
      obtain ⟨v,hv,unique⟩ := h.marks m
      obtain ⟨j,hj⟩ := pair_parent.mp hv
      refine ⟨j,(occ_pair (s := s) F).mpr ⟨v,hj⟩,?_⟩
      intro l hl
      obtain ⟨w,hw⟩ := (occ_pair (s := s) F).mp hl
      obtain rfl := unique w (pair_parent.mpr ⟨l,hw⟩)
      exact h.disjoint (pair_mem_vertex hw) (pair_mem_vertex hj)
  · rintro ⟨⟨inj,onto⟩,ord,marks,unique,dag,sep⟩
    refine ⟨⟨fun a b eq => Sum.inl.inj (inj eq),?_,?_,?_,?_,?_,?_⟩,dag,sep⟩
    · intro j
      exact (nd j).mpr fun a b eq => eq_of_heq ((Sigma.mk.inj_iff.mp (Sum.inr.inj (inj eq))).2)
    · intro j i mem
      obtain ⟨x,hx⟩ := (mem_labelled (s := s) (F := F)).mp mem
      exact Sum.inr_ne_inl (inj hx)
    · intro v j l mj ml
      obtain ⟨x,hx⟩ := (mem_labelled (s := s) (F := F)).mp mj
      obtain ⟨y,hy⟩ := (mem_labelled (s := s) (F := F)).mp ml
      exact (Sigma.mk.inj_iff.mp (Sum.inr.inj (inj (hx.trans hy.symm)))).1
    · intro v
      obtain ⟨i | ⟨j,x⟩,eq⟩ := onto v
      · exact Or.inl ⟨i,eq⟩
      · exact Or.inr ⟨j,(mem_labelled (s := s) (F := F)).mpr ⟨x,eq⟩⟩
    · intro m
      obtain ⟨j,hj,only⟩ := unique m
      obtain ⟨v,hv⟩ := (occ_pair (s := s) F).mp hj
      refine ⟨v,pair_parent.mpr ⟨j,hv⟩,?_⟩
      intro w hw
      obtain ⟨l,hl⟩ := pair_parent.mp hw
      have jl := only l ((occ_pair (s := s) F).mpr ⟨w,hl⟩)
      subst l
      have d := marks j
      rw [←shape_names s F j] at d
      exact congrArg Prod.snd (List.inj_on_of_nodup_map d hl hv rfl)
    · intro j v a b mem
      exact (sorted j).mpr (fun i => ord ⟨j,i⟩) v a b mem

end NormalShape

end Domains.Biology.Phylogenetics.FewReticulation
