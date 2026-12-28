/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.BoundaryColors

/-! # Inherited labels on the cyclic word of a region -/

namespace PlanarQueueNumber

open Set List SimpleGraph

/-- **Monochromatic boundary piece.** All vertices in a boundary piece inherit one common label. -/
@[expose] public def ConstantOnWord {V B : Type*} (f : V → B) (w : List V) : Prop := ∀ x ∈ w,
    ∀ y ∈ w, f x = f y

-- Taking or reversing a contiguous piece does not introduce a new label.
public theorem ConstantOnWord.sub {V B : Type*} {f : V → B} {u v : List V} (h : ConstantOnWord f v)
    (hs : u ⊆ v) : ConstantOnWord f u := fun x hx y hy => h x (hs hx) y (hs hy)

private theorem label_budget {V B : Type*} {f : V → B} (P : List (List V))
    (h : ∀ p ∈ P, p ≠ [] ∧ ConstantOnWord f p) : (f '' {x | x ∈ P.flatten}).encard ≤ P.length := by
  classical
  induction P with
  | nil => simp
  | cons a P ih =>
    obtain ⟨hn,hm⟩ := h a List.mem_cons_self
    let b := f (a.head hn)
    have sub : f '' {x | x ∈ (a::P).flatten} ⊆ {b} ∪ f '' {x | x ∈ P.flatten} := by
      rintro y ⟨x,hx,rfl⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl (hm x hx _ (List.head_mem _))
      · exact Or.inr ⟨_,hx,rfl⟩
    have bound := (Set.encard_mono sub).trans (Set.encard_union_le _ _)
    rw [Set.encard_singleton] at bound
    refine bound.trans ?_
    have tail := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simpa [add_comm] using add_le_add_right tail 1

/-- **Number of inherited labels.** A packing by at most $n$ monochromatic words uses at most $n$
boundary labels. -/
public theorem packed_label_count {V B : Type*} {f : V → B} {w : List V} {n : ℕ}
    (h : Packed (ConstantOnWord f) n w) : (f '' {x | x ∈ w}).encard ≤ n := by
  obtain ⟨P,rfl,hl,h⟩ := h
  exact (label_budget P h).trans (by exact_mod_cast hl)

-- Reversal of a packed monochromatic word preserves its piece budget.
public theorem packed_reverse_labels {V B : Type*} {f : V → B} {w : List V} {n : ℕ}
    (h : Packed (ConstantOnWord f) n w) : Packed (ConstantOnWord f) n w.reverse := by
  obtain ⟨P,rfl,hl,h⟩ := h
  refine ⟨(P.map List.reverse).reverse,List.reverse_flatten.symm,by simpa using hl,?_⟩
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
  exact ⟨by simpa using (h z hz).1,(h z hz).2.sub (fun _ hx => List.mem_reverse.mp hx)⟩

-- On a word where two labelings agree, any packing for the first labeling works for the second.
public theorem packed_change_labels {V B C : Type*} {f : V → B} {g : V → C} {w : List V} {n : ℕ}
    (h : Packed (ConstantOnWord f) n w) (eq : ∀ x ∈ w, ∀ y ∈ w, f x = f y → g x = g y) :
    Packed (ConstantOnWord g) n w := by
  obtain ⟨P,rfl,hp,ho⟩ := h
  exact ⟨P,rfl,hp,fun p hP => ⟨(ho p hP).1,fun x hx y hy => eq _ (List.mem_flatten.mpr ⟨p,hP,hx⟩)
    _ (List.mem_flatten.mpr ⟨p,hP,hy⟩) ((ho p hP).2 _ hx _ hy)⟩⟩

/-- **Label budget of a child.** The two-piece suffix and prefix between contacts and the two
single-label legs give a six-piece inherited-label packing for a child. -/
public theorem child_label_budget {V : Type*} {G : SimpleGraph V} {s t : Fin 3 → V}
    (P : ∀ i : Fin 3, G.Walk (s i) (s (i+1))) (Q : ∀ i, G.Walk (t i) (s i)) (h : ∀ i : Fin 3, G.Adj
      (t i) (t (i+1)))
    (R : Fin 3 → List V) (f g : V → V) (hR : ∀ i, Packed (ConstantOnWord f) 2 (R i))
    (agree : ∀ i x, x ∈ R i → g x = f x) (leg : ∀ i x, x ∈ (Q i).support.dropLast → g x = t i)
    (i : Fin 3) (slice : ∃ x y, (P i).support = (R i).drop x ++ (R (i+1)).take y) :
    Packed (ConstantOnWord g) 6 (Geometry.Faces.childWalk P Q h i).support.dropLast := by
  obtain ⟨x,y,he⟩ := slice
  have rr (j) := packed_change_labels (g := g) (hR j) (fun u hu v hv eq => (agree j u hu).trans
    (eq.trans (agree j v hv).symm))
  have lg (j) : Packed (ConstantOnWord g) 1 (Q j).support.dropLast := Packed.one
    (fun u hu v hv => (leg j u hu).trans (leg j v hv).symm)
  rw [child_boundary_word,he]
  exact (lg i).append ((((rr i).drop (fun _ z h => h.sub (List.drop_suffix z _).subset) x).append
    ((rr (i+1)).take (fun _ z h => h.sub (List.take_prefix z _).subset) y)).append
      (packed_reverse_labels (lg _)))

end PlanarQueueNumber
