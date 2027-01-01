/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleBarDiagramModels
import MathlibExt.Algebra.BigOperators.CyclicAlternatingSum

/-!
# Faces and the extra degeneracy of the diagram bar

Keeping an initial arrow with the path makes the face identities equalities in a fixed
type, even when deleting a vertex changes the first object. The same identities then apply
to every choice of coefficients.
-/

open CategoryTheory

universe u

namespace MathlibExt.CategoryTheory.DGModuleBarDiagramModels

set_option backward.isDefEq.respectTransparency false

@[expose] public section

variable {J : Type u} [Category.{u} J] {x y j j' : J} {m n l : ℕ}

/-- A bar chain with the arrow along which to transport the initial coefficient. -/
structure BasedChain (x : J) (n : ℕ) (j : J) where
  path : BarChain J n j
  start : x ⟶ path.sequence.obj 0

namespace BasedChain

/-- The coefficient starts at the first vertex. -/
def base (c : BarChain J n j) : BasedChain (c.sequence.obj 0) n j := ⟨c, 𝟙 _⟩

/-- Change the object supplying coefficients. -/
def pre (c : BasedChain y n j) (a : x ⟶ y) : BasedChain x n j := ⟨c.path, a ≫ c.start⟩

/-- Restrict to a sequence of vertices, composing the two legs with the omitted arrows. -/
def restrict (c : BasedChain x n j) (F : Fin (m + 1) ⥤ Fin (n + 1)) : BasedChain x m j :=
  ⟨⟨F ⋙ c.path.sequence,
    c.path.sequence.map (homOfLE (Fin.le_last (F.obj (Fin.last m)))) ≫ c.path.terminal⟩,
    c.start ≫ c.path.sequence.map (homOfLE (Fin.zero_le (F.obj 0)))⟩

private theorem restrict_comp (c : BasedChain x n j) (F : Fin (m + 1) ⥤ Fin (n + 1))
    (G : Fin (l + 1) ⥤ Fin (m + 1)) : (c.restrict F).restrict G = c.restrict (G ⋙ F) := by
  simp only [restrict, Functor.comp_obj, Functor.comp_map, Category.assoc, ← Functor.map_comp]
  rw [← Category.assoc _ _ c.path.terminal, ← Functor.map_comp]
  rfl

/-- Delete one of the `n + 2` vertices of a based path of length `n + 1`, retaining
the maps at both ends. -/
def face (c : BasedChain x (n + 1) j) (i : Fin (n + 2)) : BasedChain x n j :=
  c.restrict (faceIndex i)

/-- For a based path of positive length, deleting vertex `i` gives the corresponding path face
and composes the initial arrow with its first map. -/
theorem face_eq (c : BasedChain x (n + 1) j) (i : Fin (n + 2)) :
    c.face i = ⟨c.path.face i, c.start ≫ c.path.firstMap i⟩ := rfl

/-- Precomposing the identity leg of a path by the original initial arrow recovers the based
path. -/
theorem pre_base (c : BasedChain x n j) : (base c.path).pre c.start = c := by
  simp [base, pre]

/-- Change the target of the terminal leg. -/
def post (c : BasedChain x n j) (a : j ⟶ j') : BasedChain x n j' :=
  ⟨c.path.postcompose a, c.start⟩

/-- For a path of positive length, deleting a vertex commutes with postcomposing the terminal
arrow. -/
theorem face_post (c : BasedChain x (n + 1) j) (a : j ⟶ j') (i : Fin (n + 2)) :
    (c.post a).face i = (c.face i).post a := by
  simp [post, face_eq, BarChain.postcompose, BarChain.face, BarChain.firstMap]

/-- For a path of positive length, deleting a vertex commutes with precomposing the initial
arrow. -/
theorem face_pre (c : BasedChain y (n + 1) j) (a : x ⟶ y) (i : Fin (n + 2)) :
    (c.pre a).face i = (c.face i).pre a := by simp [face_eq, pre]

/-- Deleting a vertex of a positive-length path with identity initial arrow gives the based
face with the first map as its initial arrow. -/
theorem face_base (c : BarChain J (n + 1) j) (i : Fin (n + 2)) :
    (base c).face i = (base (c.face i)).pre (c.firstMap i) := by simp [face_eq, pre, base]

/-- For a based path of length `n + 2`, deleting two distinct vertices in either order
gives the same length-`n` based path after reindexing the second deletion. -/
theorem face_face (c : BasedChain x (n + 2) j) (i : Fin (n + 3)) (t : Fin (n + 2)) :
    (c.face (i.succAbove t)).face (t.predAbove i) = (c.face i).face t := by
  rw [face, face, face, face, restrict_comp, restrict_comp]
  congr 1
  refine CategoryTheory.Functor.ext (fun r => Fin.succAbove_succAbove_succAbove_predAbove i t r) ?_
  intros
  apply Subsingleton.elim

/-- For a based path of length `n + 2` and any function from length-`n` based paths
with the same endpoints to an additive commutative group, the nested alternating sum
of its values after two successive vertex deletions is zero. -/
theorem sum_face_face {A : Type*} [AddCommGroup A] (c : BasedChain x (n + 2) j)
    (f : BasedChain x n j → A) :
    ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val •
        ∑ t : Fin (n + 2), (-1 : ℤ) ^ t.val • f ((c.face i).face t) = 0 := by
  refine TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i t => f ((c.face i).face t)) fun i t h => ?_
  have e := c.face_face i.castSucc t
  rw [Fin.succAbove_castSucc_of_le _ _ h, Fin.predAbove_castSucc_of_le _ _ h] at e
  exact congrArg f e

/-- A single vertex at the target, with its prescribed initial arrow. -/
def vertex (a : x ⟶ j) : BasedChain x 0 j := ⟨⟨ComposableArrows.mk₀ j, 𝟙 j⟩, a⟩

private def cons (a : x ⟶ y) (c : BasedChain y n j) : BasedChain x (n + 1) j :=
  ⟨⟨c.path.sequence.precomp c.start, c.path.terminal⟩, a⟩

private lemma cons_surjective (c : BasedChain x (n + 1) j) :
    ∃ (y : J) (a : x ⟶ y) (d : BasedChain y n j), c = cons a d := by
  rcases c with ⟨⟨s, t⟩, a⟩
  obtain ⟨s, y, b, rfl⟩ := s.precomp_surjective
  exact ⟨y, a, ⟨⟨s, t⟩, b⟩, rfl⟩

private def tail (c : BasedChain x (n + 1) j) : BasedChain (c.path.sequence.obj 0) n j :=
  ⟨⟨c.path.sequence.δ₀, c.path.terminal⟩, c.path.sequence.map' 0 1⟩

end BasedChain

end

namespace BasedChain

variable {J : Type u} [Category.{u} J] {x y j j' : J} {m n l : ℕ}

/-- Adjoin the terminal object, putting the old terminal leg inside the sequence. -/
public def append : {x : J} → {n : ℕ} → BasedChain x n j → BasedChain x (n + 1) j
  | _, 0, c => cons c.start (vertex c.path.terminal)
  | _, _ + 1, c => cons c.start (append (tail c))

public section

private lemma append_cons (a : x ⟶ y) (c : BasedChain y n j) :
    (cons a c).append = cons a c.append := by
  rw [append]
  rfl

/-- Appending the target of a based path commutes with precomposing the initial arrow. -/
theorem append_pre (c : BasedChain y n j) (a : x ⟶ y) :
    (c.pre a).append = c.append.pre a := by
  cases n <;> rw [append, append] <;> rfl

private def cut (c : BasedChain x (n + 1) j) : BasedChain x n j :=
  c.restrict (Fin.castSuccFunctor (n + 1))

private lemma face_last (c : BasedChain x (n + 1) j) : c.face (Fin.last _) = c.cut := by
  have e : faceIndex (Fin.last (n + 1)) = Fin.castSuccFunctor (n + 1) := by
    refine CategoryTheory.Functor.ext (fun i => Fin.succAbove_last_apply i) ?_
    intros
    apply Subsingleton.elim
  rw [face, cut, e]

private lemma cut_eq (c : BasedChain x (n + 1) j) :
    c.cut = ⟨⟨Fin.castSuccFunctor _ ⋙ c.path.sequence,
      c.path.sequence.map (homOfLE (Fin.le_last (Fin.last n).castSucc)) ≫ c.path.terminal⟩,
      c.start⟩ := by
  have e : c.path.sequence.map (homOfLE (Fin.zero_le ((Fin.castSuccFunctor (n + 1)).obj 0))) =
      𝟙 (c.path.sequence.obj 0) := c.path.sequence.map_id _
  rw [cut, restrict, e, Category.comp_id]

private lemma mk_eq {s t : ComposableArrows J n} {a : x ⟶ s.obj 0} {b : x ⟶ t.obj 0}
    {f : s.obj (Fin.last n) ⟶ j} {g : t.obj (Fin.last n) ⟶ j}
    (e : s = t) (ha : HEq a b) (hf : HEq f g) :
    (⟨⟨s, f⟩, a⟩ : BasedChain x n j) = ⟨⟨t, g⟩, b⟩ := by
  cases e
  rw [eq_of_heq ha, eq_of_heq hf]

private lemma cut_cons (a : x ⟶ y) (c : BasedChain y (n + 1) j) :
    (cons a c).cut = cons a c.cut := by
  rw [cut_eq, cut_eq]
  refine mk_eq ?_ (HEq.rfl) (HEq.rfl)
  refine ComposableArrows.ext_succ ?_ ?_ ?_
  · rfl
  · rfl
  · simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl

private lemma cut_append (c : BasedChain x n j) : c.append.cut = c := by
  induction n generalizing x with
  | zero =>
    rcases c with ⟨⟨s, t⟩, a⟩
    obtain ⟨y, rfl⟩ := s.mk₀_surjective
    rw [cut_eq, append]
    refine mk_eq (ComposableArrows.ext₀ rfl) HEq.rfl ?_
    exact heq_of_eq (Category.comp_id t)
  | succ n ih =>
    obtain ⟨y, a, c, rfl⟩ := cons_surjective c
    rw [append_cons, cut_cons, ih]

/-- Deleting the last vertex after appending the target recovers the original based path. -/
theorem append_face_last (c : BasedChain x n j) : c.append.face (Fin.last _) = c := by
  rw [face_last, cut_append]

private def EndsAt (c : BasedChain x n j) : Prop :=
  ∃ h : c.path.sequence.obj (Fin.last n) = j, c.path.terminal = eqToHom h

private lemma append_endsAt (c : BasedChain x n j) : EndsAt c.append := by
  induction n generalizing x with
  | zero => rw [append]; exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨y, a, d, rfl⟩ := cons_surjective c
    rw [append_cons]
    exact ih d

private lemma vertex_of_endsAt (c : BasedChain x 0 j) (h : EndsAt c) :
    ∃ a : x ⟶ j, c = vertex a := by
  rcases c with ⟨⟨s, t⟩, a⟩
  obtain ⟨y, rfl⟩ := s.mk₀_surjective
  obtain ⟨e, ht⟩ := h
  change y = j at e
  subst j
  change t = 𝟙 y at ht
  subst t
  exact ⟨a, rfl⟩

private lemma append_cut (c : BasedChain x (n + 1) j) (h : EndsAt c) : c.cut.append = c := by
  induction n generalizing x with
  | zero =>
    obtain ⟨y, a, d, rfl⟩ := cons_surjective c
    obtain ⟨b, rfl⟩ := vertex_of_endsAt d h
    exact congrArg append (cut_append (⟨⟨ComposableArrows.mk₀ y, b⟩, a⟩ : BasedChain x 0 j))
  | succ n ih =>
    obtain ⟨y, a, d, rfl⟩ := cons_surjective c
    rw [cut_cons, append_cons, ih d h]

private lemma endsAt_face (c : BasedChain x (n + 1) j) (h : EndsAt c) (i : Fin (n + 1)) :
    EndsAt (c.face i.castSucc) := by
  have e : i.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
    rw [Fin.succAbove_castSucc_of_le _ _ (Fin.le_last i)]
    rfl
  have aux (t : Fin (n + 2)) (ht : t = Fin.last (n + 1)) :
      ∃ he : c.path.sequence.obj t = j,
        c.path.sequence.map (homOfLE (Fin.le_last t)) ≫ c.path.terminal = eqToHom he := by
    subst t
    obtain ⟨he, ht⟩ := h
    exact ⟨he, by rw [show homOfLE (Fin.le_last (Fin.last (n + 1))) = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id, Category.id_comp, ht]⟩
  exact aux _ e

/-- For a length-`n + 1` based path, appending the target commutes with deleting
any of the original `n + 2` vertices, including the original last vertex. -/
theorem append_face (c : BasedChain x (n + 1) j) (i : Fin (n + 2)) :
    c.append.face i.castSucc = (c.face i).append := by
  have e := face_face c.append (Fin.last _) i
  rw [Fin.succAbove_last_apply, Fin.predAbove_right_last, append_face_last, face_last] at e
  rw [← append_cut _ (endsAt_face _ (append_endsAt c) i), e]

/-- For a length-zero path, appending the target and deleting the first vertex gives the
vertex based at the composite of the two legs. -/
theorem append_face_zero (c : BasedChain x 0 j) :
    c.append.face 0 = vertex (c.start ≫ c.path.terminal) := by
  rw [append, face_eq]
  refine mk_eq (ComposableArrows.ext₀ rfl) HEq.rfl ?_
  exact heq_of_eq (Category.id_comp (𝟙 j))

/-- For either face of a length-one path, the first map followed by the terminal leg of the
face equals the edge followed by the original terminal leg. -/
theorem face_terminal (c : BarChain J 1 j) (i : Fin 2) :
    c.firstMap i ≫ (c.face i).terminal =
      c.sequence.map (homOfLE (Fin.zero_le (Fin.last 1))) ≫ c.terminal := by
  unfold BarChain.firstMap BarChain.face
  dsimp only
  rw [← Category.assoc, ← Functor.map_comp]
  congr 2

end

end BasedChain

end MathlibExt.CategoryTheory.DGModuleBarDiagramModels
