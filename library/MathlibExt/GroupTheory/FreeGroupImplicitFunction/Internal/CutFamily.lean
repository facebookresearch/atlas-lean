/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62.Words

/-!
# Finite families of cut equations

Internal helpers for `MathlibExt.GroupTheory.FreeGroupImplicitFunction.Commutator`.

A word `T` with constants has unknowns `x₀, x₁, x₂, …`, and the first two are parameters. A cut
equation is a finite list of expressions of `x₀`, `x₁` or their inverses as words in constants and
new unknowns, together with such words for the other unknowns of `T`, its outputs. `exists_cuts`
turns a uniform bound on the size of the other unknowns, relative to the parameters, into finitely
many cut equations. The outputs of any solution of each cut equation solve `T = 1`, and together the
cut equations cover all the parameters considered.

The size of a value is measured in pieces: a piece is a letter, the identity, or a segment of the
reduced word of a parameter or of its inverse.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal

open MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted
  (exists_tripod)
open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open FreeGroup hiding map_mul map_one map_inv
open SignedWordSystem (listsUpTo mem_listsUpTo)

variable {r : ℕ}

-- The free group of rank `r`.
abbrev F (r : ℕ) := FreeGroup (Fin r)

-- Values for the unknowns `x₀, x₁, x₂, …`.
abbrev Env (r : ℕ) := ℕ → F r

-- The value of a word with constants.
def value (x : Env r) (w : Equation r) : F r := FreeGroup.lift (Sum.elim of x) (mk w)

-- The values `x` of the two parameters, with the values `y` of the other unknowns.
def join (x y : Env r) : Env r := fun j => if j < 2 then x j else y j

-- One of the two parameters, or its inverse when the sign is `false`.
def face (x : Env r) (i : Fin 2) (b : Bool) : F r := bif b then x i.val else (x i.val)⁻¹

-- A parameter with a sign, and a word that describes it.
abbrev Interval (r : ℕ) := Fin 2 × Bool × Equation r

-- A cut equation: words for the parameters and their inverses (`intervals`), and words for the
-- other unknowns `x₂, x₃, …` in this order (`outputs`).
structure Cuts (r : ℕ) where
  intervals : List (Interval r)
  outputs : List (Equation r)

-- The reduced words of the values of the letters of `w`, one after the other.
def spelling (z : Env r) (w : Equation r) : List (Fin r × Bool) :=
  w.flatMap fun l => (value z [l]).toWord

-- The words of the intervals spell the parameters without cancellation.
def LiteralCut (C : Cuts r) (x z : Env r) : Prop :=
  ∀ e ∈ C.intervals, (face x e.1 e.2.1).toWord = spelling z e.2.2

-- The words of the intervals have the parameters as values.
def GroupCut (C : Cuts r) (x z : Env r) : Prop :=
  ∀ e ∈ C.intervals, face x e.1 e.2.1 = value z e.2.2

-- Every solution of the cut equation gives a solution of `T = 1` through its outputs.
def CutSound (C : Cuts r) (T : Equation r) : Prop :=
  ∀ x z, GroupCut C x z → value (join x fun j => value z (C.outputs.getD (j - 2) [])) T = 1

-- An element of length at most one, or a segment of a parameter or of its inverse.
def Piece (x : Env r) (g : F r) : Prop :=
  norm g ≤ 1 ∨ ∃ (i : Fin 2) (b : Bool), g.toWord <:+: (face x i b).toWord

-- For all parameters satisfying `P`, the equation `T = 1` is solved by products of at most `K`
-- pieces, with one bound `K` for all of them.
def RelativeBound (P : Env r → Prop) (T : Equation r) : Prop :=
  ∃ K : ℕ, ∀ x, P x → ∃ Y : ℕ → List (F r),
    (∀ j, (Y j).length ≤ K ∧ ∀ g ∈ Y j, Piece x g) ∧ value (join x fun j => (Y j).prod) T = 1

theorem value_nil (z : Env r) : value z [] = 1 := by simp [value, ← one_eq_mk]

private theorem value_append (z : Env r) (v w : Equation r) :
    value z (v ++ w) = value z v * value z w := by
  simp only [value, ← mul_mk, map_mul]

theorem value_cons (z : Env r) (l : (Fin r ⊕ ℕ) × Bool) (w : Equation r) :
    value z (l :: w) = value z [l] * value z w := value_append z [l] w

-- The reduced words of the elements of `L`, one after the other.
private def spell (L : List (F r)) := L.flatMap FreeGroup.toWord

-- The map `f` fixes the elements of length at most one and commutes with inversion. If at most four
-- elements of `S` spell a parameter of `x`, or its inverse, then their images multiply to the same
-- parameter of `y`, or its inverse.
private def Respects (S : List (F r)) (x y : Env r) (f : F r → F r) : Prop :=
  (∀ g, norm g ≤ 1 → f g = g) ∧ (∀ g, f g⁻¹ = (f g)⁻¹) ∧
  ∀ (i : Fin 2) (e : Bool) (L : List (F r)), L.length ≤ 4 → (∀ g ∈ L, g ∈ S) →
    (face x i e).toWord = spell L → face y i e = (L.map f).prod

-- A segment of a piece is a piece.
private theorem Piece.part {x : Env r} {a b : F r} (ha : Piece x a)
    (he : b.toWord <:+: a.toWord) : Piece x b := by
  rcases ha with h | ⟨i, e, h⟩
  · exact Or.inl (he.length_le.trans h)
  · exact Or.inr ⟨i, e, he.trans h⟩

-- The inverse of a piece is a piece.
theorem Piece.inverse {x : Env r} {a : F r} (ha : Piece x a) : Piece x a⁻¹ := by
  rcases ha with h | ⟨i, e, l, t, he⟩
  · exact Or.inl (by rwa [norm_inv_eq])
  · have hn : face x i (!e) = (face x i e)⁻¹ := by cases e <;> simp [face]
    refine Or.inr ⟨i, !e, invRev t, invRev l, ?_⟩
    rw [hn, toWord_inv, toWord_inv, ← he, invRev_append, invRev_append, List.append_assoc]

private theorem spell_cons (a : F r) (l : List (F r)) :
    spell (a :: l) = a.toWord ++ spell l := rfl

private theorem spell_prod (l : List (F r)) : mk (spell l) = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [spell_cons, ← mul_mk, mk_toWord, ih, List.prod_cons]

private theorem Respects.mono {x y : Env r} {f : F r → F r} {S S' : List (F r)}
    (h : Respects S x y f) (he : ∀ a ∈ S', a ∈ S) : Respects S' x y f :=
  ⟨h.1, h.2.1, fun i e L hl hm => h.2.2 i e L hl (fun a ha => he a (hm a ha))⟩

-- If a piece is a product `u v` without cancellation, then there are at most five elements such
-- that every map that respects them respects this product.
private theorem split_support {x : Env r} {a u v : F r} (ha : Piece x a)
    (he : a.toWord = u.toWord ++ v.toWord) : ∃ S : List (F r), S.length ≤ 5 ∧
      ∀ y f, Respects S x y f → f a = f u * f v := by
  rcases ha with hs | ⟨i, e, l, t, h⟩
  · refine ⟨[], by simp, fun y f hf => ?_⟩
    have hl : norm u + norm v ≤ 1 := by simpa only [norm, he, List.length_append] using hs
    rw [hf.1 a hs, hf.1 u (by omega), hf.1 v (by omega)]
    simpa only [← mul_mk, mk_toWord] using congrArg mk he
  · have hr : IsReduced (l ++ a.toWord ++ t) := by rw [h]; exact isReduced_toWord
    let p := mk l
    let q := mk t
    have hp : p.toWord = l := toWord_mk.trans (IsReduced.reduce_eq hr.left_of_append.left_of_append)
    have hq : q.toWord = t := toWord_mk.trans (IsReduced.reduce_eq hr.right_of_append)
    refine ⟨[p, q, a, u, v], by simp, fun y f hf => ?_⟩
    have h₁ := hf.2.2 i e [p, a, q] (by simp) (by simp) (by simp [spell, hp, hq, ← h])
    have h₂ := hf.2.2 i e [p, u, v, q] (by simp) (by simp) (by simp [spell, hp, hq, ← h, he])
    have eq := h₁.symm.trans h₂
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at eq
    exact mul_right_cancel ((mul_left_cancel eq).trans (mul_assoc _ _ _).symm)

-- The reduced words of `a`, `b` and `a * b`, split at the letters that cancel.
private theorem factor (a b : F r) : ∃ u v w : F r,
    a.toWord = u.toWord ++ v.toWord ∧ b.toWord = v⁻¹.toWord ++ w.toWord ∧
    (a * b).toWord = u.toWord ++ w.toWord := by
  obtain ⟨U, V, W, ha, hb, he⟩ := exists_tripod a b
  have h : IsReduced (U ++ V) := by rw [← ha]; exact isReduced_toWord
  have h' : IsReduced (U ++ W) := by rw [← he]; exact isReduced_toWord
  refine ⟨mk U, mk V, mk W, ?_⟩
  rw [toWord_inv, toWord_mk, toWord_mk, toWord_mk, IsReduced.reduce_eq h.left_of_append,
    IsReduced.reduce_eq h.right_of_append, IsReduced.reduce_eq h'.right_of_append]
  exact ⟨ha, hb, he⟩

private theorem done_prod {L : List (F r)} (hr : IsReduced (spell L)) (he : L.prod = 1)
    (f : F r → F r) (hf : f 1 = 1) : (L.map f).prod = 1 := by
  have h := congrArg FreeGroup.toWord ((spell_prod L).trans he)
  rw [toWord_mk, hr.reduce_eq, toWord_one] at h
  clear hr he
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [spell_cons, List.append_eq_nil_iff, toWord_eq_nil_iff] at h
    rw [List.map_cons, List.prod_cons, h.1, hf, one_mul, ih h.2]

-- If pieces multiply to `1`, then there are boundedly many elements such that the images of the
-- pieces also multiply to `1` under every map that respects them. Here the reduced words of `P` do
-- not cancel.
private theorem certificate_aux (x : Env r) (n : ℕ) (P Q : List (F r))
    (hn : P.length + 2 * Q.length ≤ n) (hr : IsReduced (spell P))
    (hp : ∀ g ∈ P ++ Q, Piece x g) (he : (P ++ Q).prod = 1) :
    ∃ S : List (F r), S.length ≤ 10 * n ∧
      ∀ y f, Respects S x y f → ((P ++ Q).map f).prod = 1 := by
  induction n generalizing P Q with
  | zero =>
    have hp : P = [] := List.length_eq_zero_iff.mp (by omega)
    have hq : Q = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[], by simp, by simp [hp, hq]⟩
  | succ n ih =>
    cases Q with
    | nil =>
      rw [List.append_nil] at he ⊢
      exact ⟨[], by simp, fun _ f h => done_prod hr he f (h.1 _ (by simp))⟩
    | cons b Q =>
      rcases List.eq_nil_or_concat P with rfl | ⟨P, a, rfl⟩
      · obtain ⟨S, hs, hall⟩ := ih [b] Q
          (by simp only [List.length_cons, List.length_nil] at hn ⊢; omega)
          (by simpa [spell] using (isReduced_toWord (x := b))) hp he
        exact ⟨S, by omega, hall⟩
      rw [List.concat_eq_append] at hn hr hp he ⊢
      simp only [List.length_append, List.length_cons, List.length_nil] at hn
      simp only [List.forall_mem_append, List.forall_mem_cons] at hp
      have ha := hp.1.2.1
      have hb := hp.2.1
      have hr' : IsReduced (spell P ++ a.toWord) := by simpa [spell] using hr
      obtain ⟨u, v, w, h₁, h₂, h₃⟩ := factor a b
      have hu : Piece x u := ha.part ⟨[], v.toWord, by simp [h₁]⟩
      have hw : Piece x w := hb.part ⟨v⁻¹.toWord, [], by simp [h₂]⟩
      obtain ⟨A, hA, eA⟩ := split_support ha h₁
      obtain ⟨B, hB, eB⟩ := split_support hb h₂
      have eq : a * b = u * w := by
        simpa only [← mul_mk, mk_toWord] using congrArg mk h₃
      have eq' (y f) (h : Respects (A ++ B) x y f) : f a * f b = f u * f w := by
        rw [eA y f (h.mono fun _ h => List.mem_append_left _ h),
          eB y f (h.mono fun _ h => List.mem_append_right _ h), h.2.1, mul_assoc,
          mul_inv_cancel_left]
      have ht : P.prod * (u * w * Q.prod) = 1 := by
        rw [← eq, mul_assoc]
        simpa only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc] using he
      suffices ∃ S : List (F r), S.length ≤ 10 * n ∧
          ∀ y f, Respects S x y f → (P.map f).prod * (f u * f w * (Q.map f).prod) = 1 by
        obtain ⟨S, hs, hsol⟩ := this
        refine ⟨(A ++ B) ++ S, by simp only [List.length_append]; omega, fun y f h => ?_⟩
        have hh := hsol y f (h.mono fun _ h => List.mem_append_right _ h)
        rw [← eq' y f (h.mono fun _ h => List.mem_append_left _ h)] at hh
        simpa only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one, mul_assoc] using hh
      by_cases h : u = 1
      · subst u
        rw [one_mul] at ht
        obtain ⟨S, hs, hsol⟩ := ih P (w :: Q) (by simp only [List.length_cons]; omega)
          hr'.left_of_append (List.forall_mem_append.mpr
            ⟨hp.1.1, List.forall_mem_cons.mpr ⟨hw, hp.2.2⟩⟩)
          (by rw [List.prod_append, List.prod_cons, ht])
        refine ⟨S, hs, fun y f h => ?_⟩
        rw [h.1 1 (by simp), one_mul]
        simpa only [List.map_append, List.prod_append, List.map_cons, List.prod_cons] using
          hsol y f h
      · have hred : IsReduced (spell (P ++ [u, w])) := by
          rw [h₁, ← List.append_assoc] at hr'
          have hw' : IsReduced (u.toWord ++ w.toWord) := by rw [← h₃]; exact isReduced_toWord
          have hs := IsReduced.append_overlap hr'.left_of_append hw' (mt toWord_eq_nil_iff.mp h)
          simpa [spell] using hs
        obtain ⟨S, hs, hsol⟩ := ih (P ++ [u, w]) Q
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) hred
          (by simp only [List.forall_mem_append, List.forall_mem_cons];
              exact ⟨⟨hp.1.1, hu, hw, by simp⟩, hp.2.2⟩)
          (by simpa only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
                using ht)
        refine ⟨S, hs, fun y f h => ?_⟩
        simpa only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one, mul_assoc] using hsol y f h

-- The same for one list of pieces.
private theorem certificate (x : Env r) (L : List (F r)) (hp : ∀ g ∈ L, Piece x g)
    (he : L.prod = 1) :
    ∃ S : List (F r), S.length ≤ 20 * L.length ∧
      ∀ y f, Respects S x y f → (L.map f).prod = 1 := by
  obtain ⟨S, hs, h⟩ := certificate_aux x (2 * L.length) [] L (by simp) .nil hp he
  exact ⟨S, by omega, h⟩

-- There is a list of boundedly many pieces whose product is the value of `T`. For every map `f`
-- that fixes the elements of length at most one and commutes with inversion, the product of their
-- images is the value of `T` after `f` is applied to the parameters and to the pieces of the other
-- unknowns.
private theorem expansion {x : Env r} {Y : ℕ → List (F r)} {K : ℕ}
    (hb : ∀ j, (Y j).length ≤ K ∧ ∀ g ∈ Y j, Piece x g) (T : Equation r) :
    ∃ L : List (F r), L.length ≤ T.length * (K + 1) ∧ (∀ g ∈ L, Piece x g) ∧
      ∀ f : F r → F r, (∀ g, norm g ≤ 1 → f g = g) → (∀ g, f g⁻¹ = (f g)⁻¹) →
        (L.map f).prod = value (join (fun j => f (x j)) fun j => ((Y j).map f).prod) T := by
  let A := Fin r ⊕ ℕ
  let U : A → List (F r) := Sum.elim (fun a => [of a]) (fun j => if j < 2 then [x j] else Y j)
  have hs (a : A) : (U a).length ≤ K + 1 ∧ ∀ g ∈ U a, Piece x g := by
    rcases a with a | j
    · exact ⟨by simp [U], List.forall_mem_singleton.mpr (Or.inl (by simp))⟩
    · by_cases hj : j < 2
      · simp only [U, Sum.elim_inr, hj, ↓reduceIte, List.forall_mem_singleton]
        exact ⟨by simp, Or.inr ⟨⟨j, hj⟩, true, [], [], by simp [face]⟩⟩
      · simp only [U, Sum.elim_inr, hj, ↓reduceIte]
        exact ⟨(hb j).1.trans (Nat.le_succ _), (hb j).2⟩
  let R (a : A) (e : Bool) := bif e then U a else (U a).reverse.map Inv.inv
  have hor (a : A) (e : Bool) : (R a e).length ≤ K + 1 ∧ ∀ g ∈ R a e, Piece x g := by
    cases e with
    | true => exact hs a
    | false =>
      refine ⟨by simpa [R] using (hs a).1, ?_⟩
      intro g hg
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
      exact ((hs a).2 _ (List.mem_reverse.mp hw)).inverse
  have hprod (f : F r → F r) (hf : ∀ g, norm g ≤ 1 → f g = g)
      (hi : ∀ g, f g⁻¹ = (f g)⁻¹) (a : A) (e : Bool) :
      ((R a e).map f).prod =
        value (join (fun j => f (x j)) fun j => ((Y j).map f).prod) [(a, e)] := by
    have hv : ((U a).map f).prod = Sum.elim of
        (join (fun j => f (x j)) fun j => ((Y j).map f).prod) a := by
      rcases a with b | j
      · simp [U, hf (of b) (by simp)]
      · by_cases hj : j < 2 <;> simp [U, join, hj]
    cases e with
    | true => simpa [R, value, lift_mk] using hv
    | false =>
      have hm (L : List (F r)) : ((L.reverse.map Inv.inv).map f).prod = (L.map f).prod⁻¹ := by
        induction L with
        | nil => simp
        | cons g L ih =>
          rw [List.reverse_cons, List.map_append, List.map_append, List.prod_append, ih]
          simp [mul_inv_rev, hi]
      simp only [R, Bool.cond_false, hm, hv]
      simp [value, lift_mk]
  induction T with
  | nil => exact ⟨[], by simp, by simp, fun _ _ _ => by simp [value_nil]⟩
  | cons l T ih =>
    obtain ⟨a, e⟩ := l
    obtain ⟨L, hl, hp, he⟩ := ih
    obtain ⟨h₁, h₂⟩ := hor a e
    refine ⟨R a e ++ L, ?_, List.forall_mem_append.mpr ⟨h₂, hp⟩, fun f hf hi => ?_⟩
    · rw [List.length_append, List.length_cons, Nat.succ_mul]
      omega
    · rw [List.map_append, List.prod_append, hprod f hf hi, he f hf hi, ← value_cons]

-- The word for `g`: its letters if `g` has length at most one. Otherwise it is the unknown numbered
-- by the first place of `g` in `S`, or the inverse of the unknown for `g⁻¹` if `g⁻¹` comes first,
-- or the empty word if `S` contains neither.
private def atom (S : List (F r)) (g : F r) : Equation r :=
  if norm g ≤ 1 then g.toWord.map fun t => (Sum.inl t.1, t.2)
  else if S.idxOf g < S.idxOf g⁻¹ then [(Sum.inr (S.idxOf g), true)]
  else if S.idxOf g⁻¹ < S.idxOf g then [(Sum.inr (S.idxOf g⁻¹), false)] else []

-- The value of this word.
private def applyAtom (S : List (F r)) (z : Env r) (g : F r) := value z (atom S g)

-- The words for the elements of `L`, one after the other.
private def encode (S L : List (F r)) : Equation r := L.flatMap (atom S)

private theorem atom_short (S : List (F r)) (z : Env r) (g : F r) (h : norm g ≤ 1) :
    applyAtom S z g = g := by
  have he : (FreeGroup.lift (Sum.elim of z)).comp
      (FreeGroup.map (Sum.inl : Fin r → Fin r ⊕ ℕ)) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun i => by simp
  rw [applyAtom, atom, ite_eq_left h, value]
  change FreeGroup.lift (Sum.elim of z) (FreeGroup.map Sum.inl (mk g.toWord)) = g
  rw [← MonoidHom.comp_apply, he, mk_toWord, MonoidHom.id_apply]

private theorem atom_inv (S : List (F r)) (z : Env r) (g : F r) :
    applyAtom S z g⁻¹ = (applyAtom S z g)⁻¹ := by
  by_cases h : norm g ≤ 1
  · rw [atom_short S z g h, atom_short S z g⁻¹ (by rwa [norm_inv_eq])]
  rcases lt_trichotomy (S.idxOf g) (S.idxOf g⁻¹) with hl | he | hg
  · simp [applyAtom, atom, norm_inv_eq, h, hl, hl.not_gt, value, lift_mk]
  · simp [applyAtom, atom, norm_inv_eq, h, he, value, lift_mk]
  · simp [applyAtom, atom, norm_inv_eq, h, hg, hg.not_gt, value, lift_mk]

-- The elements of `S` as the values of the unknowns.
private def initial (S : List (F r)) (j : ℕ) := S.getD j 1

private theorem initial_atom (S : List (F r)) (g : F r) (hg : g ∈ S) :
    applyAtom S (initial S) g = g := by
  by_cases h : norm g ≤ 1
  · exact atom_short _ _ _ h
  have hv := List.getElem?_idxOf hg
  have hd : S.idxOf g ≠ S.idxOf g⁻¹ := by
    intro he
    have hi : g⁻¹ ∈ S := List.idxOf_lt_length_iff.mp (he ▸ List.idxOf_lt_length_iff.mpr hg)
    have hh := List.getElem?_idxOf hi
    rw [← he, hv] at hh
    have hu := _root_.self_eq_inv.mp (Option.some.inj hh)
    exact h (by rw [hu, norm_one]; decide)
  rcases hd.lt_or_gt with hl | hl
  · simp [applyAtom, atom, h, hl, value, lift_mk, initial, List.getD_eq_getElem?_getD, hv]
  · have hi : g⁻¹ ∈ S := List.idxOf_lt_length_iff.mp (hl.trans (List.idxOf_lt_length_iff.mpr hg))
    simp [applyAtom, atom, h, hl, hl.not_gt, value, lift_mk, initial, List.getD_eq_getElem?_getD,
      List.getElem?_idxOf hi]

private theorem atom_len (S : List (F r)) (g : F r) : (atom S g).length ≤ 1 := by
  unfold atom
  split
  · rw [List.length_map]; exact ‹norm g ≤ 1›
  split_ifs <;> simp

private theorem encode_len (S L : List (F r)) : (encode S L).length ≤ L.length := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    rw [encode, List.flatMap_cons, ← encode, List.length_append, List.length_cons]
    have := atom_len S g
    omega

private theorem value_encode (S L : List (F r)) (z : Env r) :
    value z (encode S L) = (L.map (applyAtom S z)).prod := by
  induction L with
  | nil => simp [encode, value_nil]
  | cons g L ih =>
    rw [encode, List.flatMap_cons, ← encode, List.map_cons, List.prod_cons, ← ih, value_append,
      applyAtom]

private theorem spell_atom (S : List (F r)) (g : F r) (hg : g ∈ S) :
    spelling (initial S) (atom S g) = g.toWord := by
  have e : value (initial S) (atom S g) = g := initial_atom S g hg
  have hl := atom_len S g
  generalize atom S g = w at e hl ⊢
  rw [← e]
  rcases w with _ | ⟨l, _ | ⟨b, w⟩⟩
  · simp [spelling, value_nil]
  · simp [spelling]
  · simp at hl

private theorem spell_encode (S L : List (F r)) (hs : ∀ g ∈ L, g ∈ S) :
    spelling (initial S) (encode S L) = spell L := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    rw [encode, List.flatMap_cons, ← encode, spelling, List.flatMap_append, ← spelling, ← spelling,
      spell_atom S g (hs g (.head _)), ih (fun a ha => hs a (.tail _ ha)), spell_cons]

-- The generators and the first `n` unknowns, with both signs.
private def alphabet (r n : ℕ) : Equation r :=
  ((List.finRange r).flatMap fun i => [(Sum.inl i, true), (Sum.inl i, false)]) ++
  ((List.range n).flatMap fun j => [(Sum.inr j, true), (Sum.inr j, false)])

private theorem mem_atom {S : List (F r)} {n : ℕ} (hn : S.length ≤ n) (g : F r) :
    ∀ l ∈ atom S g, l ∈ alphabet r n := by
  intro l hl
  unfold atom at hl
  split at hl
  · obtain ⟨⟨i, _ | _⟩, -, rfl⟩ := List.mem_map.mp hl <;> simp [alphabet]
  split at hl
  · rename_i h
    have hlt := (h.trans_le (List.idxOf_le_length (a := g⁻¹) (l := S))).trans_le hn
    rw [List.mem_singleton] at hl
    subst l
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hlt, .head _⟩)
  split at hl
  · rename_i h
    have hlt := (h.trans_le (List.idxOf_le_length (a := g) (l := S))).trans_le hn
    rw [List.mem_singleton] at hl
    subst l
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hlt, .tail _ (.head _)⟩)
  · contradiction

private theorem mem_encode {S L : List (F r)} {n k : ℕ} (hn : S.length ≤ n) (hk : L.length ≤ k) :
    encode S L ∈ listsUpTo (alphabet r n) k := by
  refine mem_listsUpTo.mpr ⟨(encode_len S L).trans hk, ?_⟩
  intro l hl
  obtain ⟨g, -, hg⟩ := List.mem_flatMap.mp hl
  exact mem_atom hn g l hg

-- All intervals with words of at most four letters from `alphabet r n`.
private def tests (r n : ℕ) : List (Interval r) :=
  (List.finRange 2).product ([true, false].product (listsUpTo (alphabet r n) 4))

-- The intervals among them that hold without cancellation for `x` and the values `initial S`.
private def actual (n : ℕ) (x : Env r) (S : List (F r)) :=
  (tests r n).filter fun e => decide ((face x e.1 e.2.1).toWord = spelling (initial S) e.2.2)

-- A solution of these intervals gives a map that respects `S`.
private theorem respects_of_actual {n : ℕ} {S : List (F r)} (hn : S.length ≤ n)
    {x y z : Env r} (h : ∀ e ∈ actual n x S, face y e.1 e.2.1 = value z e.2.2) :
    Respects S x y (applyAtom S z) := by
  refine ⟨atom_short _ _, atom_inv _ _, fun i b L hl hm he => ?_⟩
  have hm' : (i, b, encode S L) ∈ actual n x S := by
    refine List.mem_filter.mpr ⟨List.mem_product.mpr ⟨List.mem_finRange i,
      List.mem_product.mpr ⟨by cases b <;> simp, mem_encode hn hl⟩⟩, decide_eq_true ?_⟩
    exact he.trans (spell_encode S L hm).symm
  exact (h _ hm').trans (value_encode _ _ _)

-- `T.unknownBound` words, for the unknowns `x₂`, `x₃` and so on.
private def listed (T : Equation r) (S : List (F r)) (Y : ℕ → List (F r)) : List (Equation r) :=
  (List.range T.unknownBound).map fun i => encode S (Y (2 + i))

private theorem listed_eval (T : Equation r) (S : List (F r)) (Y : ℕ → List (F r))
    (z : Env r) {j : ℕ} (hj : j < T.unknownBound) (h : ¬ j < 2) :
    value z ((listed T S Y).getD (j - 2) []) = ((Y j).map (applyAtom S z)).prod := by
  have he : j - 2 < T.unknownBound := by omega
  simp [listed, he, List.getD_eq_getElem?_getD, show 2 + (j - 2) = j by omega, value_encode]

-- These words are sound outputs.
private theorem actual_sound {T : Equation r} {x : Env r} {Y : ℕ → List (F r)}
    {n : ℕ} {S : List (F r)} (hn : S.length ≤ n) (hx : ∀ j < 2, x j ∈ S)
    (he : ∀ y f, Respects S x y f →
      value (join (fun j => f (x j)) fun j => ((Y j).map f).prod) T = 1) :
    CutSound ⟨actual n x S, listed T S Y⟩ T := by
  intro y z h
  have hr := respects_of_actual hn (x := x) (y := y) (z := z) h
  refine Eq.trans ?_ (he y _ hr)
  apply Equation.lift_congr
  intro j b hj
  unfold join
  by_cases hlt : j < 2
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    have hx' := hr.2.2 ⟨j, hlt⟩ true [x j] (by simp)
      (List.forall_mem_singleton.mpr (hx j hlt)) (by simp [face, spell])
    simpa [face] using hx'
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    exact listed_eval T S Y z (Equation.lt_unknownBound hj) hlt

-- **Cut equations from a relative bound.** If the parameters satisfying `P` have solutions of
-- `T = 1` made of boundedly many pieces, then there are finitely many cut equations, all sound for
-- `T`, such that all parameters satisfying `P` satisfy one of them without cancellation.
theorem exists_cuts (P : Env r → Prop) (T : Equation r) (h : RelativeBound P T) :
    ∃ B : List (Cuts r), (∀ C ∈ B, CutSound C T) ∧
      ∀ x, P x → ∃ C ∈ B, ∃ z, LiteralCut C x z := by
  classical
  obtain ⟨K, hK⟩ := h
  let n := 20 * (T.length * (K + 1)) + 2
  let B : List (Cuts r) := ((listsUpTo (tests r n) (tests r n).length).product
    (listsUpTo (listsUpTo (alphabet r n) K) T.unknownBound)).map fun s => ⟨s.1, s.2⟩
  refine ⟨B.filter (fun C => decide (CutSound C T)),
    fun C hC => of_decide_eq_true (List.mem_filter.mp hC).2, fun x hx => ?_⟩
  obtain ⟨Y, hb, hv⟩ := hK x hx
  obtain ⟨L, hl, hp, he⟩ := expansion hb T
  have hprod : L.prod = 1 := by
    have hf := he id (fun _ _ => rfl) (fun _ => rfl)
    simp only [List.map_id, id] at hf
    exact hf.trans hv
  obtain ⟨S₀, hs, hf⟩ := certificate x L hp hprod
  let S := x 0 :: x 1 :: S₀
  have hn : S.length ≤ n := by simp only [S, n, List.length_cons]; omega
  have hall : ∀ j < 2, x j ∈ S := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [S]
  have sound : CutSound ⟨actual n x S, listed T S Y⟩ T := by
    refine actual_sound hn hall fun y f hr => ?_
    rw [← he f hr.1 hr.2.1]
    exact hf y f (hr.mono fun _ hg => .tail _ (.tail _ hg))
  refine ⟨⟨actual n x S, listed T S Y⟩, List.mem_filter.mpr ⟨List.mem_map.mpr
    ⟨(actual n x S, listed T S Y), ?_, rfl⟩, decide_eq_true sound⟩, initial S, ?_⟩
  · apply List.mem_product.mpr
    refine ⟨mem_listsUpTo.mpr ⟨List.length_filter_le _ _, fun _ h =>
      (List.mem_filter.mp h).1⟩, mem_listsUpTo.mpr ⟨by simp [listed], ?_⟩⟩
    intro w hw
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
    exact mem_encode hn (hb _).1
  · intro e he'
    exact of_decide_eq_true (List.mem_filter.mp he').2

end MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal
