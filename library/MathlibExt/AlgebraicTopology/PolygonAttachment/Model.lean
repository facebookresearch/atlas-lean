/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.AlternatingFaceMapComplex
public import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Hom.Set

/-!
# The coned polygon with all outer edges identified

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  Example 3.9, pp. 208–209. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace AlgebraicTopology.PolygonAttachment

variable (m : ℕ)

abbrev Edge := Option (ZMod m)

@[expose] def initial (e : Edge m) : Bool := e.isNone

@[expose] def Cells : ℕ → Type
  | 0 => Bool
  | 1 => Edge m
  | 2 => ZMod m
  | _ + 3 => Empty

private lemma dim_le {p q : ℕ} (f : Fin (p + 1) ↪o Fin (q + 1)) : p ≤ q := by
  simpa using Fintype.card_le_of_injective _ f.injective

@[expose] def restrict : {p q : ℕ} → (Fin (p + 1) ↪o Fin (q + 1)) → Cells m q → Cells m p
  | 0, 0, _ => id
  | 1, 1, _ => id
  | 2, 2, _ => id
  | 0, 1, f => fun e => if f 0 = 0 then initial m e else true
  | 0, 2, f => fun _ => decide (f 0 ≠ 0)
  | 1, 2, f => fun (i : ZMod m) => if f 0 = 0 then some (if f 1 = 1 then i else i + 1) else none
  | p + 1, 0, f => False.elim (by have := dim_le f; omega)
  | p + 2, 1, f => False.elim (by have := dim_le f; omega)
  | p + 3, 2, f => False.elim (by have := dim_le f; omega)
  | _, _ + 3, _ => Empty.elim

private lemma restrict_id {p : ℕ} (x : Cells m p) : restrict m (.refl _) x = x := by
  rcases p with _ | _ | _ | p <;> first | rfl | exact x.elim

private lemma selfEmbedding {p : ℕ} (f : Fin p ↪o Fin p) : f = .refl _ := by
  apply OrderEmbedding.eq_of_range_eq
  rw [Set.range_eq_univ.mpr ((Finite.injective_iff_surjective).mp f.injective)]
  exact Set.range_id.symm

private lemma restrict_comp {p q r : ℕ} (f : Fin (p + 1) ↪o Fin (q + 1))
    (g : Fin (q + 1) ↪o Fin (r + 1)) (x : Cells m r) :
    restrict m (f.trans g) x = restrict m f (restrict m g x) := by
  by_cases hp : p = q
  · subst q
    rw [selfEmbedding f, restrict_id]
    rfl
  by_cases hq : q = r
  · subst r
    rw [selfEmbedding g, restrict_id]
    rfl
  by_cases hr : 3 ≤ r
  · obtain ⟨r, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
    exact x.elim
  have := dim_le f
  have := dim_le g
  obtain ⟨rfl, rfl, rfl⟩ : p = 0 ∧ q = 1 ∧ r = 2 := by omega
  have hg := g.strictMono (show (0 : Fin 2) < 1 by decide)
  have hg₁ : g 1 ≠ 0 := ne_of_gt ((Fin.zero_le (g 0)).trans_lt hg)
  by_cases h : f 0 = 0
  · by_cases h' : g 0 = 0 <;> simp [restrict, h, h', initial] <;> rfl
  · have h' : f 0 = 1 := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) (f 0) |>.resolve_left h
    simp [restrict, h', hg₁]
    rfl

/-- **Ordered triangles of the polygonal degree-m attachment.**
The coned $m$-gon with all boundary edges identified in their cyclic direction has two vertices,
a common outer loop and radial edges $e_i$. Triangle $i$ has ordered edges $e_i$, the outer
loop, and $e_{i+1}$, indexed cyclically. There are no higher-dimensional simplices. Here
$m>0$; allowing the same formulas with integer indices gives an infinite diagram when $m=0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.9, p. 209, for the finite polygon. -/
@[expose] def model : SemiSimplicialObject (Type 0) where
  obj q := Cells m q.unop.len
  map f := ↾(restrict m (SemiSimplexCategory.homEquiv f.unop))
  map_id _ := by ext x; exact restrict_id m x
  map_comp f g := by
    apply ConcreteCategory.ext_apply
    intro x
    change restrict m (SemiSimplexCategory.homEquiv (g.unop ≫ f.unop)) x = _
    rw [SemiSimplexCategory.homEquiv_comp]
    exact restrict_comp m _ _ x

@[simp] lemma edge_terminal (e : Edge m) : (model m).δ (n := 0) 0 e = true := by rfl
@[simp] lemma edge_initial (e : Edge m) : (model m).δ (n := 0) 1 e = initial m e := by rfl

@[expose] def face (i : ZMod m) (k : Fin 3) : Edge m :=
  (model m).δ (n := 1) k i

@[simp] lemma face_zero (i : ZMod m) : face m i 0 = none := by rfl
@[simp] lemma face_one (i : ZMod m) : face m i 1 = some (i + 1) := by rfl
@[simp] lemma face_two (i : ZMod m) : face m i 2 = some i := by rfl

end AlgebraicTopology.PolygonAttachment
