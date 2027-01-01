/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGCoherentPosetIndex.Faces

/-!
# Homogeneous morphism spaces

The degree-`r` morphisms are spanned inside the string algebra by the words with the
specified endpoints and degree. Their basis is inherited from the ambient monoid basis.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.DGCoherentPosetIndex

open DGCoherentIndexModels

variable {J k : Type*} [Field k] [PartialOrder J] {a b c : J} {p q n : ℤ}

/-- A word regarded as a single monomial in the ambient algebra. -/
def monomial (w : Word J a b) : Strings k J := atom (encode w)

/-- The subspace of morphisms with fixed endpoints and degree. -/
def space (k : Type*) [Field k] (a b : J) (r : ℤ) : Submodule k (Strings k J) :=
  Submodule.span k (Set.range fun w : {w : Word J a b // w.degree = r} ↦ monomial w.val)

/-- Distinct homogeneous words are distinct elements of the ambient string basis. -/
theorem wordIndependent (k : Type*) [Field k] (a b : J) (r : ℤ) :
    LinearIndependent k (fun w : {w : Word J a b // w.degree = r} ↦
      (monomial w.val : Strings k J)) := by
  let f (w : {w : Word J a b // w.degree = r}) := FreeMonoid.ofList (encode w.val)
  let B := MonoidAlgebra.basis (FreeMonoid (J ⊕ J)) k
  change LinearIndependent k (B ∘ f)
  exact B.linearIndependent.comp f fun _ _ h ↦
    Subtype.ext (encode_injective (congrArg FreeMonoid.toList h))

/-- The free word basis of the homogeneous morphism space. -/
def wordBasis (k : Type*) [Field k] (a b : J) (r : ℤ) :
    Module.Basis {w : Word J a b // w.degree = r} k (space k a b r) :=
  Module.Basis.span (wordIndependent k a b r)

/-- A native word evaluates in its prescribed degree. -/
theorem monomial_mem (w : Word J a b) (h : w.degree = p) : monomial w ∈ space k a b p :=
  Submodule.subset_span ⟨⟨w, h⟩, rfl⟩

/-- A single chain, including a single edge, evaluates in minus its internal length. -/
theorem segment_mem {m : ℕ} (g : Generator J a b m) :
    atom (segment g) ∈ space k a b (-(m : ℤ)) := by
  simpa [monomial, encode] using
    monomial_mem (k := k) (.cons g (.nil b)) (by simp [Word.degree] : _ = -(m : ℤ))

/-- Multiplication restricts to the spaces of composable words. -/
theorem mul_mem_space (h : p + q = n) {x y : Strings k J} (hx : x ∈ space k a b p)
    (hy : y ∈ space k b c q) : x * y ∈ space k a c n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w, hw⟩, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨t, ht⟩, rfl⟩ := hy
      simpa only [monomial, encode_concatenate, atom, FreeMonoid.ofList_append, map_mul] using
        monomial_mem (k := k) (concatenate w t) (by simpa only [degree_concatenate, hw, ht] using h)
    | zero => simp
    | add y z _ _ hy hz => simpa only [mul_add] using (space k a c n).add_mem hy hz
    | smul r y _ hy => simpa only [mul_smul_comm] using (space k a c n).smul_mem r hy
  | zero => simp
  | add x z _ _ hx hz => simpa only [add_mul] using (space k a c n).add_mem hx hz
  | smul r x _ hx => simpa only [smul_mul_assoc] using (space k a c n).smul_mem r hx

private theorem boundary_segment_mem {m : ℕ} (g : Generator J a b m) :
    boundary (atom (segment g)) ∈ space k a b (-(m : ℤ) + 1) := by
  cases m with
  | zero =>
    rw [boundary_edge]
    exact Submodule.zero_mem _
  | succ m =>
    rw [boundary_segment]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_of_tower_mem
    apply Submodule.sub_mem
    · convert segment_mem (k := k) (g.face i) using 2; omega
    · exact mul_mem_space (by omega) (segment_mem (g.prefix i)) (segment_mem (g.suffix i))

private theorem boundary_monomial_mem (w : Word J a b) :
    boundary (monomial w) ∈ space k a b (w.degree + 1) := by
  induction w with
  | nil a =>
    change boundary (1 : Strings k J) ∈ _
    simp
  | cons g w ih =>
    simp only [monomial, encode, atom, FreeMonoid.ofList_append, map_mul]
    rw [boundary_atom_mul]
    apply Submodule.add_mem
    · exact mul_mem_space (by simp [Word.degree]; omega) (boundary_segment_mem g)
        (monomial_mem w rfl)
    · apply Submodule.smul_of_tower_mem
      exact mul_mem_space (by simp [Word.degree, add_assoc]) (segment_mem g) ih

/-- The boundary preserves endpoints and increases cohomological degree by one. -/
theorem boundary_mem_space {x : Strings k J} (hx : x ∈ space k a b p) :
    boundary x ∈ space k a b (p + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w, rfl⟩, rfl⟩ := hx
    exact boundary_monomial_mem w
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using (space k a b _).add_mem hx hy
  | smul r x _ hx => simpa only [map_smul] using (space k a b _).smul_mem r hx

/-- Homogeneous Leibniz rule for the word spaces. -/
theorem boundary_mul {x : Strings k J} (hx : x ∈ space k a b p) (y : Strings k J) :
    boundary (x * y) = boundary x * y + p.negOnePow • (x * boundary y) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w, rfl⟩, rfl⟩ := hx
    simpa only [monomial, degree_eq_neg_countP, Int.negOnePow_neg, Units.smul_def,
      Int.coe_negOnePow_natCast] using boundary_atom_mul (encode w) y
  | zero => simp
  | add x z _ _ hx hz => simp only [add_mul, map_add, smul_add, hx, hz]; abel
  | smul r x _ hx => simp only [smul_mul_assoc, map_smul, hx, smul_add, smul_comm p.negOnePow r]

end MathlibExt.CategoryTheory.DGCoherentPosetIndex
