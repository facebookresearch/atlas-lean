/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BurnsidePaqb.CharacterOrthogonality
public import MathlibExt.RepresentationTheory.CharacterInnerProduct

/-!
# Counting constituents of complex representations

We use the finite family of representatives from `BurnsidePaqb`. Evaluating
`BurnsidePaqb.classfun_expand` at the identity counts degrees. Pairing the same
expansion with a second character counts equivariant maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory BurnsidePaqb Finset

namespace SimplyReducible

variable {G H : Type} [Group G] [Group H]

/-- The chosen simple representation in an isomorphism class. -/
abbrev rep (i : Irr G) : FDRep ℂ G := (Irr.repBundle G i).1

/-- The chosen representative of each isomorphism class of simple complex representations is
simple. -/
instance simpleRep (i : Irr G) : Simple (rep i) := (Irr.repBundle G i).2

/-- Dimension of a complex representation. -/
abbrev deg (V : FDRep ℂ G) := Module.finrank ℂ V

/-- Dimension of the space of equivariant maps from `W` to `V`. This counts copies
of `W` in `V` when the group is finite and `W` is simple. -/
abbrev pair (V W : FDRep ℂ G) := Module.finrank ℂ (W ⟶ V)

/-- Pullback along a group homomorphism, with unchanged underlying space. -/
abbrev pull (f : G →* H) (V : FDRep ℂ H) : FDRep ℂ G := FDRep.of (V.ρ.comp f)

/-- The contragredient representation. -/
abbrev contr (V : FDRep ℂ G) : FDRep ℂ G := FDRep.of (Representation.dual V.ρ)

/-- For a homomorphism `f : G →* H`, the character of the pullback of an `H`-representation `V` at
`g` is the character of `V` at `f g`. -/
theorem char_pull (f : G →* H) (V : FDRep ℂ H) (g : G) :
    (pull f V).character g = V.character (f g) := rfl

/-- The representative of the trivial class of a finite group has constant
character one, by `BurnsidePaqb.Irr.charFun_triv`. -/
theorem char_triv [Fintype G] (g : G) : (rep (Irr.triv G)).character g = 1 := by
  rw [rep, Irr.charFun_repBundle, Irr.charFun_triv]

/-- The representative of the trivial class of a finite group has degree one,
by evaluating `BurnsidePaqb.Irr.charFun_triv` at the identity. -/
theorem deg_triv [Fintype G] : deg (rep (Irr.triv G)) = 1 := by
  apply Nat.cast_injective (R := ℂ)
  rw [deg, ← FDRep.char_one, char_triv, Nat.cast_one]

/-- The degree of the tensor product is the product of the degrees, by
`Module.finrank_tensorProduct` on the underlying complex vector spaces. -/
theorem deg_tensor (V W : FDRep ℂ G) : deg (V ⊗ W) = deg V * deg W :=
  Module.finrank_tensorProduct (R := ℂ) (S := ℂ) (M := ↥V) (M' := ↥W)

/-- Taking the contragredient preserves degree by `Subspace.dual_finrank_eq`. -/
theorem deg_contr (V : FDRep ℂ G) : deg (contr V) = deg V :=
  Subspace.dual_finrank_eq

/-- The dimension of the space of morphisms from `W` to `V` in `FDRep ℂ G` equals the complex
dimension of the space of intertwiners from the action on `W` to that on `V`. -/
theorem pair_intertwining (V W : FDRep ℂ G) :
    pair V W = Module.finrank ℂ (Representation.IntertwiningMap W.ρ V.ρ) :=
  (Representation.linHom.invariantsEquivFDRepHom W V).finrank_eq.symm.trans
    (Representation.invariantsEquivIntertwiningMap W.ρ V.ρ).finrank_eq

/-- Pulling back both representations along a surjective group homomorphism preserves the
dimension of the space of equivariant maps from `W` to `V`. -/
theorem pair_pull {f : G →* H} (hf : Function.Surjective f) (V W : FDRep ℂ H) :
    pair (pull f V) (pull f W) = pair V W := by
  have h : (Representation.linHom (W.ρ.comp f) (V.ρ.comp f)).invariants =
      (Representation.linHom W.ρ V.ρ).invariants := by
    ext u
    rw [Representation.mem_invariants, Representation.mem_invariants]
    constructor
    · intro hu x
      obtain ⟨y, rfl⟩ := hf x
      change V.ρ (f y) ∘ₗ u ∘ₗ W.ρ (f y)⁻¹ = u
      rw [← map_inv]
      exact hu y
    · intro hu x
      have e := hu (f x)
      change V.ρ (f x) ∘ₗ u ∘ₗ W.ρ (f x)⁻¹ = u at e
      rw [← map_inv] at e
      exact e
  unfold pair
  rw [← (Representation.linHom.invariantsEquivFDRepHom (pull f W) (pull f V)).finrank_eq,
    ← (Representation.linHom.invariantsEquivFDRepHom W V).finrank_eq]
  exact congrArg (fun p : Submodule ℂ (W →ₗ[ℂ] V) => Module.finrank ℂ p) h

variable [Fintype G]

omit [Fintype G] in
/-- A simple complex representation of a finite group has positive degree by
`CharacterTheory.finrank_pos_of_isIrreducible`. -/
theorem deg_pos [Finite G] (V : FDRep ℂ G) [Simple V] : 0 < deg V := by
  let := irreducible_of_simple_fdrep G V
  exact CharacterTheory.finrank_pos_of_isIrreducible V.ρ

omit [Fintype G] in
/-- For complex representations of a finite group, if `χ_V(g) χ_W(g⁻¹) = χ_X(g) χ_Y(g⁻¹)` for
every `g`, the spaces of equivariant maps from `W` to `V` and from `Y` to `X` have equal
dimension. -/
theorem pair_congr [Finite G] {V W X Y : FDRep ℂ G}
    (h : ∀ g, V.character g * W.character g⁻¹ = X.character g * Y.character g⁻¹) :
    pair V W = pair X Y := by
  let _ := Fintype.ofFinite G
  apply Nat.cast_injective (R := ℂ)
  simp only [pair, ← FDRep.scalar_product_char_eq_finrank_equivariant]
  simp_rw [h]

omit [Fintype G] in
/-- For two complex representations of a finite group, the spaces of equivariant maps in the two
directions have equal dimension. -/
theorem pair_comm [Finite G] (V W : FDRep ℂ G) : pair V W = pair W V := by
  let _ := Fintype.ofFinite G
  apply Nat.cast_injective (R := ℂ)
  simp only [pair, ← FDRep.scalar_product_char_eq_finrank_equivariant]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp [mul_comm]

omit [Fintype G] in
/-- For a finite group the endomorphism space of a simple complex representation has
dimension one, by `FDRep.simple_iff_end_is_rank_one`. -/
theorem pair_self [Finite G] (V : FDRep ℂ G) [Simple V] : pair V V = 1 :=
  (FDRep.simple_iff_end_is_rank_one V).mp inferInstance

omit [Fintype G] in
/-- For two simple classes of a finite group with decidable equality on classes,
the space of equivariant maps between their representatives has dimension one for
equal classes and zero otherwise, by `BurnsidePaqb.charInner_orth`. -/
theorem pair_rep [Finite G] [DecidableEq (Irr G)] (i j : Irr G) :
    pair (rep i) (rep j) = if i = j then 1 else 0 := by
  let _ := Fintype.ofFinite G
  apply Nat.cast_injective (R := ℂ)
  rw [pair, ← FDRep.scalar_product_char_eq_finrank_equivariant]
  simp only [rep, Irr.charFun_repBundle, charInner_orth]
  split_ifs <;> simp_all

/-- For a finite group, `BurnsidePaqb.classfun_expand` expresses the character
of a representation pointwise as the sum of the simple characters weighted by
their multiplicities, using `FDRep.scalar_product_char_eq_finrank_equivariant`. -/
theorem expand_char (V : FDRep ℂ G) (g : G) :
    ∑ i : Irr G, (pair V (rep i) : ℂ) * (rep i).character g = V.character g := by
  have h := congrFun (classfun_expand G (f := V.character) (FDRep.char_conj V)) g
  simpa only [pair, ← FDRep.scalar_product_char_eq_finrank_equivariant, rep,
    Irr.charFun_repBundle, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    using h.symm

/-- For a finite group, the degrees of the simple constituents counted with
multiplicity sum to the degree of the representation. This is
`BurnsidePaqb.classfun_expand` at the identity, via `expand_char`. -/
theorem sum_deg (V : FDRep ℂ G) :
    ∑ i : Irr G, deg (rep i) * pair V (rep i) = deg V := by
  apply Nat.cast_injective (R := ℂ)
  simpa only [Nat.cast_sum, Nat.cast_mul, deg, FDRep.char_one, mul_comm] using expand_char V 1

omit [Fintype G] in
/-- For a finite group, a finite pointwise expansion of the character of `V` as a sum
with natural coefficients gives the same expansion of the dimensions of equivariant
maps from a fixed representation `W` into `V`. -/
theorem pair_of_expansion [Finite G] {ι : Type*} [Fintype ι] (V W : FDRep ℂ G)
    (a : ι → ℕ) (U : ι → FDRep ℂ G)
    (h : ∀ g, ∑ i, (a i : ℂ) * (U i).character g = V.character g) :
    ∑ i, a i * pair (U i) W = pair V W := by
  let _ := Fintype.ofFinite G
  apply Nat.cast_injective (R := ℂ)
  simp only [Nat.cast_sum, Nat.cast_mul, pair, ← FDRep.scalar_product_char_eq_finrank_equivariant]
  simp_rw [← h, sum_mul, mul_left_comm (a _ : ℂ) (Nat.card G : ℂ)⁻¹]
  rw [← mul_sum, sum_comm]
  simp_rw [mul_sum, mul_assoc]

/-- For a finite group, the sum over simple classes of the products of their multiplicities in `V`
and `W` equals the dimension of the space of equivariant maps from `W` to `V`. -/
theorem sum_pair (V W : FDRep ℂ G) :
    ∑ i : Irr G, pair V (rep i) * pair W (rep i) = pair V W := by
  simp_rw [pair_comm W (rep _)]
  exact pair_of_expansion V W _ _ (expand_char V)

/-- For a finite group, the dimension of the space of equivariant maps from `X` to `V ⊗ W` is the
sum of the corresponding dimensions for `U ⊗ W` over simple constituents `U` of `V`, counted with
multiplicity. -/
theorem sum_pair_tensor (V W X : FDRep ℂ G) :
    ∑ i : Irr G, pair V (rep i) * pair (rep i ⊗ W) X = pair (V ⊗ W) X := by
  refine pair_of_expansion _ _ _ _ fun g => ?_
  simp only [FDRep.char_tensor, Pi.mul_apply, ← mul_assoc, ← sum_mul, expand_char]

end SimplyReducible
