/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimplyReducible.CharacterCounts
public import MathlibExt.RepresentationTheory.FourierTransformFiniteGroup
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index

/-!
# Restriction to the stabilizer of a simple character

For a finite group, the regular character bounds the degree of any simple containing
a fixed type on restriction. For the inertia subgroup we get the opposite
inequality by counting conjugates. A character average gives the exact degree
of the inertia piece.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory BurnsidePaqb Finset

namespace SimplyReducible

variable {G H : Type} [Group G] [Group H]

section Restrict

variable [Fintype G]

/-- For a homomorphism `f : H → G` of finite groups, the dimension of the space of
`H`-equivariant maps from `W` into the pullback of `V` is the sum of those dimensions
for the simple constituents of `V`, counted with multiplicity. -/
theorem sum_pull [Finite H] (f : H →* G) (V : FDRep ℂ G) (W : FDRep ℂ H) :
    ∑ i : Irr G, pair V (rep i) * pair (pull f (rep i)) W = pair (pull f V) W :=
  pair_of_expansion _ _ _ _ (fun g => expand_char V (f g))

omit [Fintype G] in
/-- The pullback of a simple complex representation along a surjective homomorphism of finite
groups is simple. -/
theorem simple_pull [Finite G] [Finite H] {f : G →* H} (hf : Function.Surjective f)
    (W : FDRep ℂ H) [Simple W] : Simple (pull f W) :=
  (FDRep.simple_iff_end_is_rank_one _).mpr ((pair_pull hf W W).trans (pair_self W))

/-- For a finite group `G` and subgroup `H`, sum the dimensions of the spaces of
`H`-equivariant maps from `W` into the restricted simples of `G`, weighted by the degrees
of those simples. The result is the index times the dimension of `W`. -/
theorem regular_sum (H : Subgroup G) (W : FDRep ℂ H) :
    ∑ i : Irr G, deg (rep i) * pair (pull H.subtype (rep i)) W = H.index * deg W := by
  classical
  let _ := Fintype.ofFinite H
  apply Nat.cast_injective (R := ℂ)
  simp only [Nat.cast_sum, Nat.cast_mul, pair, ← FDRep.scalar_product_char_eq_finrank_equivariant,
    char_pull]
  simp_rw [mul_left_comm (deg _ : ℂ) (Nat.card H : ℂ)⁻¹, ← mul_sum]
  conv_lhs => enter [2, 2, i]; rw [mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, ← sum_mul]
  rw [sum_eq_single (1 : H)]
  · simp only [map_one, inv_one, FDRep.char_one]
    have h : ∑ i : Irr G, (deg (rep i) : ℂ) * (deg (rep i) : ℂ) = Nat.card G := by
      simpa only [Irr.charFun_one, sq, Fintype.card_eq_nat_card, deg, rep] using sum_deg_sq G
    rw [h, ← H.index_mul_card, Nat.cast_mul, mul_comm (H.index : ℂ), mul_assoc,
      inv_mul_cancel_left₀ (NeZero.ne _)]
  · intro h _ hn
    have ht : H.subtype h ≠ 1 := fun e => hn (Subtype.ext e)
    have hz := regular_character_vanishes G (H.subtype h) ht
    simp only [deg, rep, Irr.charFun_repBundle, ← Irr.charFun_one, hz, zero_mul]
  · simp

end Restrict

variable {N : Subgroup G} [N.Normal]

/-- The subgroup stabilizing the character of `U` under conjugation on the normal subgroup `N`. -/
def inertia (U : FDRep ℂ N) : Subgroup G where
  carrier := {g | ∀ t : N, U.character (MulAut.conjNormal g t) = U.character t}
  one_mem' := by intro t; rw [map_one]; rfl
  mul_mem' := by
    intro g h hg hh t
    rw [map_mul, MulAut.mul_apply, hg, hh]
  inv_mem' := by
    intro g hg t
    have h := hg (MulAut.conjNormal g⁻¹ t)
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h
    exact h.symm

/-- A normal subgroup `N` lies in the stabilizer of the character of every complex representation
`U` of `N` under conjugation. -/
theorem le_inertia (U : FDRep ℂ N) : N ≤ inertia U := by
  intro g hg t
  change U.character (MulAut.conjNormal (↑(⟨g, hg⟩ : N) : G) t) = _
  rw [MulAut.conjNormal_val]
  exact FDRep.char_conj U t ⟨g, hg⟩

/-- Inclusion of the normal subgroup in the inertia subgroup. -/
abbrev inside (U : FDRep ℂ N) := Subgroup.inclusion (le_inertia U)

/-- For a representation `U` of a normal subgroup `N`, the inclusion of `N` in the inertia
subgroup of `U` commutes with conjugation by every element of that inertia subgroup. -/
theorem inside_conj (U : FDRep ℂ N) (h : inertia U) (t : N) :
    inside U (MulAut.conjNormal h.val t) = h * inside U t * h⁻¹ := rfl

section Average

variable [Fintype N]

private def averageOp (U Y : FDRep ℂ N) : Module.End ℂ Y :=
  (Nat.card N : ℂ)⁻¹ • ∑ t : N, U.character t⁻¹ • Y.ρ t

omit [N.Normal] in
private theorem trace_average (U Y : FDRep ℂ N) :
    LinearMap.trace ℂ Y (averageOp U Y) = (pair Y U : ℂ) := by
  rw [pair, ← FDRep.scalar_product_char_eq_finrank_equivariant, averageOp, map_smul,
    map_sum, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

private theorem average_comm (U : FDRep ℂ N) (X : FDRep ℂ (inertia U)) (h : inertia U) :
    averageOp U (pull (inside U) X) * X.ρ h = X.ρ h * averageOp U (pull (inside U) X) := by
  change ((Nat.card N : ℂ)⁻¹ • ∑ t : N, U.character t⁻¹ • X.ρ (inside U t)) * X.ρ h =
    X.ρ h * ((Nat.card N : ℂ)⁻¹ • ∑ t : N, U.character t⁻¹ • X.ρ (inside U t))
  rw [smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum]
  congr 1
  symm
  refine Fintype.sum_equiv (MulAut.conjNormal h.val : MulAut N).toEquiv _ _ fun t => ?_
  change X.ρ h * _ =
    U.character (MulAut.conjNormal h.val t)⁻¹ • X.ρ (inside U (MulAut.conjNormal h.val t)) * X.ρ h
  rw [← map_inv, h.property, inside_conj, smul_mul_assoc, mul_smul_comm, ← map_mul,
    ← map_mul, inv_mul_cancel_right]

omit [N.Normal] in
private theorem average_scalar (U Y : FDRep ℂ N) [Simple U] (h : 0 < pair Y U)
    {c : ℂ} (he : averageOp U Y = c • 1) : averageOp U U = c • 1 := by
  let := irreducible_of_simple_fdrep N U
  rw [pair_intertwining] at h
  have : Nontrivial (Representation.IntertwiningMap U.ρ Y.ρ) := Module.finrank_pos_iff.mp h
  obtain ⟨u, hu⟩ := exists_ne (0 : Representation.IntertwiningMap U.ρ Y.ρ)
  apply LinearMap.ext
  intro v
  apply (Representation.IsIrreducible.injective_or_eq_zero u).resolve_right hu
  have e : u (averageOp U U v) = averageOp U Y (u v) := by
    simp only [averageOp, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
      Representation.IntertwiningMap.isIntertwining]
  rw [e, he, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  rfl

end Average

open MathlibExt.RepresentationTheory.FourierTransformFiniteGroup

/-- If a simple representation of a normal subgroup of a finite group occurs
in a simple representation of its inertia subgroup, the latter's degree is
the multiplicity times the former's degree. -/
theorem inertia_deg [Finite G] (U : FDRep ℂ N) [Simple U]
    (X : FDRep ℂ (inertia U)) [Simple X] (h : 0 < pair (pull (inside U) X) U) :
    deg X = pair (pull (inside U) X) U * deg U := by
  let _ := Fintype.ofFinite N
  let := irreducible_of_simple_fdrep _ X
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute X.ρ _ (average_comm U X)
  have hu := trace_average U U
  have hx := trace_average U (pull (inside U) X)
  rw [average_scalar U _ h hc, map_smul, LinearMap.trace_one, smul_eq_mul, pair_self,
    Nat.cast_one] at hu
  rw [hc, map_smul, LinearMap.trace_one, smul_eq_mul] at hx
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_mul, ← hx]
  change (deg X : ℂ) = c * deg X * deg U
  rw [mul_comm c, mul_assoc, show c * (deg U : ℂ) = 1 from hu, mul_one]

variable [Finite G] (U : FDRep ℂ N) [Simple U]

private def conjugateClass (g : G) : Irr N :=
  let e : MulAut N := MulAut.conjNormal g⁻¹
  Quotient.mk (BurnsidePaqb.Simple.isoSetoid N)
    ⟨pull e.toMonoidHom U, simple_pull (f := e.toMonoidHom) e.surjective U⟩

private theorem conjugate_char (g : G) (t : N) :
    (rep (conjugateClass U g)).character t = U.character (MulAut.conjNormal g⁻¹ t) := by
  rw [rep, Irr.charFun_repBundle]
  rfl

private theorem conjugate_inj :
    Function.Injective (fun q : G ⧸ inertia U => conjugateClass U q.out) := by
  intro p q h
  rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' q, QuotientGroup.eq]
  intro t
  have e := congrArg (fun i => (rep i).character (MulAut.conjNormal q.out t)) h
  dsimp only at e
  rw [conjugate_char, conjugate_char, ← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul,
    ← map_mul, inv_mul_cancel, map_one] at e
  exact e

private theorem conjugate_deg (g : G) : deg (rep (conjugateClass U g)) = deg U := by
  apply Nat.cast_injective (R := ℂ)
  rw [deg, deg, ← FDRep.char_one, ← FDRep.char_one, conjugate_char, map_one]

private theorem conjugate_pair (V : FDRep ℂ G) (g : G) :
    pair (pull N.subtype V) (rep (conjugateClass U g)) = pair (pull N.subtype V) U := by
  let e : MulAut N := MulAut.conjNormal g⁻¹
  refine Eq.trans ?_ (pair_pull (f := e.toMonoidHom) e.surjective (pull N.subtype V) U)
  apply pair_congr
  intro t
  simp only [char_pull, conjugate_char, e, MulEquiv.coe_toMonoidHom,
    Subgroup.coe_subtype, MulAut.conjNormal_apply, FDRep.char_conj]

/-- The dimension of a finite group representation `V` is at least the inertia index
of a simple normal type `U` times its multiplicity on restriction times its degree. -/
theorem orbit_bound (V : FDRep ℂ G) :
    (inertia U).index * (pair (pull N.subtype V) U * deg U) ≤ deg V := by
  classical
  let _ := Fintype.ofFinite N
  let _ := Fintype.ofFinite (G ⧸ inertia U)
  let f : (G ⧸ inertia U) ↪ Irr N := ⟨_, conjugate_inj U⟩
  let a (i : Irr N) := deg (rep i) * pair (pull N.subtype V) (rep i)
  calc
    _ = ∑ i ∈ univ.map f, a i := by
      rw [sum_map]
      simp only [a, f, Function.Embedding.coeFn_mk, conjugate_deg, conjugate_pair,
        sum_const, card_univ, smul_eq_mul, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      rw [mul_comm (deg U)]
    _ ≤ ∑ i, a i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := sum_deg (pull N.subtype V)

omit [N.Normal] in
private theorem exists_pair_pull [Finite H] (f : G →* H) (V : FDRep ℂ H)
    (W : FDRep ℂ G) (h : 0 < pair (pull f V) W) :
    ∃ i : Irr H, 0 < pair V (rep i) ∧ 0 < pair (pull f (rep i)) W := by
  let _ := Fintype.ofFinite H
  rw [← sum_pull] at h
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨i, Nat.pos_of_ne_zero (left_ne_zero_of_mul hi),
    Nat.pos_of_ne_zero (right_ne_zero_of_mul hi)⟩

/-- For a finite group, if a simple `U` of a normal subgroup occurs in the restriction
of a simple `V`, there is a simple `X` of the inertia subgroup of `U` containing `U` on
restriction, such that the degree of `V` equals the inertia index times the degree of `X`. -/
theorem exists_piece (i : Irr G) (h : 0 < pair (pull N.subtype (rep i)) U) :
    ∃ X : FDRep ℂ (inertia U), Simple X ∧ 0 < pair (pull (inside U) X) U ∧
      deg (rep i) = (inertia U).index * deg X := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (inertia U)
  let V := pull (inertia U).subtype (rep i)
  obtain ⟨j, hj, hu⟩ := exists_pair_pull (inside U) V U h
  refine ⟨rep j, inferInstance, hu, le_antisymm ?_ ?_⟩
  · rw [← regular_sum]
    exact (Nat.le_mul_of_pos_right _ hj).trans (single_le_sum
      (f := fun l => deg (rep l) * pair (pull (inertia U).subtype (rep l)) (rep j))
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  · rw [inertia_deg U (rep j) hu]
    refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)) (orbit_bound U (rep i))
    change pair (pull (inside U) (rep j)) U ≤ pair (pull (inside U) V) U
    rw [← sum_pull (inside U) V]
    exact (Nat.le_mul_of_pos_left _ hj).trans (single_le_sum
      (f := fun l => pair V (rep l) * pair (pull (inside U) (rep l)) U)
      (fun _ _ => Nat.zero_le _) (mem_univ j))

end SimplyReducible
