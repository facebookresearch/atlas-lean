/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.Transfer.MonomialInvariants.Grading
public import MathlibExt.AlgebraicTopology.Transfer.SimplicialOrbits
public import Mathlib.RepresentationTheory.Homological.Resolution
public import Mathlib.CategoryTheory.Action.Monoidal
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Weighted cohomology coordinates after finite orbit descent

Use the standard simplicial $EG$ for the free replacement. The comparison takes the
upstairs polynomial coordinates as input, not a presentation of the invariant subalgebra
and not any hypotheses on the cohomology of the orbit quotient.
-/

public noncomputable section
open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial
open SimplicialOrbitTransfer MvPolynomial
namespace MonomialTransfer

variable {G : Type} [Group G]
abbrev freeSpace (Y : Space G) : Space G := Y ⊗ classifyingSpaceUniversalCover G
abbrev borel (Y : Space G) := quotient (freeSpace Y)

/-- **The diagonal action in the simplicial Borel construction is free on every simplex.**
For a simplicial group action, multiply the simplicial set by the standard homogeneous
$EG$ with its diagonal action. A translate of a simplex remembers the translating element
already in the first group coordinate, regardless of stabilizers in the original action.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.6, printed p. 325, for the free replacement
before transfer. The degreewise simplicial statement is derived here. -/
lemma free_translate (Y : Space G) (m : SimplexCategoryᵒᵖ) (x : ((freeSpace Y).obj m).V) :
    Function.Injective (fun g : G => ((freeSpace Y).obj m).ρ g x) := by
  intro a b e; exact mul_right_cancel (congrArg (fun y : ((freeSpace Y).obj m).V => y.2 0) e :
    a * x.2 0 = b * x.2 0)

variable {p n d : ℕ} [hp : Fact p.Prime]
abbrev W (p n d : ℕ) [Fact p.Prime] := GroupOf (Fin n) (ZMod p) d
abbrev FieldPoly (p n : ℕ) := P (Fin n) (ZMod p)
abbrev Input (p n t : ℕ) := homogeneousSubmodule (Fin n) (ZMod p) t
abbrev Output (p n d t : ℕ) := weightedHomogeneousSubmodule (ZMod p) (weight d : Fin n → ℕ) t

private lemma finiteW [NeZero d] : Finite (W p n d) := Finite.of_equiv
  (Diag (Fin n) (ZMod p) d × Equiv.Perm (Fin n)) SemidirectProduct.equivProd.symm

variable (X : Space (W p n d)) (t : ℕ)
variable (up : H (ZMod p) (forgetSpace X) (2 * t) ≃ₗ[ZMod p] Input p n t)
-- Pullbacks form a right action; use the inverse for our left monomial substitution.
variable (cov : ∀ (g : W p n d) z, (up (moved X (ZMod p) (2 * t) g z)).val = subst g⁻¹ (up z).val)

private def restrictionPoly : H (ZMod p) (quotient X) (2 * t) →ₗ[ZMod p] FieldPoly p n :=
  (Input p n t).subtype.comp (up.toLinearMap.comp (restriction X (ZMod p) (2 * t)))

include cov in
private lemma restrict_range [NeZero d] (div : d ∣ p - 1) (tame : n < p) :
    Function.Injective (restrictionPoly X t up) ∧ ∀ q : FieldPoly p n,
    q ∈ (restrictionPoly X t up).range ↔ q.IsHomogeneous t ∧ q ∈ fixed (Fin n) (ZMod p) d := by
  have := finiteW (p := p) (n := n) (d := d); let _ := Fintype.ofFinite (W p n d)
  have h := (tame_order p n d div).mpr tame; rw [Nat.card_eq_fintype_card] at h
  obtain ⟨inj, ran⟩ := restriction_range X (ZMod p) h (2 * t)
  refine ⟨Subtype.val_injective.comp (up.injective.comp inj), ?_⟩; intro q; constructor
  · rintro ⟨z, rfl⟩; refine ⟨(up _).property, (fixed_iff _).mpr (fun g => ?_)⟩
    have he := cov g⁻¹ (restriction X (ZMod p) (2 * t) z)
    rw [inv_inv, restrict_fixed] at he; exact he.symm
  · rintro ⟨grade, fix⟩; let z := up.symm ⟨q, grade⟩
    have hz : (up z).val = q := congrArg Subtype.val (up.apply_symm_apply _)
    have h : z ∈ (restriction X (ZMod p) (2 * t)).range := (ran z).mpr fun g => up.injective
      (Subtype.ext (by rw [cov, hz]; exact (fixed_iff _).mp fix g⁻¹))
    obtain ⟨v, hv⟩ := h; exact ⟨v, (congrArg (fun a => (up a).val) hv).trans hz⟩

private def built (div : d ∣ p - 1) (tame : n < p) :
    {e : H (ZMod p) (quotient X) (2 * t) ≃ₗ[ZMod p] Output p n d t //
      ∀ z, polys (ZMod p) n d (e z).val = (up (restriction X _ _ z)).val} := by
  have hd := Nat.pos_of_dvd_of_pos div (show 0 < p - 1 by have := hp.out.two_le; omega)
  have : NeZero d := ⟨hd.ne'⟩
  let e := presentation (Fin n) (ZMod p) d (Fintype.card_fin n) (prime_root p d div).choose_spec
  obtain ⟨inj, ran⟩ := restrict_range X t up cov div tame
  let f := restrictionPoly X t up
  let g := f.codRestrict (fixed (Fin n) (ZMod p) d).toSubmodule fun x =>
    (ran (f x)).mp ⟨x, rfl⟩ |>.2
  let lin := e.symm.toLinearEquiv.toLinearMap.comp g
  have read (x) : polys (ZMod p) n d (lin x) = f x :=
    (presentation_read ..).symm.trans (congrArg Subtype.val (e.apply_symm_apply (g x)))
  let lin' := lin.codRestrict (Output p n d t) fun x => (graded_iff _ n d hd _ t).mp
    (read x ▸ (up (restriction X _ _ x)).property)
  refine ⟨LinearEquiv.ofBijective lin' ⟨fun {x y} he => inj ((read x).symm.trans
    ((congrArg (fun a : Output p n d t => polys (ZMod p) n d a.val) he).trans (read y))), ?_⟩, read⟩
  intro w
  have fixedW := (e w.val).property
  have gradeW := (graded_iff _ n d hd w.val t).mpr w.property
  obtain ⟨x, hx⟩ := (ran _).mpr ⟨gradeW, (presentation_read (Fin n) (ZMod p) d (Fintype.card_fin n)
    (prime_root p d div).choose_spec w.val) ▸ fixedW⟩
  refine ⟨x, Subtype.ext (e.injective (Subtype.ext ?_))⟩
  let readE (q : FieldPoly p n) : (e q).val = polys (ZMod p) n d q := presentation_read ..
  rw [readE, readE]; exact (read x).trans hx

/-- **Tame orbit cohomology in the elementary-power coordinates.** Suppose linear coordinates
identify upstairs cohomology in degree $2t$ with homogeneous polynomials of degree $t$ on $n$
variables over the field of $p$ elements. Assume also that in these coordinates pullback by each
group element $g$ is polynomial substitution by $g^{-1}$. If $d$ divides $p-1$ and $n<p$, the
cohomology of the
simplicial orbit quotient in degree $2t$ identifies with weight-$t$ polynomials on generators of
weights $d,2d,\ldots,nd$. No basis or transfer formula on the quotient is needed as an input.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.6, printed p. 325, for transfer from the product
of Prüfer classifying spaces. The comparison from given upstairs coordinates is derived here. -/
def descent (div : d ∣ p - 1) (tame : n < p) :
    H (ZMod p) (quotient X) (2 * t) ≃ₗ[ZMod p] Output p n d t := (built X t up cov div tame).val

lemma descent_read (div : d ∣ p - 1) (tame : n < p) (z : H (ZMod p) (quotient X) (2 * t)) :
    polys (ZMod p) n d (descent X t up cov div tame z).val =
      (up (restriction X (ZMod p) (2 * t) z)).val := (built X t up cov div tame).property z

end MonomialTransfer
