/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.PrincipalIndexChange

/-!
# Degree and sections of powers of a line bundle

Compute the Euler difference by rational coordinates. Tensoring a frame with
itself multiplies the divisor by the exponent. A nonzero global section gives
an effective representative, which must vanish as a divisor when the degree
is nonpositive.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Module
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor

noncomputable section

namespace MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (.of k))} [IsProper C.hom]
  [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]
  {L : C.left.Modules} {d : Point C →₀ ℤ}

/-- On a smooth proper integral curve over an algebraically closed field the
Euler degree of a line bundle equals the sum of the coefficients of any
representing divisor by `principal_index`. -/
public theorem Represented.degree_eq (hd : Represented L d) (hL : IsLineBundle L) :
    degree C.hom L hL = Finsupp.degree d := by
  obtain ⟨i, _, h⟩ := hd
  obtain ⟨j, _, h₀⟩ := represented_zero C
  rw [degree, h.zeroEquiv.finrank_eq, h.oneEquiv.finrank_eq,
    finrank_cohomology_zero_structureModule, h₀.oneEquiv.finrank_eq, principal_index]
  omega

/-- For a line bundle on a smooth proper integral curve over an algebraically closed
field the degree of its natural tensor power is the exponent times its degree. -/
public theorem power_degree (C : Over (Spec (.of k))) [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] {L : C.left.Modules}
    (hL : IsLineBundle L) (n : ℕ) :
    degree C.hom (power L n) (hL.power n) = n * degree C.hom L hL := by
  obtain ⟨d, hd, hp⟩ := represented_powers (C := C) hL
  rw [(hp n).degree_eq, hd.degree_eq, map_nsmul, nsmul_eq_mul]

/-- On a smooth proper integral curve over an algebraically closed field the
dimension of sections of a line bundle is at least degree plus one minus genus. -/
public theorem sections_lower (C : Over (Spec (.of k))) [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] {L : C.left.Modules}
    (hL : IsLineBundle L) :
    degree C.hom L hL + 1 - (genus C.hom : ℤ) ≤ finrank k (cohomology C.hom L 0) := by
  rw [degree, finrank_cohomology_zero_structureModule, genus]
  omega

/-- An effective divisor representing a line bundle of nonpositive degree on a
smooth proper integral curve over an algebraically closed field is zero. -/
public theorem Represented.effective_eq_zero (hd : Represented L d)
    (hL : IsLineBundle L) (hle : degree C.hom L hL ≤ 0) (he : ∀ x, 0 ≤ d x) : d = 0 := by
  rw [hd.degree_eq, Finsupp.degree_apply] at hle
  by_contra h
  apply hle.not_gt
  apply Finset.sum_pos _ (Finsupp.support_nonempty_iff.mpr h)
  intro x hx
  exact lt_of_le_of_ne (he x) (Ne.symm (Finsupp.mem_support_iff.mp hx))

/-- A line bundle of nonpositive degree on a smooth proper integral curve over
an algebraically closed field has at most one independent global section. -/
public theorem sections_le_one (hL : IsLineBundle L) (hle : degree C.hom L hL ≤ 0) :
    finrank k (cohomology C.hom L 0) ≤ 1 := by
  by_cases h : ∃ s : Γ(L, ⊤), s ≠ 0
  · obtain ⟨s, hs⟩ := h
    obtain ⟨d, hd, he⟩ := represented_effective (C := C) hL s hs
    have eq := hd.effective_eq_zero hL hle he
    subst d
    obtain ⟨i, _, hi⟩ := hd
    obtain ⟨j, _, hj⟩ := represented_zero C
    rw [hi.zeroEquiv.finrank_eq, ← hj.zeroEquiv.finrank_eq,
      finrank_cohomology_zero_structureModule]
  · push Not at h
    have : Subsingleton ((sectionsFunctor C.hom).obj L) :=
      ⟨fun s t => (h s).trans (h t).symm⟩
    rw [cohomology,
      ((sectionsFunctor C.hom).rightDerivedZeroIsoSelf.app L).toLinearEquiv.finrank_eq]
    exact (finrank_zero_of_subsingleton (R := k) (M := (sectionsFunctor C.hom).obj L)).le.trans
      (Nat.zero_le _)

end MathlibExt.AlgebraicGeometry.CurvePrincipalParts
