/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.TropicalPolynomial
import Mathlib.Data.Fin.VecNotation

/-!
# The standard tropical line

For any additive valuation `ℚ → WithTop ℝ`, the tropicalization of `1 + X + Y` has value
`min 0 (min (w 0) (w 1))`, bends at the origin, and has the standard triangle as a subdivision
cell. For a Laurent monomial, the subdivision covers just its exponent, even in zero variables.
-/

namespace MathlibExtTest.AlgebraicGeometry.TropicalPolynomial

open MathlibExt.AlgebraicGeometry.TropicalVarietyWanted

private abbrev ex : Fin 2 → ℤ := ![1, 0]
private abbrev ey : Fin 2 → ℤ := ![0, 1]

private noncomputable def line : LaurentPoly ℚ 2 :=
  AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single ex 1 + AddMonoidAlgebra.single ey 1

private lemma coeff_line (u : Fin 2 → ℤ) :
    line.coeff u = if u ∈ ({0, ex, ey} : Finset (Fin 2 → ℤ)) then 1 else 0 := by
  have h₁ : (0 : Fin 2 → ℤ) ≠ ex := by decide
  have h₂ : (0 : Fin 2 → ℤ) ≠ ey := by decide
  have h₃ : ex ≠ ey := by decide
  simp only [line, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all
  tauto

private lemma line_support : line.coeff.support = {0, ex, ey} := by
  ext u
  rw [Finsupp.mem_support_iff, coeff_line]
  split_ifs <;> simp_all

private lemma line_ne : line ≠ 0 := by
  intro h
  have h₀ : (0 : Fin 2 → ℤ) ∈ line.coeff.support := by simp [line_support]
  simp [h] at h₀

variable (v : AddValuation ℚ (WithTop ℝ))

private lemma line_term (w : Fin 2 → ℝ) (u : Fin 2 → ℤ) (hu : u ∈ line.coeff.support) :
    tropTerm v line w u = ((u 0 : ℝ) * w 0 + (u 1 : ℝ) * w 1 : ℝ) := by
  rw [line_support] at hu
  simp [tropTerm, coeff_line, hu, Fin.sum_univ_two]

-- The value is the minimum of the three distinct affine pieces, not a sum of them.
example (w : Fin 2 → ℝ) :
    (tropicalPolynomial v line line_ne).1 w = min 0 (min (w 0) (w 1)) := by
  obtain ⟨hle, u, hu, he⟩ := (tropicalPolynomial v line line_ne).2.1 w
  have bound i (hi : i ∈ line.coeff.support) : (tropicalPolynomial v line line_ne).1 w ≤
      (i 0 : ℝ) * w 0 + (i 1 : ℝ) * w 1 := by
    simpa only [line_term v w i hi, WithTop.untopD_coe] using hle i hi
  rw [line_term v w u hu, WithTop.untopD_coe] at he
  refine le_antisymm (le_min ?_ (le_min ?_ ?_)) ?_
  · simpa using bound 0 (by simp [line_support])
  · simpa [ex] using bound ex (by simp [line_support])
  · simpa [ey] using bound ey (by simp [line_support])
  · rw [he]
    simp only [line_support, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> simp [ex, ey]

-- At the origin the constant and X pieces tie; indeed all three weights vanish.
example : ¬ DifferentiableAt ℝ (tropicalPolynomial v line line_ne).1 0 := by
  change 0 ∈ {w | ¬ DifferentiableAt ℝ (tropicalPolynomial v line line_ne).1 w}
  rw [(tropicalPolynomial v line line_ne).2.2.2.2.1]
  have h (u) (hu : u ∈ line.coeff.support) : tropTerm v line 0 u = 0 := by
    simp [line_term v 0 u hu]
  have h₀ : (0 : Fin 2 → ℤ) ∈ line.coeff.support := by simp [line_support]
  have hx : ex ∈ line.coeff.support := by simp [line_support]
  exact ⟨0, h₀, ex, hx, by decide, (h _ h₀).trans (h _ hx).symm,
    fun u hu ↦ ((h _ h₀).trans (h u hu).symm).le⟩

-- The whole standard triangle, not just its three vertices, is one subdivision cell.
example : convexHull ℝ ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) ∈
    regularNewtonSubdivision v line := by
  let vertices : Set (Fin 2 → ℝ) := {0, ![1, 0], ![0, 1]}
  let incl := LinearMap.inl ℝ (Fin 2 → ℝ) ℝ
  let cast (u : Fin 2 → ℤ) (i : Fin 2) := (u i : ℝ)
  have cast₀ : cast 0 = 0 := by ext i; simp [cast]
  have castX : cast ex = ![1, 0] := by ext i; fin_cases i <;> norm_num [cast, ex]
  have castY : cast ey = ![0, 1] := by ext i; fin_cases i <;> norm_num [cast, ey]
  have flat : liftedSupport v line = incl '' vertices := by
    ext p
    constructor
    · rintro ⟨u, hu, hx, hz⟩
      rw [line_support] at hu
      have hzero : p.2 = 0 := by simpa [coeff_line, hu] using hz
      refine ⟨p.1, ?_, Prod.ext rfl hzero.symm⟩
      rw [funext hx]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      change cast u ∈ vertices
      rcases hu with rfl | rfl | rfl <;> simp [cast₀, castX, castY, vertices]
    · rintro ⟨x, hx, rfl⟩
      have lift (u : Fin 2 → ℤ) (hu : u ∈ line.coeff.support) :
          incl (cast u) ∈ liftedSupport v line := by
        refine ⟨u, hu, fun _ ↦ rfl, ?_⟩
        rw [line_support] at hu
        simp [incl, coeff_line, hu]
      rcases hx with rfl | rfl | hx
      · exact cast₀ ▸ lift 0 (by simp [line_support])
      · exact castX ▸ lift ex (by simp [line_support])
      · obtain rfl : x = ![0, 1] := hx
        exact castY ▸ lift ey (by simp [line_support])
  have base : convexHull ℝ (liftedSupport v line) = incl '' convexHull ℝ vertices := by
    rw [flat, incl.image_convexHull]
  have cylinder (p : (Fin 2 → ℝ) × ℝ) : p ∈ liftedPolyhedron v line ↔
      p.1 ∈ convexHull ℝ vertices ∧ 0 ≤ p.2 := by
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      obtain ⟨x, hx, rfl⟩ := base ▸ hs
      simpa [incl] using And.intro hx ht
    · rintro ⟨hx, hz⟩
      exact ⟨incl p.1, base ▸ ⟨p.1, hx, rfl⟩, p.2, hz, by simp [incl]⟩
  let F := {p ∈ liftedPolyhedron v line | p.2 = 0}
  have h₀ : (0 : Fin 2 → ℝ) ∈ convexHull ℝ vertices := subset_convexHull ℝ _ (by simp [vertices])
  refine ⟨F, ⟨LinearMap.snd ℝ _ ℝ, 0, rfl, fun p hp ↦ ((cylinder p).mp hp).2,
    zero_lt_one, (0, 0), (cylinder _).mpr ⟨h₀, le_rfl⟩, rfl⟩, ?_⟩
  ext x
  exact ⟨fun hx ↦ ⟨(x, 0), ⟨(cylinder _).mpr ⟨hx, le_rfl⟩, rfl⟩, rfl⟩,
    fun ⟨p, hp, he⟩ ↦ he ▸ ((cylinder p).mp hp.1).1⟩

/-- The subdivision of a monomial covers just its exponent, even in zero variables. -/
public theorem sUnion_subdivision_single {n : ℕ} (u : Fin n → ℤ) :
    Set.sUnion (regularNewtonSubdivision v (AddMonoidAlgebra.single u (1 : ℚ))) =
      {fun i ↦ (u i : ℝ)} := by
  have hf : (AddMonoidAlgebra.single u (1 : ℚ) : LaurentPoly ℚ n) ≠ 0 := by simp
  rw [(tropicalPolynomial v _ hf).2.2.2.2.2.1]
  delta newtonPolytope
  simp [AddMonoidAlgebra.coeff_single, Finsupp.support_single]

end MathlibExtTest.AlgebraicGeometry.TropicalPolynomial
