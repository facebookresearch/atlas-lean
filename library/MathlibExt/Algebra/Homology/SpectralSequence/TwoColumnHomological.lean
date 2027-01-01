/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.SpectralSequence.IncreasingHomologicalCore

/-!
# Finite survivor isomorphisms for two-column homological spectral sequences

Let E be a spectral sequence in an abelian category whose page-r differential has bidegree
(-r,r−1) on ℕ². Assume E^2_{p,q}=0 for all p≥2. These high-column terms remain zero on every
page 2+k. On page r=2+k, outgoing differentials from columns p≤1+k are excluded by the
nonnegative horizontal index, outgoing differentials from columns p≥2 have a zero source, and
every incoming differential has a zero high-column source.

Hence cycles and homology projection identify E^r_{p,q} canonically with its homology and then
with E^{r+1}_{p,q}, in every column p. Their finite composites give E^2_{p,q}≅E^{2+k}_{p,q} for
all k,p,q∈ℕ. The survivor columns zero and one are the special case of interest; in columns p≥2
both sides are zero. The result concerns these specified page coordinates; it does not require a
filtered-complex realization. The category's object and morphism universes are arbitrary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.SpectralSequence.IncreasingHomological

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (E : SpectralSequence C
  (fun r : ℤ => ComplexShape.spectralSequenceNat ⟨-r, r - 1⟩) 1)

/-- Let C be abelian and E a spectral sequence on ℕ² starting at page one, with page-r differential
of bidegree (-r,r−1). This condition is E^2_{p,q}=0 for every p,q∈ℕ with p≥2. It permits
arbitrary second-page objects in columns p=0 and p=1. -/
def IsTwoColumnAtTwo : Prop :=
  ∀ (p q : ℕ), 2 ≤ p → IsZero ((E.page (2 : ℤ)).X (p, q))

/-- Every increasing homological spectral sequence on ℕ² has zero
outgoing differentials on page 2+k from every column p≤1+k.
The allowed target would have negative horizontal index. Columns zero and one on every page
at least two are the special case. -/
theorem page_d_from_survivor_eq_zero
    (k p q : ℕ) (hp : p ≤ 1 + k) (pq' : ℕ × ℕ) :
    (E.page (((2 + k : ℕ) : ℤ))).d (p, q) pq' = 0 := by
  apply (E.page (((2 + k : ℕ) : ℤ))).shape
  intro hrel
  simp only [ComplexShape.spectralSequenceNat_rel_iff] at hrel
  omega

namespace IsTwoColumnAtTwo

variable {E}


/-- Let C be abelian and E an increasing homological spectral sequence indexed by (p,q)∈ℕ², starting
at page one and with page-r differential of bidegree (-r,r−1). Assume E^2_{p,q}=0 whenever p≥2.
For k,p,q∈ℕ with p≥2, the object E^{2+k}_{p,q} is zero. Vanishing propagates because the next
page is the homology of the preceding page at the same bidegree. -/
theorem isZero_page_two_add_X (h : IsTwoColumnAtTwo E)
    (k p q : ℕ) (hp : 2 ≤ p) :
    IsZero ((E.page (((2 + k : ℕ) : ℤ))).X (p, q)) := by
  induction k with
  | zero =>
      simpa only [Nat.add_zero, Nat.cast_ofNat] using h p q hp
  | succ k ih =>
      have hHomology : IsZero
          ((E.page (((2 + k : ℕ) : ℤ))).homology (p, q)) :=
        ShortComplex.isZero_homology_of_isZero_X₂
          (S := (E.page (((2 + k : ℕ) : ℤ))).sc (p, q)) ih
      exact IsZero.of_iso hHomology
        (E.iso (((2 + k : ℕ) : ℤ))
          (((2 + k.succ : ℕ) : ℤ)) (p, q)
          (hrr' := by omega) (hr := by omega)).symm

/-- Let C be abelian and E an increasing homological spectral sequence indexed by (p,q)∈ℕ², starting
at page one and with page-r differential of bidegree (-r,r−1). Assume E^2_{p,q}=0 whenever p≥2.
For all k,p,q∈ℕ and any (a,b)∈ℕ², the differential d_{2+k}:E^{2+k}_{a,b}→E^{2+k}_{p,q} is
zero. If the shape allows the arrow then a=p+2+k≥2, so its source vanishes on that page; all
other arrows are shape-zero. The survivor columns p≤1 are the special case. -/
theorem page_d_to_survivor_eq_zero (h : IsTwoColumnAtTwo E)
    (k p q : ℕ) (pq' : ℕ × ℕ) :
    (E.page (((2 + k : ℕ) : ℤ))).d pq' (p, q) = 0 := by
  by_cases hrel :
      (ComplexShape.spectralSequenceNat
        ⟨-(((2 + k : ℕ) : ℤ)), ((2 + k : ℕ) : ℤ) - 1⟩).Rel pq' (p, q)
  · have hpq' : 2 ≤ pq'.1 := by
      simp only [ComplexShape.spectralSequenceNat_rel_iff] at hrel
      omega
    exact (h.isZero_page_two_add_X k pq'.1 pq'.2 hpq').eq_of_src _ _
  · exact (E.page (((2 + k : ℕ) : ℤ))).shape pq' (p, q) hrel

/-- Let C be abelian and E an increasing homological spectral sequence indexed by (p,q)∈ℕ², starting
at page one and with page-r differential of bidegree (-r,r−1). Assume E^2_{p,q}=0 whenever p≥2.
For k,p,q∈ℕ and r=2+k, this isomorphism E^r_{p,q}≅E^{r+1}_{p,q} is the inverse
cycles-inclusion isomorphism followed by the homology projection and the spectral successor-page
isomorphism. Outgoing and incoming differential vanishing make the first two arrows invertible;
outgoing differentials vanish by shape for p≤1 and have a zero source for p≥2. The survivor
columns p≤1 are the special case of interest; for p≥2 both objects are zero. -/
noncomputable def pageSuccIso (h : IsTwoColumnAtTwo E)
    (k p q : ℕ) :
    (E.page (((2 + k : ℕ) : ℤ))).X (p, q) ≅
      (E.page (((2 + k.succ : ℕ) : ℤ))).X (p, q) :=
  let r : ℤ := ((2 + k : ℕ) : ℤ)
  let K := E.page r
  (K.iCyclesIso (p, q)
      ((ComplexShape.spectralSequenceNat ⟨-r, r - 1⟩).next (p, q)) rfl
      (by
        rcases Nat.lt_or_ge p 2 with hp | hp
        · exact CategoryTheory.SpectralSequence.IncreasingHomological.page_d_from_survivor_eq_zero
            E k p q (by omega) _
        · exact (h.isZero_page_two_add_X k p q hp).eq_of_src _ _)).symm ≪≫
    K.isoHomologyπ
      ((ComplexShape.spectralSequenceNat ⟨-r, r - 1⟩).prev (p, q))
      (p, q) rfl (h.page_d_to_survivor_eq_zero k p q _) ≪≫
    E.iso r (((2 + k.succ : ℕ) : ℤ)) (p, q)
      (hrr' := by omega) (hr := by omega)

/-- Let C be abelian and E an increasing homological spectral sequence indexed by (p,q)∈ℕ², starting
at page one and with page-r differential of bidegree (-r,r−1). Assume E^2_{p,q}=0 whenever p≥2.
For k,p,q∈ℕ, this is the canonical composite E^2_{p,q}≅E^{2+k}_{p,q}. At k=0 it is the
identity page coordinate, and each successor appends the cycles-and-homology successor
isomorphism in the same bidegree. The survivor columns p≤1 are the special case of interest;
for p≥2 both objects are zero. -/
noncomputable def pageTwoToPageIso (h : IsTwoColumnAtTwo E)
    (k p q : ℕ) :
    (E.page (2 : ℤ)).X (p, q) ≅
      (E.page (((2 + k : ℕ) : ℤ))).X (p, q) :=
  Nat.rec
    (E.pageXIsoOfEq (p, q) (2 : ℤ) (((2 + 0 : ℕ) : ℤ)) (by omega))
    (fun k e => e ≪≫ h.pageSuccIso k p q) k

/-- The canonical survivor comparison starts with the identity page coordinate, in every
column p; the survivor columns p≤1 are the special case. -/
@[simp]
theorem pageTwoToPageIso_zero (h : IsTwoColumnAtTwo E)
    (p q : ℕ) :
    h.pageTwoToPageIso 0 p q =
      E.pageXIsoOfEq (p, q) (2 : ℤ) (((2 + 0 : ℕ) : ℤ)) (by omega) := rfl

/-- Each canonical survivor comparison appends the actual next-page isomorphism, in every
column p; the survivor columns p≤1 are the special case. -/
@[simp]
theorem pageTwoToPageIso_succ (h : IsTwoColumnAtTwo E)
    (k p q : ℕ) :
    h.pageTwoToPageIso (k + 1) p q =
      h.pageTwoToPageIso k p q ≪≫ h.pageSuccIso k p q := rfl

end IsTwoColumnAtTwo

end CategoryTheory.SpectralSequence.IncreasingHomological

end
