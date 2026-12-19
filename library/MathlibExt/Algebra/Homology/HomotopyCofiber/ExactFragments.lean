/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberConnecting
public import Mathlib.Algebra.Homology.HomologySequence

/-!
# Exact homology fragments of a chain-map cofiber

For a chain map \(\varphi:X\to Y\) in an abelian category, the cofiber
sequence and its negative shift give the three consecutive fragments
\[
 H_nX\longrightarrow H_nY\longrightarrow H_n\operatorname{Cof}(\varphi),
\qquad
 H_nY\longrightarrow H_n\operatorname{Cof}(\varphi)\longrightarrow H_{n-1}X,
\qquad
 H_n\operatorname{Cof}(\varphi)\longrightarrow H_{n-1}X\longrightarrow H_{n-1}Y.
\]
The last-row projection is followed by the constructed shift-homology
isomorphism. Exactness is transported from the cofiber long exact sequence;
no homology-isomorphism or vanishing premise is used.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : ChainComplex C ℤ} (φ : X ⟶ Y)

private lemma cofiberHomology_rel (n : ℤ) :
    (ComplexShape.down ℤ).Rel n (n - 1) := by
  simp only [ComplexShape.down_Rel]
  omega

private lemma cofiberHomology_incoming_zero_pred (n : ℤ) :
    homologyMap φ (n - 1) ≫ homologyMap (cofiberInr φ) (n - 1) = 0 := by
  have h := (cofiberSequence_shortExact φ).δ_comp n (n - 1)
    (cofiberHomology_rel n)
  rw [cofiberSequence_δ] at h
  exact (cancel_epi (cofiberShiftHomologyIso X n).hom).1
    (by simpa only [Category.assoc, comp_zero] using h)

/-- The original homology map followed by cofiber inclusion is zero.

For an abelian category, chain map \(\varphi:X\to Y\), and \(n\in\mathbb Z\),
the composite \(H_n(\varphi);H_n(\operatorname{inr})\) vanishes. -/
lemma cofiberHomology_incoming_zero (n : ℤ) :
    homologyMap φ n ≫ homologyMap (cofiberInr φ) n = 0 := by
  simpa only [add_sub_cancel_right] using
    cofiberHomology_incoming_zero_pred φ (n + 1)

/-- The incoming cofiber homology fragment uses the original homology map.

Its terms are \(H_nX,H_nY,H_n\operatorname{Cof}(\varphi)\), with maps induced by
\(\varphi\) and the target inclusion. -/
def cofiberHomologyIncoming (n : ℤ) : ShortComplex C :=
  ShortComplex.mk (homologyMap φ n) (homologyMap (cofiberInr φ) n)
    (cofiberHomology_incoming_zero φ n)

private lemma cofiberHomology_incoming_exact_pred (n : ℤ) :
    (cofiberHomologyIncoming φ (n - 1)).Exact := by
  let e := cofiberShiftHomologyIso X n
  let S : ShortComplex C := ShortComplex.mk
    ((cofiberSequence_shortExact φ).δ n (n - 1) (cofiberHomology_rel n))
    (homologyMap (cofiberInr φ) (n - 1))
    (by simpa only [cofiberSequence] using
      (cofiberSequence_shortExact φ).δ_comp n (n - 1) (cofiberHomology_rel n))
  let α : S ⟶ cofiberHomologyIncoming φ (n - 1) :=
    ShortComplex.homMk e.hom (𝟙 _) (𝟙 _)
      (by
        change e.hom ≫ homologyMap φ (n - 1) =
          (cofiberSequence_shortExact φ).δ n (n - 1) (cofiberHomology_rel n) ≫ 𝟙 _
        simpa only [Category.comp_id] using (cofiberSequence_δ φ n).symm)
      (by simp only [Category.id_comp, Category.comp_id])
  haveI : Epi α.τ₁ := by change Epi e.hom; infer_instance
  haveI : IsIso α.τ₂ := by change IsIso (𝟙 _); infer_instance
  haveI : Mono α.τ₃ := by change Mono (𝟙 _); infer_instance
  apply (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).mp
  simpa only [S, cofiberSequence] using
    (cofiberSequence_shortExact φ).homology_exact₁ n (n - 1) (cofiberHomology_rel n)

/-- The incoming fragment is exact at \(H_nY\).

Its kernel consists exactly of the classes in the image of \(H_n(\varphi)\).
The statement uses the constructed cofiber and holds at every integer degree. -/
lemma cofiberHomologyIncoming_exact (n : ℤ) :
    (cofiberHomologyIncoming φ n).Exact := by
  simpa only [add_sub_cancel_right] using
    cofiberHomology_incoming_exact_pred φ (n + 1)

/-- The shifted cofiber projection induces the map to preceding source homology.

For \(n\in\mathbb Z\), compose \(H_n(\operatorname{pr})\) with the shift chart
\(H_n(X[1])\simeq H_{n-1}X\). -/
def cofiberHomologyShiftedProjection (n : ℤ) :
    (homotopyCofiber φ).homology n ⟶ X.homology (n - 1) :=
  homologyMap (cofiberProjection φ) n ≫ (cofiberShiftHomologyIso X n).hom

/-- Target inclusion followed by the shifted homology projection vanishes.

The two underlying chain maps compose to zero before homology is taken. -/
lemma cofiberHomology_middle_zero (n : ℤ) :
    homologyMap (cofiberInr φ) n ≫ cofiberHomologyShiftedProjection φ n = 0 := by
  simp only [cofiberHomologyShiftedProjection, ← Category.assoc,
    ← homologyMap_comp, cofiberInr_projection, homologyMap_zero, zero_comp]

/-- The middle fragment has source homology in degree \(n-1\) as its last term.

Its two maps are cofiber inclusion and the shifted projection. -/
def cofiberHomologyMiddle (n : ℤ) : ShortComplex C :=
  ShortComplex.mk (homologyMap (cofiberInr φ) n)
    (cofiberHomologyShiftedProjection φ n) (cofiberHomology_middle_zero φ n)

/-- The middle fragment is exact at cofiber homology.

A cofiber class projects to zero exactly when it comes from target homology. -/
lemma cofiberHomologyMiddle_exact (n : ℤ) : (cofiberHomologyMiddle φ n).Exact := by
  let S := (cofiberSequence φ).map (homologyFunctor C (ComplexShape.down ℤ) n)
  let α : S ⟶ cofiberHomologyMiddle φ n :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (cofiberShiftHomologyIso X n).hom
      (by simp only [Category.id_comp, Category.comp_id])
      (by
        change 𝟙 _ ≫ (homologyMap (cofiberProjection φ) n ≫
          (cofiberShiftHomologyIso X n).hom) =
          homologyMap (cofiberProjection φ) n ≫ (cofiberShiftHomologyIso X n).hom
        simp only [Category.id_comp])
  haveI : Epi α.τ₁ := by change Epi (𝟙 _); infer_instance
  haveI : IsIso α.τ₂ := by change IsIso (𝟙 _); infer_instance
  haveI : Mono α.τ₃ := by change Mono (cofiberShiftHomologyIso X n).hom; infer_instance
  apply (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).mp
  simpa only [S] using (cofiberSequence_shortExact φ).homology_exact₂ n

/-- The shifted projection is killed by the preceding original homology map.

This is the connecting-map equation of the cofiber sequence in source-homology coordinates. -/
lemma cofiberHomology_outgoing_zero (n : ℤ) :
    cofiberHomologyShiftedProjection φ n ≫ homologyMap φ (n - 1) = 0 := by
  have h := (cofiberSequence_shortExact φ).comp_δ n (n - 1)
    (cofiberHomology_rel n)
  simpa only [cofiberSequence_δ, cofiberHomologyShiftedProjection, Category.assoc] using h

/-- The outgoing fragment ends with the preceding source-to-target homology map. -/
def cofiberHomologyOutgoing (n : ℤ) : ShortComplex C :=
  ShortComplex.mk (cofiberHomologyShiftedProjection φ n) (homologyMap φ (n - 1))
    (cofiberHomology_outgoing_zero φ n)

/-- The outgoing fragment is exact at preceding source homology.

The shifted cofiber projection reaches precisely the kernel of \(H_{n-1}(\varphi)\). -/
lemma cofiberHomologyOutgoing_exact (n : ℤ) : (cofiberHomologyOutgoing φ n).Exact := by
  let S : ShortComplex C := ShortComplex.mk (homologyMap (cofiberProjection φ) n)
    ((cofiberSequence_shortExact φ).δ n (n - 1) (cofiberHomology_rel n))
    (by simpa only [cofiberSequence] using
      (cofiberSequence_shortExact φ).comp_δ n (n - 1) (cofiberHomology_rel n))
  let α : S ⟶ cofiberHomologyOutgoing φ n :=
    ShortComplex.homMk (𝟙 _) (cofiberShiftHomologyIso X n).hom (𝟙 _)
      (by
        change 𝟙 _ ≫ (homologyMap (cofiberProjection φ) n ≫
          (cofiberShiftHomologyIso X n).hom) =
          homologyMap (cofiberProjection φ) n ≫ (cofiberShiftHomologyIso X n).hom
        simp only [Category.id_comp])
      (by
        change (cofiberShiftHomologyIso X n).hom ≫ homologyMap φ (n - 1) =
          (cofiberSequence_shortExact φ).δ n (n - 1) (cofiberHomology_rel n) ≫ 𝟙 _
        simpa only [Category.comp_id] using (cofiberSequence_δ φ n).symm)
  haveI : Epi α.τ₁ := by change Epi (𝟙 _); infer_instance
  haveI : IsIso α.τ₂ := by change IsIso (cofiberShiftHomologyIso X n).hom; infer_instance
  haveI : Mono α.τ₃ := by change Mono (𝟙 _); infer_instance
  apply (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).mp
  simpa only [S, cofiberSequence] using
    (cofiberSequence_shortExact φ).homology_exact₃ n (n - 1) (cofiberHomology_rel n)

end HomologicalComplex
