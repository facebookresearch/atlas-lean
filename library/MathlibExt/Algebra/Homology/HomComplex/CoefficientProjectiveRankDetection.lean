/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.SingleClassCoefficientComparison
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Balanced

/-!
# Original coefficient rank detected by projective-source quotient maps

At a degree where the stated mapped differentials vanish, native single-source
classes retain the original coefficient maps. A separating family detects their
injectivity, and a separating projective family detects their surjectivity.
The resulting criteria use actual coefficient components and the earned quotient
maps. No comparison isomorphism or class-level compatibility is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD uI

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  {Φ Ψ : C ⥤ D} [Φ.Additive] [Ψ.Additive]
  {K : CochainComplex C ℤ} {n : ℤ}

private lemma coefficient_two_classes_eq_iff (τ : Φ ⟶ Ψ) {Q : D}
    (f g : Q ⟶ ((Φ.mapHomologicalComplex (.up ℤ)).obj K).X n)
    (hf : f ≫ ((Φ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0)
    (hg : g ≫ ((Φ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0)
    (hd : ((Ψ.mapHomologicalComplex (.up ℤ)).obj K).d (n - 1) n = 0) :
    CohomologyClass.postcompAddHom ((τ.mapHomologicalComplex (.up ℤ)).app K)
        (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)) =
      CohomologyClass.postcompAddHom ((τ.mapHomologicalComplex (.up ℤ)).app K)
        (.mk (Cocycle.fromSingleMk g (zero_add n) (n + 1) rfl hg)) ↔
      f ≫ τ.app (K.X n) = g ≫ τ.app (K.X n) := by
  rw [coefficient_fromSingleClass τ f hf, coefficient_fromSingleClass τ g hg,
    fromSingleClass_eq_iff_of_zero_incoming _ _ _ _ hd]

private lemma epi_of_indexed_lifts {ι : Type uI} (Q : ι → D)
    (hQ : ObjectProperty.IsSeparating (.ofObj Q)) {X Y : D} (e : X ⟶ Y)
    (hlift : ∀ j, ∀ q : Q j ⟶ Y, ∃ p : Q j ⟶ X, p ≫ e = q) : Epi e := by
  constructor
  intro Z f g h
  apply hQ f g
  intro G hG q
  obtain ⟨j, rfl⟩ := (ObjectProperty.ofObj_iff Q G).1 hG
  obtain ⟨p, hp⟩ := hlift j q
  calc
    q ≫ f = (p ≫ e) ≫ f := by rw [hp]
    _ = p ≫ (e ≫ f) := Category.assoc _ _ _
    _ = p ≫ (e ≫ g) := by rw [h]
    _ = (p ≫ e) ≫ g := (Category.assoc _ _ _).symm
    _ = q ≫ g := by rw [hp]

/-- **A separating family detects the original coefficient mono through quotient injectivity.**
Fix preadditive $C,D$ with independent object/Hom worlds and a zero object in $D$,
additive $\Phi,\Psi:C\to D$, an actual coefficient $\tau:\Phi\to\Psi$,
integer complex $K$, $n\in\mathbb Z$ and a native separating family $Q_j$ in $D$.
Assume the actual incoming and outgoing differentials of $\Phi K$ at $n$ and
the incoming differential of $\Psi K$ are zero. Then $\tau_{K^n}$ is mono if
and only if every actual quotient map
$(\tau_K)_*:H^n\operatorname{Hom}(Q_j[0],\Phi K)\to H^n\operatorname{Hom}(Q_j[0],\Psi K)$
is injective. Finite projective generating families are included.

Source: derived here. -/
lemma coefficient_mono_iff_separating_quotients_injective (τ : Φ ⟶ Ψ)
    {ι : Type uI} (Q : ι → D) (hQ : ObjectProperty.IsSeparating (.ofObj Q))
    (hΦin : ((Φ.mapHomologicalComplex (.up ℤ)).obj K).d (n - 1) n = 0)
    (hΦout : ((Φ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0)
    (hΨin : ((Ψ.mapHomologicalComplex (.up ℤ)).obj K).d (n - 1) n = 0) :
    Mono (τ.app (K.X n)) ↔ ∀ j, Function.Injective
      (CohomologyClass.postcompAddHom ((τ.mapHomologicalComplex (.up ℤ)).app K) :
        CohomologyClass ((CochainComplex.singleFunctor D 0).obj (Q j))
          ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n → CohomologyClass _ _ n) := by
  constructor
  · intro hτ j x y hxy
    letI := hτ
    obtain ⟨z, rfl⟩ := x.mk_surjective
    obtain ⟨w, rfl⟩ := y.mk_surjective
    obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
    obtain ⟨g, hg, rfl⟩ := Cocycle.fromSingleMk_surjective w n (zero_add n) (n + 1) rfl
    have he := (coefficient_two_classes_eq_iff τ f g hf hg hΨin).1 hxy
    have hfg : f = g := (cancel_mono (τ.app (K.X n))).1 he
    subst g
    rfl
  · intro h
    apply (hQ.mono_iff (τ.app (K.X n))).2
    intro G hG f g he
    obtain ⟨j, rfl⟩ := (ObjectProperty.ofObj_iff Q G).1 hG
    have hf : f ≫ ((Φ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0 := by
      rw [hΦout, comp_zero]
    have hg : g ≫ ((Φ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0 := by
      rw [hΦout, comp_zero]
    have hc := h j ((coefficient_two_classes_eq_iff τ f g hf hg hΨin).2 he)
    exact (fromSingleClass_eq_iff_of_zero_incoming f g hf hg hΦin).1 hc

/-- **A separating projective family detects the original coefficient epi
through quotient surjectivity.**
Fix preadditive $C,D$ with independent worlds and a zero object in $D$, additive
$\Phi,\Psi$, coefficient $\tau:\Phi\to\Psi$, integer complex $K$ and $n\in\mathbb Z$.
Let $Q_j$ be a native separating projective family. If the actual outgoing
differentials of $\Phi K$ and $\Psi K$, and the incoming differential of $\Psi K$
at $n$, vanish, then $\tau_{K^n}$ is epi if and only if every actual quotient
map $(\tau_K)_*$ on $H^n\operatorname{Hom}(Q_j[0],-)$ is surjective.
Projectivity lifts original morphisms; quotient equality reflects their actual composite.

Source: derived here. -/
lemma coefficient_epi_iff_projective_quotients_surjective (τ : Φ ⟶ Ψ)
    {ι : Type uI} (Q : ι → D) [∀ j, Projective (Q j)]
    (hQ : ObjectProperty.IsSeparating (.ofObj Q))
    (hΦout : ((Φ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0)
    (hΨin : ((Ψ.mapHomologicalComplex (.up ℤ)).obj K).d (n - 1) n = 0)
    (hΨout : ((Ψ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0) :
    Epi (τ.app (K.X n)) ↔ ∀ j, Function.Surjective
      (CohomologyClass.postcompAddHom ((τ.mapHomologicalComplex (.up ℤ)).app K) :
        CohomologyClass ((CochainComplex.singleFunctor D 0).obj (Q j))
          ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n → CohomologyClass _ _ n) := by
  constructor
  · intro hτ j y
    letI := hτ
    obtain ⟨z, rfl⟩ := y.mk_surjective
    obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
    let g := Projective.factorThru f (τ.app (K.X n))
    have hg : g ≫ ((Φ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0 := by
      rw [hΦout, comp_zero]
    refine ⟨CohomologyClass.mk (Cocycle.fromSingleMk g (zero_add n) (n + 1) rfl hg), ?_⟩
    rw [coefficient_fromSingleClass]
    apply (fromSingleClass_eq_iff_of_zero_incoming _ _ _ _ hΨin).2
    exact Projective.factorThru_comp f (τ.app (K.X n))
  · intro h
    apply epi_of_indexed_lifts Q hQ (τ.app (K.X n))
    intro j f
    have hf : f ≫ ((Ψ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0 := by
      rw [hΨout, comp_zero]
    obtain ⟨x, hx⟩ := h j (CohomologyClass.mk
      (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf))
    obtain ⟨z, rfl⟩ := x.mk_surjective
    obtain ⟨g, hg, rfl⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
    refine ⟨g, ?_⟩
    rw [coefficient_fromSingleClass] at hx
    exact (fromSingleClass_eq_iff_of_zero_incoming _ _ _ _ hΨin).1 hx

/-- **In a balanced category, the actual coefficient is an iso
exactly when the quotient tests are bijective.**
Fix the same preadditive $C,D$, with $D$ balanced and having a zero object,
additive $\Phi,\Psi$, original coefficient $\tau$, integer complex $K$, degree $n$,
and a native separating projective family $Q_j$. If the actual incoming and outgoing
differentials of both mapped complexes vanish at $n$, then
$\tau_{K^n}$ is an isomorphism if and only if every native quotient test
$(\tau_K)_*:H^n\operatorname{Hom}(Q_j[0],\Phi K)\to H^n\operatorname{Hom}(Q_j[0],\Psi K)$
is bijective. This is a criterion for the original coefficient, not an assumed model iso.

Source: derived here. -/
lemma coefficient_isIso_iff_projective_quotients_bijective [Balanced D] (τ : Φ ⟶ Ψ)
    {ι : Type uI} (Q : ι → D) [∀ j, Projective (Q j)]
    (hQ : ObjectProperty.IsSeparating (.ofObj Q))
    (hΦin : ((Φ.mapHomologicalComplex (.up ℤ)).obj K).d (n - 1) n = 0)
    (hΦout : ((Φ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0)
    (hΨin : ((Ψ.mapHomologicalComplex (.up ℤ)).obj K).d (n - 1) n = 0)
    (hΨout : ((Ψ.mapHomologicalComplex (.up ℤ)).obj K).d n (n + 1) = 0) :
    IsIso (τ.app (K.X n)) ↔ ∀ j, Function.Bijective
      (CohomologyClass.postcompAddHom ((τ.mapHomologicalComplex (.up ℤ)).app K) :
        CohomologyClass ((CochainComplex.singleFunctor D 0).obj (Q j))
          ((Φ.mapHomologicalComplex (.up ℤ)).obj K) n → CohomologyClass _ _ n) := by
  rw [isIso_iff_mono_and_epi,
    coefficient_mono_iff_separating_quotients_injective τ Q hQ hΦin hΦout hΨin,
    coefficient_epi_iff_projective_quotients_surjective τ Q hQ hΦout hΨin hΨout]
  constructor
  · rintro ⟨hi, hs⟩ j
    exact ⟨hi j, hs j⟩
  · intro h
    exact ⟨fun j => (h j).1, fun j => (h j).2⟩

end CochainComplex.HomComplex
