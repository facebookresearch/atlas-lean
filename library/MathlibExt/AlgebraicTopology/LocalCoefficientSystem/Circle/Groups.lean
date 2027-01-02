/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.LocalCoefficientSystem.Circle.Descent
public import MathlibExt.Algebra.Homology.CyclicModuleHomology
public import Mathlib.Algebra.Homology.Double
import Mathlib.Tactic

/-!
# Native homology of the marked two-term cellular complex
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CellularTopology.CircleMonodromy
variable {A : Type} [AddCommGroup A] (T : A ≃ₗ[ℤ] A)
variable {c : ComplexShape ℕ} {i j : ℕ} (h : c.Rel i j) (ne : i ≠ j)

abbrev arrow := ModuleCat.ofHom (stepMap T)
abbrev model := double (arrow T) h
abbrev source := doubleXIso₀ (arrow T) h
abbrev target := doubleXIso₁ (arrow T) h ne
abbrev chains := model T (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
abbrev cellularCochains := model T (show (ComplexShape.up ℕ).Rel 0 1 from rfl)

lemma src_closed (ne : i ≠ j) (x : T.toLinearMap.fixedSubmodule) :
    (model T h).d i j ((source T h).inv x.val) = 0 := by
  rw [double_d (arrow T) h ne]; change (target T h ne).inv (stepMap T
    ((source T h).hom ((source T h).inv x.val))) = 0
  rw [Iso.inv_hom_id_apply, (mem_fixed_iff T _).mp x.property]; exact map_zero _

lemma tgt_closed (x : A) : (model T h).d j (c.next j) ((target T h ne).inv x) = 0 := by
  rw [double_d_eq_zero₀ _ h _ _ ne.symm]; rfl

@[expose] def fixedClass (ne : i ≠ j) : T.toLinearMap.fixedSubmodule →ₗ[ℤ] (model T h).homology i :=
  (model T h).moduleCatHomologyClass (c.next_eq' h)
    ((source T h).inv.hom.comp T.toLinearMap.fixedSubmodule.subtype) (src_closed T h ne)

@[expose] def fibreClass : A →ₗ[ℤ] (model T h).homology j :=
  (model T h).moduleCatHomologyClass rfl (target T h ne).inv.hom (tgt_closed T h ne)

private lemma fixed_bijective : Function.Bijective (fixedClass T h ne) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr; intro x hx
    have w := ((model T h).moduleCatHomologyClass_eq_zero_iff (c.next_eq' h)
      ((source T h).inv.hom.comp T.toLinearMap.fixedSubmodule.subtype) (src_closed T h ne) rfl
        x).mp hx
    obtain ⟨y, hy⟩ := w
    rw [double_d_eq_zero₁ _ h _ _ ne] at hy
    apply Subtype.ext; apply (source T h).toLinearEquiv.symm.injective
    exact hy.symm.trans (map_zero _).symm
  · apply (model T h).moduleCatHomologyClass_surjective; intro x hx
    rw [double_d (arrow T) h ne] at hx
    have v : stepMap T ((source T h).hom x) = 0 :=
      (target T h ne).toLinearEquiv.symm.injective (hx.trans (map_zero _).symm)
    exact ⟨⟨_, (mem_fixed_iff T _).mpr v⟩, (source T h).toLinearEquiv.symm_apply_apply x⟩

lemma fibre_onto : Function.Surjective (fibreClass T h ne) :=
  (model T h).moduleCatHomologyClass_surjective _ _ _ fun x _ =>
    ⟨(target T h ne).hom x, (target T h ne).toLinearEquiv.symm_apply_apply x⟩

lemma fibre_zero (x : A) : fibreClass T h ne x = 0 ↔ x ∈ (stepMap T).range := by
  apply ((model T h).moduleCatHomologyClass_eq_zero_iff rfl _ (tgt_closed T h ne)
    (c.prev_eq' h) x).trans
  rw [double_d (arrow T) h ne]; constructor
  · rintro ⟨y, hy⟩; exact ⟨(source T h).hom y, (target T h ne).toLinearEquiv.symm.injective hy⟩
  · rintro ⟨y, rfl⟩; refine ⟨(source T h).inv y, ?_⟩
    change (target T h ne).inv (stepMap T ((source T h).hom ((source T h).inv y))) = _
    rw [Iso.inv_hom_id_apply]

def fixedEquiv (ne : i ≠ j) : T.toLinearMap.fixedSubmodule ≃ₗ[ℤ] (model T h).homology i :=
  LinearEquiv.ofBijective _ (fixed_bijective T h ne)

def quotientEquiv : quotient T ≃ₗ[ℤ] (model T h).homology j :=
  (Submodule.quotEquivOfEq _ _ (show (stepMap T).range = (fibreClass T h ne).ker from
    Submodule.ext fun x => (fibre_zero T h ne x).symm)).trans
      ((fibreClass T h ne).quotKerEquivOfSurjective (fibre_onto T h ne))

lemma fixed_mark (x : T.toLinearMap.fixedSubmodule) :
    fixedEquiv T h ne x = fixedClass T h ne x := by
  unfold fixedEquiv; rfl
lemma quotient_mark (x : A) : quotientEquiv T h ne (residue T x) = fibreClass T h ne x := by
  unfold quotientEquiv; rfl

lemma outside (s : ℕ) (hs : s ≠ i) (ht : s ≠ j) : IsZero ((model T h).homology s) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_double_X (arrow T) h s hs ht)

/-- **The cellular groups of the circle with a local system are invariants and coinvariants.**
For any abelian fibre $A$ with forward transport $T$, first homology and zeroth cohomology are
$\ker(T-1)$; zeroth homology and first cohomology are $A/(T-1)A$. Higher groups vanish.
The homological edge is oriented forwards, and the cohomological edge coordinate is read on
the backwards lift; both marked two-term complexes then have differential $T-1$.

Source: Derived here for the cellular model of the problem posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 1, printed p. 336, for the nontrivial integral line. The marked arbitrary-fibre
calculation in the cellular model is derived here. -/
theorem cellular_groups : Nonempty ((chains T).homology 0 ≃ₗ[ℤ] quotient T) ∧
    Nonempty ((chains T).homology 1 ≃ₗ[ℤ] T.toLinearMap.fixedSubmodule) ∧
    Nonempty ((cellularCochains T).homology 0 ≃ₗ[ℤ] T.toLinearMap.fixedSubmodule) ∧
    Nonempty ((cellularCochains T).homology 1 ≃ₗ[ℤ] quotient T) ∧ ∀ k,
      IsZero ((chains T).homology (k + 2)) ∧ IsZero ((cellularCochains T).homology (k + 2)) := by
  let hc : (ComplexShape.down ℕ).Rel 1 0 := rfl
  let hu : (ComplexShape.up ℕ).Rel 0 1 := rfl
  exact ⟨⟨(quotientEquiv T hc (by decide)).symm⟩, ⟨(fixedEquiv T hc (by decide)).symm⟩,
    ⟨(fixedEquiv T hu (by decide)).symm⟩, ⟨(quotientEquiv T hu (by decide)).symm⟩,
    fun k => ⟨outside T hc _ (by omega) (by omega), outside T hu _ (by omega) (by omega)⟩⟩

end CellularTopology.CircleMonodromy
