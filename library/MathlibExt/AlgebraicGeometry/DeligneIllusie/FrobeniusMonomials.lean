/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.ChartParameters
public import MathlibExt.RingTheory.Etale.FrobeniusPushout
import Mathlib.FieldTheory.Finite.Polynomial

/-!
# A basis over p-th powers

The coefficient of exponent p m + v reads the m-th coefficient of the
polynomial multiplying the v-th monomial through Frobenius. Base change
along the étale coordinate map gives the analogous basis on the chart.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie

open MvPolynomial CategoryTheory Module

abbrev Residues (p d : ℕ) := Fin d → Fin p

def BasisAlong {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → S) : Prop :=
  letI := f.toAlgebra
  ∃ b : Basis ι R S, ∀ i, b i = x i

private theorem pushout_basis {R S T A ι : Type} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] (f : R →+* S) (g : R →+* T) (u : S →+* A) (v : T →+* A)
    (h : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom u)
      (CommRingCat.ofHom v)) {x : ι → S} (hx : BasisAlong f x) :
    BasisAlong v (fun i => u (x i)) := by
  algebraize [f, g, u, v, v.comp g]
  have hw : v.comp g = u.comp f := congrArg CommRingCat.Hom.hom h.w.symm
  have : IsScalarTower R S A := .of_algebraMap_eq' hw
  have : Algebra.IsPushout R T S A := CommRingCat.isPushout_iff_isPushout.mp h.flip
  obtain ⟨b, hb⟩ := hx
  refine ⟨(b.baseChange T).map (Algebra.IsPushout.equiv R T S A).toLinearEquiv, fun i => ?_⟩
  rw [Basis.map_apply, Basis.baseChange_apply, AlgEquiv.toLinearEquiv_apply,
    Algebra.IsPushout.equiv_tmul, map_one, one_mul, hb]
  rfl

variable {p d : ℕ} [Fact p.Prime]

private def expVec (v : Residues p d) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (v i).val)

private theorem read_coeff (f : Residues p d → Poly p d) (v : Residues p d)
    (m : Fin d →₀ ℕ) :
    (∑ w, frobenius _ p (f w) * monomial (expVec w) 1).coeff (p • m + expVec v) =
      (f v).coeff m := by
  rw [coeff_sum, Finset.sum_eq_single v]
  · rw [coeff_mul_monomial, mul_one, MvPolynomial.frobenius_zmod,
      coeff_expand_smul p (Fact.out : p.Prime).ne_zero]
  · intro w _ hw
    rw [coeff_mul_monomial', mul_one, MvPolynomial.frobenius_zmod]
    split
    · rename_i h
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ v i := Function.ne_iff.mp hw
      apply coeff_expand_of_not_dvd _ (i := i)
      intro he
      apply hi
      have e := (Nat.modEq_iff_dvd' (h i)).mpr he
      apply Fin.ext
      change (w i).val % p = (p * m i + (v i).val) % p at e
      rwa [Nat.mod_eq_of_lt (w i).isLt, add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (v i).isLt] at e
    · rfl
  · simp

private theorem poly_basis (p d : ℕ) [Fact p.Prime] :
    BasisAlong (frobenius (Poly p d) p) (fun v : Residues p d => monomial (expVec v) 1) := by
  let F := frobenius (Poly p d) p
  let b (v : Residues p d) : Poly p d := monomial (expVec v) 1
  let := F.toAlgebra
  let : Module (Poly p d) (Poly p d) := Algebra.toModule
  have li : LinearIndependent (Poly p d) b := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf v
    ext m
    rw [← read_coeff f v m]
    change (∑ w, frobenius _ p (f w) * monomial (expVec w) 1) = 0 at hf
    rw [hf]
    rfl
  have span : ⊤ ≤ Submodule.span (Poly p d) (Set.range b) := by
    intro x hx
    clear hx
    induction x using MvPolynomial.induction_on' with
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | monomial m a =>
      let v : Residues p d := fun i => ⟨m i % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
      let u : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => m i / p)
      have e : p • u + expVec v = m := by
        ext i
        change p * (m i / p) + m i % p = m i
        rw [add_comm, Nat.mod_add_div]
      have hh := Submodule.smul_mem (Submodule.span (Poly p d) (Set.range b))
        (monomial u a) (Submodule.subset_span (Set.mem_range_self (f := b) v))
      change F (monomial u a) * monomial (expVec v) 1 ∈ _ at hh
      rw [show F = frobenius _ p from rfl, MvPolynomial.frobenius_zmod, expand_monomial,
        monomial_mul_monomial, mul_one, e] at hh
      exact hh
  exact ⟨Basis.mk li span, fun i => Basis.mk_apply _ _ i⟩

def powerProduct {A : Type} [CommRing A] (x : Fin d → A) (v : Residues p d) : A :=
  ∏ i, x i ^ (v i).val

theorem monomial_basis {A : Type} [CommRing A] [Algebra (ZMod p) A] [CharP A p]
    (g : Poly p d →ₐ[ZMod p] A) (hg : g.Etale) :
    BasisAlong (frobenius A p) (fun v : Residues p d => powerProduct (fun i => g (X i)) v) := by
  have h := pushout_basis (frobenius (Poly p d) p) g.toRingHom g.toRingHom (frobenius A p)
    (RingHom.Etale.isPushout_frobenius p hg) (poly_basis p d)
  convert h using 1
  funext v
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_one, one_mul, map_prod]
  simp only [map_pow]
  rfl

end MathlibExt.AlgebraicGeometry.DeligneIllusie
