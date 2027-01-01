/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidEtaleNeighborhoods
import MathlibExt.AlgebraicGeometry.PerfectoidClopenParts
import MathlibExt.AlgebraicGeometry.PerfectoidFiniteEtale
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Roots of separable polynomials on étale neighbourhoods

On a clopen part where the discriminant of a monic polynomial is invertible, a root extends
by zero to a function coming from an étale neighbourhood.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidLocalModels

open CategoryTheory
open AffinePerfectoidVSite MathlibExt.RingTheory.CompleteHuberPairModels

variable {p : ℕ} [Fact p.Prime]

section AdjoinRoot

open Polynomial

variable {R : Type*} [CommRing R]

private lemma exists_mul_add_derivative_mul {f : R[X]} (hf : f.Monic) :
    ∃ a b : R[X], f * a + derivative f * b = C f.discr := by
  obtain h | h := Nat.eq_zero_or_pos f.natDegree
  · obtain rfl := hf.natDegree_eq_zero.1 h
    have h₁ : discr (1 : R[X]) = 1 := by rw [← C_1, discr_C]
    exact ⟨1, 0, by rw [h₁, mul_zero, add_zero, mul_one, C_1]⟩
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant f (derivative f) le_rfl
    (natDegree_derivative_le f) (.inl h.ne')
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.1 h), hf.leadingCoeff, mul_one] at hab
  let k := f.natDegree * (f.natDegree - 1) / 2
  refine ⟨C ((-1) ^ k) * a, C ((-1) ^ k) * b, ?_⟩
  rw [mul_left_comm, mul_left_comm (derivative f), ← mul_add, hab, ← C_mul, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

private lemma etale_adjoinRoot {S : Type*} [CommRing S] (φ : R →+* S) {f : R[X]} (hf : f.Monic)
    (h : IsUnit (φ f.discr)) : Algebra.Etale S (AdjoinRoot (f.map φ)) := by
  obtain ⟨a, b, hab⟩ := exists_mul_add_derivative_mul hf
  let P : StandardEtalePair S :=
    { f := f.map φ
      monic_f := hf.map φ
      g := 1
      cond := by
        refine ⟨C (↑h.unit⁻¹ : S) * b.map φ, C (↑h.unit⁻¹ : S) * a.map φ, 1, ?_⟩
        have := congrArg (Polynomial.map φ) hab
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C,
          ← derivative_map] at this
        rw [mul_left_comm, mul_left_comm (f.map φ), ← mul_add, add_comm, this, ← C_mul,
          h.val_inv_mul, C_1, pow_one] }
  have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by
    rw [show P.g = 1 from rfl, map_one]
    exact isUnit_one
  exact .of_equiv (P.equivAwayAdjoinRoot.trans ((IsLocalization.atUnit _
    (Localization.Away (AdjoinRoot.mk P.f P.g)) _ hu).restrictScalars S).symm)

end AdjoinRoot

variable {Q P : Affine p} {g : Q ⟶ P}

namespace EtaleNbhd

-- Let the discriminant of a monic polynomial over `P` be invertible on the part of `Q` where the
-- idempotent `e` is one. The extension by zero of a root on that part comes from a function on an
-- étale neighbourhood.
/-- If `f` is monic, a root where `e` is one and `f.discr` a unit comes from a neighbourhood. -/
theorem exists_root (f : Polynomial P.ring) (hf : f.Monic) (e r : Q.ring) (he : e * e = e)
    (hr : e * (f.map g.hom).eval r = 0) (hd : ∃ u, g.hom f.discr * u = e) :
    ∃ (V : EtaleNbhd g) (a : V.space.ring), V.point.hom a = e * r := by
  obtain rfl | hne := eq_or_ne e 0
  · exact ⟨⟨P, 𝟙 P, g, isEtale_id P, Category.comp_id g⟩, 0,
      (map_zero g.hom).trans (zero_mul r).symm⟩
  obtain ⟨Q₁, q, hq⟩ := exists_isClopenPart Q he hne
  obtain ⟨D, k, hk, hu⟩ := exists_rationalModel_isUnit (q ≫ g) f.discr (by
    obtain ⟨u, hu⟩ := hd
    refine .of_mul_eq_one (q.hom u) ?_
    change q.hom (g.hom _) * _ = 1
    rw [← map_mul, hu, hq.map_idem])
  have hk' (x : P.ring) : k.hom (D.map.hom x) = q.hom (g.hom x) :=
    congrArg (fun c : Q₁ ⟶ P ↦ c.hom x) hk
  let B := AdjoinRoot (f.map D.map.hom)
  let ψ : B →+* Q₁.ring := AdjoinRoot.lift k.hom (q.hom r) (by
    have h := congrArg q.hom hr
    rw [map_mul, hq.map_idem, one_mul, map_zero, Polynomial.eval_map,
      Polynomial.hom_eval₂] at h
    rw [Polynomial.eval₂_map, ← h]
    congr 1
    exact RingHom.ext hk')
  have : Nontrivial Q₁.ring :=
    CharP.nontrivial_of_char_ne_one (R := Q₁.ring) (Fact.out : p.Prime).ne_one
  have : Nontrivial B := ψ.domain_nontrivial
  have : Module.Finite D.affine.ring B := (hf.map _).finite_adjoinRoot
  have : Algebra.Etale D.affine.ring B := etale_adjoinRoot D.map.hom hf hu
  obtain ⟨W, w, ε, hw, hε⟩ := exists_finiteEtale D.affine B
  obtain ⟨a, ha⟩ := lift_finite hw k (ψ.comp ε.toRingHom) (by
    rw [RingHom.comp_assoc, hε]
    exact AdjoinRoot.lift_comp_of _)
  obtain ⟨c, hc⟩ := disjointUnion.exists_hom he
    ((hq.extend : Q₁.ring →ₙ+* Q.ring).comp (a.hom : W.ring →ₙ+* Q₁.ring))
    (hq.continuous_extend.comp a.continuous)
    (by
      change hq.extend (a.hom 1) = e
      rw [map_one, hq.extend_one])
    (fun x hx ↦ hq.extend_mem (a.plus x hx)) g
  let m : W ⟶ P := w ≫ (D.map : D.affine ⟶ P)
  have ham (x : P.ring) : hq.extend (a.hom (m.hom x)) = e * g.hom x := by
    rw [← hq.extend_hom, ← hk']
    refine congrArg hq.extend ?_
    change a.hom (w.hom (D.map.hom x)) = _
    rw [ha]
    change ψ (ε (w.hom (D.map.hom x))) = _
    rw [show ε (w.hom (D.map.hom x)) = algebraMap D.affine.ring B (D.map.hom x) from
      DFunLike.congr_fun hε _]
    exact AdjoinRoot.lift_of _
  refine ⟨⟨disjointUnion W P, disjointUnion.desc m (𝟙 P), c,
    (IsFiniteEtale.isEtale D hw).desc (isEtale_id P), RingMap.ext _ _ (RingHom.ext fun x ↦ ?_)⟩,
    ((ε.symm (AdjoinRoot.root _), 0) : W.ring × P.ring), ?_⟩
  · refine (hc (m.hom x, x)).trans ?_
    change hq.extend (a.hom (m.hom x)) + (1 - e) * g.hom x = g.hom x
    rw [ham]
    ring
  · refine (hc (ε.symm (AdjoinRoot.root _), 0)).trans ?_
    change hq.extend (a.hom (ε.symm _)) + (1 - e) * g.hom 0 = e * r
    rw [map_zero, mul_zero, add_zero, ha, ← hq.extend_hom]
    refine congrArg hq.extend ?_
    change ψ (ε (ε.symm _)) = _
    rw [ε.apply_symm_apply]
    exact AdjoinRoot.lift_root _

end EtaleNbhd

end MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
