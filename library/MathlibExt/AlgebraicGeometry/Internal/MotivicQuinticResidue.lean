/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicQuinticChart
public import MathlibExt.AlgebraicGeometry.Internal.MotivicQuinticBoundary
public import MathlibExt.AlgebraicGeometry.Internal.MotivicLineTest
public import MathlibExt.AlgebraicGeometry.Internal.MotivicChartResidue

/-!
# Centres of the quintic transformation

Over an infinite field `k`, with finite `σ`, `a ≠ 0` and elliptic `model a`, we use all the prime,
open-set and residue field conditions in `SeparateComponents a s` to separate the charts.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

section Pullback

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

open Polynomial

private def pullbackFactor (a x v h : R) : R[X] :=
  (C v - X * (1 - X)) * C v ^ 2 * C h * X +
    (1 - X * C x) * (C a * (1 - X) ^ 2 - C v * (1 - X * C x))

private theorem factor_nonzero {p : Ideal R} {a v : R} (x h : R) (hav : a - v ∉ p) :
    (pullbackFactor a x v h).map (Ideal.Quotient.mk p) ≠ 0 := by
  intro he
  have hev := congrArg (Polynomial.eval 0) he
  have hn : Ideal.Quotient.mk p a - Ideal.Quotient.mk p v ≠ 0 := by
    rw [← map_sub, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hav
  simp [pullbackFactor, hn] at hev

private theorem pullback_identity (a x v h : R) (l : K) (hv : algebraMap R K v ≠ 0) :
    let i := algebraMap R K
    let d := l * (1 - l) / i v
    let c := l ^ 2 * (1 - l * i x) / i v
    i v ^ 3 * E (i a) d c (i h * l ^ 5) = l ^ 4 * aeval l (pullbackFactor a x v h) := by
  simp only [E, pullbackFactor, map_add, map_mul, map_sub, map_pow, map_one, aeval_C, aeval_X]
  field_simp

end Pullback

open MvPolynomial

variable {k σ : Type} [Field k] {a : k} {s : MvPolynomial σ k}

private theorem unit_on_inverse (a : k) (s : MvPolynomial σ k)
    {p : Ideal (CoordRing k σ)} (hav : C a - X (.inl 1) ∉ p)
    (V : ValuationSubring (Ambient k σ)) :
    let i := algebraMap (CoordRing k σ) (Ambient k σ)
    let l := i (form F a s) / i (form D a s)
    UnitAt V (i (X (.inl 1))) → UnitAt V l →
    (∀ t : Polynomial (CoordRing k σ), UnitAt V (Polynomial.aeval l t) ↔
      t.map (Ideal.Quotient.mk p) ≠ 0) →
    ∀ j : CoordRing k σ →+* Ambient k σ,
      Related j i (form E a s) (form N a s) (form F a s) (form D a s) →
        UnitAt V (j (form E a s)) := by
  intro i l hv hl hunit j hj
  obtain ⟨hC, hX, _, _, _, hd, hc, hU⟩ := hj
  let x : CoordRing k σ := X (.inl 0)
  let v : CoordRing k σ := X (.inl 1)
  let u : CoordRing k σ := X (.inl 2)
  let h : CoordRing k σ := rename Sum.inr s * u ^ 5
  have hjS : j (rename Sum.inr s) = i (rename Sum.inr s) := by
    have heq : j.comp (rename (Sum.inr : σ → Vars σ)).toRingHom =
        i.comp (rename (Sum.inr : σ → Vars σ)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          rename_C, hC]
      · intro t
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          rename_X, hX]
    exact DFunLike.congr_fun heq s
  have he : i v ^ 3 * j (form E a s) = l ^ 4 * Polynomial.aeval l (pullbackFactor (C a) x v h) := by
    have hU' : j (X (.inl 2)) = l * i u := hU
    have hd' : j (X (.inl 0)) = l * (1 - l) / i v := hd
    have hc' : j (X (.inl 1)) = l ^ 2 * (1 - l * i x) / i v := hc
    have heq : j (form E a s) = E (i (C a)) (l * (1 - l) / i v)
        (l ^ 2 * (1 - l * i x) / i v) (i h * l ^ 5) := by
      simp only [form, h, E, map_add, map_mul, map_sub, map_one, map_pow, hd', hc', hU', hjS, ← hC]
      ring
    rw [heq]
    exact pullback_identity (C a) x v h l hv.1
  have ht := (hunit (pullbackFactor (C a) x v h)).mpr (factor_nonzero x h hav)
  have h₄ : UnitAt V (l ^ 4) := by
    rw [show l ^ 4 = l * l * (l * l) by ring]
    exact (hl.mul hl).mul (hl.mul hl)
  have h₃ : UnitAt V ((i v) ^ 3) := by
    rw [show (i v) ^ 3 = i v * i v * i v by ring]
    exact (hv.mul hv).mul hv
  have h₃' : UnitAt V ((i v) ^ 3)⁻¹ := ⟨inv_ne_zero h₃.1, h₃.2.2, by rw [inv_inv]; exact h₃.2.1⟩
  have hmul := h₃'.mul (h₄.mul ht)
  rw [← he, inv_mul_cancel_left₀ h₃.1] at hmul
  exact hmul

private theorem not_ruled_embedding [Infinite k] (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    {P : Ideal (CoordRing k σ)} [P.IsPrime] (hgen : GenericComponent (form D a s) (form F a s) P)
    (hx : ∀ c : k, X (.inl 0) - C c ∉ P) : ¬ Nonempty (RuledField P →ₐ[k] Ambient k σ) := by
  rintro ⟨e⟩
  let A := CoordRing k σ ⧸ P
  let q := Ideal.Quotient.mkₐ k P
  let j : A →ₐ[k] RuledField P := IsScalarTower.toAlgHom k A (RuledField P)
  have hj : Function.Injective j := by
    change Function.Injective (algebraMap A (RuledField P))
    rw [IsScalarTower.algebraMap_eq A (Polynomial A) (RuledField P), Polynomial.algebraMap_eq]
    exact (IsFractionRing.injective (Polynomial A) (RuledField P)).comp Polynomial.C_injective
  let i := e.comp (j.comp q)
  have hi (p : CoordRing k σ) : i p = 0 ↔ p ∈ P := by
    change e (j (q p)) = 0 ↔ _
    have he : Function.Injective e := e.injective
    rw [← map_zero e, he.eq_iff, ← map_zero j, hj.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  let x := i (X (.inl 0))
  let v := i (X (.inl 1))
  let h := i (rename Sum.inr s * X (.inl 2) ^ 5)
  let b := algebraMap k (Ambient k σ) a
  have hb : i (C a) = b := i.commutes a
  have hd : D b x v h = 0 := by
    have hd := (hi _).mpr (hgen.1 (Ideal.subset_span (by simp : form D a s ∈ _)))
    simpa only [form, D, map_mul, map_pow, map_add, map_sub, map_one, hb, x, v, h] using hd
  have hf : F b x v h = 0 := by
    have hf := (hi _).mpr (hgen.1 (Ideal.subset_span (by simp : form F a s ∈ _)))
    simpa only [form, F, map_mul, map_pow, map_add, map_sub, map_one, hb, x, v, h] using hf
  have hc : cubic b x (x ^ 2 * v) = 0 := by rw [cubic_left b x v h, hd, hf]; ring
  obtain ⟨c, he⟩ := cubic_constant ha hΔ hc
  apply hx c
  rw [← hi, map_sub, sub_eq_zero]
  exact he.trans (i.commutes c).symm

/-- The algebraic conditions on one component and the other centre, without valuations. -/
def SeparateComponents (a : k) (s : MvPolynomial σ k) : Prop :=
  let d := form D a s
  let f := form F a s
  let e := form E a s
  let n := form N a s
  let v : CoordRing k σ := X (.inl 1)
  ∃ (_ : (Ideal.span {e, n}).IsPrime) (P : Ideal (CoordRing k σ)) (_ : P.IsPrime),
      GenericComponent d f P ∧ v ∉ P ∧ C a - v ∉ P ∧
      (∀ c : k, X (.inl 0) - C c ∉ P) ∧
      ¬ Nonempty (RuledField P ≃ₐ[k] RuledField (Ideal.span {e, n}))

/-- For finite `σ`, infinite `k`, `a ≠ 0` and elliptic `model a`, the component conditions in
`SeparateComponents a s`, including nonisomorphism of the ruled fields, imply `SeparatedCharts`. -/
theorem separated_of_components [Finite σ] [Infinite k] (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    (h : SeparateComponents a s) :
    SeparatedCharts (form E a s) (form N a s) (form F a s) (form D a s) := by
  have hd := form_D_ne_zero a s ha
  have he := form_E_ne_zero a s
  have hen := isRelPrime_E_N a s ha
  obtain ⟨hprime, P, hP, hgen, hv, hav, hx, hcen⟩ := h
  have hbd := not_ruled_embedding ha hΔ hgen hx
  obtain ⟨V, hV, hres, hunit, hpoly⟩ := exists_ratio_divisor k (Ambient k σ)
    (isRelPrime_D_F a s ha) hd hgen
  have hD := hunit (form D a s)
  have hq : form D a s ∈ P := hgen.1 (Ideal.subset_span (by simp))
  have hv' := (hunit (X (.inl 1))).mpr hv
  let i := algebraMap (CoordRing k σ) (Ambient k σ)
  let l := i (form F a s) / i (form D a s)
  have hl : UnitAt V l := by
    have heq := hpoly Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.map_X] at heq
    exact heq.mpr Polynomial.X_ne_zero
  refine ⟨V, hV, fun h => hD.mp h hq, hv', hl, unit_on_inverse a s hav V hv' hl hpoly, ?_, ?_⟩
  · rintro W ⟨Q, hQ, ht, hw⟩ hbad
    have hloc : LocalAt Q W := hw
    apply hres.distinct (hloc.residue k)
    rintro ⟨e⟩
    obtain ⟨ι⟩ := boundary_embedding ha s Q ht (by
      simpa only [hloc.unit_iff, not_not] using hbad)
    exact hbd ⟨ι.comp e.toAlgHom⟩
  · intro W hw hn
    exact hres.distinct (ratio_divisor_residue k hen he hw hn) hcen

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
