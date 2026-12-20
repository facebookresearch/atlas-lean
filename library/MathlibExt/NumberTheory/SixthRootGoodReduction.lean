/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassSingularPoints
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic

/-!
# A sixth-root change giving good reduction

## References

* J. S. Milne, *Elliptic Curves*, second edition, II §3, “Semistable reduction”.
-/

namespace WeierstrassCurve
open IsLocalRing

/-- **A sixth-root scaling changes a cuspidal model into a model with good reduction.**
Let $p>3$ be prime. In a characteristic-zero discrete valuation ring $R$ of residue
characteristic $p$, suppose that $\pi$ is in the maximal ideal and $\pi^6=p$. Over its
fraction field the change $(x,y)=(\pi^2X,\pi^3Y)$ takes $y^2=x^3+px+p$ to
$Y^2=X^3+\pi^2X+1$. The special fiber of the second model is the elliptic curve
$Y^2=X^3+1$; the first fiber has a cusp at the geometric origin.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), 2021, Chapter II, §3, p. 60, gives the change after adjoining a sixth root of $p$ and the nonsingular reduction of the new model. Discriminant checks used here are derived here. -/
public theorem sixth_root_good_reduction_short_model {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CharP (ResidueField R) p]
    (π : R) (hπ : π ^ 6 = p) (hmem : π ∈ maximalIdeal R) :
    let W : WeierstrassCurve R := ⟨0,0,0,p,p⟩
    let V : WeierstrassCurve R := ⟨0,0,0,π^2,1⟩
    let κ := ResidueField R
    (∃ u : Kˣ, (u : K) = algebraMap R K π ∧
      (VariableChange.mk u 0 0 0) • W.map (algebraMap R K) = V.map (algebraMap R K)) ∧
    V.map (residue R) = (⟨0,0,0,0,1⟩ : WeierstrassCurve κ) ∧
    (V.map (residue R)).IsElliptic ∧
    ((W.map (residue R)).map (algebraMap κ (AlgebraicClosure κ))).IsCusp 0 0 := by
  intro W V κ
  have hn : π ≠ 0 := by
    rintro rfl; simp only [zero_pow (by decide : 6≠0)] at hπ
    exact (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero) hπ.symm
  have hK : algebraMap R K π ≠ 0 := by simpa using (IsFractionRing.injective R K).ne hn
  let u := Units.mk0 (algebraMap R K π) hK
  have H := congrArg (algebraMap R K) hπ
  simp only [map_pow,map_natCast] at H
  have hr : residue R π = 0 := (IsLocalRing.residue_eq_zero_iff π).mpr hmem
  have hv : V.map (residue R) = (⟨0,0,0,0,1⟩ : WeierstrassCurve κ) := by
    ext <;> simp [V,map,hr]
  refine ⟨⟨u,rfl,?_⟩,hv,?_,?_⟩
  · ext <;> simp [W,V,map,variableChange_def,u,←H] <;> field_simp [hK]
  · rw [hv,isElliptic_iff]; apply isUnit_iff_ne_zero.mpr
    have nz (m : ℕ) (hm : 0<m) (hm' : m<p) : (m:κ) ≠ 0 := fun e =>
      (Nat.not_dvd_of_pos_of_lt hm hm') ((CharP.cast_eq_zero_iff κ p m).mp e)
    have h2 : (2:κ) ≠ 0 := nz 2 (by decide) (by omega)
    have h3 : (3:κ) ≠ 0 := nz 3 (by decide) hp
    suffices H : (-16 : κ) * 27 ≠ 0 by convert H using 1; norm_num [Δ,b₂,b₄,b₆,b₈]
    exact mul_ne_zero (neg_ne_zero.mpr (by convert pow_ne_zero 4 h2 using 1; norm_num))
      (by convert pow_ne_zero 3 h3 using 1; norm_num)
  · have hz : (W.map (residue R)).map (algebraMap κ (AlgebraicClosure κ)) = ⟨0,0,0,0,0⟩ := by
      ext <;> simp [W,map]
    rw [hz]; apply isCusp_of_singular
    · norm_num [Affine.equation_iff]
    · simp [Affine.nonsingular_iff']
    · norm_num [c₄,b₂,b₄]

end WeierstrassCurve
