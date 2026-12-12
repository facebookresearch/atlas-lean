/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.TateCurve
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic

/-!
# Specialization of the integral Tate model on a punctured p-adic disc

## References

* J. S. Milne, *Elliptic Curves*, second edition, the p-adic Tate subsection of Chapter III.
-/
namespace TateCurve
open PowerSeries WeierstrassCurve Filter
open scoped Topology PowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime]
private lemma linearTopology (p : ℕ) [Fact p.Prime] : IsLinearTopology ℤ_[p] ℤ_[p] := by
  let ball (r : { t : ℝ // 0 < t }) : Ideal ℤ_[p] :=
    { carrier := {x | ‖x‖ < r.val}
      zero_mem' := by simpa using r.prop
      add_mem' := fun {x y} hx hy => (PadicInt.nonarchimedean x y).trans_lt (max_lt hx hy)
      smul_mem' := fun a x hx => by
        change ‖a * x‖ < r.val; rw [norm_mul]
        exact
          ((mul_le_mul_of_nonneg_right (PadicInt.norm_le_one a) (norm_nonneg x)).trans_eq
                (one_mul _)).trans_lt
            hx }
  apply
    IsLinearTopology.mk_of_hasBasis ℤ_[p] (S := Ideal ℤ_[p]) (s := ball) (p := fun _ =>
      True)
  apply Metric.nhds_basis_ball.to_hasBasis
  · intro r hr; exact ⟨⟨r, hr⟩, trivial, by simp [ball, Metric.ball, dist_zero_right]⟩
  · intro r _; exact ⟨r.val, r.prop, by simp [ball, Metric.ball, dist_zero_right]⟩

private lemma canEval {q : ℤ_[p]} (hq : ‖q‖ < 1) : HasEval q :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq

local instance inverseJLinearTopology {p : ℕ} [Fact p.Prime] : IsLinearTopology ℤ_[p] ℤ_[p] :=
  linearTopology p

private noncomputable def evalAt (q : ℤ_[p]) (hq : ‖q‖ < 1) : PowerSeries ℤ →+* ℤ_[p] :=
  PowerSeries.eval₂Hom (φ := Int.castRingHom ℤ_[p]) continuous_of_discreteTopology
    (canEval hq)

private lemma evalAt_eq (q : ℤ_[p]) (hq : ‖q‖ < 1) :
    ⇑(evalAt q hq) = PowerSeries.eval₂ (Int.castRingHom ℤ_[p]) q :=
  PowerSeries.coe_eval₂Hom ..

private lemma evalX (q : ℤ_[p]) (hq : ‖q‖ < 1) : evalAt q hq X = q := by
  rw [evalAt_eq, eval₂_X]

private lemma evalC (q : ℤ_[p]) (hq : ‖q‖ < 1) (z : ℤ) : evalAt q hq (C z) = z := by
  rw [evalAt_eq, eval₂_C]; rfl

private lemma evalHasSum (q : ℤ_[p]) (hq : ‖q‖ < 1) (f : PowerSeries ℤ) :
    HasSum (fun n => ((coeff n f : ℤ) : ℤ_[p]) * q ^ n) (evalAt q hq f) := by
  rw [evalAt_eq]
  exact
    hasSum_eval₂ (φ := Int.castRingHom ℤ_[p]) continuous_of_discreteTopology (canEval hq)
      f

private lemma deltaTerms :
    constantCoeff tatePowerSeries.Δ = 0 ∧ coeff 1 tatePowerSeries.Δ = 1 := by
  have form :
    tatePowerSeries.Δ =
      -tateA6 + tateA4 ^ 2 - 64 * tateA4 ^ 3 - 432 * tateA6 ^ 2 +
        72 * (tateA4 * tateA6) :=
    by simp [tatePowerSeries, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]; ring
  have cc4 := constantCoeff_tateA4; have cc6 := constantCoeff_tateA6
  rw [form]; constructor
  · simp [cc4, cc6]
  · change
      coeff 1
          (-tateA6 + tateA4 ^ 2 - C 64 * tateA4 ^ 3 - C 432 * tateA6 ^ 2 +
            C 72 * (tateA4 * tateA6)) =
        1
    simp [pow_succ, coeff_one_mul, cc4, cc6, coeff_one_tateA6, coeff_one_tateA4]

private lemma cFour : constantCoeff tatePowerSeries.c₄ = 1 := by
  simp [tatePowerSeries, WeierstrassCurve.c₄, b₂, b₄, constantCoeff_tateA4]

private lemma lipschitzEval {q r : ℤ_[p]} (hq : ‖q‖ < 1) (hr : ‖r‖ < 1)
    (f : PowerSeries ℤ) : ‖evalAt q hq f - evalAt r hr f‖ ≤ ‖q - r‖ := by
  have sums := (evalHasSum q hq f).sub (evalHasSum r hr f)
  apply le_of_tendsto sums.norm
  apply Filter.Eventually.of_forall; intro s
  have term (i : ℕ) :
    ‖((coeff i f : ℤ) : ℤ_[p]) * q ^ i - ((coeff i f : ℤ) : ℤ_[p]) * r ^ i‖ ≤ ‖q - r‖ := by
    rw [← mul_sub, ← geom_sum₂_mul]; rw [← mul_assoc, norm_mul]
    exact
      (mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)).trans_eq
        (one_mul _)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (PadicInt.nonarchimedean ..).trans (max_le (term i) ih)

private lemma evalCompos {q : ℤ_[p]} (hq : ‖q‖ < 1) (f g : PowerSeries ℤ)
    (hg : constantCoeff g = 0) (hd : ‖evalAt q hq g‖ < 1) :
    evalAt q hq (f.subst g) = evalAt _ hd f := by
  let h :=
    PowerSeries.HasSubst.of_constantCoeff_zero
      (show MvPowerSeries.constantCoeff g = 0 from hg)
  have id1 : f.subst g = eval₂ (algebraMap ℤ (PowerSeries ℤ)) g f := by
    change MvPowerSeries.subst (fun _ : Unit => g) f = _
    rw [MvPowerSeries.subst_eq_eval₂]; rfl
  have cont : Continuous (evalAt q hq) := by
    rw [evalAt_eq]
    exact continuous_eval₂ continuous_of_discreteTopology (canEval hq)
  have cp :=
    PowerSeries.comp_eval₂ (φ := algebraMap ℤ (PowerSeries ℤ))
      continuous_of_discreteTopology h.hasEval (ε := evalAt q hq) cont
  rw [id1, evalAt_eq (evalAt q hq g) hd]
  simpa only [Function.comp_apply,
    show (evalAt q hq).comp (algebraMap ℤ (PowerSeries ℤ)) = Int.castRingHom ℤ_[p] from
        Subsingleton.elim _ _] using
    congrFun cp f

private noncomputable def c4unit : (PowerSeries ℤ)ˣ :=
  (isUnit_iff_constantCoeff.mpr (cFour ▸ isUnit_one)).unit

private noncomputable def recip :=
  tatePowerSeries.Δ * ((c4unit⁻¹).val) ^ 3

private lemma recipEq : recip * tatePowerSeries.c₄ ^ 3 = tatePowerSeries.Δ := by
  change _ * c4unit.val ^ 3 = _; dsimp only [recip]
  rw [mul_assoc, ← mul_pow, show ((c4unit⁻¹).val * c4unit.val) = 1 from c4unit.inv_val,
    one_pow, mul_one]

private lemma recipCC : constantCoeff recip = 0 := by simp [recip, deltaTerms.1]

private lemma recipOne : coeff 1 recip = 1 := by
  have h := congrArg (coeff 1) recipEq
  simpa [coeff_one_mul, cFour, recipCC, deltaTerms.2] using h

private noncomputable def invrec :=
  recip.substInvOfIsUnit (recipOne ▸ isUnit_one)

private lemma invCC : constantCoeff invrec = 0 :=
  constantCoeff_substInvOfIsUnit ..

private lemma invL : recip.subst invrec = X :=
  subst_substInvOfIsUnit_right recip recipCC _

private lemma invR : invrec.subst recip = X :=
  subst_substInvOfIsUnit_left recip recipCC _

private lemma discMap {q : ℤ_[p]} (hq : ‖q‖ < 1) (f : PowerSeries ℤ)
    (h : constantCoeff f = 0) : ‖evalAt q hq f‖ < 1 := by
  obtain ⟨a, rfl⟩ := X_dvd_iff.mpr h; rw [map_mul, evalX, norm_mul]
  exact
    (mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg q)).trans_lt
      (by rwa [mul_one])

private lemma inversePair (p : ℕ) [Fact p.Prime] :
    ∃ E : { q : ℤ_[p] // ‖q‖ < 1 } ≃ᵢ { t : ℤ_[p] // ‖t‖ < 1 },
      (∀ q, (E q).val = evalAt q.val q.prop recip) ∧
        (∀ t, (E.symm t).val = evalAt t.val t.prop invrec) := by
  let f (q : { q : ℤ_[p] // ‖q‖ < 1 }) :=
    (⟨evalAt q.val q.prop recip, discMap q.prop _ recipCC⟩ : { q : ℤ_[p] // ‖q‖ < 1 })
  let g (q : { q : ℤ_[p] // ‖q‖ < 1 }) :=
    (⟨evalAt q.val q.prop invrec, discMap q.prop _ invCC⟩ : { q : ℤ_[p] // ‖q‖ < 1 })
  have gf (q) : g (f q) = q :=
    Subtype.ext
      (by change evalAt _ _ invrec = q.val; rw [← evalCompos _ _ _ recipCC, invR, evalX])
  have fg (q) : f (g q) = q :=
    Subtype.ext
      (by change evalAt _ _ recip = q.val; rw [← evalCompos _ _ _ invCC, invL, evalX])
  let E : { q : ℤ_[p] // ‖q‖ < 1 } ≃ᵢ { t : ℤ_[p] // ‖t‖ < 1 } :=
    { toFun := f, invFun := g, left_inv := gf, right_inv := fg,
      isometry_toFun := by
        rw [isometry_iff_dist_eq]; intro x y
        apply le_antisymm (lipschitzEval x.prop y.prop recip)
        calc
          dist x y = dist (g (f x)) (g (f y)) := by rw [gf, gf]
          _ ≤ _ := lipschitzEval (f x).prop (f y).prop invrec }
  exact ⟨E, fun _ => rfl, fun _ => rfl⟩

private def forwardJet {R : Type*} [CommRing R] (x : R) :=
  x - 744 * x ^ 2 + 356652 * x ^ 3

private def reverseJet {R : Type*} [CommRing R] (x : R) :=
  x + 744 * x ^ 2 + 750420 * x ^ 3

private lemma undo {R : Type*} [CommRing R] {x : R} (h : x ^ 4 = 0) :
    reverseJet (forwardJet x) = x := by
  unfold reverseJet forwardJet
  linear_combination
    ((-732408480) * x ^ 0 + (1654230393936) * x ^ 1 + (-1409148349697664) * x ^ 2 +
            (730804855462925760) * x ^ 3 +
          (-213053129576592053760) * x ^ 4 +
        (34043828301859636719360) * x ^ 5) *
      h

private lemma jets : (X : PowerSeries ℤ) ^ 4 ∣ invrec - reverseJet X := by
  let I := Ideal.span {(X : PowerSeries ℤ) ^ 4}; let Q := (PowerSeries ℤ) ⧸ I
  let ρ := Ideal.Quotient.mk I
  let x := ρ X
  have nil : x ^ 4 = 0 := by
    rw [show x ^ 4 = ρ (X ^ 4) from (map_pow ..).symm]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  let a4 : PowerSeries ℤ := -5 * X - 45 * X ^ 2 - 140 * X ^ 3
  let a6 : PowerSeries ℤ := -X - 23 * X ^ 2 - 154 * X ^ 3
  have a4e : ρ tateA4 = ρ a4 := by
    apply Ideal.Quotient.eq.mpr; apply Ideal.mem_span_singleton.mpr; rw [X_pow_dvd_iff]
    intro m hm
    interval_cases m <;>
        simp only [a4, map_sub, map_neg, coeff_tateA4, coeff_X, coeff_X_pow, coeff_ofNat_mul,
          neg_mul, ite_true] <;>
      decide +kernel
  have a6e : ρ tateA6 = ρ a6 := by
    apply Ideal.Quotient.eq.mpr; apply Ideal.mem_span_singleton.mpr; rw [X_pow_dvd_iff]
    intro m hm
    interval_cases m <;>
        simp only [a6, map_sub, map_neg, coeff_tateA6, coeff_X, coeff_X_pow, coeff_ofNat_mul,
          tateB, ite_true] <;>
      decide +kernel
  have f4 : tatePowerSeries.c₄ = 1 - 48 * tateA4 := by
    simp [tatePowerSeries, c₄, b₂, b₄]
    ring
  have fD :
    tatePowerSeries.Δ =
      -tateA6 + tateA4 ^ 2 - 64 * tateA4 ^ 3 - 432 * tateA6 ^ 2 +
        72 * (tateA4 * tateA6) :=
    by simp [tatePowerSeries, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]; ring
  have e : ρ (forwardJet X) * ρ tatePowerSeries.c₄ ^ 3 = ρ tatePowerSeries.Δ := by
    simp only [forwardJet, f4, fD, map_add, map_sub, map_mul, map_pow, map_one, map_neg,
      map_ofNat, a4e, a6e, a4, a6]
    change
      forwardJet x * (1 - 48 * (-5 * x - 45 * x ^ 2 - 140 * x ^ 3)) ^ 3 =
        -(-x - 23 * x ^ 2 - 154 * x ^ 3) + (-5 * x - 45 * x ^ 2 - 140 * x ^ 3) ^ 2 -
              64 * (-5 * x - 45 * x ^ 2 - 140 * x ^ 3) ^ 3 -
            432 * (-x - 23 * x ^ 2 - 154 * x ^ 3) ^ 2 +
          72 * ((-5 * x - 45 * x ^ 2 - 140 * x ^ 3) * (-x - 23 * x ^ 2 - 154 * x ^ 3))
    unfold forwardJet
    linear_combination
      ((140361799) * x ^ 0 + (51723000408) * x ^ 1 + (5756166347312) * x ^ 2 +
                    (138165915129600) * x ^ 3 +
                  (1620264869913600) * x ^ 4 +
                (11003370571878400) * x ^ 5 +
              (44924940361728000) * x ^ 6 +
            (104140024676352000) * x ^ 7 +
          (108231202308096000) * x ^ 8) *
        nil
  have fd : ρ recip = ρ (forwardJet X) := by
    apply ((c4unit.isUnit.map ρ).pow 3).mul_left_inj.mp
    calc
      ρ recip * ρ tatePowerSeries.c₄ ^ 3 = ρ tatePowerSeries.Δ := by
        rw [← map_pow, ← map_mul, recipEq]
      _ = _ := e.symm
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp fd)
  have imX : (X : PowerSeries ℤ) ∣ invrec := X_dvd_iff.mpr invCC
  obtain ⟨b, hb⟩ := imX
  let y := ρ invrec
  have yn : y ^ 4 = 0 := by
    change ρ invrec ^ 4 = 0
    rw [hb, map_mul, mul_pow, nil, zero_mul]
  let S := substAlgHom (R := ℤ) (HasSubst.of_constantCoeff_zero (a := invrec) invCC)
  have sx : S X = invrec := by
    dsimp only [S]
    rw [coe_substAlgHom, subst_X (HasSubst.of_constantCoeff_zero (a := invrec) invCC)]
  have sy : S recip = X := by dsimp only [S]; rw [coe_substAlgHom, invL]
  have H := congrArg (ρ.comp S.toRingHom) ha
  have xy : x = forwardJet y := by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      forwardJet, map_sub, map_add, map_mul, map_pow, map_ofNat, sx, sy] at H
    change x - (y - 744 * y ^ 2 + 356652 * y ^ 3) = y ^ 4 * ρ (S a) at H
    rw [yn, zero_mul] at H; exact sub_eq_zero.mp H
  apply Ideal.mem_span_singleton.mp; apply Ideal.Quotient.eq_zero_iff_mem.mp
  have rev := undo yn; change ρ (invrec - reverseJet X) = 0
  simpa [reverseJet, map_ofNat, show ρ X = x from rfl, xy, y] using
    sub_eq_zero.mpr rev.symm

/--
**The reciprocal Tate j-invariant is an isometry of the p-adic open unit disc onto itself.**
With $t=1/j$, the inverse is an integral convergent series $q=t+744t^2+750420t^3+\cdots$. Each
j-invariant of absolute value greater than one comes from exactly one Tate parameter.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), Chapter III, (26) and the paragraph following it, p. 103. Milne gives integral inversion and existence. Isometry, uniqueness and these inverse coefficients are derived here; the integral Tate model is taken as known.
-/
public theorem reciprocal_tate_j_isometry_and_inverse_parameter (p : ℕ) [Fact p.Prime] :
    ∃ (f g : PowerSeries ℤ) (E : { q : ℤ_[p] // ‖q‖ < 1 } ≃ᵢ { t : ℤ_[p] // ‖t‖ < 1 }),
      f * tatePowerSeries.c₄ ^ 3 = tatePowerSeries.Δ ∧
        f.subst g = X ∧
          g.subst f = X ∧
            (X : PowerSeries ℤ) ^ 4 ∣ g - (X + 744 * X ^ 2 + 750420 * X ^ 3) ∧
              (∀ q, HasSum (fun n => ((coeff n f : ℤ) : ℤ_[p]) * q.val ^ n) (E q).val) ∧
                (∀ t,
                    HasSum (fun n => ((coeff n g : ℤ) : ℤ_[p]) * t.val ^ n)
                      (E.symm t).val) ∧
                  (∀ q : { q : ℤ_[p] // ‖q‖ < 1 }, ‖(E q).val‖ = ‖q.val‖) ∧
                    ∀ J : ℚ_[p],
                      1 < ‖J‖ →
                        ∃! q : { q : ℤ_[p] // ‖q‖ < 1 }, ((E q).val : ℚ_[p]) = J⁻¹ := by
  obtain ⟨E, he, hg⟩ := inversePair p
  let z : { q : ℤ_[p] // ‖q‖ < 1 } := ⟨0, by simp⟩
  have ez : E z = z :=
    Subtype.ext
      (by
        rw [he]; obtain ⟨v, e⟩ := X_dvd_iff.mpr recipCC; rw [e, map_mul, evalX]
        simp [z])
  refine
    ⟨recip, invrec, E, recipEq, invL, invR, jets, fun q =>
      he q ▸ evalHasSum q.val q.prop _, fun t => hg t ▸ evalHasSum t.val t.prop _, ?_, ?_⟩
  · intro q; have h := E.isometry.dist_eq q z; rw [ez] at h
    simpa [z, Subtype.dist_eq] using h
  · intro J h; have sm : ‖J⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    let t : { q : ℤ_[p] // ‖q‖ < 1 } := ⟨⟨J⁻¹, sm.le⟩, sm⟩
    refine ⟨E.symm t, ?_, ?_⟩
    · exact
        congrArg (fun q : { q : ℤ_[p] // ‖q‖ < 1 } => (q.val : ℚ_[p]))
          (E.apply_symm_apply t)
    · intro q hq; apply E.injective; rw [E.apply_symm_apply]
      exact Subtype.ext (Subtype.ext hq)


end TateCurve
