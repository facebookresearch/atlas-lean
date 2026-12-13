/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Robust oracle effort over a continuous tilt family

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates a bounded oracle average. Here its
stratum weights vary with a scalar tilt, whereas the sampling proposal must be fixed.
-/

@[expose] public section
namespace MathlibExt.Probability.CentralTiltOracleMinimax

/-- **Second moment for an importance proposal on a three-stratum tilt curve.**
For $K>0$ and $t>0$ the unnormalized target masses are $1,Kt,t^2$. The proposal
probabilities $x,y,z$ are strictly positive, sum to one and do not vary with the target.
The bill sums the squared target probabilities divided by their proposal probabilities.
The two limit targets consist of the first stratum alone or the third stratum alone.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates oracle averages by sampling. Here
different weighted averages must use the same proposal distribution. -/
noncomputable def bill (K t x y z : ℝ) :=
  (1/x+(K*t)^2/y+t^4/z)/(1+K*t+t^2)^2

/-- **Two endpoint targets and the central tilt jointly determine the minimax proposal.**
Assume $K>0$ and compare strictly positive probabilities on three named strata
that sum to one. Include both limiting point targets in the continuous family
of positive tilts. Put $b=K^2/(K^2+4K+2)$. Only the proposal proportional to
$(1,b,1)$ keeps the whole family's bill at most $2+b$. At this proposal both
limits and the central tilt attain that amount; all other interior tilts cost
strictly less. No symmetry restriction is placed on the competing proposal.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for an estimate of an oracle mean. The
common design here must also protect intermediate target laws that give the middle stratum
positive weight. -/
theorem design (K : ℝ) (pk : 0 < K) :
    let b := K^2/(K^2+4*K+2); let H := 2+b; let e := 1/H; let m := b/H
    (0<e ∧ 0<m ∧ e+m+e=1 ∧ 1/e=H) ∧
      (∀ t>0,bill K t e m e≤H ∧ (bill K t e m e=H ↔ t=1)) ∧
      ∀ x y z : ℝ,0<x → 0<y → 0<z → x+y+z=1 →
        ((1/x≤H ∧ 1/z≤H ∧ ∀ t>0,bill K t x y z≤H) ↔ x=e ∧ y=m ∧ z=e) := by
  intro b H e m; have den : 0<K^2+4*K+2 := by positivity
  have pb : 0<b := div_pos (sq_pos_of_pos pk) den
  have weight : (K^2+4*K+2)*b=K^2 := by dsimp [b]; field_simp
  have small : b<K := by
    apply (div_lt_iff₀ den).mpr
    nlinarith only [pk,sq_pos_of_pos pk,pow_pos pk 3]
  have ph : 0<H := by dsimp [H]; linarith only [pb]
  have pe : 0<e := one_div_pos.mpr ph; have pm : 0<m := div_pos pb ph
  have unit : e+m+e=1 := by dsimp [e,m]; field_simp [ph.ne']; dsimp [H]; ring
  have ep : 1/e=H := by dsimp [e]; simp
  have bound (t : ℝ) (pt : 0<t) : bill K t e m e≤H ∧ (bill K t e m e=H ↔ t=1) := by
    let d := 1+K*t+t^2; have pd : 0<d := by dsimp [d]; positivity
    have identity : (H-bill K t e m e)*d^2=2*H*K*t*(t-1)^2 := by
      have kb : K^2/b=K^2+4*K+2 := (div_eq_iff pb.ne').mpr weight.symm
      have form : bill K t e m e=((1+t^4)*H+(K^2/b)*H*t^2)/d^2 := by
        dsimp only [bill,e,m]; change (_)/d^2=_; congr 1; field_simp [ph.ne',pb.ne']; ring
      rw [form,kb]; field_simp [pd.ne']; dsimp [d]; ring
    have p : 0<2*H*K*t := by positivity
    constructor
    · apply sub_nonneg.mp; apply nonneg_of_mul_nonneg_left (b:=d^2) _ (sq_pos_of_pos pd)
      rw [identity]; exact mul_nonneg p.le (sq_nonneg _)
    · constructor
      · intro h; rw [h,sub_self,zero_mul] at identity
        have z := (mul_eq_zero.mp identity.symm).resolve_left p.ne'
        nlinarith only [z,sq_nonneg (t-1)]
      · rintro rfl
        norm_num at identity
        exact (sub_eq_zero.mp (identity.resolve_right pd.ne')).symm
  refine ⟨⟨pe,pm,unit,ep⟩,bound,?_⟩
  intro x y z px py pz norm; constructor
  · rintro ⟨hx,hz,all⟩
    have lo : e≤x := (div_le_iff₀ ph).mpr (by linarith only [(div_le_iff₀ px).mp hx])
    have hi : e≤z := (div_le_iff₀ ph).mpr (by linarith only [(div_le_iff₀ pz).mp hz])
    have ym : y≤m := by linarith only [lo,hi,norm,unit]
    have tight := (bound 1 (by norm_num)).2.mpr rfl
    have ce : 1/x+K^2/y+1/z≤1/e+K^2/m+1/e := by
      have h := (all 1 (by norm_num)).trans_eq tight.symm; dsimp [bill] at h; norm_num at h
      simpa only [one_div] using (div_le_div_iff_of_pos_right (by positivity : 0<(1+K+1)^2)).mp h
    have tangent (a A : ℝ) (p : 0<a) (P : 0<A) : 1/A+(A-a)/A^2≤1/a := by
      field_simp [p,P]; nlinarith only [sq_nonneg (a-A)]
    have cost := mul_le_mul_of_nonneg_left (tangent y m py pm) (sq_nonneg K)
    have heavy : 1/e^2<K^2/m^2 := by
      dsimp [e,m]
      field_simp [ph,pb]
      nlinarith only [mul_pos (sub_pos.mpr small) (add_pos pk pb)]
    have gain : (m-y)*(K^2/m^2-1/e^2)≤0 := by
      linear_combination ce+(tangent x e px pe)+(tangent z e pz pe)+cost+(norm-unit)/e^2
    have eq : y=m := by
      by_contra! h
      exact (not_lt_of_ge gain) (mul_pos (sub_pos.mpr (lt_of_le_of_ne ym h)) (sub_pos.mpr heavy))
    exact ⟨by linarith only [hi,norm,unit,eq,lo],eq,by linarith only [hi,norm,unit,eq,lo]⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨ep.le,ep.le,fun t pt ↦ (bound t pt).1⟩

end MathlibExt.Probability.CentralTiltOracleMinimax
