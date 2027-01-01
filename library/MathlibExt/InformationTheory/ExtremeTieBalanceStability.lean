/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Ties at sample extremes identify a rare atom only with square-root stability.**
An ordered law has one atom of mass $m$ and otherwise no ties. For an iid batch compare the
chances of a tie in the bottom two and in the top two, taking their difference divided by
their sum. For each batch size, an unknown strictly positive reporting factor common to both
tie rates cancels in that balance. Fix the three-draw balance $0<d<1$. Write $x=m/(3-m)$;
both continuous side masses are positive precisely for $0<x<(1-d)/2$. In these coordinates
the four-draw balance is $F(x)=2d/(1+d^2+2x^2)$. The least multiplier bounding squared mass
error by absolute four-draw balance error is $9(1+d^2)^2/(4d)$. No finite multiplier bounds
unsquared mass error on the same open family. In particular the instability does not require
balanced tails.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.19, p. 178, poses a problem about ordered samples.
Proved here: the sharp inverse stability and failure of a linear bound for extreme tie balances.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem extreme_tie_balance_stability (d : ℝ) (di : d ∈ Ioo (0 : ℝ) 1) :
    let K := 1+d^2; let I := Ioo (0:ℝ) ((1-d)/2); let M := fun x : ℝ => 3*x/(1+x)
    let F := fun x : ℝ => 2*d/(K+2*x^2)
    IsLeast {c : ℝ | ∀ x∈I,∀ y∈I,(M y-M x)^2≤c*|F y-F x|} (9*K^2/(4*d)) ∧
      ¬∃ c : ℝ,∀ x∈I,∀ y∈I,|M y-M x|≤c*|F y-F x| := by
  intro K I M F; have dpos := di.1; let D := fun x : ℝ => K+2*x^2
  have kp : 0<K := by dsimp only [K]; positivity
  have dp x : 0<D x := by dsimp only [D]; positivity
  have cap : 0<(1-d)/2 := by linarith only [di.2]
  have bound x (xi : x∈I) : D x≤K*(1+x)^2 := by
    have xu : x<1 := by linarith only [xi.2,di.1]
    dsimp only [D,K]; nlinarith only [mul_nonneg xi.1.le (sub_nonneg.mpr xu.le),xi.1,
      mul_nonneg (sq_nonneg d) (sq_nonneg x),mul_nonneg (sq_nonneg d) xi.1.le]
  have delta x (xp : 0<x) y (xy : x<y) :
      M y-M x=3*(y-x)/((1+x)*(1+y)) ∧ |F y-F x|=4*d*(y-x)*(y+x)/(D x*D y) := by
    have yp := xp.trans xy; constructor
    · dsimp only [M]; field_simp; ring
    · have eq : F x-F y=4*d*(y-x)*(y+x)/(D x*D y) := by
        change 2*d/D x-2*d/D y=_; field_simp [(dp x).ne',(dp y).ne']; dsimp only [D]; ring
      rw [abs_sub_comm,eq,abs_of_pos]; exact div_pos
        (mul_pos (mul_pos (mul_pos (by norm_num) di.1) (sub_pos.mpr xy)) (add_pos yp xp))
        (mul_pos (dp _) (dp _))
  let H := fun (q x y : ℝ) => 9*(y-x)*D x*D y≤4*d*q*(y+x)*(1+x)^2*(1+y)^2
  have clear q x (xp : 0<x) y (xy : x<y) : (M y-M x)^2≤q*|F y-F x| ↔ H q x y := by
    rw [(delta _ xp _ xy).1,(delta _ xp _ xy).2]; dsimp only [H]; have yp := xp.trans xy
    field_simp [(dp x).ne',(dp y).ne']; rw [le_div_iff₀ (mul_pos (dp x) (dp y))]
    constructor <;> intro h <;> linarith only [h]
  have start {b : ℝ} (bp : 0<b) {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
      (all : ∀ x∈Ioo (0:ℝ) b,f x≤g x) : f 0≤g 0 := by
    have h := closure_minimal (show Ioo (0:ℝ) b ⊆ {x | f x≤g x} from fun x hx => all x hx)
      (isClosed_le cf cg); rw [closure_Ioo bp.ne] at h; exact h (left_mem_Icc.mpr bp.le)
  let C := 9*K^2/(4*d)
  have c : 4*d*C=9*K^2 := mul_div_cancel₀ _ (by positivity : 4*d≠0)
  have one x (xi : x∈I) y (yi : y∈I) (xy : x<y) : (M y-M x)^2≤C*|F y-F x| := by
    apply (clear _ _ xi.1 _ xy).mpr; dsimp only [H]; rw [c]
    have prod := mul_le_mul (bound x xi) (bound y yi) (dp _).le (by positivity)
    have k := mul_le_mul_of_nonneg_left prod (sub_nonneg.mpr xy.le)
    nlinarith only [k,mul_nonneg xi.1.le (mul_nonneg (sq_nonneg K)
      (mul_nonneg (sq_nonneg (1+x)) (sq_nonneg (1+y))))]
  constructor
  · constructor
    · intro x xi y yi; rcases lt_trichotomy x y with lt|rfl|lt
      · exact one _ xi _ yi lt
      · simp
      · rw [abs_sub_comm,←neg_sub (M x)]; simpa only [neg_sq] using one _ yi _ xi lt
    · intro q law
      have inner y (yi : y∈I) : 9*K*D y≤4*d*q*(1+y)^2 := by
        have h : H q 0 y := start yi.1 (f:=fun x => 9*(y-x)*D x*D y)
          (g:=fun x => 4*d*q*(y+x)*(1+x)^2*(1+y)^2) (by dsimp only [D]; fun_prop)
          (by fun_prop) (fun x hx => (clear q x hx.1 y hx.2).mp (law x ⟨hx.1,hx.2.trans yi.2⟩ y yi))
        dsimp only [H,D] at h ⊢; apply (mul_le_mul_iff_right₀ yi.1).mp; linarith only [h]
      have h := start cap (f:=fun y => 9*K*D y) (g:=fun y => 4*d*q*(1+y)^2)
        (by dsimp only [D]; fun_prop) (by fun_prop) inner
      apply (div_le_iff₀ (by positivity : 0<4*d)).mpr; dsimp only [D] at h; linarith only [h]
  · rintro ⟨q,law⟩; have inner y (yi : y∈I) : 3*K*D y≤4*d*q*y*(1+y) := by
      have row x (hx : x∈Ioo (0:ℝ) y) : 3*D x*D y≤4*d*q*(y+x)*(1+x)*(1+y) := by
        have hi := law x ⟨hx.1,hx.2.trans yi.2⟩ y yi
        rw [(delta _ hx.1 _ hx.2).1,(delta _ hx.1 _ hx.2).2,abs_of_pos] at hi
        · have xp := hx.1; have yp := yi.1; field_simp [(dp x).ne',(dp y).ne'] at hi
          rw [le_div_iff₀ (mul_pos (dp x) (dp y))] at hi
          apply (mul_le_mul_iff_right₀ (sub_pos.mpr hx.2)).mp; linarith only [hi]
        · exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hx.2))
            (mul_pos (by linarith only [hx.1]) (by linarith only [yi.1]))
      have h := start yi.1 (f:=fun x => 3*D x*D y) (g:=fun x => 4*d*q*(y+x)*(1+x)*(1+y))
        (by dsimp only [D]; fun_prop) (by fun_prop) row
      dsimp only [D] at h ⊢; linarith only [h]
    have h := start cap (f:=fun y => 3*K*D y) (g:=fun y => 4*d*q*y*(1+y))
      (by dsimp only [D]; fun_prop) (by fun_prop) inner
    dsimp only [D] at h; nlinarith only [h,sq_pos_of_pos kp]

end InformationTheory
