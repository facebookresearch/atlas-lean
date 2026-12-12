/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **Calibrating alternating survival chances by shifting the start one tick.**
Given its initial phase and survival through all previous ticks, a trial survives the next
tick with alternating conditional probabilities $x,y$. Its initial phase is unobserved.
Repeat the experiment with the same starting mixture but advance the starting
phase by one tick. Denote the two one-tick survivals by $A,B$ and the common two-tick
survival by $C$. The entire unshifted and shifted survival curves follow from these three
numbers. For $A,B$ between zero and one, the sharp interval for $C$ is
$\max(0,A+B-1)\le C\le AB$. With the smaller chance first, the roots of the quadratic
with sum $A+B$ and product $C$ are the two chances. Their mixture is determined unless
the roots coincide. One unshifted curve alone can have different explanations.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.3(d), p. 175 (Markov transition probabilities).
Proved here: the shifted-start survival inverse, feasibility interval and one-curve alias.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem shifted_phase_survival_calibration (A B C : ℝ) (ha : A ∈ Icc 0 1)
    (hb : B ∈ Icc 0 1) :
    let fit := fun (x y w : ℝ) => 0≤x ∧ x≤y ∧ y≤1 ∧ w∈Icc 0 1 ∧
      A=w*x+(1-w)*y ∧ B=w*y+(1-w)*x ∧ C=x*y
    let z := sqrt ((A+B)^2-4*C); let x₀ := (A+B-z)/2; let y₀ := (A+B+z)/2
    ((∃ x y w,fit x y w) ↔ max 0 (A+B-1)≤C ∧ C≤A*B) ∧
      (∀ x y w,fit x y w → x=x₀ ∧ y=y₀ ∧ (x<y → w=(y-A)/(y-x))) ∧
      ∀ (x y w : ℝ) (a b : ℕ → ℝ),a 0=1 → b 0=1 → (∀ j,a (j+1)=x*b j) →
        (∀ j,b (j+1)=y*a j) → ∀ k : ℕ,
          w*a (2*k)+(1-w)*b (2*k)=(x*y)^k ∧
          w*a (2*k+1)+(1-w)*b (2*k+1)=(w*x+(1-w)*y)*(x*y)^k := by
  intro fit z X Y
  have sum x y w (f : fit x y w) : A+B=x+y := by
    rw [f.2.2.2.2.1,f.2.2.2.2.2.1]; ring
  have recover x y w (f : fit x y w) : x=X ∧ y=Y ∧ (x<y → w=(y-A)/(y-x)) := by
    have e := sum x y w f; have g := f.2.2.2.2.2.2; have ord := f.2.1
    have zz : z=y-x := by
      dsimp only [z]; rw [e,g,show (x+y)^2-4*(x*y)=(y-x)^2 by ring,sqrt_sq (sub_nonneg.mpr ord)]
    refine ⟨by dsimp only [X]; linarith only [e,zz],by dsimp only [Y]; linarith only [e,zz],?_⟩
    intro lt; apply (eq_div_iff (sub_pos.mpr lt).ne').mpr; rw [f.2.2.2.2.1]; ring
  refine ⟨⟨?_,?_⟩,recover,?_⟩
  · rintro ⟨x,y,w,f⟩; obtain ⟨xp,ord,yu,ww,aa,bb,cc⟩ := f
    have d := mul_nonneg (sub_nonneg.mpr yu) (sub_nonneg.mpr (ord.trans yu))
    have e := mul_nonneg (mul_nonneg ww.1 (sub_nonneg.mpr ww.2)) (sq_nonneg (x-y))
    rw [aa,bb,cc]; exact ⟨max_le (mul_nonneg xp (xp.trans ord)) (by nlinarith only [d]),
      by nlinarith only [e]⟩
  · rintro ⟨low,up⟩; obtain ⟨cp,lower⟩ := max_le_iff.mp low
    have rad : 0≤(A+B)^2-4*C := by nlinarith only [up,sq_nonneg (A-B)]
    have sq : z^2=(A+B)^2-4*C := sq_sqrt rad; have zp : 0≤z := sqrt_nonneg _
    have e0 : z≤A+B := (sq_le_sq₀ zp (add_nonneg ha.1 hb.1)).mp (by nlinarith only [sq,cp])
    have e1 : z≤2-A-B := (sq_le_sq₀ zp (by linarith only [ha.2,hb.2])).mp (by
      nlinarith only [sq,lower])
    have sep : |A-B|≤z := (sq_le_sq₀ (abs_nonneg _) zp).mp (by rw [sq_abs]; nlinarith only [sq,up])
    have lo : X≤A := by dsimp only [X]; linarith only [(abs_le.mp sep).1]
    have hi : A≤Y := by dsimp only [Y]; linarith only [(abs_le.mp sep).2]
    have sx : X+Y=A+B := by dsimp only [X,Y]; ring
    have xy : C=X*Y := by dsimp only [X,Y]; nlinarith only [sq]
    have xp : 0≤X := by dsimp only [X]; linarith only [e0]
    have yu : Y≤1 := by dsimp only [Y]; linarith only [e1]
    rcases lt_or_eq_of_le (lo.trans hi) with neq|eq
    · have d := sub_pos.mpr neq
      let w := (Y-A)/(Y-X); have p : 0≤w := div_nonneg (sub_nonneg.mpr hi) d.le
      have u : w≤1 := (div_le_one d).mpr (by linarith only [lo])
      have pr : w*(Y-X)=Y-A := div_mul_cancel₀ _ d.ne'
      exact ⟨X,Y,w,xp,neq.le,yu,⟨p,u⟩,by linarith only [pr],by linarith only [pr,sx],xy⟩
    · refine ⟨X,Y,0,xp,eq.le,yu,by constructor <;> norm_num,?_,?_,xy⟩ <;>
        linarith only [lo,hi,sx,eq]
  · intro x y w a b aa bb sa sb k
    have both j : a (2*j)=(x*y)^j ∧ b (2*j)=(x*y)^j := by
      induction j with
      | zero => simpa using And.intro aa bb
      | succ j ih => rw [show 2*(j+1)=2*j+1+1 by omega,sa,sb,sb,sa,ih.1,ih.2,pow_succ]
                     constructor <;> ring
    obtain ⟨l,r⟩ := both k; rw [sa,sb,l,r]; constructor <;> ring

end InformationTheory
