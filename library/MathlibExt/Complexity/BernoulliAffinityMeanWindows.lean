/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset Set
open scoped BigOperators

/-- **A pooled mean gives two exact orientation windows for Bernoulli affinity calibration.**
Use finitely many probabilities strictly between 0 and 1, positive pooling weights summing
to one, and angular span $0<L<\pi/2$.
In square-root coordinates a Bernoulli probability is $\sin^2\theta$. Affinities to
an extreme reference fix nonnegative angular distances $d_i$, with maximum $L$ and
zero at the reference. A low-reference table has entries $\sin^2(t+d_i)$; its
complement describes every high-reference table. The respective pooled-mean windows
are open and reflected about one half. Each eligible orientation has one offset, and
when both are eligible the fitted tables differ even if their pooled means agree.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers inputs with heterogeneous bit biases.
The calibration windows for a one-anchor affinity experiment are proved here. -/
theorem bernoulli_affinity_mean_windows {I : Type*} [Fintype I] (w d : I → ℝ) (o z : I)
    (pw : ∀ i, 0 < w i) (unit : ∑ i, w i = 1) (ref : d o = 0) (span : 0 < d z)
    (short : d z < π / 2) (limits : ∀ i, d i ∈ Icc (0 : ℝ) (d z)) :
    let T := π/2-d z; let p := fun t i => sin (t+d i)^2
    let F := fun t => ∑ i,w i*p t i
    let G := fun t => ∑ i,w i*(1-p t i); let A := F 0; let B := F T
    A<B ∧ (∀ m,((∃! t,t∈Ioo (0:ℝ) T ∧ F t=m) ↔ m∈Ioo A B) ∧
      ((∃! t,t∈Ioo (0:ℝ) T ∧ G t=m) ↔ m∈Ioo (1-B) (1-A))) ∧
      (∀ s∈Ioo (0:ℝ) T,∀ t∈Ioo (0:ℝ) T,p s≠fun i => 1-p t i) ∧
      ∀ θ : I → ℝ,(∀ i,θ i∈Ioo (0:ℝ) (π/2)) →
        ((∀ i,θ o≤θ i) ∨ (∀ i,θ i≤θ o)) → (∀ i,cos (θ i-θ o)=cos (d i)) →
          ∃ t∈Ioo (0:ℝ) T,(∀ i,θ i=t+d i) ∨ (∀ i,θ i=π/2-(t+d i)) := by
  intro T p F G A B; have pt : 0<T := sub_pos.mpr short
  have angle {x y : ℝ} (nn : 0≤x) (lt : x<y) (hi : y≤π/2) : sin x^2<sin y^2 := by
    have pos := Real.pi_pos
    have v := strictMonoOn_sin (show x∈Icc (-(π/2)) (π/2) from ⟨by linarith,lt.le.trans hi⟩)
      (show y∈Icc (-(π/2)) (π/2) from ⟨by linarith,hi⟩) lt
    exact pow_lt_pow_left₀ v (sin_nonneg_of_nonneg_of_le_pi nn (by linarith)) (by decide)
  have inc : StrictMonoOn F (Icc 0 T) := by
    intro s hs t ht st; apply sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨o⟩)
    intro i _; apply mul_lt_mul_of_pos_left _ (pw i)
    apply angle (add_nonneg hs.1 (limits i).1) (by linarith only [st] : s+d i<t+d i) _
    have a := ht.2; dsimp only [T] at a; linarith only [a,(limits i).2]
  have cont : Continuous F := by dsimp [F,p]; fun_prop
  have lower : A<B := inc ⟨le_rfl,pt.le⟩ ⟨pt.le,le_rfl⟩ pt
  have unique m : (∃! t,t∈Ioo (0:ℝ) T ∧ F t=m) ↔ m∈Ioo A B := by
    constructor
    · rintro ⟨t,⟨ht,rfl⟩,_⟩; exact ⟨inc ⟨le_rfl,pt.le⟩ ⟨ht.1.le,ht.2.le⟩ ht.1,
        inc ⟨ht.1.le,ht.2.le⟩ ⟨pt.le,le_rfl⟩ ht.2⟩
    · rintro ⟨lo,hi⟩; obtain ⟨t,ht,e⟩ := intermediate_value_Icc pt.le cont.continuousOn
        (show m∈Icc (F 0) (F T) from ⟨lo.le,hi.le⟩)
      refine ⟨t,⟨⟨lt_of_le_of_ne ht.1 (by rintro rfl; exact lo.ne e),
        lt_of_le_of_ne ht.2 (by rintro rfl; exact hi.ne e.symm)⟩,e⟩,?_⟩
      rintro s ⟨hs,eq⟩; exact inc.injOn ⟨hs.1.le,hs.2.le⟩ ht (eq.trans e.symm)
  have rev t : G t=1-F t := by
    dsimp only [G,F]; simp_rw [mul_sub,mul_one]; rw [sum_sub_distrib,unit]
  refine ⟨lower,fun m => ⟨unique m,?_⟩,?_,?_⟩
  · simp_rw [rev,show ∀ t,1-F t=m ↔ F t=1-m by
      intro t; constructor <;> intro h <;> linarith only [h]]
    rw [unique]; constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith only [l,r]
  · intro s hs t ht eq
    have order x (hx : x∈Ioo (0:ℝ) T) : p x o<p x z := by
      dsimp only [p]; rw [ref,add_zero]; apply angle hx.1.le (by linarith only [span])
      have v := hx.2; dsimp only [T] at v; linarith only [v]
    have u := congrFun eq o; have v := congrFun eq z
    linarith only [u,v,order s hs,order t ht]
  · intro θ bounds extreme hits
    have piPos := pi_pos
    have D i : d i∈Icc (0:ℝ) π := ⟨(limits i).1,by linarith only [(limits i).2,short,piPos]⟩
    rcases extreme with low|high
    · have eq i : θ i-θ o=d i := by
        apply strictAntiOn_cos.injOn _ (D i) (hits i)
        exact ⟨sub_nonneg.mpr (low i),by linarith only [(bounds i).2,(bounds o).1,piPos]⟩
      refine ⟨θ o,⟨(bounds o).1,?_⟩,Or.inl (fun i => by linarith only [eq i])⟩
      dsimp only [T]; linarith only [eq z,(bounds z).2]
    · have eq i : θ o-θ i=d i := by
        have inside : θ o-θ i∈Icc (0:ℝ) π :=
          ⟨sub_nonneg.mpr (high i),by linarith only [(bounds o).2,(bounds i).1,piPos]⟩
        apply strictAntiOn_cos.injOn inside (D i); rw [←cos_neg (θ o-θ i),neg_sub]; exact hits i
      refine ⟨π/2-θ o,⟨sub_pos.mpr (bounds o).2,?_⟩,Or.inr (fun i => by linarith only [eq i])⟩
      dsimp only [T]; linarith only [eq z,(bounds z).1]

end MathlibExt.Probability
