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
# Unbalanced donor quotas under heterogeneous sign readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, binary corruption models, pp. 132–134; §3.5.4, moments of samples, pp. 68–69. Vadhan treats
coordinate corruption and sample moments. The without-replacement donor model and its moment
calibration are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ImbalancedDonorPanelCalibration

/-- **Centered pair and triple readouts for a fixed-quota donor population.** Donor
signs have population mean $m$ and are drawn without replacement from $N>2$ positions.
Each observed sign has a private signed attenuation multiplying its conditional mean.
The pair and triple central products use distinct sampled sites. The one-site mean
at attenuation $a$ is $am$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, binary corruption models, pp. 132–134; §3.5.4, moments of samples, pp. 68–69. Vadhan
considers binary corruption and sample moments. The fixed-quota sign readouts with heterogeneous
attenuations are defined here. -/
noncomputable def centered (N m a b c : ℝ) :=
  (-a*b*(1-m^2)/(N-1),-4*a*b*c*m*(1-m^2)/((N-1)*(N-2)))

/-- **Three imbalanced donor readouts distinguish population size from independent sign noise.**
Both populations have more than two positions and nonzero means strictly between minus
one and one. Compare all site means, the centered product at one pair of distinct sites
and the centered triple extending this pair. Nonzero signed gains at the three anchor
sites suffice. The sizes agree, and the mean and all gains agree up to one joint sign.
The identification is algebraic and permits real sizes greater than two, though genuine
populations require integral sizes and achievable sign means.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, binary corruption models, pp. 132–134; §3.5.4, moments of samples, pp. 68–69. Vadhan
analyzes repeated binary readings. The separation of a without-replacement quota from
heterogeneous private gains by an odd centered product is proved here. -/
theorem identify {I : Type*} (N M m r : ℝ) (a b : I → ℝ) (i j k : I)
    (hn : 2 < N) (hM : 2 < M) (pm : -1 < m ∧ m < 1 ∧ m ≠ 0) (pr : -1 < r ∧ r < 1 ∧ r ≠ 0)
    (gains : a i ≠ 0 ∧ a j ≠ 0 ∧ a k ≠ 0) :
    ((∀ z,a z*m=b z*r) ∧ centered N m (a i) (a j) (a k)=centered M r (b i) (b j) (b k)) ↔
      N=M ∧ ((m=r ∧ a=b) ∨ (m= -r ∧ ∀ z,a z= -b z)) := by
  constructor
  · rintro ⟨means,obs⟩; have n1 : N-1≠0 := by linarith
    have n2 : N-2≠0 := by linarith
    have m1 : M-1≠0 := by linarith
    have m2 : M-2≠0 := by linarith
    have spread : 0<1-m^2 := by
      nlinarith only [mul_pos (sub_pos.mpr pm.2.1) (by linarith [pm.1] : 0 < 1+m)]
    let P := (centered N m (a i) (a j) (a k)).1
    let T := (centered N m (a i) (a j) (a k)).2
    have pn : P≠0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr gains.1) gains.2.1) spread.ne') n1
    have bridge (n u A B C : ℝ) (nz : n-1≠0) (nt : n-2≠0) :
        (centered n u A B C).2*(n-2)=4*(C*u)*(centered n u A B C).1 := by
      unfold centered; field_simp [nz,nt]
    have z : T*(N-2)=4*(a k*m)*P := bridge N m (a i) (a j) (a k) n1 n2
    have y : T*(M-2)=4*(a k*m)*P := by
      dsimp only [T,P]; rw [obs,means]; exact bridge M r (b i) (b j) (b k) m1 m2
    have tn : T≠0 := fun e ↦
      (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℝ)≠0) (mul_ne_zero gains.2.2 pm.2.2)) pn)
        (by rw [← z,e,zero_mul])
    have eq : N=M := by apply mul_left_cancel₀ tn; linear_combination z-y
    subst M; have p := congrArg Prod.fst obs; dsimp only [centered] at p
    have h := (div_eq_div_iff n1 n1).mp p
    have base : a i*a j*(1-m^2)=b i*b j*(1-r^2) := by
      apply mul_right_cancel₀ n1; linear_combination -h
    have prod : a i*a j*m^2=b i*b j*r^2 := by linear_combination a j*m*means i+b i*r*means j
    have same : a i*a j=b i*b j := by linear_combination base+prod
    have square : m^2=r^2 := by
      apply mul_left_cancel₀ (mul_ne_zero gains.1 gains.2.1); linear_combination prod-r^2*same
    have fact : (m-r)*(m+r)=0 := by linear_combination square
    refine ⟨rfl,?_⟩; rcases mul_eq_zero.mp fact with e|e
    · left; have mr := sub_eq_zero.mp e; subst r
      exact ⟨rfl,funext fun z ↦ mul_right_cancel₀ pm.2.2 (means z)⟩
    · right; have mr := eq_neg_of_add_eq_zero_left e; refine ⟨mr,fun z ↦ ?_⟩
      apply mul_right_cancel₀ pm.2.2; have h := means z; rw [mr] at h ⊢; linear_combination h
  · rintro ⟨rfl,⟨rfl,rfl⟩|⟨e,f⟩⟩; · exact ⟨fun _ ↦ rfl,rfl⟩
    refine ⟨fun z ↦ by rw [e,f]; ring,?_⟩; rw [e,f i,f j,f k]; unfold centered; congr 1 <;> ring

end MathlibExt.InformationTheory.ImbalancedDonorPanelCalibration
