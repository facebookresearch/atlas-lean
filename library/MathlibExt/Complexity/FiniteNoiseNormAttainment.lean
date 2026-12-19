/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Finset Set

/-- **The weighted $p$-moment attains its minimum on the unit level of a noisy second moment.**
Let $I$ be finite, let $w_i > 0$ be weights with $\sum_i w_i = 1$, write $E[g] = \sum_i w_i g_i$,
and fix $0 < r < 1$ and $p > 0$. Put $G(f) = r^2 E[f^2] + (1 - r^2)(E f)^2$ (the constraint) and
$F(f) = E|f|^p$ (the objective), and let $S = \{f \mid G(f) = 1\}$. Then $S$ is compact; every
$f \in S$ satisfies $|f_i| \le 1/(r\sqrt{w_i})$ for every $i$; and there is $h \in S$ with
$F(h) \le F(f)$ for every $f \in S$ and $F(h)\,G(f)^{p/2} \le F(f)$ for every $f$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.19(b), p. 317, which minimizes the $p$-norm subject to the
noisy two-norm being one, on a finite alphabet with a positive law. The coordinate box, compact
level set and sharp homogeneous inequality for the attained minimum are proved here. The
characterization by two values from later parts is not claimed. -/
theorem finite_noise_norm_attainment {I : Type*} [Fintype I] (w : I → ℝ) (wp : ∀ i, 0 < w i)
    (sum : ∑ i, w i = 1) {p r : ℝ} (hp : 0 < p) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let G := fun (f : I → ℝ) => r^2*(∑ i,w i*(f i)^2)+(1-r^2)*(∑ i,w i*f i)^2
    let F := fun (f : I → ℝ) => ∑ i,w i*|f i|^p
    let S := {f | G f=1}
    IsCompact S ∧ (∀ f∈S,∀ i, |f i|≤1/(r*sqrt (w i))) ∧
      ∃ h∈S, (∀ f∈S,F h≤F f) ∧ (∀ f,F h*(G f)^(p/2)≤F f) := by
  classical
  intro G F S
  have r0 := hr.1
  have rs : 0≤1-r^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr.2.le) (show 0≤1+r by linarith)]
  have coord f i : (r*sqrt (w i)*f i)^2 ≤ G f := by
    have le := single_le_sum (s := Finset.univ) (f := fun j => w j*(f j)^2)
      (fun j _ => mul_nonneg (wp j).le (sq_nonneg _)) (mem_univ i)
    dsimp only [G]; rw [mul_pow,mul_pow,sq_sqrt (wp i).le]
    nlinarith only [mul_le_mul_of_nonneg_left le (sq_nonneg r),
      mul_nonneg rs (sq_nonneg (∑ i,w i*f i))]
  have box f (hf : f∈S) i : |f i|≤1/(r*sqrt (w i)) := by
    have z := coord f i; rw [show G f=1 from hf] at z
    have e : |r*sqrt (w i)*f i| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith only [z,sq_nonneg (r*sqrt (w i)*f i-1),
        sq_nonneg (r*sqrt (w i)*f i+1)]
    rw [abs_mul,abs_of_pos (mul_pos r0 (sqrt_pos.mpr (wp i)))] at e
    exact (le_div_iff₀ (mul_pos r0 (sqrt_pos.mpr (wp i)))).mpr (by linarith only [e])
  let B i := 1/(r*sqrt (w i)); have cg : Continuous G := by dsimp only [G]; fun_prop
  have cf : Continuous F := by dsimp only [F]; fun_prop (disch := positivity)
  have closed : IsClosed S := isClosed_eq cg continuous_const
  have comp : IsCompact S := (isCompact_Icc (a := fun i => -B i) (b := B)).of_isClosed_subset closed
    (fun f hf => ⟨fun i => (abs_le.mp (box f hf i)).1, fun i => (abs_le.mp (box f hf i)).2⟩)
  have ne : S.Nonempty := ⟨fun _ => 1,by change G _=1; simp [G,sum]⟩
  obtain ⟨h,hs,minimal⟩ := comp.exists_isMinOn ne cf.continuousOn
  refine ⟨comp,box,h,hs,fun f hf => minimal hf,?_⟩; intro f
  have nonneg : 0≤G f := add_nonneg
     (mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => mul_nonneg (wp i).le (sq_nonneg _)))
    (mul_nonneg rs (sq_nonneg _))
  rcases nonneg.eq_or_lt with z|z
  · rw [← z,zero_rpow (by positivity : p/2≠0),mul_zero]
    exact sum_nonneg fun i _ => mul_nonneg (wp i).le (rpow_nonneg (abs_nonneg _) _)
  · let a := (sqrt (G f))⁻¹; have ap : 0<a := inv_pos.mpr (sqrt_pos.mpr z)
    have scale : G (fun i => a*f i)=a^2*G f := by
      have e i : w i*(a*f i)^2=a^2*(w i*(f i)^2) := by ring
      have e' i : w i*(a*f i)=a*(w i*f i) := by ring
      dsimp only [G]; simp_rw [e,e',← mul_sum]; ring
    have inS : (fun i => a*f i)∈S := by
      change G _=1; rw [scale]; dsimp [a]; rw [inv_pow,sq_sqrt z.le]; field_simp
    have min : F h ≤ F (fun i => a*f i) := minimal inS
    have fs : F (fun i => a*f i)=a^p*F f := by
      dsimp only [F]; simp_rw [abs_mul,abs_of_pos ap,mul_rpow ap.le (abs_nonneg _)]
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    rw [fs] at min
    have id : (G f)^(p/2)*a^p=1 := by
      dsimp [a]; rw [inv_rpow (sqrt_nonneg _),sqrt_eq_rpow,← rpow_mul z.le,
        show (1/2:ℝ)*p=p/2 by ring]; field_simp
    nlinarith only [mul_le_mul_of_nonneg_left min (rpow_nonneg z.le (p/2)),
      congrArg (fun v : ℝ => v*F f) id]

end MathlibExt.Complexity
