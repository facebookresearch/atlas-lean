/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Majority and split probabilities with partial vote reuse

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and majority, pp. 22–23. Vadhan amplifies by independent majority
votes. The partial-copy model and its threshold calibration are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ClonedTriplePanelThresholds
open Finset

/-- **Majority and split readings for a partially copied triple.** At one threshold
let $u$ be the chance of a positive draw. Three independent votes occur with probability $a$;
with probability $b$ just one vote is copied and the third is independent. The remaining
case makes all votes copies of a single draw. Choose the mode independently of the draws,
with $a,b≥0$ and $a+b≤1$. Conditional on any mode, draw its distinct source votes independently
with the same Bernoulli($u$) law before copying. A split means the votes are not unanimous.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and majority, pp. 22–23. Vadhan uses independent majority votes.
The two readings for a mixture of reuse modes are defined here. -/
def panel (a b u : ℝ) := (u+a*u*(1-u)*(2*u-1),(3*a+2*b)*u*(1-u))

private theorem cubic {A B C : ℝ} (x : Fin 3 → ℝ) (pos : ∀ i, 0 < x i)
    (sep : Function.Injective x) (zero : ∀ i, A * x i + B * (x i) ^ 2 + C * (x i) ^ 3 = 0) :
    A=0 ∧ B=0 ∧ C=0 := by
  let v : Fin 3 → ℝ := ![A,B,C]
  have eq := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (v := v) sep (fun i ↦ by
    rw [Fin.sum_univ_three]
    change A*(x i)^0+B*(x i)^1+C*(x i)^2=0
    apply mul_right_cancel₀ (pos i).ne'; linear_combination zero i)
  exact ⟨congrFun eq 0,congrFun eq 1,congrFun eq 2⟩

/-- **Three distinct positive split readings identify both common copying weights.**
Use any collection of thresholds of one ordered source. Assume nonnegative reuse-mode
weights, with positive split factors in both candidate models. The observations agree
at every threshold only if both models have the same weights and threshold probabilities,
provided three thresholds give different positive split readings. At a lone fair threshold,
even legal, different copying mechanisms can have exactly the same observations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions and majority, pp. 22–23. Vadhan discusses independent
error-reduction trials. The partially copied panel and the threshold-identification criterion are
proved here. -/
theorem identify {I : Type*} (a b c d : ℝ) (p q : I → ℝ) (aa : 0 ≤ a) (cc : 0 ≤ c)
    (mu : 0 < 3 * a + 2 * b) (nu : 0 < 3 * c + 2 * d) (sel : Fin 3 → I)
    (bound : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (pos : ∀ i, 0 < (panel a b (p (sel i))).2)
    (sep : Function.Injective (fun i ↦ (panel a b (p (sel i))).2)) :
    ((∀ i,panel a b (p i)=panel c d (q i)) ↔ a=c ∧ b=d ∧ p=q) ∧
      panel (1/2) 0 (1/2)=panel (1/6) (1/2) (1/2) := by
  constructor; swap; · norm_num [panel]
  constructor; swap; · rintro ⟨rfl,rfl,rfl⟩; simp
  intro obs
  let M := 3*a+2*b; let N := 3*c+2*d; let h := 2*a/M; let k := 2*c/N
  let f := fun m t x : ℝ ↦ (1-4*x/m)*(1+t*x)^2
  have law (a b u : ℝ) (nz : 3*a+2*b ≠ 0) :
      (2*(panel a b u).1-1)^2=f (3*a+2*b) (2*a/(3*a+2*b)) (panel a b u).2 := by
    let m := 3*a+2*b
    change (2*(u+a*u*(1-u)*(2*u-1))-1)^2=(1-4*(m*u*(1-u))/m)*(1+(2*a/m)*(m*u*(1-u)))^2
    have left : 4*(m*u*(1-u))/m=4*u*(1-u) := by field_simp [show m≠0 from nz]
    have right : (2*a/m)*(m*u*(1-u))=2*a*u*(1-u) := by field_simp [show m≠0 from nz]
    rw [left,right]; ring
  let x := fun i ↦ (panel a b (p (sel i))).2
  have eval i : f M h (x i)=f N k (x i) := by
    have e := law a b (p (sel i)) mu.ne'; have g := law c d (q (sel i)) nu.ne'
    change f _ _ _=f _ _ _; dsimp only [M,N,h,k,x]; rw [← e,obs, g]
  let A := fun m t : ℝ ↦ 2*t-4/m; let B := fun m t : ℝ ↦ t^2-8*t/m
  let C := fun m t : ℝ ↦ -4*t^2/m
  have expand m t y : f m t y=1+A m t*y+B m t*y^2+C m t*y^3 := by dsimp [f,A,B,C]; ring
  obtain ⟨ea,eb,ec⟩ := cubic (A := A M h-A N k) (B := B M h-B N k) (C := C M h-C N k)
    x pos sep (fun i ↦ by
    have z := eval i; rw [expand,expand] at z; linear_combination z)
  have every y : f M h y=f N k y := by
    rw [expand,expand,sub_eq_zero.mp ea,sub_eq_zero.mp eb,sub_eq_zero.mp ec]
  have root := every (M/4); dsimp only [f] at root
  have mpos : 0 < M := mu; have npos : 0 < N := nu
  have kp : 0 ≤ k := div_nonneg (by linarith) npos.le
  have nz : (1+k*(M/4))^2≠0 := by positivity
  have eMN : M=N := by
    rw [show 1-4*(M/4)/M=0 by field_simp; ring,zero_mul] at root
    have s := (mul_eq_zero.mp root.symm).resolve_right nz; field_simp at s; linarith
  have eh : h=k := by dsimp [A] at ea; rw [eMN] at ea; linarith
  have ac : a=c := by dsimp only [h,k] at eh; rw [eMN] at eh; field_simp at eh; linarith
  have bd : b=d := by dsimp [M,N] at eMN; linarith
  refine ⟨ac,bd,?_⟩; subst c; subst d; funext i
  have m := congrArg Prod.fst (obs i); have s := congrArg Prod.snd (obs i)
  dsimp [panel] at m s
  have e : p i*(1-p i)=q i*(1-q i) := by apply mul_left_cancel₀ mu.ne'; linear_combination s
  have gain : (p i-q i)*(1+2*a*(q i*(1-q i)))=0 := by linear_combination m-a*(2*p i-1)*e
  have odds := mul_nonneg (bound i).1 (sub_nonneg.mpr (bound i).2)
  exact sub_eq_zero.mp ((mul_eq_zero.mp gain).resolve_right (by positivity))

end MathlibExt.Probability.ClonedTriplePanelThresholds
