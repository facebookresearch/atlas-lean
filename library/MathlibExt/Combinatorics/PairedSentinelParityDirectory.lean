/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Jointly marked sentinel parity scans

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan considers static hash buckets. The combined sentinel
interventions and their calibration of a thinned parity directory are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PairedSentinelParityDirectory
open Polynomial Finset

/-- **Parity responses from the baseline, single-sentinel and double-sentinel directories.**
The normalized load polynomial is $P$. Each key independently survives with probability
$st$ at setting $t$. In the two padded arms a fraction $h$ of buckets receive one or two
extra keys, respectively, regardless of load. The retained parity sign has the same
reporting gain $g$ and additive offset $b$ in each arm.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan uses a static address table. The jointly marked
bucket arms and their three readouts are defined here. -/
def scans (P : ℝ[X]) (s h g b t : ℝ) :=
  let z := 1-2*s*t; let v := g*P.eval z
  (b+v,b+(1-h+h*z)*v,b+(1-h+h*z^2)*v)

/-- **Two padded parity scans calibrate the unknown settings of a finite directory.**
Assume positive retention scales, marking fractions and gains in both models. Include
setting zero, where both load polynomials are normalized at one. Use more distinct
settings than the largest candidate degree. At two nonzero settings the baseline
responses must differ, and the reference polynomial must not vanish at the first
calibration argument. These conditions identify both gains, additive offsets, marking
fractions, retention scales and every load coefficient. The algebra permits signed
coefficients.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan treats static hashing into buckets. The two-sentinel
calibration and recovery of the load histogram from parity measurements are derived here. -/
theorem identify (P Q : ℝ[X]) (s h g b S H G B : ℝ) (T : Finset ℝ) (u v : ℝ)
    (pos : 0 < s ∧ 0 < h ∧ 0 < g ∧ 0 < S ∧ 0 < H ∧ 0 < G)
    (zero : 0 ∈ T) (norm : P.eval 1 = 1 ∧ Q.eval 1 = 1)
    (many : max P.natDegree Q.natDegree < T.card)
    (sites : u ∈ T ∧ v ∈ T ∧ u ≠ 0 ∧ v ≠ 0) (live : P.eval (1 - 2 * s * u) ≠ 0)
    (different : P.eval (1 - 2 * s * u) ≠ P.eval (1 - 2 * s * v)) :
    (∀ t∈T,scans P s h g b t=scans Q S H G B t) ↔ P=Q ∧ s=S ∧ h=H ∧ g=G ∧ b=B := by
  obtain ⟨ps,ph,pg,pS,pH,pG⟩ := pos
  let x := fun t ↦ g*P.eval (1-2*s*t); let y := fun t ↦ G*Q.eval (1-2*S*t)
  constructor
  · intro obs
    have triple t (ht : t∈T) : b+x t=B+y t ∧ h*s*t*x t=H*S*t*y t ∧
        (2-2*s*t)*(h*s*t*x t)=(2-2*S*t)*(H*S*t*y t) := by
      have e := obs t ht; simp only [scans,Prod.mk.injEq] at e; obtain ⟨a,c,d⟩ := e
      dsimp only [x,y]; exact ⟨a,by linear_combination (a-c)/2,by linear_combination (a-d)/2⟩
    obtain ⟨_,m,k⟩ := triple u sites.1; rw [←m] at k
    have xu : x u≠0 := mul_ne_zero pg.ne' live
    have rate := mul_right_cancel₀
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ph.ne' ps.ne') sites.2.2.1) xu) k
    have ss : s=S := by apply mul_right_cancel₀ sites.2.2.1; linear_combination -rate/2
    subst S
    have point t (ht : t∈T) (nz : t≠0) : h*x t=H*y t := by
      apply mul_right_cancel₀ (mul_ne_zero ps.ne' nz); linear_combination (triple t ht).2.1
    have u1 := (triple u sites.1).1; have v1 := (triple v sites.2.1).1
    have neq : x u≠x v := fun e ↦ different (mul_left_cancel₀ pg.ne' e)
    have mark : h=H := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr neq)
      linear_combination point u sites.1 sites.2.2.1-point v sites.2.1 sites.2.2.2-H*u1+H*v1
    subst H
    have xx := mul_left_cancel₀ ph.ne' (point u sites.1 sites.2.2.1)
    have bb : b=B := by linarith only [xx,u1]
    subst B; have e := (triple 0 zero).1
    simp only [x,y,mul_zero,sub_zero,norm.1,norm.2,mul_one] at e
    have gg : g=G := by linarith only [e]
    subst G
    have eq := eq_of_natDegree_lt_card_of_eval_eq P Q (f := fun t : T ↦ 1-2*s*(t:ℝ))
      (by intro i j eq; apply Subtype.ext
          apply mul_left_cancel₀ ps.ne'; linear_combination -eq/2)
      (fun i ↦ by have z := add_left_cancel ((triple i i.2).1); exact mul_left_cancel₀ pg.ne' z)
      (by simpa using many)
    exact ⟨eq,rfl,rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩ _ _; rfl

end MathlibExt.Combinatorics.PairedSentinelParityDirectory
