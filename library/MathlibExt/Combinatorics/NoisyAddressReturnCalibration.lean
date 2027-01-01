/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Noisy return reports of refreshed addresses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, p. 67. Vadhan considers collisions of directory addresses. The temporal
readout, detector and their joint calibration are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.NoisyAddressReturnCalibration
open Finset

/-- **Positive report on a return to the initial address.** Conditional on the full past,
each step keeps the address with probability $r$ and otherwise draws afresh from the
fixed law giving the initial address mass $p$.
At lag $k$ the match probability is $p+(1-p)r^k$. The report is
positive with probability $f$ on a mismatch and $g$ on a match.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, p. 67. Vadhan discusses hash-address collisions. The noisy temporal
return reading is defined here. -/
def report (r f g p : ℝ) (k : ℕ) := f+(g-f)*(p+(1-p)*r^k)

/-- **Three short lags calibrate the detector and the refresh law.** On a finite
alphabet of at least two labels let both candidate redraw mass vectors sum to one.
Take interior reference reuse probability and distinct ordered reference detector
endpoints. At lag one measure each starting label separately. At lags two and three
only the unweighted sum across initial labels is needed. Equal observations force
equal reuse probabilities, detector endpoints and redraw masses, also when all masses
are equal. The formulas extend to signed normalized candidate masses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, p. 67. Vadhan counts address collisions. The lagged noisy-match
experiment and its joint calibration are proved here. -/
theorem identify {I : Type*} [Fintype I] (p q : I → ℝ) (r f g R F G : ℝ)
    (many : 2 ≤ Fintype.card I) (pr : r ∈ Set.Ioo 0 1) (gain : f < g)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
    let total := fun (x : I → ℝ) (t a b : ℝ) k ↦ ∑ i, report t a b (x i) k
    ((∀ i,report r f g (p i) 1=report R F G (q i) 1) ∧
      total p r f g 2=total q R F G 2 ∧ total p r f g 3=total q R F G 3) ↔
        r=R ∧ f=F ∧ g=G ∧ p=q := by
  intro total; let n : ℝ := Fintype.card I
  have npos : 1<n := by dsimp [n]; exact_mod_cast (show 1<Fintype.card I by omega)
  let L := fun a b : ℝ ↦ n*a+(b-a)
  let D := fun a b : ℝ ↦ (n-1)*(b-a)
  have expansion x t a b k (norm : (∑ i,x i)=1) : total x t a b k=L a b+D a b*t^k := by
    dsimp only [total,report,L,D,n]; simp only [sum_add_distrib,← mul_sum,← sum_mul,
      sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,norm]; ring
  constructor
  · rintro ⟨one,two,three⟩; have first := sum_congr (s₁ := univ) rfl (fun i _ ↦ one i)
    change total p r f g 1=total q R F G 1 at first
    rw [expansion _ _ _ _ _ sp,expansion _ _ _ _ _ sq,pow_one,pow_one] at first
    rw [expansion _ _ _ _ _ sp,expansion _ _ _ _ _ sq] at two three
    have nz : D f g*r*(1-r)≠0 := (mul_pos (mul_pos (mul_pos (sub_pos.mpr npos)
      (sub_pos.mpr gain)) pr.1) (sub_pos.mpr pr.2)).ne'
    have eqr : r=R := by
      apply mul_right_cancel₀ nz; linear_combination two-three-R*(first-two)
    subst R
    have dEq : D f g=D F G := by
      apply mul_right_cancel₀ (mul_ne_zero pr.1.ne' (sub_pos.mpr pr.2).ne')
      linear_combination first-two
    have gainEq : g-f=G-F := mul_left_cancel₀ (sub_pos.mpr npos).ne' dEq
    have lEq : L f g=L F G := by rw [dEq] at first; linarith only [first]
    have floorEq : f=F := by
      apply mul_left_cancel₀ (by linarith : n≠0); dsimp only [L] at lEq
      linear_combination lEq-gainEq
    subst F; have ceilEq : g=G := by linarith only [gainEq]
    subst G; refine ⟨rfl,rfl,rfl,?_⟩; funext i; have e := one i
    simp only [report,pow_one] at e
    apply mul_left_cancel₀ (mul_ne_zero (sub_pos.mpr gain).ne' (sub_pos.mpr pr.2).ne')
    linear_combination e
  · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨fun _ ↦ rfl,rfl,rfl⟩

end MathlibExt.Combinatorics.NoisyAddressReturnCalibration
