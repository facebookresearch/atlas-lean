/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Calibration from retained unequal address pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, hash addresses and collisions, pp. 64–67. Vadhan treats finite address distributions
and collisions. The inverse from the collision-rejected joint table is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.UnequalAddressPairCalibration
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Address-pair table after rejecting ties.** Draw twice independently from the same
finite law and retain only unequal addresses, preserving their order. The denominator must be
positive for this table to be the conditional law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, hash addresses and collisions, pp. 64–67. Vadhan describes finite hash addresses
and their collisions. Conditioning two independent addresses on not colliding is the observation
rule here. -/
noncomputable def table (p : I → ℝ) (i j : I) :=
  if i=j then 0 else p i*p j/(1-∑ k,(p k)^2)

/-- **Recovery from a positive triangle of retained pairs.** For a table produced by some normalized
nonnegative law with positive retention, given three distinct anchors with positive entries on all
three connecting pairs, one row-ratio calibration recovers that law, which is unique, including any
unobserved zero coordinates. An arbitrary real table with that triangle is feasible exactly when the
reconstructed vector is a law with positive retention and reproduces the full table. With just two
available addresses all interior laws instead give the very same two ordered unequal outcomes with
equal conditional probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, hash addresses and collisions, pp. 64–67. Vadhan discusses finite address families.
The recovery criterion and its two-address obstruction for collision-rejected data are proved
here. -/
theorem calibrate (T : I → I → ℝ) (a b c : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (tab : 0 < T a b) (tac : 0 < T a c) (tbc : 0 < T b c) :
    let r := fun i ↦ if i=a then 1 else if i=b then T b c/T a c else T i b/T a b
    let p := fun i ↦ r i/(∑ j,r j)
    let fits := fun q ↦ (∀ i,0≤q i) ∧ (∑ i,q i)=1 ∧ 0<1-∑ i,(q i)^2 ∧ table q=T
    (∀ q,fits q → q=p) ∧ ((∃ q,fits q) ↔ fits p) ∧
      ∀ t : ℝ,0<t → t<1 → ∀ i j : Bool,
        table (fun u : Bool ↦ if u then t else 1-t) i j=if i=j then 0 else 1/2 := by
  intro r p fits
  have unique (q : I → ℝ) (fit : fits q) : q=p := by
    obtain ⟨nn,norm,pos,eq⟩ := fit
    let Z := 1-∑ i,(q i)^2
    have obs i j (ne : i≠j) : T i j=q i*q j/Z := by rw [← eq]; simp [table,ne,Z]
    have nz : Z≠0 := pos.ne'
    have qa : q a≠0 := by intro z; rw [obs a b ab,z,zero_mul,zero_div] at tab; exact lt_irrefl _ tab
    have qb : q b≠0 := by intro z; rw [obs b c bc,z,zero_mul,zero_div] at tbc; exact lt_irrefl _ tbc
    have qc : q c≠0 := by intro z; rw [obs a c ac,z,mul_zero,zero_div] at tac; exact lt_irrefl _ tac
    have ratio i : r i=q i/q a := by
      dsimp only [r]; split_ifs with ia ib
      · subst i; rw [div_self qa]
      · subst i; rw [obs b c bc,obs a c ac]; field_simp [nz,qa,qc]
      · rw [obs i b ib,obs a b ab]; field_simp [nz,qa,qb]
    have sum : (∑ i,r i)=1/q a := by simp_rw [ratio,← sum_div,norm]
    funext i; dsimp only [p]; rw [sum,ratio]; field_simp [qa]
  refine ⟨unique,⟨fun ⟨q,h⟩ ↦ unique q h ▸ h,fun h ↦ ⟨p,h⟩⟩,?_⟩
  intro t lo hi i j
  have non : 1-(t^2+(1-t)^2)≠0 := by nlinarith [mul_pos lo (sub_pos.mpr hi)]
  have den : 1-(∑ u : Bool,(if u then t else 1-t)^2)=1-(t^2+(1-t)^2) := by
    rw [Fintype.sum_bool]; simp
  dsimp only [table]; rw [den]; by_cases eq : i=j; · simp [eq]
  rw [ite_eq_right eq,ite_eq_right eq]; apply (div_eq_iff non).mpr
  cases i <;> cases j <;> simp_all <;> ring

end MathlibExt.Combinatorics.UnequalAddressPairCalibration
