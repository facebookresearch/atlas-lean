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
# Inverting short excursions through a hidden hub

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version,
§2.4.2, Definition 2.48, p. 35, defines a graph hitting time; p. 36 describes the matrix of
one-step transitions. Given a visible row that enters the hub, recovery from the direct rows
and the length-zero excursion table, and the formula for all longer tables, are proved here.
<https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>
-/

@[expose] public section
namespace MathlibExt.Probability.HiddenHubExcursionCalibration
open Finset
variable {I : Type*} [Fintype I]

/-- **Length-resolved excursion table.** Enter one hidden state, stay there for
exactly $k$ more transitions, and then exit at the reported visible state. This counts
only first returns, not paths with intermediate visible visits.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version,
§2.4.2, pp. 35–36 (graph hitting time and one-step transitions). The weight of paths
from a visible state $i$ to a visible state $j$ spending exactly $k$ further transitions
at the hub is defined here.
<https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf> -/
noncomputable def excursion (u v : I → ℝ) (h : ℝ) (k : ℕ) (i j : I) := u i*h^k*v j

/-- **Inverse of the one-hub first-return observations.** Let $A,B$ be the direct
and two-step first-return tables. Assume some anchor row of $A$ sums to less than one.
The missing direct mass gives the entrance probability in every row; the anchor row of
$B$ determines every exit probability, and normalization determines the holding rate.
Nonnegativity, the row constraints and reproduction of $B$ are sufficient for a valid
extension. All longer excursion tables then follow. An absorbing hub is allowed.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version,
§2.4.2, Definition 2.48, p. 35 (graph hitting time), and p. 36 (one-step transitions).
The necessary and sufficient test, recovery using a visible row that enters the hub, and
the resulting length-$k$ excursion tables are proved here.
<https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf> -/
theorem recover (A B : I → I → ℝ) (s : I) (access : (∑ j, A s j) < 1) :
    let U := fun i ↦ 1-∑ j,A i j
    let V := fun j ↦ B s j/U s
    let H := 1-∑ j,V j
    let fits := fun u v h ↦ (∀ i j,0≤A i j) ∧ (∀ i,0≤u i ∧ (∑ j,A i j)+u i=1) ∧
      (∀ j,0≤v j) ∧ 0≤h ∧ (∑ j,v j)+h=1 ∧ ∀ i j,excursion u v h 0 i j=B i j
    ((∃ u v h,fits u v h) ↔ (∀ i j,0≤A i j) ∧ (∀ i,0≤U i) ∧
      (∀ j,0≤B s j) ∧ (∑ j,B s j)≤U s ∧ ∀ i j,U s*B i j=U i*B s j) ∧
      ∀ u v h,fits u v h → u=U ∧ v=V ∧ h=H ∧
        ∀ k i j,excursion u v h k i j=H^k*B i j := by
  intro U V H fits; have pos : 0<U s := sub_pos.mpr access
  have iden u v h (f : fits u v h) : u=U ∧ v=V ∧ h=H := by
    obtain ⟨_,row,_,_,unit,obs⟩ := f
    have uu : u=U := funext fun i ↦ by dsimp [U]; linarith [(row i).2]
    subst u; have vv : v=V := by
      funext j; apply (eq_div_iff pos.ne').mpr; simpa [excursion,mul_comm] using obs s j
    subst v; exact ⟨rfl,rfl,by dsimp [H]; linarith⟩
  constructor
  · constructor
    · rintro ⟨u,v,h,f⟩; obtain ⟨eu,ev,eh⟩ := iden u v h f; subst u; subst v; subst h
      obtain ⟨a,row,nn,nh,unit,obs⟩ := f
      have cell i j : U i*V j=B i j := by simpa [excursion] using obs i j
      refine ⟨a,fun i ↦ (row i).1,fun j ↦ cell s j ▸ mul_nonneg pos.le (nn j),?_,?_⟩
      · simp_rw [← cell,← mul_sum]; nlinarith [mul_nonneg pos.le nh,congrArg (U s * ·) unit]
      · intro i j; rw [← cell,← cell]; ring
    · rintro ⟨a,nn,b,small,rank⟩
      refine ⟨U,V,H,a,fun i ↦ ⟨nn i,by dsimp [U]; ring⟩,
        fun j ↦ div_nonneg (b j) pos.le,?_,by dsimp [H]; ring,?_⟩
      · dsimp [H,V]; rw [← sum_div]; exact sub_nonneg.mpr ((div_le_one pos).mpr small)
      · intro i j; dsimp [excursion,V]; rw [pow_zero,mul_one,← mul_div_assoc]
        apply (div_eq_iff pos.ne').mpr; linarith only [rank i j]
  · intro u v h f; obtain ⟨uu,vv,hh⟩ := iden _ _ _ f; refine ⟨uu,vv,hh,?_⟩
    intro k i j; rw [← f.2.2.2.2.2 i j,← hh]; simp only [excursion,pow_zero,mul_one]; ring

end MathlibExt.Probability.HiddenHubExcursionCalibration
