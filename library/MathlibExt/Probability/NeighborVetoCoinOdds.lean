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
# Central activity from three marginals on a vetoed path

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite sampling, pp. 24–25. Vadhan uses independent sampling. The
no-neighbor-success selection experiment and its local inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.NeighborVetoCoinOdds

/-- **Three local marginals on a path with adjacent heads forbidden.** Toss mutually independent
coins on the entire path, then condition on no adjacent heads. At an interior site let $l,r$
be the ratios of head to tail boundary weights of the retained left and right segments in
isolation. Normalize their two tail weights to one. With the
central bit zero both sides are unrestricted; with a central head of odds $t$ both must
end in tails. The three entries record the left, central and right head probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite sampling, pp. 24–25. Vadhan uses independent trial laws. The path
selection constraint and local boundary-weight representation are defined here. -/
noncomputable def localLaw (l t r : ℝ) :=
  let Z := (1+l)*(1+r)+t
  (l*(1+r)/Z,t/Z,r*(1+l)/Z)

/-- **Neighbor sums characterize the local marginals and recover the central odds.**
For three strictly positive reported marginals, positive finite boundary odds and central
odds exist exactly when neither adjacent pair of marginals sums to one or more. All three
parameters are unique, including the two side weight ratios. Every feasible triple is
already attainable with single-site sides, and the central formula remains valid with
longer independent-coin segments represented by their positive endpoint weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite sampling, pp. 24–25. Vadhan studies independent finite samples. The
local inverse after a neighbor veto, its uniqueness and the feasible region are proved here. -/
theorem characterize (x m y : ℝ) (px : 0 < x) (pm : 0 < m) (py : 0 < y) :
    let A := 1-m-x; let B := 1-m-y
    let L := x/A; let T := m*(1-m)/(A*B); let R := y/B
    (∀ l t r : ℝ,0 < l → 0 < t → 0 < r → localLaw l t r=(x,m,y) →
      0 < A ∧ 0 < B ∧ L=l ∧ T=t ∧ R=r) ∧
      ((0 < A ∧ 0 < B) ↔ ∃ l t r : ℝ,0 < l ∧ 0 < t ∧ 0 < r ∧ localLaw l t r=(x,m,y)) := by
  intro A B L T R
  have inverse l t r (pl : 0 < l) (pt : 0 < t) (pr : 0 < r) (fit : localLaw l t r=(x,m,y)) :
      0 < A ∧ 0 < B ∧ L=l ∧ T=t ∧ R=r := by
    let Z := (1+l)*(1+r)+t; have pz : 0 < Z := by dsimp [Z]; positivity
    have eqx := congrArg Prod.fst fit; have eqm := congrArg (fun v : ℝ × ℝ × ℝ ↦ v.2.1) fit
    have eqy := congrArg (fun v : ℝ × ℝ × ℝ ↦ v.2.2) fit
    change l*(1+r)/Z=x at eqx; change t/Z=m at eqm; change r*(1+l)/Z=y at eqy
    have left : A=(1+r)/Z := by dsimp [A]; rw [← eqx,← eqm]; field_simp [pz.ne']; dsimp [Z]; ring
    have right : B=(1+l)/Z := by dsimp [B]; rw [← eqy,← eqm]; field_simp [pz.ne']; dsimp [Z]; ring
    have aPos : 0 < A := left ▸ div_pos (by linarith) pz
    have bPos : 0 < B := right ▸ div_pos (by linarith) pz
    refine ⟨aPos,bPos,?_,?_,?_⟩
    · apply (div_eq_iff aPos.ne').mpr; rw [left,← eqx]; ring
    · apply (div_eq_iff (mul_pos aPos bPos).ne').mpr; rw [left,right,← eqm]
      field_simp [pz.ne']; dsimp [Z]; ring
    · apply (div_eq_iff bPos.ne').mpr; rw [right,← eqy]; ring
  refine ⟨inverse,⟨?_,?_⟩⟩
  · rintro ⟨aPos,bPos⟩; have mm : 0 < 1-m := by dsimp [A] at aPos; linarith
    refine ⟨L,T,R,div_pos px aPos,div_pos (mul_pos pm mm) (mul_pos aPos bPos),div_pos py bPos,?_⟩
    have left : 1+L=(1-m)/A := by dsimp [L]; field_simp [aPos.ne']; dsimp [A]; ring
    have right : 1+R=(1-m)/B := by dsimp [R]; field_simp [bPos.ne']; dsimp [B]; ring
    have Z : (1+L)*(1+R)+T=(1-m)/(A*B) := by rw [left,right]; dsimp only [T]; ring
    dsimp only [localLaw]; rw [Z,left,right]; dsimp only [L,R,T]
    apply Prod.ext; swap; · apply Prod.ext <;> dsimp <;> field_simp [aPos.ne',bPos.ne',mm.ne']
    dsimp; field_simp [aPos.ne',bPos.ne',mm.ne']
  · rintro ⟨l,t,r,pl,pt,pr,h⟩; have v := inverse l t r pl pt pr h; exact ⟨v.1,v.2.1⟩

end MathlibExt.Probability.NeighborVetoCoinOdds
