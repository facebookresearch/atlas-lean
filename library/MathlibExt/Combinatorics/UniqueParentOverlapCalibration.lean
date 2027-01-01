/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Unique-parent labels under shared and independent thinning

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10, unique neighbors, p. 126; §2.3.1, independent sampling, pp. 24–25. Vadhan asks
about unique neighbors. The conditional comparisons, one-private-parent intervention and boundary
ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.UniqueParentOverlapCalibration
open Finset

/-- **Three conditional unique-parent matching probabilities.** For two nonempty finite
neighborhoods of sizes $m,n$ with $t$ common parents, activate distinct labels independently
at common known odds $z>0$. Compare independent thinnings, one shared thinning, and
independent thinnings after giving only the first neighborhood a new private parent. In each
experiment keep only pairs with one active parent on either side and compare their labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10, unique neighbors, p. 126; §2.3.1, independent sampling, pp. 24–25. Vadhan
defines unique neighbors. The conditional matching experiments are defined here. -/
noncomputable def readings (m n t z : ℝ) := (t/(m*n),t/(t+z*(m-t)*(n-t)),t/((m+1)*n))

/-- **Shared and independent unique matches reveal the union size before padding.**
Take two finite neighborhoods with a nonempty intersection, and common positive odds for
independent parent activations. A shared thinning with two unique hits either selects one
intersection site or one private site from each side. The independent-match and shared-match
rates identify the union size. The extra private-parent experiment identifies the first
size, and then the second size and the overlap unless all second-side sites are shared.
Under that containment the entire triple depends on the first size alone.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10, unique neighbors, p. 126; §2.3.1, independent sampling, pp. 24–25. Vadhan
asks about vertices with a unique incident edge from a chosen set. The thinning readouts,
inversion and contained-side exception are proved here. -/
theorem calibrate {I : Type*} [DecidableEq I] (A B : Finset I) (overlap : (A ∩ B).Nonempty)
    (z : ℝ) (odds : 0 < z) :
    let m := (A.card:ℝ); let n := (B.card:ℝ); let t := ((A∩B).card:ℝ)
    let R := readings m n t z; let u := R.1; let s := R.2.1; let v := R.2.2
    let unionSize := 1/u-(1/s-1)/z; let firstSize := v/(u-v)
    s=(t*z)/(t*z+(((A\B) ×ˢ (B\A)).card:ℝ)*z^2) ∧ unionSize=((A∪B).card:ℝ) ∧
      firstSize=m ∧ (t<n → let secondSize := (unionSize-firstSize)/(1-u*firstSize)
        secondSize=n ∧ u*firstSize*secondSize=t) ∧
      (∀ k : ℝ,0 < k → k ≤ m → readings m k k z=(1/m,1,1/(m+1))) := by
  intro m n t R u s v unionSize firstSize
  have pt : 0 < t := by dsimp only [t]; exact_mod_cast card_pos.mpr overlap
  have lm : t ≤ m := by
    dsimp only [t,m]; exact_mod_cast card_le_card (inter_subset_left (s₁ := A) (s₂ := B))
  have ln : t ≤ n := by
    dsimp only [t,n]; exact_mod_cast card_le_card (inter_subset_right (s₁ := A) (s₂ := B))
  have pm := lt_of_lt_of_le pt lm; have pn := lt_of_lt_of_le pt ln
  have coord : t+z*(m-t)*(n-t)≠0 := (add_pos_of_pos_of_nonneg pt
    (mul_nonneg (mul_nonneg odds.le (sub_nonneg.mpr lm)) (sub_nonneg.mpr ln))).ne'
  have am : ((A\B).card:ℝ)=m-t := by
    apply eq_sub_of_add_eq; dsimp only [m,t]; exact_mod_cast card_sdiff_add_card_inter A B
  have bn : ((B\A).card:ℝ)=n-t := by
    apply eq_sub_of_add_eq; dsimp only [n,t]; rw [inter_comm A B]
    exact_mod_cast card_sdiff_add_card_inter B A
  have tot : unionSize=m+n-t := by
    dsimp only [unionSize,u,s,R,readings]; field_simp [coord,pt.ne',pm.ne',pn.ne',odds.ne']; ring
  have un := card_union_add_card_inter A B
  have size : firstSize=m := by
    have one : m+1≠0 := by linarith
    have d : u-v=t/(m*(m+1)*n) := by
      dsimp only [u,v,R,readings]; field_simp [pm.ne',pn.ne',one]; ring
    dsimp only [firstSize]; rw [d]; dsimp only [v,R,readings]; field_simp [pm.ne',pn.ne',pt.ne',one]
  refine ⟨?_,?_,size,?_,?_⟩
  · dsimp only [s,R,readings]; rw [card_product,Nat.cast_mul,am,bn]
    have k : t*z+(m-t)*(n-t)*z^2=(t+z*(m-t)*(n-t))*z := by ring
    rw [k]; exact (mul_div_mul_right _ _ odds.ne').symm
  · rw [tot]; have e : ((A∪B).card:ℝ)+t=m+n := by dsimp only [m,n,t]; exact_mod_cast un
    linarith only [e]
  · intro lt secondSize
    have um : u*m=t/n := by dsimp only [u,R,readings]; field_simp [pm.ne',pn.ne']
    have d : 1-u*m≠0 := by rw [um]; have h := (div_lt_one pn).mpr lt; linarith
    have recov : secondSize=n := by
      dsimp only [secondSize]; rw [size,tot]; apply (div_eq_iff d).mpr
      rw [um]; field_simp [pn.ne']; ring
    refine ⟨recov,?_⟩; rw [recov,size,um,div_mul_cancel₀ _ pn.ne']
  · intro k pk _; dsimp [readings]; simp only [sub_self,mul_zero,add_zero,div_self pk.ne']
    field_simp [pk.ne',pm.ne',show m+1≠0 by linarith]

end MathlibExt.Combinatorics.UniqueParentOverlapCalibration
