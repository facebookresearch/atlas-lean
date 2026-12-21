/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **A four-interval identity orders optimal cuts in coarsened ranking area.**
Positive class weights $p_i,q_i$ have strictly increasing ratios $p_i/q_i$ on an
ordered grid. When all categories in $[l,r)$ receive one tied rank, $W(l,r)$ is the
lost pairwise area: each formerly ordered pair now receives half credit. For cutpoints
$a\le b\le c\le d$, the four-interval difference equals the total penalty on pairs
from $[a,b)$ and $[c,d)$. Consequently, given any prefix cost, every optimal last cut
for a shorter right endpoint is at most every optimal last cut for a longer endpoint.
Only nonempty last segments are considered.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The exact
four-interval ranking-loss difference and the monotone ordering of optimal last cuts (each optimal
last cut for a smaller right endpoint is at most each one for a larger right endpoint) are proved
here. -/
theorem coarsened_auc_monge (p q : ℕ → ℝ) (pq : ∀ i, 0 < q i)
    (order : StrictMono fun i => p i / q i) :
    let loss := fun i j => p j*q i-(p i*q j+p j*q i)/2
    let C := fun a b c d => ∑ i∈Ico a b,∑ j∈Ico c d,loss i j
    let W := fun a b => ∑ i∈Ico a b,∑ j∈Ico (i+1) b,loss i j
    (∀ a b c d,a≤b → b≤c → c≤d → W a d+W b c-W a c-W b d=C a b c d) ∧
      ∀ (v : ℕ → ℝ) r s i j,r<s → i<r → j<s →
        (∀ k<r,v i+W i r≤v k+W k r) → (∀ k<s,v j+W j s≤v k+W k s) → i≤j := by
  intro loss C W
  have good i j (lt : i<j) : 0<loss i j := by
    dsimp only [loss]; linarith only [(div_lt_div_iff₀ (pq i) (pq j)).mp (order lt)]
  have split a b c (ab : a≤b) (bc : b≤c) : W a c=W a b+W b c+C a b b c := by
    dsimp only [W,C]; rw [←sum_Ico_consecutive _ ab bc]
    have e i (hi : i∈Ico a b) : (∑ j∈Ico (i+1) c,loss i j)=
        (∑ j∈Ico (i+1) b,loss i j)+∑ j∈Ico b c,loss i j :=
      (sum_Ico_consecutive _ (mem_Ico.mp hi).2 bc).symm
    rw [sum_congr rfl e,sum_add_distrib]; ring
  have four a b c d (ab : a≤b) (bc : b≤c) (cd : c≤d) :
      W a d+W b c-W a c-W b d=C a b c d := by
    rw [split a b d ab (bc.trans cd),split a b c ab bc]
    have e : C a b b d=C a b b c+C a b c d := by
      dsimp only [C]; simp_rw [←sum_Ico_consecutive (fun j => loss _ j) bc cd,sum_add_distrib]
    rw [e]; ring
  refine ⟨four,?_⟩; intro v r s i j rs ir js left right
  by_contra! ji; have id := four j i r s ji.le ir.le rs.le
  have strict : 0<C j i r s := by
    apply sum_pos _ ⟨j,mem_Ico.mpr ⟨le_rfl,ji⟩⟩; intro k hk
    apply sum_pos _ ⟨r,mem_Ico.mpr ⟨le_rfl,rs⟩⟩; intro l hl
    exact good _ _ (((mem_Ico.mp hk).2.trans ir).trans_le (mem_Ico.mp hl).1)
  linarith only [id,strict,left j (ji.trans ir),right i (ir.trans rs)]

end MathlibExt.Probability
