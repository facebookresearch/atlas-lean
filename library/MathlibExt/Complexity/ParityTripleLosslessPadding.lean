/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **One more fair bit can preserve the entire count signal of a hidden parity triple.**
For $k\ge2$ and $0\le j\le k$ put $a=k+j$, $b=k-j$,
$\mathrm{odd}(a,b)=a(a-1)(a-2)+3ab(b-1)$, $\mathrm{even}(a,b)=b(b-1)(b-2)+3ba(a-1)$ and
$d_j=\binom{2k}{k+j}(\mathrm{odd}(a,b)-\mathrm{even}(a,b))$. Let
$\mathrm{old}=2\sum_{j\le k}|d_j|$ and $\mathrm{new}=|d_k|+\sum_{j<k}|d_j+d_{j+1}|$. Then
$\mathrm{new}\le\mathrm{old}$, with equality exactly when $3k=2j^2+1$ for some natural $j$,
and strict inequality otherwise.

Reading, not proved here: in a panel of $2k$ fair binary answers, three designated answers
are uniform over triples of odd parity under one model and of even parity under the other.
The remaining fair answers are mutually independent and independent of the parity triple.
Only the total yes count is released. Then $d_j$ is read as a
positive multiple of the difference of the two count laws at count $k+j$, and $\mathrm{old}$
and $\mathrm{new}$ as the same positive multiple of the optimal count-only distinguishing
advantage before and after adding one independent fair answer. Neither the count law, the
folding by complement symmetry, nor the optimality of the test is formalized here.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite samples. The
arithmetic criterion is proved here. -/
theorem parity_triple_lossless_padding (k : ℕ) (hk : 2 ≤ k) :
    let odd := fun a b : ℤ => a*(a-1)*(a-2)+3*a*b*(b-1)
    let even := fun a b : ℤ => b*(b-1)*(b-2)+3*b*a*(a-1)
    let d := fun j : ℕ => let a := (k:ℤ)+j; let b := (k:ℤ)-j
      ((2*k).choose (k+j):ℤ)*(odd a b-even a b)
    let old := 2*∑ j∈range (k+1),|d j|
    let new := |d k|+∑ j∈range k,|d j+d (j+1)|
    new≤old ∧ (new=old ↔ ∃ j : ℕ,2*j^2+1=3*k) ∧
      (new<old ↔ ∀ j : ℕ,2*j^2+1≠3*k) := by
  classical
  intro odd even d old new
  let g := fun j : ℕ => 2*(j:ℤ)^2+1-3*k
  have fact j : d j=4*(j:ℤ)*((2*k).choose (k+j):ℤ)*g j := by dsimp only [d,odd,even,g]; ring
  have cz : d 0=0 := by rw [fact]; norm_num
  have weight j (pos : 0<j) (le : j≤k) : 0<4*(j:ℤ)*((2*k).choose (k+j):ℤ) := by
    have b := Nat.choose_pos (show k+j≤2*k by omega); exact mul_pos (mul_pos (by norm_num)
      (by exact_mod_cast pos)) (by exact_mod_cast b)
  have mono {i j : ℕ} (h : i≤j) : g i≤g j := by
    have le : (i:ℤ)≤j := by exact_mod_cast h
    have e := pow_le_pow_left₀ (by exact_mod_cast (Nat.zero_le i) : (0:ℤ) ≤ (i:ℤ)) le 2
    dsimp only [g]; linarith
  have same : old=|d k|+∑ j∈range k,(|d j|+|d (j+1)|) := by
    dsimp only [old]; rw [sum_add_distrib]; have x := sum_range_succ (fun i => |d i|) k
    have y := sum_range_succ' (fun i => |d i|) k; rw [cz,abs_zero,add_zero] at y
    linarith only [x,y]
  have triangle j (_ : j∈range k) : |d j+d (j+1)|≤|d j|+|d (j+1)| := abs_add_le _ _
  have order : new≤old := by
    rw [same]; dsimp only [new]; exact add_le_add_right (sum_le_sum triangle) _
  have equality : new=old ↔ ∀ j<k,0≤d j ∧ 0≤d (j+1) ∨ d j≤0 ∧ d (j+1)≤0 := by
    rw [same]; dsimp only [new]; rw [add_right_inj,sum_eq_sum_iff_of_le triangle]
    simp only [mem_range,abs_add_eq_add_abs_iff]
  have classify : new=old ↔ ∃ j : ℕ,2*j^2+1=3*k := by
    constructor
    · intro eq
      have lo : g 1<0 := by dsimp only [g]; norm_num; omega
      have hi : 0≤g k := by
        dsimp only [g]; have c : (2:ℤ)≤k := by exact_mod_cast hk
        nlinarith only [c,sq_nonneg ((k:ℤ)-1)]
      have someJ : ∃ j : ℕ,0≤g j := ⟨k,hi⟩
      let j := Nat.find someJ; have upper : j≤k := Nat.find_min' someJ hi
      have gj : 0≤g j := Nat.find_spec someJ
      have big : 1<j := lt_of_not_ge fun h => by linarith only [gj,mono h,lo]
      have pred : g (j-1)<0 := lt_of_not_ge (Nat.find_min someJ (by change j-1<j; omega))
      have neg : d (j-1)<0 := by
        rw [fact]; exact mul_neg_of_pos_of_neg (weight _ (by omega) (by omega)) pred
      have x := equality.mp eq (j-1) (by omega); rw [show j-1+1=j by omega] at x
      have non : d j≤0 := x.elim (fun z => False.elim (neg.not_ge z.1)) (fun z => z.2)
      have gz : g j=0 := by
        apply le_antisymm _ gj; by_contra! pos
        rw [fact] at non; exact (mul_pos (weight j (by omega) upper) pos).not_ge non
      refine ⟨j,?_⟩; dsimp only [g] at gz; exact_mod_cast (by linarith : 2*(j:ℤ)^2+1=3*(k:ℤ))
    · rintro ⟨r,root⟩; apply equality.mpr; intro j jk
      have e : g r=0 := by dsimp only [g]; exact sub_eq_zero.mpr (by exact_mod_cast root)
      have p (i : ℕ) : 0≤4*(i:ℤ)*((2*k).choose (k+i):ℤ) := by positivity
      by_cases le : r≤j
      · left; rw [fact j,fact (j+1)]; exact ⟨mul_nonneg (p _) (e ▸ mono le),
          mul_nonneg (p _) (e ▸ mono (show r≤j+1 by omega))⟩
      · right; rw [fact j,fact (j+1)]
        exact ⟨mul_nonpos_of_nonneg_of_nonpos (p _) (e ▸ mono (by omega : j≤r)),
          mul_nonpos_of_nonneg_of_nonpos (p _) (e ▸ mono (show j+1≤r by omega))⟩
  refine ⟨order,classify,?_⟩
  rw [lt_iff_le_and_ne]; simp only [order,true_and,ne_eq,classify,not_exists]

end MathlibExt.Probability
