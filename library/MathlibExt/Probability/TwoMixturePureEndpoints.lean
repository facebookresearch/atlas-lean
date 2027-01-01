/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Extremal latent laws behind two mixed populations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, finite sources and mixtures, pp. 172–174. Vadhan represents finite sources as mixtures.
The two-population extrapolation, anchor witnesses and identifiability criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.TwoMixturePureEndpoints
open Finset
variable {I : Type*} [Fintype I]

/-- **Population on the line of two observations.** Parameters zero and one give
the observed laws. Other parameters are allowed only if every coordinate stays nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, finite sources and mixtures, pp. 172–174. Vadhan represents sources using mixtures. This
affine observation line uses `AffineMap.lineMap`. -/
noncomputable abbrev line (p q : I → ℝ) (t : ℝ) (i : I) := AffineMap.lineMap p q t i

omit [Fintype I] in
private lemma line_apply (p q : I → ℝ) (t : ℝ) (i : I) :
    line p q t i = p i + t * (q i - p i) := by
  rw [line, AffineMap.lineMap_apply_module', Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, add_comm]

/-- **Exclusive labels identify the extreme latent laws.** Two distinct normalized
nonnegative laws on a finite alphabet determine a maximal probability segment on their line.
Its endpoints are the largest lower and smallest upper coordinate-ratio bounds. Each end has
a zero atom positive at the other end. If the observations are two mixtures in increasing
order of the second component weight, and each latent population lacks an atom present in
the other, those populations must be exactly the two endpoints. The observations themselves
need not have full support or be interior to the segment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, finite sources and mixtures, pp. 172–174. Vadhan describes mixtures of finite
distributions. The two-observation inverse, coordinate limits and support witnesses are proved
here. -/
theorem endpoints (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (one : (∑ i, p i) = 1) (two : (∑ i, q i) = 1) (ne : p ≠ q) :
    let d := fun i ↦ q i-p i; let ok := fun t ↦ ∀ i,0≤line p q t i
    ∃ lo hi : ℝ,lo≤0 ∧ 1≤hi ∧ (∀ t,ok t ↔ lo≤t ∧ t≤hi) ∧
      (∃ i,0 < d i ∧ lo= -p i/d i) ∧ (∃ j,d j < 0 ∧ hi= -p j/d j) ∧
      (∀ t,(∑ i,line p q t i)=1) ∧
      ∀ A B : I → ℝ,(∀ i,0≤A i) → (∀ i,0≤B i) →
        (∃ i,A i=0 ∧ 0 < B i) → (∃ j,B j=0 ∧ 0 < A j) → ∀ s t : ℝ,s < t →
        (∀ i,p i=(1-s)*A i+s*B i) → (∀ i,q i=(1-t)*A i+t*B i) →
        A=line p q lo ∧ B=line p q hi := by
  classical
  intro d ok; have sum0 : (∑ i,d i)=0 := by dsimp [d]; rw [sum_sub_distrib,one,two,sub_self]
  have nz : ∃ i,d i≠0 := by by_contra! h; apply ne; funext i; exact (sub_eq_zero.mp (h i)).symm
  let P := univ.filter (fun i ↦ 0 < d i); let Q := univ.filter (fun i ↦ d i < 0)
  have pp : P.Nonempty := by
    by_contra e; have neg i : d i≤0 := le_of_not_gt (fun g ↦ e ⟨i,mem_filter.mpr ⟨mem_univ _,g⟩⟩)
    have equal := (sum_eq_zero_iff_of_nonpos (s := univ) (fun i _ ↦ neg i)).mp sum0
    obtain ⟨i,h⟩ := nz; exact h (equal i (mem_univ _))
  have qq : Q.Nonempty := by
    by_contra e; have pos i : 0≤d i := le_of_not_gt (fun g ↦ e ⟨i,mem_filter.mpr ⟨mem_univ _,g⟩⟩)
    have equal := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ ↦ pos i)).mp sum0
    obtain ⟨i,h⟩ := nz; exact h (equal i (mem_univ _))
  let ratio := fun i ↦ -p i/d i
  obtain ⟨a,ma,maximal⟩ := exists_max_image P ratio pp
  obtain ⟨b,mb,minimal⟩ := exists_min_image Q ratio qq
  have da := (mem_filter.mp ma).2; have db := (mem_filter.mp mb).2
  have test t : ok t ↔ ratio a≤t ∧ t≤ratio b := by
    constructor
    · intro good
      exact ⟨(div_le_iff₀ da).mpr (by have l := good a; rw [line_apply] at l; dsimp [d]; linarith),
        (le_div_iff_of_neg db).mpr (by have l := good b; rw [line_apply] at l; dsimp [d]; linarith)⟩
    · rintro ⟨l,u⟩ i; rw [line_apply]; change 0≤p i+t*d i
      rcases lt_trichotomy (d i) 0 with neg|z|pos
      · have g := (le_div_iff_of_neg neg).mp (u.trans (minimal i (mem_filter.mpr ⟨mem_univ _,neg⟩)))
        linarith
      · simp [z,hp]
      · have g := (div_le_iff₀ pos).mp ((maximal i (mem_filter.mpr ⟨mem_univ _,pos⟩)).trans l)
        linarith
  refine ⟨ratio a,ratio b,((test 0).mp (by intro i; simpa [line_apply] using hp i)).1,
    ((test 1).mp (by intro i; simpa [line_apply] using hq i)).2,test,⟨a,da,rfl⟩,⟨b,db,rfl⟩,?_,?_⟩
  · intro t; simp_rw [line_apply]
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,one,two]; ring
  · intro A B an bn ⟨i,ai,bi⟩ ⟨j,bj,aj⟩ s t st pa qb
    let L := -s/(t-s); let H := (1-s)/(t-s); have den := (sub_pos.mpr st).ne'
    have diff k : d k=(t-s)*(B k-A k) := by dsimp [d]; rw [pa k,qb k]; ring
    have left k : line p q L k=A k := by
      rw [line_apply]; change p k+L*d k=A k; rw [diff,pa]; dsimp [L]
      field_simp [den]; ring
    have right k : line p q H k=B k := by
      rw [line_apply]; change p k+H*d k=B k; rw [diff,pa]; dsimp [H]
      field_simp [den]; ring
    have l := ((test L).mp (fun k ↦ (left k).symm ▸ an k)).1
    have u := ((test H).mp (fun k ↦ (right k).symm ▸ bn k)).2
    have di : 0 < d i := by rw [diff,ai,sub_zero]; exact mul_pos (sub_pos.mpr st) bi
    have dj : d j < 0 := by
      rw [diff,bj,zero_sub]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr st) (neg_neg_of_pos aj)
    have rl : ratio i=L := by
      apply (div_eq_iff di.ne').mpr; have eq := (left i).trans ai
      rw [line_apply] at eq; change p i+L*d i=0 at eq; linarith
    have rh : ratio j=H := by
      apply (div_eq_iff dj.ne).mpr; have eq := (right j).trans bj
      rw [line_apply] at eq; change p j+H*d j=0 at eq; linarith
    have el : ratio a=L := le_antisymm l (rl ▸ maximal i (mem_filter.mpr ⟨mem_univ _,di⟩))
    have eh : H=ratio b := le_antisymm u (rh ▸ minimal j (mem_filter.mpr ⟨mem_univ _,dj⟩))
    rw [el,← eh]; exact ⟨(funext left).symm,(funext right).symm⟩

end MathlibExt.Probability.TwoMixturePureEndpoints
