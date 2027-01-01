/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **One fixed radial law realizes independent Huber-center displacements at many radii.**
Place half the mass at zero. For each of $n\ge1$ blocks use radii $4i+1,4i+2,4i+3$,
with a common combined mass $2q$ for each pair $\{r,-r\}$, split unequally in general.
At widths $4i+3/2$ the unique roots can be prescribed independently near zero. The resulting
mean is zero, and both open half-lines have mass one quarter. Varying the signs
thus changes neither the whole absolute-value histogram nor the unique median.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.14, p. 37, motivates means of finite scores. The
interpolation of clipped-score centers is proved here. -/
theorem huber_radius_path_interpolation (n : ℕ) (pn : 0 < n) (y : ℕ → ℝ) :
    let q := 1/(12*(n:ℝ)); let R := fun i : ℕ => 4*(i:ℝ)+1
    let clip := fun h x : ℝ => max (-h) (min h x)
    (∀ j<n,|y j|<q/4) → ∃ d : ℕ → ℝ,(∀ i<n,2*|d i|<q) ∧
      (∑ i∈range n,(q+d i+(q-2*d i)+(q+d i)))=1/4 ∧
      (∑ i∈range n,2*(d i*R i-2*d i*(R i+1)+d i*(R i+2)))=0 ∧
      ∀ j<n,let h := R j+1/2
        let pair := fun r v s => (q+v)*clip h (r-s)+(q-v)*clip h (-r-s)
        let score := fun s => (1/2)*clip h (-s)+∑ i∈range n,
          (pair (R i) (d i) s+pair (R i+1) (-2*d i) s+pair (R i+2) (d i) s)
        ∀ s : ℝ,score s=0 ↔ s=y j := by
  intro q R clip small; have nn : 0<(n:ℝ) := by exact_mod_cast pn
  have pq : 0<q := by dsimp only [q]; positivity
  have total : 12*(n:ℝ)*q=1 := by dsimp only [q]; field_simp
  let c := fun i : ℕ => 1/2+2*q+6*q*(i:ℝ); let d := fun i => -c i*y i
  have pc i : 0<c i := by dsimp only [c]; positivity
  have cap i (hi : i<n) : c i<1 := by
    have le : (i:ℝ)+1≤n := by exact_mod_cast hi
    dsimp only [c]; nlinarith only [mul_le_mul_of_nonneg_left le pq.le,total,pq]
  have size i (hi : i<n) : 2*|d i|<q := by
    dsimp only [d]; rw [abs_mul,abs_neg,abs_of_pos (pc i)]
    linarith only [mul_le_of_le_one_left (abs_nonneg (y i)) (cap i hi).le,small i hi,pq]
  refine ⟨d,size,?_,sum_eq_zero (fun i _ => by ring),?_⟩
  · simp_rw [show ∀ i,q+d i+(q-2*d i)+(q+d i)=3*q from fun _ => by ring]
    rw [sum_const,card_range,nsmul_eq_mul]; linarith only [total]
  · intro j hj h pair score
    have nj : 1≤(n:ℝ) := by exact_mod_cast pn
    have qb : q≤1/12 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr; linarith only [nj]
    have loc := abs_lt.mp (small j hj); have j0 := Nat.cast_nonneg (α := ℝ) j
    have interior : -h < -y j ∧ -y j<h := by
      dsimp [h,R]; constructor <;> linarith only [loc.1,loc.2,qb,j0]
    have inside x (l : -h≤x) (r : x≤h) : clip h x=x := by
      dsimp [clip]; rw [min_eq_right r,max_eq_right l]
    have blockIn r v (p : 0≤r) (room : r+|y j|≤h) : pair r v (y j)=2*v*r-2*q*y j := by
      have a := abs_le.mp (le_rfl : |y j|≤|y j|); dsimp only [pair]
      rw [inside _ (by linarith only [a.2,room,p]) (by linarith only [a.1,room]),
        inside _ (by linarith only [a.2,room]) (by linarith only [a.1,room,p])]; ring
    have blockOut r v (room : h+|y j|≤r) : pair r v (y j)=2*v*h := by
      have a := abs_le.mp (le_rfl : |y j|≤|y j|); dsimp only [pair,clip]
      rw [min_eq_left (by linarith only [room,a.2]),
        max_eq_right (by linarith only [interior.1,interior.2]),
        min_eq_right (by linarith only [room,a.1,interior.1,interior.2]),
        max_eq_left (by linarith only [room,a.1])]; ring
    let G := fun i s => pair (R i) (d i) s+pair (R i+1) (-2*d i) s+pair (R i+2) (d i) s
    have cell i : G i (y j)=(if i<j then -6*q*y j else 0)+(if i=j then -d j-2*q*y j else 0) := by
      have p : 0≤R i := by dsimp only [R]; positivity
      rcases lt_trichotomy i j with low|rfl|up
      · have z : (i:ℝ)+1≤j := by exact_mod_cast low
        dsimp only [G]; rw [ite_eq_left low,ite_eq_right low.ne]; dsimp only [h,R] at *
        rw [blockIn _ _ p (by linarith only [small j hj,z,qb]),
          blockIn _ _ (by positivity) (by linarith only [small j hj,z,qb]),
          blockIn _ _ (by positivity) (by linarith only [small j hj,z,qb])]; ring
      · dsimp only [G]; simp only [lt_irrefl,ite_false,ite_true,zero_add]
        rw [blockIn _ _ p (by dsimp only [h]; linarith only [small i hj,qb]),
          blockOut _ _ (by dsimp only [h]; linarith only [small i hj,qb]),
          blockOut _ _ (by dsimp only [h]; linarith only [small i hj,qb])]; dsimp only [h]; ring
      · have z : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast up
        dsimp only [G]; rw [ite_eq_right up.not_gt,ite_eq_right up.ne.symm]
        rw [blockOut _ _ (by dsimp only [R,h]; linarith only [small j hj,z,qb]),
          blockOut _ _ (by dsimp only [R,h]; linarith only [small j hj,z,qb]),
          blockOut _ _ (by dsimp only [R,h]; linarith only [small j hj,z,qb])]; ring
    have root : score (y j)=0 := by
      change (1/2)*clip h (-y j)+∑ i∈range n,G i (y j)=0
      rw [inside _ interior.1.le interior.2.le]; simp_rw [cell,sum_add_distrib]
      have filt : (range n).filter (·<j)=range j := by ext i; simp; omega
      rw [←sum_filter,filt,sum_const,card_range,nsmul_eq_mul]; simp [hj,d,c]; ring
    have mono : Monotone (clip h) := fun _ _ hab => max_le_max_left _ (min_le_min_left _ hab)
    have dec i (hi : i<n) : Antitone (G i) := by
      have pos := abs_lt.mp (show |d i|<q/2 by linarith only [size i hi])
      have ant r v (l : 0≤q+v) (m : 0≤q-v) : Antitone (pair r v) := fun _ _ le =>
        add_le_add (mul_le_mul_of_nonneg_left (mono (by linarith only [le])) l)
          (mul_le_mul_of_nonneg_left (mono (by linarith only [le])) m)
      exact ((ant _ _ (by linarith) (by linarith)).add (ant _ _ (by linarith) (by linarith))).add
        (ant _ _ (by linarith) (by linarith))
    intro s; constructor
    · intro z; by_contra! ne
      have equal : score s=score (y j) := z.trans root.symm
      change (1/2)*clip h (-s)+∑ i∈range n,G i s=(1/2)*clip h (-y j)+∑ i∈range n,G i (y j) at equal
      rw [inside _ interior.1.le interior.2.le] at equal; rcases lt_or_gt_of_ne ne with l|l
      · have hsum := sum_le_sum (s := range n) fun i hi => dec i (mem_range.mp hi) l.le
        have strict : -y j<clip h (-s) :=
          lt_of_lt_of_le (lt_min interior.2 (by linarith only [l])) (le_max_right ..)
        linarith only [strict,equal,hsum]
      · have hsum := sum_le_sum (s := range n) fun i hi => dec i (mem_range.mp hi) l.le
        have strict : clip h (-s)< -y j :=
          max_lt interior.1 ((min_le_right ..).trans_lt (by linarith only [l]))
        linarith only [strict,equal,hsum]
    · rintro rfl; exact root

end MathlibExt.Probability
