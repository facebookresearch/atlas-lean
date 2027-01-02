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
open Finset
open scoped BigOperators

/-- **Staggering paired repeat gaps removes a growing length-intensity instability.**
For two independent uniform slot pairs in the same latent interval, each positive
gap has mass proportional to the number of placements. Index length types downward.
The equal-gap kernel has weights $1,4,9,\ldots$; stagger by one and the weights are
$2,6,12,\ldots$. Equivalently these filters are a triple prefix sum plus its shift,
or twice that prefix sum. Uniform report error costs at most four times as much at
any interior length for the staggered design. Positive intensities attain four;
for the equal-gap audit the amplification at index $n+3$ can be $8n+20$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the independent draws in the two
audits. The stability separation between the two gap readouts is proved here. -/
theorem repeat_distance_diagonal_instability :
    let S := fun (u : ℕ → ℝ) j => ∑ i∈range (j+1),u i
    let Z := fun u => S (S (S u))
    let L := fun (f : ℕ → ℝ) n => Nat.casesOn n 0 f
    let read := fun (aligned : Bool) u j => if aligned then Z u j+L (Z u) j else 2*Z u j
    (∀ u v e n,(∀ j≤n+3,|read false u j-read false v j|≤e) → |u (n+3)-v (n+3)|≤4*e) ∧
      ∀ n : ℕ,∀ aligned : Bool,∃ u v : ℕ → ℝ,∃ e>0,(∀ j,0<u j ∧ 0<v j) ∧
        (∑ i∈range (n+4),((n+6-i:ℕ):ℝ)^4*(u i+v i))≤1 ∧
        (∀ j≤n+3,|read aligned u j-read aligned v j|=e) ∧
          |u (n+3)-v (n+3)|=(if aligned then 8*(n:ℝ)+20 else 4)*e := by
  intro S Z L read
  have step u j : S u (j+1)=S u j+u (j+1) := sum_range_succ ..
  have inv u j : u (j+3)=Z u (j+3)-3*Z u (j+2)+3*Z u (j+1)-Z u j := by
    dsimp only [Z]; rw [step _ (j+2),step _ (j+1),step _ j,step _ (j+2),step _ (j+1),step _ j,
      step _ (j+2),step _ (j+1),step _ j]; ring
  constructor
  · intro u v e n h
    have z j (hj : j≤n+3) : -e≤2*Z u j-2*Z v j ∧ 2*Z u j-2*Z v j≤e := abs_le.mp (h j hj)
    rw [inv u,inv v,abs_le]; constructor <;> linarith only [(z n (by omega)).1,(z n (by omega)).2,
      (z (n+1) (by omega)).1,(z (n+1) (by omega)).2,(z (n+2) (by omega)).1,(z (n+2) (by omega)).2,
      (z (n+3) le_rfl).1,(z (n+3) le_rfl).2]
  · intro n aligned; let f := fun j : ℕ => (-1:ℝ)^j*(if aligned then (j:ℝ)+1 else 1/2)
    let D := fun (g : ℕ → ℝ) i => g i-L g i; let a := D (D (D f))
    have undo g : S (D g)=g := by
      funext j; induction j with
      | zero => simp [D,L,S]
      | succ j ih => rw [step,ih]; change g j+(g (j+1)-g j)=g (j+1); ring
    have back : Z a=f := by dsimp only [Z,a]; rw [undo,undo,undo]
    let w := fun j => 1+|a j|; let p := fun j => w j+a j
    have wp j : 0<w j := by dsimp only [w]; linarith only [abs_nonneg (a j)]
    have pp j : 0<p j := by dsimp only [p,w]; linarith only [neg_abs_le (a j)]
    let B := ∑ i∈range (n+4),((n+6-i:ℕ):ℝ)^4*(p i+w i)
    have nn : 0≤B := sum_nonneg fun i _ => mul_nonneg (by positivity) (add_pos (pp i) (wp i)).le
    let e := 1/(1+B); have pe : 0<e := one_div_pos.mpr (by linarith only [nn])
    let u := fun j => e*p j; let v := fun j => e*w j
    have lin (u v g : ℕ → ℝ) (h : ∀ i,u i-v i=e*g i) j : S u j-S v j=e*S g j := by
      dsimp only [S]; rw [←sum_sub_distrib,mul_sum]; exact sum_congr rfl fun i _ => h i
    have delta j : u j-v j=e*a j := by dsimp only [u,v,p]; ring
    have zz j : Z u j-Z v j=e*f j := by rw [←back]; exact lin _ _ _ (lin _ _ _ (lin _ _ _ delta)) j
    refine ⟨u,v,e,pe,fun i => ⟨mul_pos pe (pp i),mul_pos pe (wp i)⟩,?_,?_,?_⟩
    · have id i : ((n+6-i:ℕ):ℝ)^4*(u i+v i)=e*(((n+6-i:ℕ):ℝ)^4*(p i+w i)) := by
        dsimp only [u,v]; ring
      simp_rw [id,←mul_sum]; change e*B≤1; dsimp only [e]; rw [one_div_mul_eq_div]
      exact (div_le_one (by linarith only [nn])).mpr (by linarith)
    · intro j _; cases aligned with
      | false =>
        change |2*Z u j-2*Z v j|=e; rw [←mul_sub,zz]; dsimp only [f]
        simp [abs_mul,abs_pow,abs_of_pos pe]; ring
      | true =>
        cases j with
        | zero => simpa [read,L,f,abs_of_pos pe] using congrArg abs (zz 0)
        | succ j =>
          change |Z u (j+1)+Z u j-(Z v (j+1)+Z v j)|=e
          have id : Z u (j+1)+Z u j-(Z v (j+1)+Z v j)=e*(-1)^j*(-1) := by
            have x := zz (j+1); have y := zz j; dsimp [f] at x y
            rw [pow_succ,Nat.cast_succ] at x; linear_combination x+y
          rw [id]; simp [abs_mul,abs_pow,abs_of_pos pe]
    · have id : a (n+3)=(-1:ℝ)^(n+3)*(if aligned then 8*(n:ℝ)+20 else 4) := by
        rw [inv a,back]; cases aligned <;> simp [f,pow_succ,Nat.cast_succ] <;> ring
      rw [delta,id,abs_mul,abs_of_pos pe,abs_mul,abs_pow]; cases aligned <;>
        simp [abs_of_nonneg (show 0≤8*(n:ℝ)+20 by positivity)] <;> ring

end MathlibExt.Probability
