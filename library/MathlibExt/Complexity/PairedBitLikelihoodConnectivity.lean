/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Logic.Relation
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **Strong win connectivity characterizes a unique anchored paired-comparison fit.**
For a finite set of items with nonnegative win weights, take the win weight from $i$ to $j$ and
charge that weight times $\log(1+e^{s_j-s_i})$. Anchor one score at zero. A unique finite minimum
exists exactly when directed wins give a path from every item to every other item. On each negative
log-likelihood sublevel, score differences along reachable pairs are bounded above. For any proper
nonempty set with no outgoing win, lifting its complement by one and reanchoring improves the
objective strictly if there is an incoming win; if there is none, the relative shift leaves the
objective unchanged. Self comparisons and zero-weight pairs are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies finite product laws. The existence and
uniqueness criterion for the paired binary comparison likelihood is proved here. -/
theorem paired_bit_likelihood_connectivity {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → I → ℝ) (nn : ∀ i j, 0 ≤ w i j) (o : I) :
    let edge := fun i j => 0<w i j; let path := Relation.ReflTransGen edge
    let H := fun x : ℝ => log (1+exp x)
    let L := fun (s : I → ℝ) => ∑ i,∑ j,w i j*H (s j-s i)
    let best := fun s => s o=0 ∧ ∀ z,z o=0 → L s≤L z
    (∀ i j,path i j → ∀ C : ℝ,∃ b,∀ s,L s≤C → s j-s i≤b) ∧
      ((∃! s,best s) ↔ ∀ i j,path i j) ∧ ∀ S : Finset I,(∀ i∈S,∀ j∉S,w i j=0) →
        ∀ s : I → ℝ,let u := fun i => (if i∈S then (0:ℝ) else 1)
        let z := fun i => s i+u i-u o
        z o=s o ∧ L z≤L s ∧ (L z<L s ↔ ∃ i∉S,∃ j∈S,0<w i j) := by
  classical
  intro edge path H L best
  have ph t : 0≤H t := log_nonneg (by linarith only [exp_pos t])
  have st : StrictMono H := fun x y lt => log_lt_log (by positivity)
    (by simpa using exp_lt_exp.mpr lt)
  have lb t : t≤H t := by calc t = log (exp t) := (log_exp t).symm
                               _ ≤ _ := log_le_log (exp_pos t) (by linarith)
  have bounded i j (walk : path i j) (C : ℝ) : ∃ b,∀ s,L s≤C → s j-s i≤b := by
    induction walk with
    | refl => exact ⟨0,fun s _ => by simp⟩
    | @tail j k prev e ih =>
      obtain ⟨b,all⟩ := ih; refine ⟨b+C/w j k,?_⟩; intro s h
      have a := single_le_sum (s := univ) (fun l _ => mul_nonneg (nn j l) (ph (s l-s j)))
        (mem_univ k)
      have b' := single_le_sum (s := univ) (fun i _ => sum_nonneg (s := univ)
        (fun l _ => mul_nonneg (nn i l) (ph (s l-s i)))) (mem_univ j)
      have z := (le_div_iff₀ e).mpr (show (s k-s j)*w j k≤C by
        nlinarith only [a,b',h,mul_le_mul_of_nonneg_left (lb (s k-s j)) e.le])
      linarith only [z,all s h]
  let u := fun (S : Finset I) i => if i∈S then (0:ℝ) else 1
  let move := fun S (s : I → ℝ) i => s i+u S i-u S o
  have cut S (none : ∀ i∈S,∀ j∉S,w i j=0) s :
      move S s o=s o ∧ L (move S s)≤L s ∧ (L (move S s)<L s ↔ ∃ i∉S,∃ j∈S,0<w i j) := by
    have eq (i j : I) : move S s j-move S s i=(s j-s i)+(u S j-u S i) := by dsimp only [move]; ring
    have term i j : w i j*H (move S s j-move S s i)≤w i j*H (s j-s i) ∧
        (w i j*H (move S s j-move S s i)<w i j*H (s j-s i) ↔ i∉S ∧ j∈S ∧ 0<w i j) := by
      rw [eq]
      by_cases a : i∈S <;> by_cases b : j∈S <;> simp [u,a,b,none]
      have less : H (s j-s i+-1)<H (s j-s i) := st (by linarith)
      exact ⟨mul_le_mul_of_nonneg_left less.le (nn i j),⟨fun h => lt_of_not_ge (fun z => by
        have e := le_antisymm z (nn i j); simp [e] at h),
        fun h => mul_lt_mul_of_pos_left less h⟩⟩
    have le i := sum_le_sum (s := univ) (fun j _ => (term i j).1)
    refine ⟨by simp [move],sum_le_sum (fun i _ => le i),?_⟩
    constructor
    · intro h; by_contra! no
      have all i j := le_antisymm (term i j).1 (le_of_not_gt (fun v => by
        obtain ⟨a,b,c⟩ := (term i j).2.mp v; exact c.not_ge (no i a j b)))
      exact h.ne (sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => all i j)))
    · rintro ⟨i,oi,j,mj,h⟩; apply sum_lt_sum (fun i _ => le i)
      exact ⟨i,mem_univ _,sum_lt_sum (fun j _ => (term i j).1)
        ⟨j,mem_univ _,(term i j).2.mpr ⟨oi,mj,h⟩⟩⟩
  refine ⟨bounded,⟨?_,?_⟩,cut⟩
  · rintro ⟨s,bs,only⟩ a b; by_contra notpath; let S := univ.filter (path a)
    have mem i : i∈S ↔ path a i := by simp [S]
    have closed i (h : i∈S) j (out : j∉S) : w i j=0 := by
      by_contra nz
      exact out ((mem j).mpr ((mem i).mp h |>.tail (lt_of_le_of_ne (nn i j) (Ne.symm nz))))
    have v := cut S closed s; have eq := only _ ⟨v.1.trans bs.1,fun z h => v.2.1.trans (bs.2 z h)⟩
    have ia := congrFun eq a; have ib := congrFun eq b
    simp only [move,u,mem,show path a a from Relation.ReflTransGen.refl,
      ite_true,notpath,ite_false] at ia ib
    linarith only [ia,ib]
  · intro strong; let C := L (fun _ => 0)
    choose upper up using fun i => bounded o i (strong o i) C
    choose lower low using fun i => bounded i o (strong i o) C
    let K := Set.Icc (fun i => -lower i) upper ∩ {s : I → ℝ | s o=0}
    have inK s (h : s o=0) (v : L s≤C) : s∈K := by
      refine ⟨⟨fun i => ?_,fun i => ?_⟩,h⟩ <;>
        first | linarith only [low i s v,h] | linarith only [up i s v,h]
    have comp : IsCompact K := isCompact_Icc.inter_right
      (isClosed_eq (continuous_apply _) continuous_const)
    have cont : Continuous L := by
      dsimp only [L,H]; fun_prop (disch := first | positivity | intro z; positivity)
    have z0 := inK (fun _ => 0) rfl le_rfl
    obtain ⟨s,sm,small⟩ := comp.exists_isMinOn ⟨_,z0⟩ cont.continuousOn
    have bs : best s := ⟨sm.2,fun z h => by
      by_cases v : L z≤C
      · exact small (inK z h v)
      · exact (small z0).trans (le_of_not_ge v)⟩
    have curv x y : H ((x+y)/2)≤(H x+H y)/2 ∧ (H ((x+y)/2)=(H x+H y)/2 → x=y) := by
      let A := exp (x/2); let B := exp (y/2)
      have a : A^2=exp x := by dsimp only [A]; rw [←exp_nat_mul]; congr 1; ring
      have b : B^2=exp y := by dsimp only [B]; rw [←exp_nat_mul]; congr 1; ring
      have m : A*B=exp ((x+y)/2) := by dsimp only [A,B]; rw [←exp_add]; congr 1; ring
      have gap : (1+exp x)*(1+exp y)-(1+exp ((x+y)/2))^2=(A-B)^2 := by rw [←a,←b,←m]; ring
      have val : 2*H ((x+y)/2)=log ((1+exp ((x+y)/2))^2) := by simp [H,log_pow]
      have lr : H x+H y=log ((1+exp x)*(1+exp y)) := (log_mul (by positivity) (by positivity)).symm
      refine ⟨by
        linarith only [val,lr,log_le_log (show 0<(1+exp ((x+y)/2))^2 by positivity)
          (show _≤(1+exp x)*(1+exp y) by linarith only [gap,sq_nonneg (A-B)])],?_⟩
      intro e; have same := log_injOn_pos (show 0<(1+exp ((x+y)/2))^2 by positivity)
        (show 0<(1+exp x)*(1+exp y) by positivity) (show _=_ by linarith only [e,val,lr])
      have Aeq := sq_eq_zero_iff.mp (show (A-B)^2=0 by linarith only [gap,same])
      have g := exp_injective (sub_eq_zero.mp Aeq); linarith only [g]
    refine ⟨s,bs,?_⟩; intro z bz; let mid := fun i => (s i+z i)/2
    let D := fun i j => w i j*((H (s j-s i)+H (z j-z i))/2-H (mid j-mid i))
    have point i j : mid j-mid i=((s j-s i)+(z j-z i))/2 := by dsimp [mid]; ring
    have dn i j : 0≤D i j := by
      dsimp only [D]; rw [point]; exact mul_nonneg (nn ..) (sub_nonneg.mpr (curv ..).1)
    have total : (∑ i,∑ j,D i j)=(L s+L z)/2-L mid := by
      dsimp only [D,L]; simp only [mul_sub,←mul_div_assoc,mul_add,sum_sub_distrib,
        sum_add_distrib,←sum_div]
    have bestZ := bz.2 s bs.1; have bestM := bs.2 mid (by simp [mid,bs.1,bz.1])
    have zero : (∑ i,∑ j,D i j)=0 := le_antisymm (by linarith only [total,bestZ,bestM])
        (sum_nonneg fun i _ => sum_nonneg fun j _ => dn i j)
    have along i j (win : edge i j) : z j-s j=z i-s i := by
      have row := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => dn i j)).mp zero i
        (mem_univ _)
      have term := (sum_eq_zero_iff_of_nonneg (fun j _ => dn i j)).mp row j (mem_univ _)
      have eq := sub_eq_zero.mp ((mul_eq_zero.mp term).resolve_left win.ne'); rw [point] at eq
      linarith only [(curv _ _).2 eq.symm]
    funext i; have reach j (h : path o j) : z j-s j=0 := by
      induction h with | refl => simp [bz.1,bs.1] | tail _ e ih => exact (along _ _ e).trans ih
    exact sub_eq_zero.mp (reach i (strong o i))

end MathlibExt.Probability
