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

@[expose] public section

namespace BooleanCube
open Finset Fintype
open scoped BigOperators

/-- **For fixed $n,w,s$, two-input acceptance of a random monotone DNF depends only on both support
sizes and the size of their intersection.**
Sample $s$ width-$w$ terms, drawing each position uniformly with replacement. A term hits
support $A$ with probability $a=(|A|/n)^w$; write $b$ for the analogous value on $B$ and
$c$ for their intersection. Joint DNF acceptance is $1-(1-a)^s-(1-b)^s+(1-a-b+c)^s$.
For positive width and size its covariance is nonnegative exactly when one uniformly
sampled coordinate has nonnegative membership covariance for the two supports.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 4.18, pp. 109–110, defines independently sampled monotone terms
with coordinate repetitions and asks in part (a) for one-input failure probabilities at its
chosen sizes. The joint law for two arbitrary input supports, any positive input dimension,
width and number of terms, and the covariance sign test for positive width and size are proved
here. -/
theorem random_monotone_dnf_joint_acceptance (n w s : ℕ) (hn : 0 < n) (A B : Finset (Fin n)) :
    let vol := fun S : Finset (Fin n) => (S.card:ℝ)/n
    let hit := fun (S : Finset (Fin n)) (v : Fin s → Fin w → Fin n) => ∃ j,∀ i,v j i∈S
    let prob := fun (D : Finset (Fin s → Fin w → Fin n)) => (D.card:ℝ)/(n^w)^s
    let X := univ.filter (hit A)
    let Y := univ.filter (hit B)
    let a := (vol A)^w
    let b := (vol B)^w
    let c := (vol (A ∩ B))^w
    prob X=1-(1-a)^s ∧ prob Y=1-(1-b)^s ∧
      prob (X ∩ Y)=1-(1-a)^s-(1-b)^s+(1-a-b+c)^s ∧
      (0<w → 0<s → (prob X*prob Y ≤ prob (X ∩ Y) ↔ vol A*vol B ≤ vol (A ∩ B))) := by
  classical
  intro vol hit prob X Y a b c
  let N := (n:ℝ)^w
  have pos : 0<N := pow_pos (by exact_mod_cast hn) _
  let T := fun D : Finset (Fin n) => piFinset (fun _ : Fin w => D)
  let fail := fun U : Finset (Fin w → Fin n) => piFinset (fun _ : Fin s => Uᶜ)
  have no U : prob (fail U)=(1-(U.card:ℝ)/N)^s := by
    dsimp only [prob,fail]
    rw [card_piFinset_const,card_compl,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    push_cast [Nat.cast_sub (show U.card ≤ n^w by simpa using U.card_le_univ)]
    dsimp only [N]; rw [←div_pow]; congr 1; field_simp
  have mass D : (T D).card/N=vol D^w := by simp [T,N,vol,div_pow]
  have miss D : (univ.filter (hit D))ᶜ=fail (T D) := by ext v; simp [hit,fail,T]
  have both : (X ∪ Y)ᶜ=fail (T A ∪ T B) := by ext v; simp [X,Y,hit,fail,T]; grind
  have overlap : T A ∩ T B=T (A ∩ B) := by ext v; simp [T,forall_and]
  have union : ((T A ∪ T B).card:ℝ)/N=a+b-c := by
    have h := card_union_add_card_inter (T A) (T B); rw [overlap] at h
    have e := congrArg (fun z : ℕ => (z:ℝ)/N) h
    push_cast at e; simp only [add_div] at e
    dsimp only [a,b,c]; rw [←mass,←mass,←mass]; linarith only [e]
  have compl D : prob D+prob Dᶜ=1 := by
    dsimp only [prob]; rw [←add_div,←Nat.cast_add,card_add_card_compl]
    simp [Nat.ne_of_gt hn]
  have single D : prob (univ.filter (hit D))=1-(1-vol D^w)^s := by
    have e := compl (univ.filter (hit D)); rw [miss,no,mass] at e; linarith
  have ex := single A; have ey := single B
  change prob X=1-(1-a)^s at ex; change prob Y=1-(1-b)^s at ey
  have un := compl (X ∪ Y); rw [both,no,union] at un
  have inc : prob (X ∪ Y)+prob (X ∩ Y)=prob X+prob Y := by
    dsimp only [prob]; rw [←add_div,←add_div,←Nat.cast_add,←Nat.cast_add,card_union_add_card_inter]
  have xy : prob (X ∩ Y)=1-(1-a)^s-(1-b)^s+(1-a-b+c)^s := by
    rw [show 1-(a+b-c)=1-a-b+c by ring] at un; linarith only [ex,ey,un,inc]
  refine ⟨ex,ey,xy,?_⟩; intro hw hs; rw [xy,ex,ey]
  have range D : vol D ∈ Set.Icc 0 1 := by
    refine ⟨by dsimp [vol]; positivity,(div_le_one (by exact_mod_cast hn)).mpr ?_⟩
    exact_mod_cast (by simpa using D.card_le_univ : D.card≤n)
  have f1 : 0 ≤ 1-a := sub_nonneg.mpr (pow_le_one₀ (range A).1 (range A).2)
  have f2 : 0 ≤ 1-b := sub_nonneg.mpr (pow_le_one₀ (range B).1 (range B).2)
  have f3 : 0 ≤ 1-a-b+c := by
    have le : ((T A ∪ T B).card:ℝ) ≤ N := by
      dsimp only [N]
      exact_mod_cast (by simpa using (T A ∪ T B).card_le_univ : (T A ∪ T B).card≤n^w)
    have h := (div_le_one pos).mpr le; rw [union] at h; linarith
  have step := pow_le_pow_iff_left₀ (mul_nonneg f1 f2) f3 hs.ne'
  have st := pow_le_pow_iff_left₀ (mul_nonneg (range A).1 (range B).1) (range (A ∩ B)).1 hw.ne'
  dsimp only [a,b,c] at *; rw [mul_pow] at step st; constructor <;> intro h
  · apply st.mp; have e := step.mp (by linarith only [h]); linarith only [e]
  · have e := st.mpr h; have l := step.mpr (by linarith only [e]); linarith only [l]

end BooleanCube
