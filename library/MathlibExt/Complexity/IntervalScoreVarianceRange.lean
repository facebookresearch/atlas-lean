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

/-- **Independent error bars give a full variance interval and characterize its extrema.** There are
finitely many real readings, each with its own bounded closed error bar and a fixed weight strictly
between zero and one; the weights sum to one. All variances between the minimum and maximum occur.
At a minimum, each reading is the projection of the weighted mean onto its error bar, and this
condition suffices. At a maximum, every reading is an endpoint. For bars of radii $h_i$ about a
common center, the maximum equals $\sum_i w_i h_i^2$ minus the least squared imbalance attainable by
assigning signs to the weighted radii. Zero widths are allowed and the maximizing signs need not be
unique.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks about centered second moments. The attainable
variance range under separate interval constraints is proved here. -/
theorem interval_score_variance_range {I : Type*} [Fintype I] (w l h : I → ℝ)
    (pw : ∀ i, w i ∈ Set.Ioo (0 : ℝ) 1) (one : (∑ i, w i) = 1) (lh : ∀ i, l i ≤ h i) :
    let E := fun (g : I → ℝ) => ∑ i,w i*g i
    let V := fun g => E (fun i => (g i-E g)^2); let S := Set.Icc l h
    let clamp := fun i m => max (l i) (min (h i) m)
    ∃ a∈S,∃ b∈S,V '' S=Set.Icc (V a) (V b) ∧ (∀ z∈S,V z=V a ↔ ∀ i,z i=clamp i (E z)) ∧
      (∀ z∈S,V z=V b → ∀ i,z i=l i ∨ z i=h i) ∧ ∀ c : ℝ,∀ r : I → ℝ,
        (∀ i,l i=c-r i ∧ h i=c+r i) →
        let D := fun s : I → Bool => E (fun i => if s i then r i else -r i)
        IsLeast (Set.range (fun s => (D s)^2)) (E (fun i => r i^2)-V b) := by
  classical
  intro E V S clamp
  have cont : Continuous V := by dsimp only [V,E]; fun_prop
  obtain ⟨a,am,minA⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr lh) cont.continuousOn
  obtain ⟨b,bm,maxB⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr lh) cont.continuousOn
  have sq (z : I → ℝ) (m : ℝ) : E (fun i => (z i-m)^2)=V z+(E z-m)^2 := by
    have pt i : (z i-m)^2=(z i-E z)^2+2*(E z-m)*z i+(m^2-(E z)^2) := by ring
    dsimp only [E,V]; change (∑ i,w i*(z i-m)^2)=(∑ i,w i*(z i-E z)^2)+(E z-m)^2
    simp_rw [pt,mul_add,sum_add_distrib,mul_left_comm _ (2*(E z-m)),←mul_sum,←sum_mul,one,one_mul]
    dsimp only [E]; ring
  have raw z : V z=E (fun i => (z i)^2)-(E z)^2 := by
    simpa using (eq_sub_iff_add_eq.mpr (sq z 0).symm)
  have less z (sz : z∈S) : V a≤V z := minA sz
  have more z (sz : z∈S) : V z≤V b := maxB sz
  have extreme z (sz : z∈S) (eq : V z=V b) i : z i=l i ∨ z i=h i := by
    by_contra! bad; let d := min (z i-l i) (h i-z i); have pd : 0<d := lt_min
      (sub_pos.mpr ((sz.1 i).lt_of_ne bad.1.symm)) (sub_pos.mpr ((sz.2 i).lt_of_ne bad.2))
    let q := fun t j => z j+(if j=i then t else 0)
    have mem (t : ℝ) (a : -d≤t) (b : t≤d) : q t∈S := by
      constructor <;> intro j <;> by_cases e : j=i <;> simp only [q,e,ite_true,ite_false,add_zero]
      · subst j; linarith only [a,min_le_left (z i-l i) (h i-z i)]
      · exact sz.1 j
      · subst j; linarith only [b,min_le_right (z i-l i) (h i-z i)]
      · exact sz.2 j
    have form t : V (q t)=V z+2*t*w i*(z i-E z)+t^2*w i*(1-w i) := by
      have first : E (q t)=E z+w i*t := by simp [E,q,mul_add,sum_add_distrib,mul_ite]
      have pt j : (q t j)^2=(z j)^2+(if j=i then 2*t*z i+t^2 else 0) := by
        by_cases e : j=i <;> simp [q,e]; ring
      rw [raw,raw z,first]; dsimp only [E]
      simp_rw [pt,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]; ring
    have left := more _ (mem (-d) le_rfl (by linarith only [pd]))
    have right := more _ (mem d (by linarith only [pd]) le_rfl)
    rw [form,←eq] at left right
    nlinarith only [left,right,mul_pos (mul_pos (sq_pos_of_pos pd) (pw i).1) (sub_pos.mpr (pw i).2)]
  refine ⟨a,am,b,bm,?_,?_,extreme,?_⟩
  · ext v; constructor
    · rintro ⟨z,h,rfl⟩; exact ⟨less _ h,more _ h⟩
    · intro bv; let z := fun (t : ℝ) i => (1-t)*a i+t*b i
      have cz : Continuous (fun t => V (z t)) := cont.comp
        (continuous_pi fun i => by dsimp only [z]; fun_prop)
      obtain ⟨t,bt,e⟩ := intermediate_value_Icc (zero_le_one' ℝ) cz.continuousOn
        (show v∈Set.Icc (V (z 0)) (V (z 1)) by simpa [z] using bv)
      refine ⟨z t,?_,e⟩; constructor <;> intro i <;> dsimp only [z]
      · nlinarith only [mul_le_mul_of_nonneg_left (am.1 i) (sub_nonneg.mpr bt.2),
          mul_le_mul_of_nonneg_left (bm.1 i) bt.1]
      · nlinarith only [mul_le_mul_of_nonneg_left (am.2 i) (sub_nonneg.mpr bt.2),
          mul_le_mul_of_nonneg_left (bm.2 i) bt.1]
  · intro z sz; constructor
    · intro eq; let m := E z; let g := fun i => clamp i m
      have gm : g∈S := ⟨fun i => le_max_left ..,fun i => max_le (lh i) (min_le_left ..)⟩
      have metric i : (g i-m)^2≤(z i-m)^2 ∧ ((g i-m)^2=(z i-m)^2 → z i=g i) := by
        dsimp only [g,clamp]; rcases le_or_gt m (l i) with low|low
        · rw [min_eq_right (low.trans (lh i)),max_eq_left low]; constructor
          · gcongr; exact sz.1 i
          · intro e; nlinarith only [e,low,sz.1 i,sq_nonneg (z i-l i)]
        · rcases le_or_gt (h i) m with high|high
          · rw [min_eq_left high,max_eq_right (lh i)]; constructor
            · nlinarith only [mul_nonneg (sub_nonneg.mpr (sz.2 i))
                (show 0≤2*m-h i-z i by linarith only [high,sz.2 i])]
            · intro e; nlinarith only [e,high,sz.2 i,sq_nonneg (h i-z i)]
          · rw [min_eq_right high.le,max_eq_right low.le,sub_self,zero_pow (by decide : 2≠0)]
            exact ⟨sq_nonneg _,fun eq => sub_eq_zero.mp (sq_eq_zero_iff.mp eq.symm)⟩
      have le := sum_le_sum (s := univ)
        (fun i _ => mul_le_mul_of_nonneg_left (metric i).1 (pw i).1.le)
      change E (fun i => (g i-m)^2)≤V z at le
      have ge : V z≤E (fun i => (g i-m)^2) := by
        rw [eq,sq]; linarith only [less _ gm,sq_nonneg (E g-m)]
      intro i
      have same := (sum_eq_sum_iff_of_le
        (fun j _ => mul_le_mul_of_nonneg_left (metric j).1 (pw j).1.le)).mp
        (le_antisymm le ge) i (mem_univ _)
      exact (metric i).2 (mul_left_cancel₀ (pw i).1.ne' same)
    · intro fixed; apply le_antisymm _ (less _ sz); let d := fun i => a i-z i
      have ed : E d=E a-E z := by simp [d,E,mul_sub,sum_sub_distrib]
      have cross i : 0≤(z i-E z)*d i := by
        dsimp only [d]; nth_rw 1 [fixed i]; dsimp only [clamp]
        rcases le_or_gt (E z) (l i) with lo|lo
        · rw [min_eq_right (lo.trans (lh i)),max_eq_left lo]
          rw [fixed i,show clamp i (E z)=l i from max_eq_left ((min_le_right ..).trans lo)]
          exact mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr (am.1 i))
        · rcases le_or_gt (h i) (E z) with hi|hi
          · rw [min_eq_left hi,max_eq_right (lh i)]
            rw [fixed i,show clamp i (E z)=h i by
              dsimp only [clamp]; rw [min_eq_left hi,max_eq_right (lh i)]]
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi) (sub_nonpos.mpr (am.2 i))
          · rw [min_eq_right hi.le,max_eq_right lo.le,sub_self,zero_mul]
      have term i : (a i-E z)^2=(z i-E z)^2+(d i)^2+2*((z i-E z)*d i) := by dsimp only [d]; ring
      have expansion := sq a (E z); conv_lhs at expansion => arg 1; ext i; rw [term i]
      dsimp only [E] at expansion
      simp only [mul_add,sum_add_distrib,mul_left_comm (w _) 2,←mul_sum] at expansion
      have varD := sq d 0; simp only [sub_zero,ed] at varD
      have positive : 0≤V d := sum_nonneg fun i _ => mul_nonneg (pw i).1.le (sq_nonneg _)
      have pc := sum_nonneg (s := univ) (fun i _ => mul_nonneg (pw i).1.le (cross i))
      dsimp only [V,E] at *; linarith only [expansion,varD,pc,positive]
  · intro c r shape D; have e (s : I → Bool) :
        let z := fun i => c+(if s i then r i else -r i)
        z∈S ∧ V z=E (fun i => r i^2)-(D s)^2 := by
      intro z; have hi i : z i=l i ∨ z i=h i := by
        dsimp only [z]; split <;> simp [(shape i).1,(shape i).2,sub_eq_add_neg]
      refine ⟨⟨fun i => by rcases hi i with h|h <;> rw [h]; exact lh i,
        fun i => by rcases hi i with h|h <;> rw [h]; exact lh i⟩,?_⟩
      have ez : E z=c+D s := by simp [z,E,D,mul_add,sum_add_distrib,←sum_mul,one]
      have pt i : (z i-c)^2=r i^2 := by dsimp only [z]; split <;> ring
      have zsq := sq z c; simp_rw [pt,ez] at zsq; linarith only [zsq]
    let s := fun i => decide (b i=h i); have point i : c+(if s i then r i else -r i)=b i := by
      rcases extreme b bm rfl i with lo|hi
      · by_cases top : b i=h i
        · simp only [s,top,decide_true,ite_true]; exact ((shape i).2).symm
        · simp only [s,top,decide_false,Bool.false_eq_true,ite_false]; rw [lo,(shape i).1]; ring
      · simp [s,hi,(shape i).2]
    have opt := (e s).2; rw [funext point] at opt
    refine ⟨⟨s,by linarith only [opt]⟩,?_⟩; rintro _ ⟨u,rfl⟩
    have v := more _ (e u).1; rw [(e u).2] at v; linarith only [v]

end MathlibExt.Probability
