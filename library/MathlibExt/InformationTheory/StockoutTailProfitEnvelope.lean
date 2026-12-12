/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **The profit envelope after a stockout censors demand.**
Take $s\ge0$ as a multiplier. For $0<s\le1$ it is the stockout probability and $X$ has the
conditional excess law; at $s=0$ supply an arbitrary admissible tail law. For $H>0$ the excess
demand $X$ has a finite law on $[0,H]$ with known mean $m$. Each additional sale earns one and
unsold units have zero salvage, so buying $u$ more units at cost $c$ per unit yields the expected
incremental profit $s\,E[\min(X,u)]-cu$. For $0\le u\le H$ its worst value is $(sm/H-c)u$ and its
best value is $s\min(m,u)-cu$. One common tail law attains each envelope at every capacity. All
intermediate profits are attainable by mixtures of the two laws. The robust optimal capacity is zero
or $H$ according to the sign of $sm/H-c$; at equality every capacity ties.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.3.2, p. 563 (worst-case decision risk).
Proved here: the attainable profit interval and the robust capacity decision for censored stock.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem stockout_tail_profit_envelope (H m s c : ℝ) (hp : 0 < H) (hm : m ∈ Set.Icc 0 H)
    (hs : 0 ≤ s) :
    let low := fun u => (s*m/H-c)*u
    let high := fun u => s*min m u-c*u
    let profit := fun {I : Type} [Fintype I] (p x : I → ℝ) u =>
      s*(∑ i,p i*min (x i) u)-c*u
    (∀ {I : Type} [Fintype I] (p x : I → ℝ),(∀ i,0≤p i) → (∑ i,p i)=1 →
      (∀ i,x i∈Set.Icc (0:ℝ) H) → (∑ i,p i*x i)=m → ∀ u∈Set.Icc (0:ℝ) H,
      profit p x u∈Set.Icc (low u) (high u)) ∧
    (∀ a∈Set.Icc (0:ℝ) 1,∃ p x : Fin 3 → ℝ,(∀ i,0≤p i ∧ x i∈Set.Icc (0:ℝ) H) ∧
      (∑ i,p i)=1 ∧ (∑ i,p i*x i)=m ∧ ∀ u∈Set.Icc (0:ℝ) H,
      profit p x u=(1-a)*low u+a*high u) ∧ ∀ u∈Set.Icc (0:ℝ) H,
      (∀ v∈Set.Icc (0:ℝ) H,low v≤low u) ↔
        ((s*m/H>c → u=H) ∧ (s*m/H<c → u=0)) := by
  intro low high profit
  refine ⟨?_,?_,?_⟩
  · intro I _ p x pn tot bounds avg u hu
    have lo i : x i*u/H≤min (x i) u := by
      apply le_min
      · rw [div_le_iff₀ hp]; exact mul_le_mul_of_nonneg_left hu.2 (bounds i).1
      · rw [div_le_iff₀ hp,mul_comm (x i) u]; exact mul_le_mul_of_nonneg_left (bounds i).2 hu.1
    have l := sum_le_sum (s:=Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (lo i) (pn i)
    have eq i : p i*(x i*u/H)=p i*x i*(u/H) := by ring
    simp_rw [eq,←sum_mul,avg] at l
    have ux := sum_le_sum (s:=Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (min_le_left (x i) u) (pn i)
    have uu := sum_le_sum (s:=Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (min_le_right (x i) u) (pn i)
    rw [avg] at ux; rw [←sum_mul,tot,one_mul] at uu; have up := le_min ux uu
    exact ⟨by dsimp only [low,profit]; calc
        _ = s*(m*(u/H))-c*u := by ring
        _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_left l hs) _,
      by dsimp only [high,profit]; linarith only [mul_le_mul_of_nonneg_left up hs]⟩
  · intro a ha; let r := m/H; have rp : r∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg hm.1 hp.le,
      (div_le_one hp).mpr hm.2⟩
    refine ⟨![(1-a)*(1-r),a,(1-a)*r],![0,m,H],?_,?_,?_,?_⟩
    · intro i; fin_cases i <;>
        simp [hm,hp.le,ha.1,mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr rp.2),
        mul_nonneg (sub_nonneg.mpr ha.2) rp.1,Set.mem_Icc]
    · simp [Fin.sum_univ_succ]; ring
    · simp [Fin.sum_univ_succ,r]; field_simp; ring
    · intro u hu
      simp [profit,Fin.sum_univ_succ,min_eq_left hu.1,min_eq_right hu.2,low,high,r]; ring
  · intro u hu; let z := s*m/H-c
    change (∀ v∈Set.Icc (0:ℝ) H,z*v≤z*u) ↔ _
    constructor
    · intro best; constructor
      · intro pos; have last := best H ⟨hp.le,le_rfl⟩
        exact le_antisymm hu.2 ((mul_le_mul_iff_right₀ (sub_pos.mpr pos)).mp last)
      · intro neg; by_contra ne
        have bad := mul_neg_of_neg_of_pos (show z<0 from sub_neg.mpr neg)
          (lt_of_le_of_ne hu.1 (Ne.symm ne))
        have good := best 0 ⟨le_rfl,hp.le⟩; linarith only [bad,good]
    · rintro ⟨top,bot⟩ v hv; rcases lt_trichotomy (s*m/H) c with neg|eq|pos
      · rw [bot neg]; exact mul_le_mul_of_nonpos_left hv.1 (sub_neg.mpr neg).le
      · dsimp only [z]; simp [eq]
      · rw [top pos]; exact mul_le_mul_of_nonneg_left hv.2 (sub_pos.mpr pos).le

end InformationTheory
