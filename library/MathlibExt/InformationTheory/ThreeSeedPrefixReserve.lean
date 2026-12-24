/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Incomplete seed triples are best reserved for the balanced prefix code.**
One letter has probability $a$; among the three others the probabilities are $b,c,c$, with the
position of $b$ unknown. Assume $a>b>c>0$, $a+b+2c=1$, $a>2/5$ and $a<b+c$. A uniformly
shared finite seed selects either the balanced two-bit code or a prefix tree with the anchor at
depth one and one chosen satellite at depth two; its other two leaves have depth three. Minimize
worst expected length over the three possible heavy satellites. With $K>0$ equally likely seeds,
each satellite must be given the short satellite leaf exactly $\lfloor K/3\rfloor$ times; all
remaining seeds must use the balanced tree. The worst total over seeds is
$2K-(5a-2)\lfloor K/3\rfloor$. Moving the anchor to a deeper leaf of a comb cannot help:
swapping it back to the shallowest occupied leaf strictly lowers length for every heavy choice.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §10.3, pp. 206–208, for binary prefix codes and mean word length.
Proved here: the uniform-seed reserve and all minimax multiplicities under a hidden heavy letter.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_seed_prefix_reserve {a b c : ℝ} (ha : b < a) (hb : c < b) (hc : 0 < c)
    (h : a + b + 2 * c = 1) (mix : 2 / 5 < a) (det : a < b + c) (N : ℕ) :
    let K := N+1; let q := K/3
    let cost := fun (d u v w : ℕ) =>
      let total := fun (i j k : ℕ) => 2*(d:ℝ)+i*(a+2*b+6*c)+(j+k:ℝ)*(a+3*b+5*c)
      max (total u v w) (max (total v u w) (total w u v))
    (∀ p∈({b,c} : Set ℝ), ∀ s l : ℕ, s<l → a*s+p*l < a*l+p*s) ∧
      (K%3+q+q+q=K ∧ cost (K%3) q q q=2*K-(5*a-2)*q) ∧
      ∀ d u v w, d+u+v+w=K → 2*K-(5*a-2)*q≤cost d u v w ∧
        (cost d u v w=2*K-(5*a-2)*q ↔ d=K%3 ∧ u=q ∧ v=q ∧ w=q) := by
  let K := N+1; let q := K/3
  let D := b+c-a; let H := b-c; let G := 5*a-2
  have dp : 0<D := sub_pos.mpr det
  have gp : 0<G := by dsimp [G]; linarith
  have hp : 0<H := sub_pos.mpr hb
  have A : a+2*b+6*c=2+D-H := by dsimp [D,H]; linarith
  have B : a+3*b+5*c=2+D := by dsimp [D]; linarith
  have group : 3*D-H= -G := by dsimp [D,H,G]; linarith
  let total := fun (d i j k : ℕ) => 2*(d:ℝ)+i*(a+2*b+6*c)+(j+k:ℝ)*(a+3*b+5*c)
  let cost := fun d u v w => max (total d u v w) (max (total d v u w) (total d w u v))
  have audit (d u v w : ℕ) (hk : d+u+v+w=K) :
      2*K-G*q≤cost d u v w ∧ (cost d u v w=2*K-G*q ↔ d=K%3 ∧ u=q ∧ v=q ∧ w=q) := by
    let m := min u (min v w)
    have mu : m≤u := min_le_left _ _
    have mv : m≤v := (min_le_right _ _).trans (min_le_left _ _)
    have mw : m≤w := (min_le_right _ _).trans (min_le_right _ _)
    have mq : m≤q := by dsimp [q]; omega
    let T : ℝ := (u:ℝ)+v+w
    have eq (i j k : ℕ) (sum : i+j+k=u+v+w) : total d i j k = 2*K+D*T-H*i := by
      dsimp [total,T]; rw [A,B]; have hsum : (i:ℝ)+j+k=(u:ℝ)+v+w := by exact_mod_cast sum
      have kd : (d:ℝ)+u+v+w=K := by exact_mod_cast hk
      linear_combination 2*kd+(2+D)*hsum
    have bound (i j k : ℕ) (sum : i+j+k=u+v+w) (mi : m≤ i) : total d i j k ≤ 2*K+D*T-H*m := by
      rw [eq i j k sum]; have r : (m:ℝ)≤ i := by exact_mod_cast mi
      linarith only [mul_le_mul_of_nonneg_left r hp.le]
    have maximum : cost d u v w=2*K+D*T-H*m := by
      apply le_antisymm (max_le (bound _ _ _ rfl mu) (max_le (bound _ _ _ (by omega) mv)
        (bound _ _ _ (by omega) mw)))
      rcases le_total u (min v w) with h | h
      · have em : m=u := min_eq_left h; rw [em,← eq u v w rfl]; exact le_max_left _ _
      · have em : m=min v w := min_eq_right h
        rcases le_total v w with hh|hh
        · rw [em,min_eq_left hh,← eq v u w (by omega)]
          exact (le_max_left _ _).trans (le_max_right _ _)
        · rw [em,min_eq_right hh,← eq w u v (by omega)]
          exact (le_max_right _ _).trans (le_max_right _ _)
    have mm : 3*(m:ℝ)≤T := by dsimp [T]; exact_mod_cast (show 3*m≤u+v+w by omega)
    have mqr : (m:ℝ)≤q := by exact_mod_cast mq
    have diff : cost d u v w-(2*K-G*q)=D*(T-3*m)+G*((q:ℝ)-m) := by
      rw [maximum]; linear_combination (m:ℝ)*group
    have z1 := mul_nonneg dp.le (sub_nonneg.mpr mm)
    have z2 := mul_nonneg gp.le (sub_nonneg.mpr mqr)
    refine ⟨by linarith only [diff,z1,z2],?_⟩; constructor
    · intro he
      have e1 : D*(T-3*m)=0 := by linarith only [diff,he,z1,z2]
      have e2 : G*((q:ℝ)-m)=0 := by linarith only [diff,he,z1,z2]
      have x : u+v+w=3*m := by
        dsimp [T] at e1
        exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left dp.ne')
      have y : q=m := by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left gp.ne')
      dsimp [q] at *; exact ⟨by omega,by omega,by omega,by omega⟩
    · rintro ⟨_,rfl,rfl,rfl⟩; dsimp [m,T] at diff; simp only [min_self] at diff
      linarith only [diff]
  dsimp only
  refine ⟨?_,⟨by omega,?_⟩,audit⟩
  · intro p hp s l sl
    have pd : p<a := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
      rcases hp with rfl|rfl
      · exact ha
      · exact hb.trans ha
    have e : (s:ℝ)<l := by exact_mod_cast sl
    nlinarith only [mul_pos (sub_pos.mpr pd) (sub_pos.mpr e)]
  · exact (audit (K%3) q q q (by dsimp [q]; omega)).2.mpr ⟨rfl,rfl,rfl,rfl⟩

end InformationTheory
