/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Runner-up probabilities of successive distinct lookups

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan discusses lookup of stored keys. This model compares the second selected key
after tilting the first-pass weight of one distinguished address.
-/

@[expose] public section
namespace MathlibExt.Probability.SecondDrawTiltRankCrossings
open Finset

/-- **Runner-up tickets for successive draws with the first key removed.**
Ordinary weights sum to one, and a distinguished key has additional weight
$t$. Remove the first sampled key before making the second proportional draw.
Multiply second-position probabilities by the common first normalizer $1+t$.
The first component is the distinguished ticket; the second is the ticket
for ordinary key $j$. A first draw of the distinguished key leaves just the
ordinary unit mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan motivates retrieving a key by randomized lookup. Here two distinct probes
are sampled successively and only the second position is compared. -/
noncomputable def tickets {I : Type*} [Fintype I] (r : I → ℝ) (j : I) (t : ℝ) :=
  let S := ∑ i,r i/(1+t-r i)
  (t*S,r j*(t+S-r j/(1+t-r j)))

/-- **A rising first-pass leader falls past every ordinary name in second position.**
The finite roster of ordinary keys has positive weights totaling one. Name
one with largest weight and assume this maximum is at most one third. Each
ordinary name has a unique crossover strictly above that largest weight.
Above the initial endpoint the distinguished runner-up ticket is greater
exactly below the crossover, and tied exactly there. Larger ordinary weights
cross strictly earlier; equal weights cross together. The distinguished key
is the first-pass leader throughout this strict comparison range.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan considers lookup algorithms. Successive weight-proportional nominations
introduce a rank change in the second ticket which does not occur in the first. -/
theorem crossings {I : Type*} [Fintype I] (r : I → ℝ) (o : I) (pos : ∀ i, 0 < r i)
    (total : (∑ i, r i) = 1) (largest : ∀ i, r i ≤ r o) (cap : r o ≤ 1 / 3) :
    ∃ k : I → ℝ,(∀ i,r o<k i) ∧
      (∀ i j,k i<k j ↔ r j<r i) ∧ ∀ j t,r o<t →
        (((tickets r j t).1>(tickets r j t).2 ↔ t<k j) ∧
         ((tickets r j t).1=(tickets r j t).2 ↔ t=k j)) := by
  classical
  let D := fun t i ↦ 1+t-r i; let S := fun t ↦ ∑ i,r i/D t i
  let H := fun j t ↦ D t j*S t-(1+t)*r j
  have bound {t : ℝ} (ok : r o≤t) i : 1≤D t i := by dsimp [D]; linarith only [largest i,ok]
  have pd {t : ℝ} (ok : r o≤t) i : 0<D t i := zero_lt_one.trans_le (bound ok i)
  have ps {t : ℝ} (ok : r o≤t) : 0<S t := sum_pos' (fun i _ ↦ (div_pos (pos i) (pd ok i)).le)
      ⟨o,mem_univ _,div_pos (pos o) (pd ok o)⟩
  let K := fun j i t ↦ D t j*(r i/D t i)
  have sumK j t : (∑ i,K j i t)=D t j*S t := by dsimp [K,S]; rw [mul_sum]
  have decr (j : I) (u v : ℝ) (start : r o≤u) (inc : u<v) : H j v<H j u := by
    have term i : K j i v-K j i u<(v-u)*r j*r i := by
      have l := pd start i; have h := pd (start.trans inc.le) i
      have id : (K j i v-K j i u)*(D u i*D v i)=(v-u)*r i*(r j-r i) := by
        dsimp only [K]; field_simp [l.ne',h.ne']; dsimp [D]; ring
      have lo : 1≤D u i*D v i := one_le_mul_of_one_le_of_one_le (bound start i) (bound
          (start.trans inc.le) i)
      apply (mul_lt_mul_iff_left₀ (mul_pos l h)).mp; rw [id]
      have p := mul_pos (sub_pos.mpr inc) (pos i)
      nlinarith only [mul_le_mul_of_nonneg_left lo (mul_pos p (pos j)).le,mul_pos p (pos i)]
    have w := sum_lt_sum (s:=(univ:Finset I)) (fun i _ ↦ (term i).le) ⟨o,mem_univ _,term o⟩
    rw [sum_sub_distrib,sumK,sumK,←mul_sum,total,mul_one] at w; dsimp [H]; linarith only [w]
  have start j : 0<H j (r o) := by
    have term i : (3/4)*r i≤K j i (r o) := by
      have p := pd (le_refl (r o)) i; dsimp only [K]; rw [←mul_div_assoc]; apply (le_div_iff₀ p).mpr
      have l := bound (le_refl (r o)) j
      have h : D (r o) i≤4/3 := by
        dsimp [D]
        linarith only [cap,pos i]
      nlinarith only [mul_le_mul_of_nonneg_right l (pos i).le,mul_le_mul_of_nonneg_right h (pos
          i).le]
    have v := sum_le_sum (s:=(univ:Finset I)) (fun i _ ↦ term i)
    rw [←mul_sum,total,mul_one,sumK] at v
    dsimp [H]
    nlinarith only [v,mul_le_mul (show 1+r o≤4/3 by linarith only [cap]) ((largest j).trans
        cap) (pos j).le (by norm_num : (0:ℝ)≤4/3)]
  have root j : ∃ k,r o<k ∧ H j k=0 := by
    let T := 1+2/r j
    have hi : r o≤T := by
      dsimp [T]
      have p := div_pos (by norm_num : (0:ℝ)<2) (pos j)
      linarith only [cap,p]
    have term i : K j i T≤2*r i := by
      have p := pd hi i; dsimp only [K]; rw [←mul_div_assoc]; apply (div_le_iff₀ p).mpr
      have d : D T j≤2*D T i := by dsimp [D]; linarith only [hi,cap,largest i,pos j,pos o]
      nlinarith only [mul_le_mul_of_nonneg_right d (pos i).le]
    have z := sum_le_sum (s:=(univ:Finset I)) (fun i _ ↦ term i)
    rw [sumK,←mul_sum,total,mul_one] at z
    have hT : H j T≤0 := by
      dsimp [H,T]
      have e := div_mul_cancel₀ (2:ℝ) (pos j).ne'
      dsimp only [T] at z
      nlinarith only [z,e,pos j]
    have ct : ContinuousOn (H j) (Set.Icc (r o) T) := by
      intro t ht; apply ContinuousAt.continuousWithinAt; unfold H S D
      fun_prop (disch := exact (pd ht.1 _).ne')
    obtain ⟨k,h,e⟩ := intermediate_value_Icc' hi ct (show (0:ℝ)∈Set.Icc (H j T) (H j (r o))
        from ⟨hT,(start j).le⟩)
    exact ⟨k,lt_of_le_of_ne h.1 (fun eq ↦ (start j).ne' (eq ▸ e)),e⟩
  choose k hk zero using root
  have sign j t (gt : r o<t) : (0<H j t ↔ t<k j) ∧ (H j t=0 ↔ t=k j) := by
    rcases lt_trichotomy t (k j) with l|l|l
    · have h := decr j _ _ gt.le l; rw [zero] at h; exact ⟨iff_of_true h l,iff_of_false h.ne' l.ne⟩
    · subst t; simp [zero]
    · have h := decr j _ _ (hk j).le l
      rw [zero] at h
      exact ⟨iff_of_false h.not_gt l.not_gt,iff_of_false h.ne l.ne'⟩
  refine ⟨k,hk,?_,?_⟩
  · intro i j; rw [←(sign j _ (hk i)).1]; have p := ps (hk i).le
    have d : H j (k i)-H i (k i)=(r i-r j)*(S (k i)+(1+k i)) := by dsimp [H,D]; ring
    rw [zero,sub_zero] at d
    rw [d,mul_pos_iff_of_pos_right (by linarith only [p,hk i,pos o]),sub_pos]
  · intro j t gt; have d := pd gt.le j; have p : 0<t-r j := sub_pos.mpr ((largest j).trans_lt gt)
    have id : ((tickets r j t).1-(tickets r j t).2)*D t j=(t-r j)*H j t := by
      change (t*S t-r j*(t+S t-r j/D t j))*D t j=_
      dsimp only [H]
      field_simp [d.ne']
      dsimp [D]
      ring
    have s := sign j t gt; constructor
    · rw [←s.1]; change (tickets r j t).2<(tickets r j t).1 ↔ _
      rw [←sub_pos (a:=(tickets r j t).1) (b:=(tickets r j t).2)]; constructor <;> intro h
      · exact pos_of_mul_pos_right (id ▸ mul_pos h d) p.le
      · exact pos_of_mul_pos_left (id.symm ▸ mul_pos p h) d.le
    · rw [←s.2,←sub_eq_zero]; constructor <;> intro h
      · rw [h,zero_mul] at id; exact (mul_eq_zero.mp id.symm).resolve_left p.ne'
      · rw [h,mul_zero] at id; exact (mul_eq_zero.mp id).resolve_right d.ne'

end MathlibExt.Probability.SecondDrawTiltRankCrossings
