/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Possible misses in deadline-conditioned renewal histograms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan discusses hitting events along sampled walks. The support
criterion with an unobserved recording rate is local.
-/

@[expose] public section

namespace MathlibExt.Probability.DeadlineNormalizedRenewalSupport
open Finset Filter
open scoped Topology

/-- **Fit to a recorded gap histogram with its pass rate omitted.**
`fits M h p` holds when $0<p\le1$ and there are a row $g$, nonnegative below $M$ with
$\sum_{i<M}g_i=1$, and a factor $a>0$ such that $h_k=a\,g_k+(1-p)\sum_{i<k}g_i\,h_{k-1-i}$ for
every $k<M$. Outside the finite range the row $g$ is not used.

Read probabilistically, index $k$ stands for a gap of $k+1$ ticks, primitive gaps follow the
probability row $g$, each renewal is independently retained with probability $p$, and $h$ is
the histogram conditioned on a recorded gap of at most $M$ ticks. The equation then sums
over the length of a missed first gap, and $a$ is $p$ divided by the probability of
reporting by the deadline. The definition states the equation, not this model.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan considers hitting events along walks. This conditioned renewal
sampling model is defined here. -/
def fits (M : ℕ) (h : ℕ → ℝ) (p : ℝ) : Prop := 0<p ∧ p≤1 ∧ ∃ g : ℕ → ℝ, ∃ a>0,
    (∀ k<M,0≤g k) ∧ (∑ i : Fin M,g i)=1 ∧ ∀ k<M,
      h k=a*g k+(1-p)*∑ i : Fin k,g i*h (k-1-i.val)

private noncomputable def peel (h : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  h k-t*∑ i : Fin k,peel h t i.val*h (k-1-i.val)
termination_by k
decreasing_by exact i.isLt

/-- **A deadline-conditioned histogram can conceal misses exactly on an additively closed support.**
Let $h$ be nonnegative below $M$, with total mass one there. Some $p<1$ satisfies
`fits M h p` exactly when the support of $h$ is additively closed in gap lengths: if $h_i>0$,
$h_j>0$ and $i+j+1<M$, then $h_{i+j+1}>0$ (the gap lengths $i+1$ and $j+1$ add up to
$i+j+2$). In that case `fits M h p` holds for every $p$ in an open interval immediately below
one, with possibly different rows $g$. No assumption is made that the first or the last bin
is positive.

Read probabilistically, $h$ is a recorded gap histogram through deadline $M$ with no pass
rate, and the theorem says when some retention probability strictly below one is consistent
with it. The theorem proves the statement about `fits`, not this model.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§4.2, Theorem 4.17, p. 93. Vadhan studies the avoidance of a set along a walk. The support
obstruction and the interval of possible recording rates under censoring are proved here. -/
theorem criterion (M : ℕ) (h : ℕ → ℝ) (non : ∀ i < M, 0 ≤ h i)
    (mass : (∑ i : Fin M, h i) = 1) :
    let closed := ∀ i j, i+j+1<M → 0<h i → 0<h j → 0<h (i+j+1)
    ((∃ p<1,fits M h p) ↔ closed) ∧
      (closed → ∃ p₀∈Set.Ioo (0:ℝ) 1, ∀ p∈Set.Ioo p₀ 1,fits M h p) := by
  classical
  intro closed
  have necessity (p) (lt : p<1) (fit : fits M h p) : closed := by
    obtain ⟨_,_,g,a,ap,gn,_,eq⟩ := fit
    have jump (i j) (bd : i+j+1<M) (gi : 0<g i) (hj : 0<h j) : 0<h (i+j+1) := by
      let k := i+j+1; let t : Fin k := ⟨i,by dsimp [k]; omega⟩
      have nb (b : Fin k) : 0≤g b*h (k-1-b.val) := by
        apply mul_nonneg (gn _ (b.isLt.trans bd)); apply non; omega
      have z := single_le_sum (s := univ) (fun b _ ↦ nb b) (mem_univ t)
      have id : k-1-t.val=j := by dsimp [k,t]; omega
      rw [id] at z; have pos := (mul_pos gi hj).trans_le z
      rw [eq _ bd]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ap.le (gn _ bd)) (mul_pos (sub_pos.mpr lt) pos)
    intro i; induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro j bd hi hj; by_cases pos : 0<g i
      · exact jump i j bd pos hj
      · have zero : g i=0 := le_antisymm (le_of_not_gt pos) (gn i (by omega))
        rw [eq i (by omega),zero,mul_zero,zero_add] at hi
        have positive : 0<∑ s : Fin i,g s*h (i-1-s.val) := (mul_pos_iff_of_pos_left
            (sub_pos.mpr lt)).1 hi
        obtain ⟨s,hs⟩ : ∃ s : Fin i,0<g s*h (i-1-s.val) := by
          by_contra! no; exact positive.not_ge (sum_nonpos (fun s _ ↦ no s))
        have gp : 0<g s := by
          by_contra! v
          have small : s.val < M := by have lt := s.isLt; omega
          have e := le_antisymm v (gn _ small)
          simp [e] at hs
        have pp := (mul_pos_iff_of_pos_left gp).1 hs
        have sb := s.isLt; have tiny := ih (i-1-s.val) (by omega) j (by omega) pp hj
        have same : s.val+(i-1-s.val+j+1)+1=i+j+1 := by omega
        exact same ▸ jump s.val _ (by omega) gp tiny
  have family (cl : closed) : ∃ p₀∈Set.Ioo (0:ℝ) 1, ∀ p∈Set.Ioo p₀ 1,fits M h p := by
    let K := peel h; let U := fun t ↦ ∑ i : Fin M,K t i
    have cont (k) : Continuous (fun t ↦ K t k) := by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        change Continuous (fun t ↦ peel h t k); simp_rw [peel.eq_def h _ k]
        apply continuous_const.sub; apply continuous_id.mul; apply continuous_finsetSum
        intro i _; exact (ih _ i.isLt).mul continuous_const
    have uk : Continuous U := continuous_finsetSum _ (fun i _ ↦ cont i)
    have orig (k) : K 0 k=h k := by rw [show K 0 k=peel h 0 k from rfl,peel]; ring
    have u0 : U 0=1 := by simpa only [U,orig] using mass
    have absent (k) (hk : k<M) (z : h k=0) (t) : K t k=0 := by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        change peel h t k=0
        rw [peel,z]
        suffices e : (∑ i : Fin k,peel h t i.val*h (k-1-i.val))=0 by rw [e]; ring
        apply sum_eq_zero; intro i _; by_cases e : h i=0
        · rw [show peel h t i.val=0 from ih _ i.isLt (i.isLt.trans hk) e,zero_mul]
        · have pos := lt_of_le_of_ne (non _ (i.isLt.trans hk)) (Ne.symm e)
          have sub : h (k-1-i.val)=0 := by
            by_contra nz; have si := i.isLt; have sum : i.val+(k-1-i.val)+1=k := by omega
            have v := cl i.val _ (by omega : i.val+(k-1-i.val)+1<M) pos
              (lt_of_le_of_ne (non _ (by omega)) (Ne.symm nz)); rw [sum,z] at v; exact v.false
          rw [sub,mul_zero]
    have event : ∀ᶠ t : ℝ in 𝓝 0, 0<U t ∧ 0<1-t*U t ∧ ∀ i : Fin M,0≤K t i := by
      have posU : ∀ᶠ t : ℝ in 𝓝 0,0<U t := ContinuousAt.eventually_lt continuousAt_const
          uk.continuousAt (by rw [u0]; norm_num)
      have posP : ∀ᶠ t : ℝ in 𝓝 0,0<1-t*U t := ContinuousAt.eventually_lt continuousAt_const
        ((continuous_const.sub (continuous_id.mul uk)).continuousAt) (by simp)
      refine posU.and (posP.and (eventually_all.mpr (fun i ↦ ?_)))
      by_cases z : h i=0
      · exact Filter.Eventually.of_forall (fun t ↦ (absent i i.isLt z t).ge)
      · have e : 0<K 0 i := orig i ▸ lt_of_le_of_ne (non _ i.isLt) (Ne.symm z)
        exact ((ContinuousAt.eventually_lt continuousAt_const (cont i).continuousAt e)).mono
            (fun t ht ↦ ht.le)
    obtain ⟨eps,pe,good⟩ := Metric.eventually_nhds_iff.mp event
    let v := eps/2; have pv : 0<v := by dsimp [v]; linarith
    have nearby (t) (ht : t∈Set.Icc 0 v) : dist t 0<eps := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; dsimp [v] at ht; linarith [ht.2]
    have bound (t) (ht : t∈Set.Icc 0 v) := good (nearby t ht)
    let rate := fun t ↦ 1-t*U t
    have atV := bound v ⟨pv.le,le_rfl⟩
    refine ⟨rate v,⟨atV.2.1,sub_lt_self _ (mul_pos pv atV.1)⟩,?_⟩
    intro p hp; have contP : Continuous rate := continuous_const.sub (continuous_id.mul uk)
    obtain ⟨t,ht,eq⟩ := intermediate_value_Ioo' pv.le contP.continuousOn
      (show p∈Set.Ioo (rate v) (rate 0) by simpa [rate] using hp)
    have e := bound t ⟨ht.1.le,ht.2.le⟩
    refine ⟨lt_trans atV.2.1 hp.1,hp.2.le,fun k ↦ K t k/U t,U t,e.1,?_,?_,?_⟩
    · intro k hk; exact div_nonneg (e.2.2 ⟨k,hk⟩) e.1.le
    · rw [←sum_div]; exact div_self e.1.ne'
    · intro k hk
      have recurrence : K t k=h k-t*∑ i : Fin k,K t i*h (k-1-i.val) := by exact peel.eq_def ..
      have term (i : Fin k) : K t i/U t*h (k-1-i.val) = (K t i*h (k-1-i.val))/U t := by ring
      change h k=U t*(K t k/U t)+(1-p)*∑ i : Fin k,_
      simp_rw [term]
      rw [←sum_div,←eq]
      dsimp only [rate]
      field_simp [e.1.ne']
      linear_combination -(U t)*recurrence
  refine ⟨⟨fun ⟨p,lt,ok⟩ ↦ necessity p lt ok,fun cl ↦ ?_⟩,family⟩
  obtain ⟨p,hp,all⟩ := family cl; let q := (p+1)/2
  have hq : q∈Set.Ioo p 1 := ⟨by dsimp [q]; linarith [hp.2],by dsimp [q]; linarith [hp.2]⟩
  exact ⟨q,hq.2,all q hq⟩

end MathlibExt.Probability.DeadlineNormalizedRenewalSupport
