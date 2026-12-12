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
open Finset

/-- **Even spacing is optimal for replication across persistent erasures.** In a stationary
time-homogeneous two-state Markov erasure chain let $p$, $0<p<1$, be the erasure probability and
$r\in(0,1)$ the persistence eigenvalue. At lag $d$ the probability of erasure given an initial
erasure is $p+(1-p)r^d$. For transmissions at a given collection of integer gaps the all-erased
probability is $p$ times their transition-probability product. At fixed gap count and total span,
any schedule using only two consecutive gap lengths minimizes that probability. Equality is
possible only for gaps of those same two lengths, in any order.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.12, p. 464 (a communication channel with Markov noise).
Proved here: the optimal integer replication spacing and the exact ties.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem interleaved_erasure_replicas (p r : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (hr : r ∈ Set.Ioo 0 1) :
    let w := fun d : ℕ => p+(1-p)*r^d
    (w 0=1 ∧ ∀ d,w (d+1)=p*(1-r)+r*w d) ∧
      ∀ (m k : ℕ) (a b : Fin m → ℕ),(∀ i,a i=k ∨ a i=k+1) → (∑ i,a i)=(∑ i,b i) →
        p*(∏ i,w (a i))≤p*(∏ i,w (b i)) ∧
          (p*(∏ i,w (a i))=p*(∏ i,w (b i)) ↔ ∀ i,b i=k ∨ b i=k+1) := by
  classical
  intro w
  have wp n : 0<w n := add_pos hp.1 (mul_pos (sub_pos.mpr hp.2) (pow_pos hr.1 _))
  have logconv n : w (n+1)^2<w n*w (n+2) := by
    have pos := mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2))
      (mul_pos (pow_pos hr.1 n) (sq_pos_of_pos (sub_pos.mpr hr.2)))
    dsimp only [w]; rw [pow_succ r (n+1),pow_succ r n]; linarith only [pos]
  let ratio := fun n => w (n+1)/w n
  have inc : StrictMono ratio := strictMono_nat_of_lt_succ fun n =>
    (div_lt_div_iff₀ (wp n) (wp (n+1))).mpr (by nlinarith only [logconv n])
  refine ⟨⟨by simp [w],fun d => by dsimp only [w]; rw [pow_succ]; ring⟩,?_⟩
  intro m k a b bal span
  let t := ratio k; have tp : 0<t := div_pos (wp _) (wp _)
  let g := fun n => w n/t^n
  have gp n : 0<g n := div_pos (wp _) (pow_pos tp _)
  have step n : g (n+1)-g n=w n*(ratio n-t)/t^(n+1) := by
    dsimp only [g,ratio]; rw [pow_succ]; field_simp [tp.ne',(wp n).ne']
  have tie : g (k+1)=g k := sub_eq_zero.mp (by rw [step,show ratio k=t from rfl,sub_self]; ring)
  have left n (h : n<k) : g k<g n := by
    have down (j : ℕ) (jk : j<k) : g (j+1)<g j := by
      rw [←sub_neg,step]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (wp j)
        (sub_neg.mpr (inc jk))) (pow_pos tp _)
    have chain (j : ℕ) (a : j≤k) (b : n<j) : g j<g n := by
      induction j with
      | zero => omega
      | succ j ih => rcases (Nat.lt_succ_iff.mp b).eq_or_lt with eq|lt
                     · subst n; exact down _ (by omega)
                     · exact (down j (by omega)).trans (ih (by omega) lt)
    exact chain k le_rfl h
  have right n (h : k+1<n) : g k<g n := by
    have up j (jk : k<j) : g j<g (j+1) := by
      rw [←sub_pos,step]; exact div_pos (mul_pos (wp j) (sub_pos.mpr (inc jk))) (pow_pos tp _)
    induction n with
    | zero => omega
    | succ n ih => rcases (Nat.lt_succ_iff.mp h).eq_or_lt with e|e
                   · rw [←e]; exact tie.ge.trans_lt (up (k+1) (by omega))
                   · exact (ih e).trans (up _ (by omega))
  have best n : g k≤g n ∧ (g k=g n ↔ n=k ∨ n=k+1) := by
    by_cases e : n=k ∨ n=k+1
    · rcases e with rfl|rfl <;> simp [tie]
    · have z : g k<g n := by
        rcases lt_or_ge n k with lt|ge
        · exact left n lt
        · exact right n (by omega)
      exact ⟨z.le,iff_of_false z.ne e⟩
  have ag i : g (a i)=g k := ((best _).2.mpr (bal i)).symm
  have conv (f : Fin m → ℕ) : (∏ i,w (f i))=(∏ i,g (f i))*t^(∑ i,f i) := by
    dsimp only [g]; rw [prod_div_distrib,prod_pow_eq_pow_sum]; field_simp [tp.ne']
  rw [conv a,conv b,span]; simp_rw [ag]; have nn i := (best (b i)).1
  have prod := prod_le_prod₀ (s:=univ) (fun i _ => (gp k).le) (fun i _ => nn i)
  refine ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right prod (pow_pos tp _).le) hp.1.le,?_⟩
  rw [mul_right_inj' hp.1.ne',mul_left_inj' (pow_pos tp _).ne']
  constructor
  · intro eq i; by_contra ne; have lt := lt_of_le_of_ne (nn i) (fun e => ne ((best _).2.mp e))
    have strict := prod_lt_prod₀ (s:=univ) (fun j _ => gp k) (fun j _ => nn j) ⟨i,mem_univ _,lt⟩
    exact strict.ne eq
  · intro all; exact prod_congr rfl fun i _ => (best _).2.mpr (all i)

end InformationTheory
