/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def repairLoss (q r : ℝ) (m k : ℕ) :=
  let u := q^(m-k)
  u^2 + 2*u*(1-u)*r^k

private noncomputable def repairSlope (q r : ℝ) (m k : ℕ) :=
  (1-q^2)/r^k + 2*(q^2-r) - 2*q*(q-r)/q^(m-k)

private theorem repair_step {q r : ℝ} (hq : 0 < q) (hr : 0 < r) {m k : ℕ} (hk : k < m) :
    q^2*(repairLoss q r m (k+1)-repairLoss q r m k) =
      (q^(m-k))^2*r^k*repairSlope q r m k := by
  have h : m-k = (m-(k+1))+1 := by omega
  unfold repairLoss repairSlope; rw [h]; simp only [pow_succ]
  field_simp; ring

private theorem ordered_sum_steps (f : ℕ → ℝ) {i j : ℕ} (h : i ≤ j)
    (adj : ∀ k, i ≤ k → k < j → f k ≤ f (k + 1)) : f i ≤ f j := by
  induction j with
  | zero =>
    have hi : i=0 := by omega
    subst i; rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with e | lt
    · rw [e]
    · exact (ih (by omega) (fun k hk hj => adj k hk (by omega))).trans
        (adj j (by omega) (by omega))

/-- **When parity first earns a slot in a paired-raw transmission budget.**
Let $0<r<q<1$ and $m=n+1$, and for $k\le m$ put $u=q^{m-k}$ and $F(k)=u^2+2u(1-u)r^k$. Local
comparisons with the feasible adjacent values characterize every minimizer of $F$ on
$\{0,\dots,m\}$. In particular $0$ is a minimizer exactly when $q^{m-1}(1-2r+q^2)\ge2(q-r)$. At
equality the minimizers are exactly $0$ and $1$; at strict inequality $0$ is the unique
minimizer. Read probabilistically, each of $m$ slots sends either both raw bits once or their
XOR once, erasures are independent with probability $q$ on each raw bit and $r$ on parity, and
$F(k)$ is meant as the probability that the two bits cannot both be recovered with $k$ parity
slots; this reading is not formalized here.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Figure 19.1, p. 380, for binary transmission with an explicit erasure output.
Proved here: the global minimization test and the exact entry boundary for $F$.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem paired_raw_parity_entry_budget {q r : ℝ} (hr : 0 < r) (rq : r < q)
    (hq : q < 1) (n : ℕ) :
    let m := n+1
    let F := fun k : ℕ => (q^(m-k))^2 + 2*q^(m-k)*(1-q^(m-k))*r^k
    let best := fun k => k≤m ∧ ∀ j≤m, F k≤F j
    (∀ k≤m, best k ↔ (∀ i, i+1=k → F k≤F i) ∧ (k<m → F k≤F (k+1))) ∧
      (best 0 ↔ 2*(q-r) ≤ q^n*(1-2*r+q^2)) ∧
      (2*(q-r) = q^n*(1-2*r+q^2) → ∀ k, best k ↔ k=0 ∨ k=1) ∧
      (2*(q-r) < q^n*(1-2*r+q^2) → ∀ k, best k ↔ k=0) := by
  let m := n+1; let f := repairLoss q r m; let g := repairSlope q r m
  let win := fun k => k≤m ∧ ∀ j≤m, f k≤f j
  change (∀ k≤m, win k ↔ _) ∧ (win 0 ↔ _) ∧ (_ → ∀ k, win k ↔ _) ∧ (_ → ∀ k, win k ↔ _)
  have qp := hr.trans rq; have ru := rq.trans hq
  have up {i j : ℕ} (ij : i<j) (jm : j≤m) : g i<g j := by
    have x := one_div_lt_one_div_of_lt (pow_pos hr j) (pow_lt_pow_right_of_lt_one₀ hr ru ij)
    have y := one_div_le_one_div_of_le (pow_pos qp (m-i))
      (pow_le_pow_of_le_one qp.le hq.le (show m-j≤m-i by omega))
    have k1 : 0<1-q^2 := by nlinarith [mul_pos (sub_pos.mpr hq) (by linarith : 0<1+q)]
    have k2 : 0<2*q*(q-r) := by positivity
    dsimp [g,repairSlope]; rw [div_eq_mul_one_div (1-q^2),div_eq_mul_one_div (1-q^2),
      div_eq_mul_one_div (2*q*(q-r)),div_eq_mul_one_div (2*q*(q-r))]
    linarith [mul_lt_mul_of_pos_left x k1,mul_le_mul_of_nonneg_left y k2.le]
  have mag {k : ℕ} (h : k<m) : f (k+1)-f k = ((q^(m-k))^2*r^k/q^2)*g k := by
    have e := repair_step qp hr h; dsimp only [f,g]
    field_simp [qp.ne']; linear_combination e
  have sg {k : ℕ} (hk : k<m) : (f k≤f (k+1) ↔ 0≤g k) ∧ (f (k+1)≤f k ↔ g k≤0) := by
    have p : 0<(q^(m-k))^2*r^k/q^2 := by positivity
    constructor
    · rw [← sub_nonneg,mag hk,mul_nonneg_iff_of_pos_left p]
    · rw [← sub_nonpos,mag hk]
      exact ⟨fun h => nonpos_of_mul_nonpos_right h p, mul_nonpos_of_nonneg_of_nonpos p.le⟩
  have localBest (k : ℕ) (km : k≤m) : win k ↔
      (∀ i, i+1=k → f k≤f i) ∧ (k<m → f k≤f (k+1)) := by
    constructor
    · rintro ⟨_,w⟩; exact ⟨fun i hi => w i (by omega),fun hi => w _ (by omega)⟩
    · rintro ⟨left,right⟩; refine ⟨km,fun j jm => ?_⟩
      rcases le_or_gt k j with h | h
      · apply ordered_sum_steps f h; intro i ki ij; apply (sg (show i<m by omega)).1.mpr
        exact ((sg (show k<m by omega)).1.mp (right (by omega))).trans
          (ki.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun l => (up l (by omega)).le))
      · have pos : 0<k := by omega
        have neg := (sg (show k-1<m by omega)).2.mp (by
          rw [Nat.sub_add_cancel pos]; exact left (k-1) (by omega))
        have step (i : ℕ) (_hi : j ≤ i) (hi : i<k) : -f i≤-f (i+1) := by
          apply neg_le_neg; apply (sg (show i<m by omega)).2.mpr
          by_cases eq : i=k-1
          · rwa [eq]
          · exact (up (show i<k-1 by omega) (by omega)).le.trans neg
        exact neg_le_neg_iff.mp (ordered_sum_steps (fun i => -f i) h.le step)
  have mp : 0<m := Nat.succ_pos n
  have entry : g 0 * q^(n+1) = q*(q^n*(1-2*r+q^2)-2*(q-r)) := by
    dsimp [g,repairSlope,m]; simp only [pow_zero,div_one]; field_simp; ring
  have wp : win 0 ↔ 0≤g 0 := by
    rw [localBest 0 mp.le]; simp [mp,(sg mp).1]
  have loss (k : ℕ) (hk : 0<k) (km : k≤m) (bad : 0<g (k-1)) : ¬win k := by
    intro w
    have d := (sg (show k-1<m by omega)).2.mp (by
      rw [Nat.sub_add_cancel hk]; exact w.2 (k-1) (by omega))
    linarith
  have sign : 0≤g 0 ↔ 2*(q-r)≤q^n*(1-2*r+q^2) := by
    rw [← mul_nonneg_iff_of_pos_right (pow_pos qp (n+1)),entry,mul_nonneg_iff_of_pos_left qp]
    exact sub_nonneg
  refine ⟨localBest,wp.trans sign,?_,?_⟩
  · intro tie k
    have z : g 0=0 := by
      rw [tie,sub_self,mul_zero] at entry
      exact (mul_eq_zero.mp entry).resolve_right (pow_ne_zero _ qp.ne')
    constructor
    · intro w; by_contra! bad
      exact loss k (by omega) w.1 (z ▸ up (show 0<k-1 by omega) (by omega)) w
    · rintro (rfl | rfl)
      · exact wp.mpr z.ge
      · apply (localBest 1 (by omega)).2; constructor
        · intro i hi; obtain rfl : i=0 := by omega
          exact (sg mp).2.mpr z.le
        · intro hi; exact (sg hi).1.mpr ((up (show 0<1 by decide) hi.le).le.trans' z.ge)
  · intro strict k
    have z : 0<g 0 := by
      apply (mul_pos_iff_of_pos_right (pow_pos qp (n+1))).mp
      rw [entry]; exact mul_pos qp (sub_pos.mpr strict)
    constructor
    · intro w; by_contra bad; apply loss k (by omega) w.1 _ w
      by_cases e : k-1=0
      · rwa [e]
      · exact z.trans (up (by omega) (by omega))
    · rintro rfl; exact wp.mpr z.le

end InformationTheory
