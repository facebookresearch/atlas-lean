/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Irrevocable stopping for independent draws from three prize levels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan considers independent
trials and numerical observations. This stopping policy, its switch horizon and the comparison
with full recall are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ThreePrizeStoppingSwitch

/-- **Attainable irrevocable stopping payoffs.** The draws are independent with the same law: each
offers zero, $c$ or one, $0<c<1$, with nonnegative probabilities $p,q,r$ summing to one. For each
observed level a policy can take the offer or continue with an independently chosen
remaining-horizon policy. No offers left pays zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan uses independent
repetitions. This finite choice experiment is defined here. -/
def attainable (p q r c : ℝ) : ℕ → Set ℝ
  | 0 => {0}
  | n+1 => {v | ∃ x ∈ insert 0 (attainable p q r c n),∃ y ∈ insert c (attainable p q r c n),
      ∃ z ∈ insert 1 (attainable p q r c n),v=p*x+q*y+r*z}

/-- **The optimal middle-prize decision switches at one horizon.** Suppose the draws are independent
with the same law on the three ordered prizes zero, $c$ and one, $0 < c < 1$, all with strictly
positive probabilities summing to one. The best irrevocable expected payoff initially follows a
geometric approach to the mean conditional on a positive offer. At its first crossing of the middle
prize, continuation becomes at least as good as taking that prize; thereafter the gap to one shrinks
by the no-top probability per extra draw. Knowing all the offers before choosing gives strictly
higher value from two draws onward. If the continuation value equals the middle prize, either action
is optimal.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan discusses independent
repetitions and samples. The horizon switch, its values and the strict full-recall comparison are
proved here. -/
theorem optimum (p q r c : ℝ) (pp : 0 < p) (pq : 0 < q) (pr : 0 < r) (pc : 0 < c)
    (cu : c < 1) (unit : p + q + r = 1) :
    let M := (q*c+r)/(1-p); let L := fun n : ℕ ↦ M*(1-p^n)
    let full := fun n : ℕ ↦ 1-(1-c)*(1-r)^n-c*p^n
    ∃ k : ℕ,c≤L k ∧ (∀ j < k,L j < c) ∧
      let V := fun n ↦ if n≤k then L n else 1-(1-L k)*(1-r)^(n-k)
      (∀ n,IsGreatest (attainable p q r c n) (V n)) ∧ ∀ n,2≤n → V n < full n := by
  classical
  intro M L full
  let step := fun v : ℝ ↦ p*v+q*max c v+r
  let W := fun n : ℕ ↦ Nat.rec (motive := fun _ ↦ ℝ) (0:ℝ) (fun _ v ↦ step v) n
  have at0 : W 0=0 := rfl
  have succ n : W (n+1)=p*W n+q*max c (W n)+r := rfl
  have box n : 0≤W n ∧ W n≤1 := by
    induction n with
    | zero => rw [at0]; norm_num
    | succ n ih =>
      rw [succ]; have mid : max c (W n)≤1 := max_le cu.le ih.2
      constructor
      · exact add_nonneg (add_nonneg (mul_nonneg pp.le ih.1)
          (mul_nonneg pq.le (pc.le.trans (le_max_left _ _)))) pr.le
      · linarith only [unit,mul_le_mul_of_nonneg_left ih.2 pp.le,
          mul_le_mul_of_nonneg_left mid pq.le]
  have best n : IsGreatest (attainable p q r c n) (W n) := by
    induction n with
    | zero => exact ⟨rfl,fun z h ↦ le_of_eq h⟩
    | succ n ih =>
      have choose (a : ℝ) : max a (W n)∈insert a (attainable p q r c n) := by
        rcases le_total a (W n) with l|l <;> simp [l,ih.1]
      constructor
      · refine ⟨W n,Set.mem_insert_of_mem _ ih.1,max c (W n),choose c,1,Set.mem_insert _ _,?_⟩
        rw [succ,mul_one]
      · rintro v ⟨x,hx,y,hy,z,hz,rfl⟩; rw [succ]
        have upper (a s : ℝ) (h : s∈insert a (attainable p q r c n)) : s≤max a (W n) :=
          h.elim (fun eq ↦ eq ▸ le_max_left _ _) (fun mem ↦ (ih.2 mem).trans (le_max_right _ _))
        have h1 := upper _ _ hx; rw [max_eq_right (box n).1] at h1
        have h3 := upper _ _ hz; rw [max_eq_left (box n).2] at h3
        linarith only [mul_le_mul_of_nonneg_left h1 pp.le,
          mul_le_mul_of_nonneg_left (upper _ _ hy) pq.le,
          mul_le_mul_of_nonneg_left h3 pr.le]
  have lowDen : 0 < 1-p := by linarith
  have mm : M*(1-p)=q*c+r := (div_mul_cancel₀ _ lowDen.ne')
  have cm : c < M := (lt_div_iff₀ lowDen).mpr (by
    nlinarith only [show (p+q+r)*c=c by rw [unit,one_mul],mul_pos pr (sub_pos.mpr cu)])
  have mpos := pc.trans cm; have den : 0 < (M-c)/M := div_pos (sub_pos.mpr cm) mpos
  obtain ⟨n,lt⟩ := exists_pow_lt_of_lt_one den (show p < 1 by linarith)
  have hits : ∃ n,c≤L n := ⟨n,by have l := (lt_div_iff₀ mpos).mp lt; dsimp [L]; linarith⟩
  let k := Nat.find hits; have hit : c≤L k := Nat.find_spec hits
  have before j (hj : j < k) : L j < c := lt_of_not_ge (Nat.find_min hits hj)
  have early j (hj : j≤k) : W j=L j := by
    induction j with
    | zero => simp [at0,L]
    | succ j ih =>
      rw [succ,ih (by omega),max_eq_left (before _ (by omega)).le]; dsimp [L]; rw [pow_succ]
      linarith only [mm]
  have stay j : c≤W (k+j) := by
    induction j with
    | zero => simpa [early k le_rfl] using hit
    | succ j ih =>
      rw [← Nat.add_assoc,succ,max_eq_right ih]; have non := (box (k+j)).2
      nlinarith only [ih,mul_nonneg pr.le (sub_nonneg.mpr non),unit,
        show (p+q+r)*W (k+j)=W (k+j) by rw [unit,one_mul]]
  have late j : W (k+j)=1-(1-L k)*(1-r)^j := by
    induction j with
    | zero => simp [early k le_rfl]
    | succ j ih =>
      rw [← Nat.add_assoc,succ,max_eq_right (stay j),ih,pow_succ]
      linear_combination (1-(1-L k)*(1-r)^j)*unit
  refine ⟨k,hit,before,?_⟩; intro V
  have value n : V n=W n := by
    by_cases e : n≤k; · simpa [V,e] using (early n e).symm
    change (if n≤k then _ else _)=_; rw [ite_eq_right e,← late,Nat.add_sub_of_le (by omega)]
  refine ⟨fun n ↦ value n ▸ best n,?_⟩; intro n nn; rw [value]
  let H := fun n : ℕ ↦ 1-(1-c)*(1-r)^n
  have recur j : full (j+1)=p*full j+q*H j+r := by
    dsimp [H,full]; rw [pow_succ,pow_succ]; linear_combination -(1-(1-c)*(1-r)^j)*unit
  have middle j : max c (full j)≤H j := by
    dsimp [full,H]; apply max_le
    · have pw : (1-r)^j≤1 := pow_le_one₀ (by linarith : 0≤1-r) (by linarith : 1-r≤1)
      nlinarith [mul_nonneg (sub_nonneg.mpr cu.le) (sub_nonneg.mpr pw)]
    · nlinarith [mul_nonneg pc.le (pow_nonneg pp.le j)]
  have gap j : W (j+2) < full (j+2) := by
    induction j with
    | zero =>
      have first : W 1=full 1 := by
        rw [show W 1=p*W 0+q*max c (W 0)+r from succ 0,at0,max_eq_left pc.le]
        dsimp [full]; norm_num; nlinarith [unit,show c*(p+q+r)=c by rw [unit,mul_one]]
      have high : c < H 1 := by
        dsimp [H]; simp only [pow_one]
        nlinarith [mul_pos pr (sub_pos.mpr cu)]
      have win : full 1 < H 1 := by dsimp [H,full]; simp only [pow_one]; nlinarith [mul_pos pc pp]
      change W (1+1) < full (1+1); rw [succ,recur,first]
      linarith only [mul_lt_mul_of_pos_left (max_lt high win) pq]
    | succ j ih =>
      change W ((j+2)+1) < full ((j+2)+1); rw [succ (j+2),recur (j+2)]
      linarith only [mul_lt_mul_of_pos_left ih pp,
        mul_le_mul_of_nonneg_left ((max_le_max_left c ih.le).trans (middle _)) pq.le]
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le nn; simpa [e,add_comm] using gap j

end MathlibExt.Probability.ThreePrizeStoppingSwitch
