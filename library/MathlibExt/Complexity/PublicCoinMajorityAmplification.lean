/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Randomized
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol

private def bindOutput {X Y : Type*} (k : Bool → Protocol X Y) : Protocol X Y → Protocol X Y
  | .output b => k b
  | .alice a l r => .alice a (bindOutput k l) (bindOutput k r)
  | .bob a l r => .bob a (bindOutput k l) (bindOutput k r)
private lemma run_bind {X Y : Type*} (k : Bool → Protocol X Y) (P : Protocol X Y) (x y) :
    (bindOutput k P).eval x y = (k (P.eval x y)).eval x y := by
  induction P <;> simp_all [bindOutput,eval] <;> split <;> simp_all
private lemma depth_bind {X Y : Type*} (k : Bool → Protocol X Y) (P : Protocol X Y) {a : ℕ}
    (h : ∀ b, (k b).depth ≤ a) : (bindOutput k P).depth ≤ P.depth+a := by
  induction P with
  | output b => simpa [bindOutput,depth] using h b
  | alice _ _ _ hl hr | bob _ _ _ hl hr => dsimp [bindOutput,depth]; omega
private def collect {X Y : Type*} : (m : ℕ) → (Fin m → Protocol X Y) → ℕ → ℕ → Protocol X Y
  | 0,_,threshold,hits => .output (decide (threshold < 2*hits))
  | m+1,P,t,a => bindOutput (fun b => collect m (fun i => P i.succ) t (a+b.toNat)) (P 0)
private lemma collect_spec {X Y : Type*} (m : ℕ) (P : Fin m → Protocol X Y) (t a x y) :
    (collect m P t a).eval x y = decide (t < 2*(a+∑ i, ((P i).eval x y).toNat)) := by
  induction m generalizing a with
  | zero => simp [collect,eval]
  | succ m ih => rw [collect,run_bind,ih,Fin.sum_univ_succ,Nat.add_assoc]
private lemma fluct {R : Type*} [Fintype R] [Nonempty R] (m : ℕ) (z : R → ℝ)
    (mean : (𝔼 r, z r) = 0) :
    (𝔼 s : Fin m → R, (∑ i,z (s i))^2) = m * (𝔼 r,z r^2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m+1) => R)
    rw [Fintype.expect_equiv e.symm _ (fun p => (∑ i,z (e p i))^2) (fun _ => by simp),
      ← univ_product_univ,expect_product]
    simp only [e,Fin.consEquiv_apply,Fin.sum_univ_succ,Fin.cons_succ,Fin.cons_zero,add_sq,
      expect_add_distrib,Fintype.expect_const, ← mul_expect,ih, ← expect_mul,mean,mul_zero,zero_mul,
      add_zero]; push_cast; ring

private lemma majority_miss {m : ℕ} (votes : Fin m → Bool) (target : Bool)
    (fail : decide (m < 2 * (∑ i, (votes i).toNat)) ≠ target) :
    (m:ℝ)/2 ≤ ∑ i, if votes i ≠ target then (1 : ℝ) else 0 := by
  let hits := ∑ i, (votes i).toNat
  have more : (m:ℝ)/2 ≤ ∑ i,if votes i ≠ target then (1 : ℝ) else 0 := by
    cases v : target
    · have win : m < 2*hits := by simpa only [v,Bool.not_eq_false,decide_eq_true_eq] using fail
      have eq i : (if votes i ≠ target then (1 : ℝ) else 0) = ((votes i).toNat:ℝ) := by
        cases votes i <;> simp [v]
      have cnt : (∑ i, (if votes i ≠ target then (1 : ℝ) else 0)) = hits := by
        simp only [eq,hits,Nat.cast_sum]
      rw [v] at cnt; rw [cnt]; have strict : (m:ℝ) < 2*hits := by exact_mod_cast win
      linarith
    · have lose : 2*hits ≤ m := by simpa [v] using fail
      have eq i : (if votes i ≠ target then (1 : ℝ) else 0) = 1-((votes i).toNat:ℝ) := by
        cases votes i <;> simp [v]
      have cnt : (∑ i, (if votes i ≠ target then (1 : ℝ) else 0)) = m-(hits:ℝ) := by
        simp [eq,sum_sub_distrib,hits]
      rw [v] at cnt; rw [cnt]; have le : 2*(hits:ℝ) ≤ m := by exact_mod_cast lose
      linarith
  exact more

private lemma error_real {X Y S : Type*} [Fintype S] [Nonempty S]
    (P : PublicCoinProtocol X Y S) (f : X → Y → Bool) (x y) :
    (P.errorProb f x y : ℝ) = 𝔼 r, if (P.run r).eval x y ≠ f x y then (1 : ℝ) else 0 := by
  rw [PublicCoinProtocol.errorProb,Fintype.expect_eq_sum_div_card,sum_boole]; push_cast; rfl

private lemma repeat_error {R : Type*} [Fintype R] [Nonempty R] (vote : R → Bool) (target : Bool)
    (e γ : ℝ) (mean : (𝔼 r, if vote r ≠ target then (1 : ℝ) else 0) = e)
    (hg : 0 < γ) (edge : e ≤ 1 / 2 - γ) (m : ℕ) (hm : 0 < m) :
    (𝔼 s : Fin m → R, if decide (m < 2 * ∑ i, (vote (s i)).toNat) ≠ target then (1 : ℝ) else 0) ≤
      e*(1-e)/(m*γ^2) := by
  classical
  let bit (r : R) : ℝ := if vote r ≠ target then 1 else 0
  change (𝔼 r, bit r) = e at mean
  let z r := bit r-e
  have mz : (𝔼 r,z r) = 0 := by simp [z,expect_sub_distrib,mean]
  have var : (𝔼 r,z r^2) = e*(1-e) := by
    have sq r : bit r^2=bit r := by dsimp [bit]; split <;> norm_num
    simp only [z,sub_sq,expect_add_distrib,expect_sub_distrib,Fintype.expect_const, ← expect_mul,
      ← mul_expect,sq,mean]; ring
  let fail (s : Fin m → R) : ℝ := if decide (m < 2*∑ i, (vote (s i)).toNat) ≠ target then 1 else 0
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have pt (s : Fin m → R) : ((m:ℝ)*γ)^2*fail s ≤ (∑ i,z (s i))^2 := by
    dsimp only [fail]; split
    · rename_i wrong
      have more : (m:ℝ)/2 ≤ ∑ i, bit (s i) := majority_miss (fun i => vote (s i)) target wrong
      simp only [z,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      have le : (m:ℝ)*γ ≤ ∑ i, bit (s i) - m*e := by
        nlinarith only [more,mul_le_mul_of_nonneg_left edge mp.le]
      exact pow_le_pow_left₀ (mul_nonneg mp.le hg.le) le 2
    · simp [sq_nonneg]
  have av := expect_le_expect (s := univ) fun s _ => pt s
  rw [← mul_expect,fluct m z mz,var] at av
  change (𝔼 s, fail s) ≤ _; apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ mp; nlinarith only [av]

private lemma collect_depth {X Y R : Type*} [Fintype R] (P : PublicCoinProtocol X Y R)
    (l : ℕ) (s : Fin l → R) (t a : ℕ) :
    (collect l (fun i => P.run (s i)) t a).depth ≤ l*P.cost := by
  induction l generalizing a with
  | zero => simp [collect,depth]
  | succ l ih =>
    apply (depth_bind _ _ (fun b => ih (fun i => s i.succ) _)).trans
    change (P.run (s 0)).depth + l*P.cost ≤ _
    rw [Nat.succ_mul,Nat.add_comm]; exact Nat.add_le_add_left (P.depth_le_cost (s 0)) _

/-- **Majority amplification for public-coin communication.**
Let a two-party protocol on arbitrary input types use a uniform shared seed from a finite
nonempty set. Suppose on every input its probability of error for a Boolean target is at
most $1/2-\gamma$, with $\gamma>0$. Then for every positive integer $m$ there is a protocol
whose shared seed is an $m$-tuple of seeds of the original kind, drawn uniformly (so its $m$
coordinates are independent), whose worst-case communication is at most $m$ times the original
cost, and whose error on every input of original error $e$ is at most $e(1-e)/(m\gamma^2)$,
which is in turn at most $1/(4m\gamma^2)$.

Source: T. Roughgarden, [*Communication Complexity (for Algorithm
Designers)*](https://arxiv.org/abs/1509.06257v1), September 2015, §2.2, pp. 21–22, describes
majority amplification of constant two-sided success with constant communication overhead. The
finite repetition bounds are proved here. -/
theorem public_coin_majority_amplification {X Y R : Type*} [Fintype R] [Nonempty R]
    (P : PublicCoinProtocol X Y R) (f : X → Y → Bool) (γ : ℝ) (hg : 0 < γ)
    (ok : ∀ x y, (P.errorProb f x y : ℝ) ≤ 1 / 2 - γ) (m : ℕ) (hm : 0 < m) :
    ∃ Q : PublicCoinProtocol X Y (Fin m → R), Q.cost ≤ m*P.cost ∧ ∀ x y,
      let e : ℝ := P.errorProb f x y
      (Q.errorProb f x y : ℝ) ≤ e*(1-e)/(m*γ^2) ∧ e*(1-e)/(m*γ^2) ≤ 1/(4*m*γ^2) := by
  classical
  -- The witness is the strict majority of the `m` runs, ties going to `false`.
  let Q : PublicCoinProtocol X Y (Fin m → R) := ⟨fun s => collect m (fun i => P.run (s i)) m 0⟩
  refine ⟨Q,Finset.sup_le (fun s _ => collect_depth P m s m 0),?_⟩; intro x y e
  constructor
  · have le := repeat_error (fun r => (P.run r).eval x y) (f x y) e γ (error_real P f x y).symm
      hg (ok x y) m hm
    rw [error_real]; simpa only [Q,collect_spec,zero_add] using le
  · have den : 0 < (m:ℝ)*γ^2 := by positivity
    apply (div_le_div_iff₀ den (by positivity)).mpr
    nlinarith only [mul_nonneg den.le (sq_nonneg (2*e-1))]

end MathlibExt.Computability.CommunicationComplexity
