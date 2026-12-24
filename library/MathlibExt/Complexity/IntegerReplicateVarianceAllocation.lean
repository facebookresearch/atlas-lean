/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Integer replicate allocation by a common marginal price

Motivation: for a family of independent sample means, where component $i$ gets one compulsory
reading and $q_i$ extra readings, the variance of a weighted sum is $\sum_i a_i/(q_i+1)$ with
$a_i\ge0$ the weighted single-reading variances. The theorem below is a deterministic
statement about this sum; it does not state or prove this probabilistic reading.
-/

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **One marginal price characterizes all optimal integer replicate allocations.**
For a nonempty finite index type $I$, reals $a_i\ge0$ and $m:I\to\mathbb N$, put
$V(q)=\sum_i a_i/(q_i+1)$ and $g_i(k)=a_i/((k+1)(k+2))$, the decrease of the $i$-th term
when $q_i$ goes from $k$ to $k+1$. Then $m$ minimizes $V$ over all $q:I\to\mathbb N$ with
$\sum_i q_i=\sum_i m_i$ if and only if $g_j(m_j)\le g_i(m_i-1)$ for all $i,j$ with $0<m_i$,
and if and only if some real $t$ satisfies $g_i(m_i)\le t$ for every $i$ and
$t\le g_i(m_i-1)$ for every $i$ with $0<m_i$. Ties and zero $a_i$ are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.41(a), p. 90, discusses sample reuse in estimating parity
coefficients. For separate independent replicate pools the exact integer allocation of a fixed
total budget is characterized here by marginal gains for adding and removing a reading. -/
theorem integer_replicate_variance_allocation {I : Type*} [Fintype I] [Nonempty I]
    (a : I → ℝ) (nn : ∀ i, 0 ≤ a i) (m : I → ℕ) :
    let cost := fun (q : I → ℕ) => ∑ i,a i/((q i:ℝ)+1)
    let gain := fun i (j : ℕ) => a i/(((j:ℝ)+1)*(j+2))
    let optimal := ∀ q : I → ℕ,(∑ i,q i)=(∑ i,m i) → cost m≤cost q
    let priced := fun t : ℝ => (∀ i,gain i (m i)≤t) ∧ ∀ i,0<m i → t≤gain i (m i-1)
    (optimal ↔ ∀ i j,0<m i → gain j (m j)≤gain i (m i-1)) ∧ (optimal ↔ ∃ t,priced t) := by
  classical
  intro cost gain optimal priced
  let v := fun i (k : ℕ) => a i/((k:ℝ)+1)
  have diff i k : v i k-v i (k+1)=gain i k := by
    dsimp only [v,gain]; push_cast; field_simp; ring
  have decreasing i : Antitone (gain i) := by
    intro x y h; dsimp only [gain]; apply div_le_div_of_nonneg_left (nn i) (by positivity)
    gcongr
  have necessity (ok : optimal) i j (has : 0<m i) : gain j (m j)≤gain i (m i-1) := by
    by_cases eq : i=j
    · subst j; exact decreasing i (Nat.sub_le ..)
    · let q := Function.update (Function.update m i (m i-1)) j (m j+1)
      have all {M : Type} [AddCommMonoid M] (f : I → ℕ → M) :
          (∑ k,f k (q k))+f i (m i)+f j (m j)=(∑ k,f k (m k))+f i (m i-1)+f j (m j+1) := by
        let s := (univ : Finset I).erase j |>.erase i
        have sum (w : I → ℕ) : (∑ k,f k (w k))=(∑ k∈s,f k (w k))+f i (w i)+f j (w j) := by
          dsimp only [s]
          rw [sum_erase_add _ _ (mem_erase.mpr ⟨eq,mem_univ _⟩),sum_erase_add _ _ (mem_univ _)]
        rw [sum q,sum m]
        have rest : (∑ k∈s,f k (q k))=∑ k∈s,f k (m k) := by
          apply sum_congr rfl; intro k hk; have ni := ne_of_mem_erase hk
          have nj := ne_of_mem_erase (mem_of_mem_erase hk); simp [q,ni,nj]
        rw [rest]; simp [q,eq,add_comm,add_left_comm]
      have budget := all (M := ℕ) (fun _ t => t)
      have improve := ok q (by omega)
      have rc := all (M := ℝ) v; change cost q+_+_=cost m+_+_ at rc
      have last := diff i (m i-1); rw [Nat.sub_add_cancel has] at last
      linarith only [rc,improve,last,diff j (m j)]
  have price (ok : ∀ i j,0<m i → gain j (m j)≤gain i (m i-1)) : ∃ t,priced t := by
    obtain ⟨j,_,mx⟩ := exists_max_image univ (fun i => gain i (m i)) univ_nonempty
    exact ⟨gain j (m j),fun i => mx i (mem_univ _),fun i h => ok i j h⟩
  have sufficient t (hp : priced t) : optimal := by
    intro q budget
    let penal := fun i (k : ℕ) => v i k+t*k
    have inc i k : penal i (k+1)-penal i k=t-gain i k := by
      dsimp only [penal]; push_cast; linarith only [diff i k]
    have pay (i : I) : penal i (m i)≤penal i (q i) := by
      rcases le_total (m i) (q i) with right|left
      · have rule (k : ℕ) (hk : m i≤k) : penal i (m i)≤penal i k := by
          induction k,hk using Nat.le_induction with
          | base => exact le_rfl
          | succ k hk ih => linarith only [ih,inc i k,(decreasing i hk).trans (hp.1 i)]
        exact rule _ right
      · have rule (k : ℕ) (hk : q i≤k) (hkm : k≤m i) : penal i k≤penal i (q i) := by
          induction k,hk using Nat.le_induction with
          | base => exact le_rfl
          | succ k hk ih =>
            have gd := (hp.2 i (by omega)).trans (decreasing i (show k≤m i-1 by omega))
            linarith only [ih (by omega),inc i k,gd]
        exact rule _ left le_rfl
    have total := sum_le_sum (s := univ) (fun i _ => pay i)
    dsimp only [penal] at total; simp only [sum_add_distrib,←mul_sum,←Nat.cast_sum,budget] at total
    exact le_of_add_le_add_right total
  exact ⟨⟨necessity,fun h => by obtain ⟨t,p⟩ := price h; exact sufficient t p⟩,
    ⟨fun h => price (necessity h),fun ⟨t,p⟩ => sufficient t p⟩⟩

end MathlibExt.Probability
