/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Filter
open scoped BigOperators Topology

/-- **Binomial layer tails determine the first-visit time to a corner of the bit-flip walk.**
Flip one uniformly chosen bit at each step on a cube of positive dimension $N$, stopping
at a prescribed corner. At distance $k$ the mean duration is the sum, for $1\le j\le k$,
of $N$ times the binomial tail count from layer $j$ through $N$, divided by
$j\binom Nj$. The finite-horizon means obey the stopped first-step recursion and converge
to this sum. At horizon $t$ the uncounted mean is at most the full mean times
$(1-1/(1+H_N))^t$, where $H_N$ is the mean from the opposite corner.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.26, p. 49, relates a coordinate Laplacian to a bit flip.
The stopped uniform-flip walk calculation is proved here. -/
theorem cube_corner_first_visit (N : ℕ) (pos : 0 < N) :
    let C := fun k => (N.choose k : ℝ)
    let tail := fun k => (∑ j∈range (N+1),C j)-(∑ j∈range k,C j)
    let d := fun j : ℕ => (N:ℝ)*tail (j+1)/(((j:ℝ)+1)*C (j+1))
    let H := fun k => ∑ j∈range k,d j
    let P := fun (h : ℕ → ℝ) (k : ℕ) => if k=0 then 0 else
      (k:ℝ)/N*h (k-1)+(1-(k:ℝ)/N)*h (min N (k+1))
    let step := fun (h : ℕ → ℝ) (k : ℕ) => if k=0 then 0 else 1+P h k
    let cost := fun (t : ℕ) => step^[t] (fun _ => (0:ℝ))
    let rho := 1-1/(1+H N)
    (∀ k≤N,step H k=H k) ∧ 0≤rho ∧ rho<1 ∧ ∀ k≤N,
      Tendsto (fun t => cost t k) atTop (𝓝 (H k)) ∧
        ∀ t,0≤H k-cost t k ∧ H k-cost t k≤rho^t*H k := by
  classical
  intro C tail d H P step cost rho
  have npos : (0:ℝ)<N := by exact_mod_cast pos
  have cp k (hk : k≤N) : 0<C k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have td j : tail (j+1)=tail j-C j := by dsimp only [tail]; rw [sum_range_succ C j]; ring
  have tpos k (hk : k≤N+1) : 0≤tail k := sub_nonneg.mpr
    (sum_le_sum_of_subset_of_nonneg (fun j h => mem_range.mpr ((mem_range.mp h).trans_le hk))
      (fun _ _ _ => Nat.cast_nonneg _))
  have dn j (hj : j<N) : 0≤d j := div_nonneg (mul_nonneg npos.le (tpos _ (by omega)))
    (mul_nonneg (by positivity) (cp _ (by omega)).le)
  have mono k l (kl : k≤l) (ln : l≤N) : H k≤H l :=
    sum_le_sum_of_subset_of_nonneg (fun j h => mem_range.mpr ((mem_range.mp h).trans_le kl))
      (fun j h _ => dn j ((mem_range.mp h).trans_le ln))
  have hz : H 0=0 := by simp [H]
  have hn k (hk : k≤N) : 0≤H k := hz ▸ mono 0 k (Nat.zero_le _) hk
  have hs k : H (k+1)=H k+d k := sum_range_succ ..
  have balance k (hk : k<N) : ((k:ℝ)+1)*d k-((N:ℝ)-(k+1))*d (k+1)=N := by
    let j := k+1; have jn : j≤N := hk
    have t1 : ((k:ℝ)+1)*d k*C j=N*tail j := by
      dsimp only [d,j]; field_simp [(cp _ hk).ne']
    have t2 : ((N:ℝ)-j)*d j*C j=N*tail (j+1) := by
      rcases lt_or_eq_of_le jn with lt|eq
      · have ch := Nat.choose_succ_right_eq N j
        have ce : C (j+1)*((j:ℝ)+1)=C j*((N:ℝ)-j) := by
          dsimp only [C]; exact_mod_cast (show N.choose (j+1)*(j+1)=N.choose j*(N-j) from ch) |> id
        have ed : ((N:ℝ)-j)*C j=((j:ℝ)+1)*C (j+1) := by linarith only [ce]
        have nz := mul_ne_zero (show (j:ℝ)+1≠0 by positivity) (cp (j+1) lt).ne'
        calc _ = (N*tail (j+1))*(((N:ℝ)-j)*C j)/(((j:ℝ)+1)*C (j+1)) := by
                  dsimp only [d]; ring
             _ = _ := by rw [ed,mul_div_cancel_right₀ _ nz]
      · rw [eq,sub_self,zero_mul,zero_mul]; simp [tail]
    have jt : (j:ℝ)=(k:ℝ)+1 := by simp [j]
    apply mul_right_cancel₀ (cp j jn).ne'; rw [jt] at t2; rw [td] at t2
    change ((k:ℝ)+1)*d k*C j=N*tail j at t1
    dsimp only [j] at t1 t2 ⊢; linarith only [t1,t2]
  have fixed k (hk : k≤N) : step H k=H k := by
    cases k with
    | zero => simp [step,H]
    | succ k =>
      have b := balance k (by omega); have nx : 1+P H (k+1)=H (k+1) := by
        dsimp only [P]
        simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
        rcases lt_or_eq_of_le hk with lt|eq
        · rw [min_eq_right (by omega),hs (k+1),hs k]; field_simp [npos.ne']; linarith only [b]
        · rw [min_eq_left (by omega),←eq]; have nn : (N:ℝ)=(k:ℝ)+1 := by exact_mod_cast eq.symm
          rw [nn] at b; push_cast
          rw [div_self (by positivity),sub_self,zero_mul,one_mul,add_zero,hs k]
          nlinarith only [b,show 0<(k:ℝ)+1 by positivity]
      exact nx
  have pden : 0<1+H N := add_pos_of_pos_of_nonneg zero_lt_one (hn N le_rfl)
  have pr : 0≤rho := sub_nonneg.mpr ((div_le_one pden).mpr (by linarith only [hn N le_rfl]))
  have r1 : rho<1 := sub_lt_self _ (div_pos zero_lt_one pden)
  have price k (hk : k≤N) : P H k≤rho*H k := by
    by_cases z : k=0
    · subst k; simp [P,hz]
    · have e := fixed k hk; dsimp only [step] at e; rw [ite_eq_right z] at e
      have h : H k/(1+H N)≤1 := (div_le_one pden).mpr (by linarith only [mono k N hk le_rfl])
      dsimp only [rho]; rw [sub_mul,one_mul,one_div,inv_mul_eq_div]; linarith only [e,h]
  have bounds t : ∀ k≤N,0≤H k-cost t k ∧ H k-cost t k≤rho^t*H k := by
    induction t with
    | zero => intro k hk; simpa [cost] using And.intro (hn k hk) (le_refl (H k))
    | succ t ih =>
      intro k hk; by_cases z : k=0
      · subst k; simp [cost,Function.iterate_succ_apply',step,hz]
      · have beta : 0≤(k:ℝ)/N := div_nonneg (Nat.cast_nonneg _) npos.le
        have gamma := sub_nonneg.mpr ((div_le_one npos).mpr (show (k:ℝ)≤N by exact_mod_cast hk))
        have id : H k-cost (t+1) k=(k:ℝ)/N*(H (k-1)-cost t (k-1))+
            (1-(k:ℝ)/N)*(H (min N (k+1))-cost t (min N (k+1))) := by
          have rc : cost (t+1) k=step (cost t) k := by
            dsimp only [cost]; rw [Function.iterate_succ_apply']
          rw [rc]; conv_lhs => lhs; rw [←fixed k hk]
          simp only [step,P,ite_eq_right z]; ring
        obtain ⟨a,b⟩ := ih (k-1) (by omega); obtain ⟨c,d⟩ := ih (min N (k+1)) (min_le_left ..)
        rw [id]; refine ⟨add_nonneg (mul_nonneg beta a) (mul_nonneg gamma c),?_⟩
        have le := add_le_add (mul_le_mul_of_nonneg_left b beta) (mul_le_mul_of_nonneg_left d gamma)
        have u := mul_le_mul_of_nonneg_left (price k hk) (pow_nonneg pr t); dsimp only [P] at u
        rw [ite_eq_right z] at u; rw [pow_succ]; linarith only [le,u]
  refine ⟨fixed,pr,r1,?_⟩; intro k hk; refine ⟨?_,fun t => bounds t k hk⟩
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one pr r1).mul_const (H k)
  have squeeze := squeeze_zero (fun t => (bounds t k hk).1) (fun t => (bounds t k hk).2)
    (by simpa using lim)
  simpa using (tendsto_const_nhds (x := H k)).sub squeeze

end BooleanCube
