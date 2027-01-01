/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Filter Topology Set

private theorem distinctEdges {I : Type*} [Fintype I] (r c : I → ℝ) (inj : Function.Injective r)
    (box : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1) (h : ℕ → ℕ) (inc : StrictMono h)
    (zero : ∀ j, (∑ i, c i * ((1 - r i ^ (h j)) / (1 + r i ^ (h j)))) = 0) : ∀ i,c i=0 := by
  classical
  let p := fun i j => r i^(h j)
  have vanish i : Tendsto (p i) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (box i).1.le (box i).2).comp inc.tendsto_atTop
  have den i j : 0<1+p i j := add_pos zero_lt_one (pow_pos (box i).1 _)
  have lim i : Tendsto (fun j => c i*((1-p i j)/(1+p i j))) atTop (𝓝 (c i)) := by
    have n := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (vanish i)
    have d := tendsto_const_nhds (x:=(1:ℝ)) |>.add (vanish i)
    simpa using (tendsto_const_nhds (x:=c i)).mul (n.div d (by norm_num))
  have total : (∑ i,c i)=0 := tendsto_nhds_unique (tendsto_finsetSum univ (fun i _ => lim i))
    ((tendsto_const_nhds (x:=(0:ℝ))).congr (fun j => (zero j).symm))
  have tail j : (∑ i,c i*(p i j/(1+p i j)))=0 := by
    have step i : c i*((1-p i j)/(1+p i j))=c i-2*(c i*(p i j/(1+p i j))) := by
      field_simp [(den i j).ne']; ring
    have v := zero j; change (∑ i,c i*((1-p i j)/(1+p i j)))=0 at v
    simp_rw [step] at v; rw [sum_sub_distrib,←mul_sum,total] at v; linarith only [v]
  by_contra! bad
  let s := univ.filter fun i => c i≠0
  obtain ⟨j,jm,big⟩ := exists_max_image s r (by obtain ⟨i,hi⟩ := bad; exact ⟨i,by simpa [s]⟩)
  let a := fun i t => c i*((r i/r j)^(h t)/(1+p i t))
  have norm t : (∑ i,a i t)=0 := by
    have id i : a i t=(c i*(p i t/(1+p i t)))/p j t := by dsimp only [a,p]; rw [div_pow]; ring
    simp_rw [id]; rw [←sum_div,tail,zero_div]
  have vals i : Tendsto (a i) atTop (𝓝 (if i=j then c j else 0)) := by
    have d := (tendsto_const_nhds (x:=(1:ℝ))).add (vanish i)
    by_cases same : i=j
    · subst i; simpa [a,(box j).1.ne'] using (tendsto_const_nhds (x:=c j)).mul
        ((tendsto_const_nhds (x:=(1:ℝ))).div d (by norm_num))
    · by_cases live : c i=0
      · simp [a,live,same]
      · have mem : i∈s := by simpa [s] using live
        have l := lt_of_le_of_ne (big i mem) (fun eq => same (inj eq))
        have small := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (box i).1.le (box j).1.le)
          ((div_lt_one (box j).1).mpr l)
        simpa [a,same] using (tendsto_const_nhds (x:=c i)).mul
          ((small.comp inc.tendsto_atTop).div d (by norm_num))
  have J := tendsto_nhds_unique (tendsto_finsetSum univ (fun i _ => vals i))
    ((tendsto_const_nhds (x:=(0:ℝ))).congr (fun t => (norm t).symm))
  have nz : c j≠0 := (mem_filter.mp jm).2; exact nz (by simpa using J)

-- Model (not proved here): for $h\ge1$, a saturating up/down predictor with $2h$
-- states predicts taken in its upper half. For a persistent iid branch type whose
-- less-likely to more-likely outcome odds are $r$, geometric stationary weights give the
-- signed accuracy (twice the probability of a correct prediction minus one)
-- $D(r)(1-r^h)/(1+r^h)$, and a fair type gives zero. The hardware multiplies each announced
-- half-width by $k$; a rival explanation proposes a multiplier $K$. Branch orientation is
-- not identified by these readings.

/-- **Sparse stationary accuracy reads identify the largest possible counter-width multiplier.**
Let $I$ be a finite index type, let $t:I\to(0,1)$ be injective, let the workload masses
$w_i\ge0$ satisfy $\sum_i w_i=1$, let $k,K$ be positive integers, and let $(h_j)_{j\in\mathbb N}$
be a strictly increasing sequence of natural numbers (the announced half-widths). The
stationary hardware interpretation requires $h_j\ge1$; $h_j=0$ is allowed algebraically
and gives only a formal zero reading. Put
$D(r)=(1-r)/(1+r)$ and $r_i=t_i^{kK}$, and for real masses $v$ and an exponent $d$ define the
readings $R_d(v)_j=\sum_i v_i\,D(t_i^d)\,(1-r_i^{h_j})/(1+r_i^{h_j})$. Set
$u_i=w_i\,D(t_i^K)/D(t_i^k)$. Then:
1. real masses $v$ satisfy $R_K(w)_j=R_k(v)_j$ for all $j$ if and only if $v_i=u_i$ for all $i$;
2. some $v$ with all $v_i\ge0$, $\sum_i v_i\le1$ and $R_K(w)_j=R_k(v)_j$ for all $j$ exists
   if and only if $K\le k$;
3. some $v$ with all $v_i\ge0$, $\sum_i v_i=1$ and $R_K(w)_j=R_k(v)_j$ for all $j$ exists if
   and only if $K=k$.
For a persistent branch type with iid outcomes and odds $r\in(0,1)$ of the less likely to the
more likely outcome, the stationary signed accuracy at half-width $h\ge1$, that is twice the
probability of a correct prediction minus one, is $D(r)(1-r^h)/(1+r^h)$; iid fair branches read
zero. For nonnegative masses with $\sum_i v_i\le1$, the mass left to iid fair branches is
$1-\sum_i v_i$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent outcomes conditional on the
branch type. The capacity test for a hidden width multiplier and the fair-branch ambiguity are
proved here. -/
theorem hidden_predictor_width_capacity {I : Type*} [Fintype I] (t w : I → ℝ)
    (unique : Function.Injective t) (rangeT : ∀ i, t i ∈ Set.Ioo (0 : ℝ) 1)
    (live : ∀ i, 0 ≤ w i) (total : (∑ i, w i) = 1) (k K : ℕ) (pk : 0 < k) (pK : 0 < K)
    (h : ℕ → ℕ) (inc : StrictMono h) :
    let D := fun r : ℝ => (1-r)/(1+r)
    let r := fun i => t i^(k*K)
    let read := fun (u : I → ℝ) (d j : ℕ) => ∑ i,u i*D (t i^d)*((1-r i^(h j))/(1+r i^(h j)))
    let u := fun i => w i*D (t i^K)/D (t i^k)
    (∀ v : I → ℝ,(∀ j,read w K j=read v k j) ↔ v=u) ∧
      ((∃ v : I → ℝ,(∀ i,0≤v i) ∧ (∑ i,v i)≤1 ∧ ∀ j,read w K j=read v k j) ↔ K≤k) ∧
      ((∃ v : I → ℝ,(∀ i,0≤v i) ∧ (∑ i,v i)=1 ∧ ∀ j,read w K j=read v k j) ↔ K=k) := by
  classical
  intro D r read u
  have pos i d : 0<t i^d := pow_pos (rangeT i).1 d
  have top i d (hd : 0<d) : t i^d<1 := pow_lt_one₀ (rangeT i).1.le (rangeT i).2 hd.ne'
  have pd i d hd : 0<D (t i^d) := div_pos (sub_pos.mpr (top i d hd)) (add_pos zero_lt_one (pos i d))
  have fit v : (∀ j,read w K j=read v k j) ↔ v=u := by
    constructor
    · intro data; let c := fun i => w i*D (t i^K)-v i*D (t i^k)
      have z j : (∑ i,c i*((1-r i^(h j))/(1+r i^(h j))))=0 := by
        dsimp only [c]; simp_rw [sub_mul]; rw [sum_sub_distrib,sub_eq_zero]; exact data j
      have order : Function.Injective r := by
        intro i j eq; rcases lt_trichotomy (t i) (t j) with l|e|g
        · exact ((pow_lt_pow_left₀ l (rangeT i).1.le (Nat.mul_pos pk pK).ne').ne eq).elim
        · exact unique e
        · exact ((pow_lt_pow_left₀ g (rangeT j).1.le (Nat.mul_pos pk pK).ne').ne eq.symm).elim
      have all := distinctEdges r c order (fun i => ⟨pos i _,top i _ (Nat.mul_pos pk pK)⟩) h inc z
      funext i; apply (eq_div_iff (pd i k pk).ne').mpr; exact (sub_eq_zero.mp (all i)).symm
    · rintro rfl j; dsimp only [u,read]; apply sum_congr rfl; intro i _
      rw [div_mul_cancel₀ _ (pd i k pk).ne']
  have non i : 0≤u i := div_nonneg (mul_nonneg (live i) (pd i K pK).le) (pd i k pk).le
  have mon i {a b : ℕ} (h : a<b) : D (t i^a)<D (t i^b) := by
    apply (div_lt_div_iff₀ (add_pos zero_lt_one (pos i a)) (add_pos zero_lt_one (pos i b))).mpr
    linarith only [pow_right_strictAnti₀ (rangeT i).1 (rangeT i).2 h]
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i,w i)≠0 by rw [total]; norm_num)
  have wi := lt_of_le_of_ne (live i) (Ne.symm nz)
  have light (lt : K<k) : (∑ i,u i)<1 := by
    rw [←total]; apply sum_lt_sum
    · intro j _; apply (div_le_iff₀ (pd j k pk)).mpr
      exact mul_le_mul_of_nonneg_left (mon j lt).le (live j)
    · exact ⟨i,mem_univ _,(div_lt_iff₀ (pd i k pk)).mpr (mul_lt_mul_of_pos_left (mon i lt) wi)⟩
  have heavy (lt : k<K) : 1<(∑ i,u i) := by
    rw [←total]; apply sum_lt_sum
    · intro j _; apply (le_div_iff₀ (pd j k pk)).mpr
      exact mul_le_mul_of_nonneg_left (mon j lt).le (live j)
    · exact ⟨i,mem_univ _,(lt_div_iff₀ (pd i k pk)).mpr (mul_lt_mul_of_pos_left (mon i lt) wi)⟩
  have same (eq : K=k) : (∑ i,u i)=1 := by subst K; simpa [u,(pd _ k pk).ne'] using total
  refine ⟨fit,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨v,_,cap,data⟩; rw [(fit v).mp data] at cap
    exact le_of_not_gt fun g => (heavy g).not_ge cap
  · intro le; exact ⟨u,non,
      le.eq_or_lt.elim (fun eq => (same eq).le) (fun h => (light h).le),(fit u).mpr rfl⟩
  · rintro ⟨v,_,tot,data⟩; rw [(fit v).mp data] at tot
    exact lt_trichotomy K k |>.resolve_left (fun h => (light h).ne tot)
      |>.resolve_right (fun h => (heavy h).ne tot.symm)
  · intro eq; exact ⟨u,non,same eq,(fit u).mpr rfl⟩

end MathlibExt.Probability
