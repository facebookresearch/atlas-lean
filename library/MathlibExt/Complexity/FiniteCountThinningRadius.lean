/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Polynomial Set Filter
open scoped Topology

/-- **A nonconstant finite count law has an identifiable smallest possible thinning retention.**
Let $P$ be its nonconstant probability-generating polynomial. At retention $s\in(0,1]$
a hidden count polynomial $H$ must satisfy $P(z)=H(1-s+sz)$. The admissible retentions
are exactly $[1/(1+B),1]$ for a finite $B\ge0$. Equivalently $B$ is the largest $b\ge0$
for which every coefficient of $P(z-b)$ is nonnegative. At $B$ some coefficient below
the leading one vanishes, whereas at each smaller nonnegative $b$ all coefficients up
to the degree are strictly positive. The hidden law is unique at each admissible retention.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, uses the Hamming count of a bit string. The
inverse binomial-thinning interval for an arbitrary observed nonconstant finite count law is
proved here. -/
theorem finite_count_thinning_radius (P : ℝ[X]) (non : 0 < P.natDegree)
    (pos : ∀ k, 0 ≤ P.coeff k) (mass : P.eval 1 = 1) :
    let good := fun b => ∀ k,0≤(taylor (-b) P).coeff k
    let law := fun H : ℝ[X] => (∀ k,0≤H.coeff k) ∧ H.eval 1=1
    let thin := fun s (H : ℝ[X]) => H.comp (C s*X+C (1-s))
    ∃ B≥0,(∀ b≥0,good b ↔ b≤B) ∧ (∃ k<P.natDegree,(taylor (-B) P).coeff k=0) ∧
      (∀ b≥0,b<B → ∀ k≤P.natDegree,0<(taylor (-b) P).coeff k) ∧
      ∀ s∈Ioc (0:ℝ) 1,(∃! H,law H ∧ thin s H=P) ↔ 1/(1+B)≤s := by
  classical
  intro good law thin
  have lc : 0<P.leadingCoeff := (pos _).lt_of_ne (Ne.symm (leadingCoeff_ne_zero.mpr (fun z =>
    by simp [z] at non)))
  have shift (Q : ℝ[X]) (u : ℝ) (hu : 0<u) (nn : ∀ k,0≤Q.coeff k) (h : 0<Q.leadingCoeff)
      k (hk : k≤Q.natDegree) : 0<(taylor u Q).coeff k := by
    rw [taylor_coeff,eval_eq_sum_range]; apply sum_pos'
    · intro l _; rw [hasseDeriv_coeff]; positivity [nn (l+k)]
    let l := Q.natDegree-k; have e : l+k=Q.natDegree := Nat.sub_add_cancel hk
    have hh : 0<(hasseDeriv k Q).coeff l := by
      rw [hasseDeriv_coeff,e,coeff_natDegree]; exact mul_pos (by exact_mod_cast Nat.choose_pos hk) h
    refine ⟨l,mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hh.ne')),
      mul_pos hh (pow_pos hu l)⟩
  have strict b c (ok : good c) (lt : b<c) k (hk : k≤P.natDegree) : 0<(taylor (-b) P).coeff k := by
    have z := shift (taylor (-c) P) (c-b) (sub_pos.mpr lt) ok (by simpa using lc) k (by simpa using
      hk)
    rwa [taylor_taylor,show c-b+ -c= -b by ring] at z
  have bound b (pb : 0≤b) (ok : good b) : b≤1/P.leadingCoeff := by
    let Q := taylor (-b) P
    have id : Q.eval (1+b)=1 := by dsimp [Q]; rw [taylor_eval]; simpa using mass
    have w := single_le_sum (s := range (Q.natDegree+1)) (fun i _ => mul_nonneg (ok i) (pow_nonneg
      (by linarith : 0≤1+b) i)) (mem_range.mpr (Nat.lt_succ_self Q.natDegree))
    rw [←eval_eq_sum_range,id,coeff_natDegree] at w
    have n : 1≤Q.natDegree := by rw [show Q.natDegree=P.natDegree from natDegree_taylor ..]; omega
    have ge : b≤(1+b)^Q.natDegree := by
      have x := pow_le_pow_right₀ (by linarith : 1≤1+b) n; simpa using (show b≤(1+b)^1
        by simp).trans x
    apply (le_div_iff₀ lc).mpr; change (taylor (-b) P).leadingCoeff*_≤1 at w
    rw [leadingCoeff_taylor] at w
    linarith only [w,mul_le_mul_of_nonneg_left ge lc.le]
  have closed : IsClosed {b | good b} := by
    dsimp only [good]; simp only [Set.ofPred_forall]; apply isClosed_iInter; intro k
    simp only [taylor_coeff]; apply isClosed_le continuous_const; fun_prop
  let A := Icc 0 (1/P.leadingCoeff) ∩ {b | good b}
  have h0 : (0:ℝ)∈A := ⟨⟨le_rfl,(one_div_pos.mpr lc).le⟩,by simpa [good] using pos⟩
  obtain ⟨B,mem,top⟩ := (isCompact_Icc.inter_right closed).exists_isMaxOn ⟨0,
    h0⟩ continuous_id.continuousOn
  have ends b (pb : 0≤b) : good b ↔ b≤B := by
    constructor
    · intro h; exact top ⟨⟨pb,bound b pb h⟩,h⟩
    · intro h; rcases h.lt_or_eq with l|rfl
      · intro k; by_cases n : k≤P.natDegree
        · exact (strict b B mem.2 l k n).le
        · rw [coeff_eq_zero_of_natDegree_lt (by simpa using lt_of_not_ge n)]
      · exact mem.2
  refine ⟨B,mem.1.1,ends,?_,fun b _ lt k hk => strict b B mem.2 lt k hk,?_⟩
  · by_contra! nz
    have evt : ∀ᶠ b : ℝ in 𝓝 B,∀ k∈range (P.natDegree+1),0<(taylor (-b) P).coeff k := by
      rw [eventually_all_finset]; intro k hk; have le := Nat.le_of_lt_succ (mem_range.mp hk)
      have pk : 0<(taylor (-B) P).coeff k := by
        rcases le.lt_or_eq with l|rfl
        · exact (mem.2 k).lt_of_ne (Ne.symm (nz k l))
        · simpa using lc
      have co : Continuous (fun b : ℝ => (hasseDeriv k P).eval (-b)) := by fun_prop
      simp only [taylor_coeff] at pk ⊢; exact co.continuousAt.eventually (lt_mem_nhds pk)
    obtain ⟨b,lt,h⟩ := ((show ∀ᶠ b in 𝓝[>] B,
      B<b from self_mem_nhdsWithin).and (evt.filter_mono nhdsWithin_le_nhds)).exists
    apply lt.not_ge; apply (ends b (mem.1.1.trans lt.le)).mp; intro k; by_cases n : k≤P.natDegree
    · exact (h k (mem_range.mpr (Nat.lt_succ_of_le n))).le
    · rw [coeff_eq_zero_of_natDegree_lt (by simpa using lt_of_not_ge n)]
  · intro s hs; let b := 1/s-1; let inv := ((taylor (-b) P).comp (C (1/s)*X))
    have pp := one_div_pos.mpr hs.1; have id : 0≤b := sub_nonneg.mpr ((one_le_div₀ hs.1).mpr hs.2)
    have range : b≤B ↔ 1/(1+B)≤s := by
      rw [div_le_iff₀ (by linarith only [mem.1.1] : 0<1+B)]; dsimp only [b]; rw [sub_le_iff_le_add,
        div_le_iff₀ hs.1]; constructor <;> intro h <;> linarith only [h]
    have iv y : inv.eval y=P.eval ((1/s)*y-b) := by
      dsimp only [inv]; rw [eval_comp,eval_mul,eval_C,eval_X,taylor_eval]; rfl
    have th (H : ℝ[X]) y : (thin s H).eval y=H.eval (s*y+(1-s)) := by simp [thin]
    have fwd : thin s inv=P := by
      apply Polynomial.funext; intro y; rw [th,iv]; congr 1; dsimp only [b]; field_simp [hs.1.ne']
      ring
    have inj {H : ℝ[X]} (e : thin s H=P) : H=inv := by
      apply Polynomial.funext; intro y; rw [iv,←e,th]; congr 1; dsimp only [b]
      field_simp [hs.1.ne']; ring
    have norm : inv.eval 1=1 := by
      dsimp only [inv]; rw [eval_comp,eval_mul,eval_C,eval_X,mul_one,taylor_eval]
      convert mass using 2; dsimp [b]; ring
    have coef k : inv.coeff k=(taylor (-b) P).coeff k*(1/s)^k := comp_C_mul_X_coeff
    rw [←range,←ends b id]; constructor
    · rintro ⟨H,⟨v,e⟩,_⟩; rw [inj e] at v; intro k
      apply nonneg_of_mul_nonneg_left _ (pow_pos pp k); rw [←coef]; exact v.1 k
    · intro h
      exact ⟨inv,⟨⟨fun k => coef k ▸ mul_nonneg (h k) (pow_pos pp k).le,norm⟩,fwd⟩,
        fun H hh => inj hh.2⟩

end MathlibExt.Probability
