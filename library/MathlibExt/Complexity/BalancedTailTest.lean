/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **One balanced two-tail count test maximizes power against every exponential tilt.**
At counts $0,\ldots,n$ let the null masses be strictly positive. A randomized test must
have size $0<\alpha<1$ and zero covariance under the null with the count. One such test is
most powerful at every real exponential tilt of the null, simultaneously. It always rejects
outside a central interval, never rejects strictly inside, and may randomize at its two
endpoints, which can coincide. Its power is at least its null size on both sides. For
a fixed interior binomial null bias, every interior alternative bias is obtained by a real
exponential tilt of the count; biases zero and one are limiting cases.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, groups cube points by Hamming count. The
simultaneous power optimum under two null-moment constraints is proved here. -/
theorem balanced_tail_test (n : ℕ) (w : Fin (n + 1) → ℝ) (pw : ∀ i, 0 < w i)
    (one : (∑ i, w i) = 1) (α : ℝ) (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    let x := fun i : Fin (n+1) => (i.val:ℝ)
    let ok := fun q : Fin (n+1) → ℝ => (∀ i,q i∈Set.Icc 0 (w i)) ∧ (∑ i,q i)=α ∧
      (∑ i,x i*q i)=α*(∑ i,x i*w i)
    let Z := fun t : ℝ => ∑ i,w i*Real.exp (t*x i)
    let power := fun q t => (∑ i,q i*Real.exp (t*x i))/Z t
    ∃ q,ok q ∧ ∃ a b : Fin (n+1),a≤b ∧ (∀ i,i < a ∨ b < i → q i=w i) ∧
      (∀ i, a < i → i < b → q i=0) ∧ ∀ t : ℝ,α≤power q t ∧ ∀ g,ok g → power g t≤power q t := by
  classical
  intro x ok Z power; let c := fun i => α*w i
  have base : ok c := by
    refine ⟨fun i => ⟨mul_nonneg ha.1.le (pw i).le,
      by
        dsimp only [c]; nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2.le) (pw i).le]⟩,?_,?_⟩
    · dsimp only [c]; rw [←mul_sum,one,mul_one]
    · dsimp only [c]; simp_rw [mul_left_comm _ α,←mul_sum]
  let C := Set.Icc (0 : Fin (n+1) → ℝ) w ∩ {g | (∑ i,g i)=α} ∩ {g | (∑ i,x i*g i)=α*(∑ i,x i*w i)}
  have member g : g∈C ↔ ok g := by
    change (((0≤g ∧ g≤w) ∧ _) ∧ _) ↔ _; constructor
    · rintro ⟨⟨⟨a,b⟩,p⟩,e⟩; exact ⟨fun i => ⟨a i,b i⟩,p,e⟩
    · rintro ⟨v,p,e⟩; exact ⟨⟨⟨fun i => (v i).1,fun i => (v i).2⟩,p⟩,e⟩
  have compact : IsCompact C := (isCompact_Icc.inter_right
      (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i))
        continuous_const)).inter_right (isClosed_eq (by fun_prop) continuous_const)
  let V := fun (g : Fin (n+1) → ℝ) => ∑ i,(x i)^2*g i
  obtain ⟨q,cq,top⟩ := compact.exists_isMaxOn ⟨c, (member _).mpr base⟩
    (show Continuous V by dsimp [V]; fun_prop).continuousOn
  have fq := (member _).mp cq
  let S := univ.filter (fun i => q i<w i)
  have ns : S.Nonempty := by
    by_contra h
    have eq i : q i=w i := le_antisymm (fq.1 i).2 (le_of_not_gt
      (fun l => h ⟨i,mem_filter.mpr ⟨mem_univ _,l⟩⟩))
    have e := fq.2.1; simp_rw [eq,one] at e; exact ha.2.ne' e
  let a := S.min' ns; let b := S.max' ns
  have am := min'_mem S ns; have bm := max'_mem S ns
  have sat i (out : i < a ∨ b < i) : q i=w i := by
    apply le_antisymm (fq.1 i).2; by_contra! l; have m : i∈S := mem_filter.mpr ⟨mem_univ i,l⟩
    rcases out with h|h
    · exact h.not_ge (min'_le _ _ m)
    · exact h.not_ge (le_max' _ _ m)
  have ax {i j : Fin (n+1)} (h : i<j) : x i<x j := by dsimp [x]; exact_mod_cast h
  have zero j (aj : a<j) (jb : j<b) : q j=0 := by
    by_contra ne; have pos := lt_of_le_of_ne (fq.1 j).1 (Ne.symm ne)
    let d := x b-x j; let e := x j-x a; let v := x b-x a
    have pd : 0<d := sub_pos.mpr (ax jb); have pe : 0<e := sub_pos.mpr (ax aj)
    have pv : 0<v := sub_pos.mpr (ax (aj.trans jb))
    let δ := min ((w a-q a)/d) (min (q j/v) ((w b-q b)/e))
    have pδ : 0<δ := lt_min (div_pos (sub_pos.mpr (mem_filter.mp am).2) pd)
      (lt_min (div_pos pos pv) (div_pos (sub_pos.mpr (mem_filter.mp bm).2) pe))
    have b1 := (le_div_iff₀ pd).mp (show δ≤(w a-q a)/d from min_le_left ..)
    have b2 := (le_div_iff₀ pv).mp (show δ≤q j/v from (min_le_right ..).trans (min_le_left ..))
    have b3 := (le_div_iff₀ pe).mp (show δ≤(w b-q b)/e from
      (min_le_right ..).trans (min_le_right ..))
    let u := fun i => q i+(if a=i then δ*d else 0)-(if j=i then δ*v else 0)+(if b=i then δ*e else 0)
    have trans (f : Fin (n+1) → ℝ) : (∑ i,f i*u i)=(∑ i,f i*q i)+δ*(f a*d-f j*v+f b*e) := by
      dsimp only [u]; simp only [mul_add,mul_sub,mul_ite,mul_zero,sum_add_distrib,sum_sub_distrib,
        sum_ite_eq,mem_univ,ite_true]; ring
    have fu : ok u := by
      refine ⟨?_,?_,?_⟩
      · intro i; dsimp only [u]; by_cases h : a=i
        · subst i; simp [aj.ne',(aj.trans jb).ne']
          constructor <;> nlinarith only [b1,(fq.1 a).1,mul_nonneg pδ.le pd.le]
        by_cases h' : j=i
        · subst i; simp [aj.ne,jb.ne']
          constructor <;> nlinarith only [b2,(fq.1 j).2,mul_nonneg pδ.le pv.le]
        · by_cases z : b=i
          · subst i; simp [(aj.trans jb).ne,jb.ne]
            constructor <;> nlinarith only [b3,(fq.1 b).1,mul_nonneg pδ.le pe.le]
          · simpa [h,h',z] using fq.1 i
      · have z := trans (fun _ => 1); simp only [one_mul] at z
        dsimp only [d,e,v] at z; linarith only [z,fq.2.1]
      · rw [trans]; dsimp only [d,e,v]; linear_combination fq.2.2
    have up := top ((member u).mpr fu); change V u≤V q at up; dsimp only [V] at up; rw [trans] at up
    dsimp only [d,e,v] at up; nlinarith only [up,mul_pos pδ (mul_pos pd (mul_pos pe pv))]
  refine ⟨q,fq,a,b,min'_le _ _ bm,sat,zero,?_⟩; intro t
  let F := fun z : ℝ => Real.exp (t*z)
  have conv : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ,?_⟩; intro u _ v _ h k ph pk hk
    have e := convexOn_exp.2 (Set.mem_univ (t*u)) (Set.mem_univ (t*v)) ph pk hk
    simpa only [smul_eq_mul,F,mul_add,mul_left_comm t] using e
  have sep : ∃ A B : ℝ,(∀ i,(i < a ∨ b < i) → A+B*x i≤F (x i)) ∧
      (∀ i, a < i → i < b → F (x i)≤A+B*x i) ∧ A+B*x a=F (x a) ∧ A+B*x b=F (x b) := by
    by_cases eq : a=b
    · let B := t*F (x a); refine ⟨F (x a)-B*x a,B,?_,fun i u v => False.elim (by omega),by ring,
        by rw [←eq]; ring⟩
      intro i _; have h := Real.add_one_le_exp (t*(x i-x a))
      have z := mul_le_mul_of_nonneg_left h (Real.exp_pos (t*x a)).le
      rw [←Real.exp_add,show t*x a+t*(x i-x a)=t*x i by ring] at z
      dsimp only [F,B]; linarith only [z]
    · have ab := lt_of_le_of_ne (min'_le _ _ bm) eq; have pos := sub_pos.mpr (ax ab)
      let B := (F (x b)-F (x a))/(x b-x a); let A := F (x a)-B*x a
      have line : B*(x b-x a)=F (x b)-F (x a) := div_mul_cancel₀ _ pos.ne'
      refine ⟨A,B,?_,?_,by dsimp only [A]; ring,by dsimp only [A]; linarith only [line]⟩
      · rintro i (l|r)
        · have h := conv.secant_mono_aux1 (Set.mem_univ (x i)) (Set.mem_univ (x b)) (ax l) (ax ab)
          dsimp only [A]; apply le_of_mul_le_mul_right (a := x b-x a) _ pos
          linear_combination h+(x i-x a)*line
        · have h := conv.secant_mono_aux1 (Set.mem_univ (x a)) (Set.mem_univ (x i)) (ax ab) (ax r)
          dsimp only [A]; apply le_of_mul_le_mul_right (a := x b-x a) _ pos
          linear_combination h+(x i-x a)*line
      · intro i ai ib; have h := conv.secant_mono_aux1 (Set.mem_univ (x a))
          (Set.mem_univ (x b)) (ax ai) (ax ib)
        dsimp only [A]; apply le_of_mul_le_mul_right (a := x b-x a) _ pos
        linear_combination h-(x i-x a)*line
  obtain ⟨A,B,out,mid,sa,sb⟩ := sep
  have cert g (fg : ok g) : power g t≤power q t := by
    apply div_le_div_of_nonneg_right _
      (sum_nonneg fun i _ => mul_nonneg (pw i).le (Real.exp_pos _).le)
    have pt i : 0≤(q i-g i)*(F (x i)-(A+B*x i)) := by
      rcases lt_trichotomy i a with l|rfl|l
      · rw [sat i (Or.inl l)]; exact mul_nonneg (sub_nonneg.mpr (fg.1 i).2)
          (sub_nonneg.mpr (out i (Or.inl l)))
      · rw [sa,sub_self,mul_zero]
      · rcases lt_trichotomy i b with r|rfl|r
        · rw [zero i l r]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [(fg.1 i).1])
            (sub_nonpos.mpr (mid i l r))
        · rw [sb,sub_self,mul_zero]
        · rw [sat i (Or.inr r)]; exact mul_nonneg (sub_nonneg.mpr (fg.1 i).2)
            (sub_nonneg.mpr (out i (Or.inr r)))
    have e := sum_nonneg (s := univ) (fun i _ => pt i)
    have terms i : (q i-g i)*(F (x i)-(A+B*x i))=q i*F (x i)-g i*F (x i)-A*(q i-g i)-
        B*(x i*q i-x i*g i) := by ring
    simp only [terms,sum_sub_distrib,←mul_sum,fq.2.1,fg.2.1,fq.2.2,fg.2.2] at e
    change (∑ i,g i*F (x i))≤∑ i,q i*F (x i); linarith only [e]
  refine ⟨?_,cert⟩; have e := cert c base
  have pz : 0<Z t := sum_pos (fun i _ => mul_pos (pw i) (Real.exp_pos _)) univ_nonempty
  have e2 : power c t=α := by
    dsimp only [power,c]; simp_rw [mul_assoc,←mul_sum]; exact mul_div_cancel_right₀ _ pz.ne'
  exact e2 ▸ e

end MathlibExt.Probability
