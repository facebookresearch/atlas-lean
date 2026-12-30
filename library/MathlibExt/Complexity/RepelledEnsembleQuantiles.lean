/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private lemma spreadSum (z : ℕ → ℝ) (n : ℕ) (ord : ∀ i j, i ≤ j → j < n → z i ≤ z j) :
    (∑ i∈range n,∑ j∈range n,|z i-z j|)=2*∑ i∈range n,(2*(i:ℝ)+1-n)*z i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have order i (hi : i∈range n) := ord i n (mem_range.mp hi).le (Nat.lt_succ_self n)
    rw [sum_range_succ,sum_range_succ (fun j => |z n-z j|)]; simp only [sub_self,abs_zero,add_zero]
    simp_rw [sum_range_succ (fun j => |z _-z j|),sum_add_distrib]
    rw [ih (fun i j b c => ord i j b (Nat.lt_succ_of_lt c))]
    have e := sum_congr (s₁ := range n) rfl fun i hi => abs_of_nonpos (sub_nonpos.mpr (order i hi))
    have e' := sum_congr (s₁ := range n) rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (order i hi))
    rw [e,e',sum_range_succ]; push_cast
    have line (i : ℕ) : (2*(i:ℝ)+1-((n:ℝ)+1))*z i=(2*i+1-n)*z i-z i := by ring
    simp_rw [line,neg_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]; ring

private lemma tilted {I : Type*} [Fintype I] [Nonempty I] (w y : I → ℝ) (pw : ∀ i, 0 < w i)
    (one : (∑ i, w i) = 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let f := fun x => (∑ i,w i*|x-y i|)+(1-2*t)*x
    let Q := fun x => (∑ i with y i<x,w i)≤t ∧ t≤∑ i with y i≤x,w i
    (∀ x,Q x ↔ ∀ z,f x≤f z) ∧ ∃ x,Q x := by
  classical
  intro f Q
  let L := fun x => ∑ i with y i<x,w i; let U := fun x => ∑ i with y i≤x,w i
  have step (x z : ℝ) (s : I → Prop) [DecidablePred s]
      (h : ∀ i,(if s i then z-x else x-z)≤|z-y i|-|x-y i|) :
      2*((∑ i with s i,w i)-t)*(z-x)≤f z-f x := by
    have e := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (h i) (pw i).le)
    have c i : w i*(if s i then z-x else x-z)=(if s i then w i else 0)*(2*(z-x))-w i*(z-x) := by
      split_ifs <;> ring
    simp_rw [c,mul_sub,sum_sub_distrib,←sum_mul,←sum_filter,one] at e; dsimp [f]; linarith only [e]
  have right x z : 2*(U x-t)*(z-x)≤f z-f x := by
    apply step; intro i; split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith only [le_abs_self (z-y i)]
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]; linarith only [neg_le_abs (z-y i)]
  have left x z : 2*(L x-t)*(z-x)≤f z-f x := by
    apply step; intro i; split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]; linarith only [le_abs_self (z-y i)]
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]; linarith only [neg_le_abs (z-y i)]
  have eq x : Q x ↔ ∀ z,f x≤f z := by
    constructor
    · rintro ⟨l,r⟩ z; rcases le_total x z with h|h
      · nlinarith only [right x z,mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr h)]
      · have v := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l) (sub_nonpos.mpr h)
        nlinarith only [left x z,v]
    · intro opt
      obtain ⟨u,_,small⟩ := exists_min_image univ (fun i => if y i=x then 1 else |y i-x|)
        univ_nonempty
      let δ := if y u=x then 1 else |y u-x|
      have pos : 0<δ := by
        dsimp only [δ]; split_ifs with h
        · exact zero_lt_one
        · exact abs_pos.mpr (sub_ne_zero.mpr h)
      have lower i (h : y i<x) : y i≤x-δ := by
        have e := small i (mem_univ _)
        rw [ite_eq_right h.ne,abs_of_nonpos (sub_nonpos.mpr h.le)] at e
        linarith only [show δ≤-(y i-x) from e]
      have upper i (h : x<y i) : x+δ≤y i := by
        have e := small i (mem_univ _)
        rw [ite_eq_right h.ne',abs_of_nonneg (sub_nonneg.mpr h.le)] at e
        linarith only [show δ≤y i-x from e]
      constructor
      · have e := right (x-δ) x
        have fEq : U (x-δ)=L x := by
          dsimp only [U,L]; congr 1; ext i; simp only [mem_filter,mem_univ,true_and]
          exact ⟨fun h => by linarith only [h,pos],lower i⟩
        rw [fEq] at e; have b := opt (x-δ); change L x≤t; by_contra! lt
        nlinarith only [e,b,mul_pos (sub_pos.mpr lt) pos]
      · have e := left (x+δ) x; have fEq : L (x+δ)=U x := by
          dsimp only [U,L]; congr 1; ext i; simp only [mem_filter,mem_univ,true_and]; constructor
          · intro h; by_contra! bad; linarith only [h,upper i bad]
          · intro h; linarith only [h,pos]
        rw [fEq] at e; have b := opt (x+δ); change t≤U x; by_contra! lt
        nlinarith only [e,b,mul_pos (sub_pos.mpr lt) pos]
  obtain ⟨v,_,top⟩ := exists_max_image univ y univ_nonempty
  have uv : U (y v)=1 := by dsimp only [U]; rw [filter_eq_self.mpr top,one]
  obtain ⟨j,hj,small⟩ := exists_min_image (univ.filter (fun i => t≤U (y i))) y
    ⟨v,mem_filter.mpr ⟨mem_univ _,uv ▸ ht.2⟩⟩
  refine ⟨eq,y j,?_,(mem_filter.mp hj).2⟩; by_cases h : (univ.filter (fun i => y i<y j)).Nonempty
  · obtain ⟨i,mem,largest⟩ := exists_max_image _ y h; have ij := (mem_filter.mp mem).2
    have e : U (y i)=L (y j) := by
      dsimp only [U,L]; congr 1; ext k; simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun le => le.trans_lt ij,fun lt => largest k (mem_filter.mpr ⟨mem_univ _,lt⟩)⟩
    by_contra! bad; exact ij.not_ge (small i (mem_filter.mpr ⟨mem_univ _,e ▸ bad.le⟩))
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]; exact ht.1

/-- **Pair repulsion selects ensemble quantiles and has a sharp threshold for escape.**
Fit $k\ge2$ ordered real reports to a finite positive probability law. Charge the sum of
their mean absolute errors minus $\lambda/(2k)$ times the sum of all ordered pair gaps.
For $0<\lambda\le k/(k-1)$ the optimal reports are exactly the quantiles at levels
$(1+\lambda(2i+1-k)/k)/2$, indexed from zero. This gives the midquantiles at $\lambda=1$
and the endpoint-inclusive levels $i/(k-1)$ at the critical value. At atoms, either side
of a quantile plateau can be optimal. Above the critical value the loss is unbounded below.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces finite product sampling. The optimal
finite-ensemble score and its critical repulsion are proved here. -/
theorem repelled_ensemble_quantiles {I : Type*} [Fintype I] [Nonempty I] (w y : I → ℝ)
    (pw : ∀ i, 0 < w i) (one : (∑ i, w i) = 1) (k : ℕ) (hk : 2 ≤ k) (lam : ℝ) (plam : 0 < lam) :
    let ok := fun z : ℕ → ℝ => ∀ i j,i≤j → j<k → z i≤z j
    let score := fun z : ℕ → ℝ => (∑ i∈range k,∑ a,w a*|z i-y a|)-
      lam/(2*k)*(∑ i∈range k,∑ j∈range k,|z i-z j|)
    let t := fun i : ℕ => (1+lam*(2*(i:ℝ)+1-k)/k)/2
    let Q := fun i x => (∑ a with y a<x,w a)≤t i ∧ t i≤∑ a with y a≤x,w a
    (lam*((k:ℝ)-1)≤k → (∃ z,ok z ∧ ∀ i<k,Q i (z i)) ∧ ∀ z,ok z →
      ((∀ u,ok u → score z≤score u) ↔ ∀ i<k,Q i (z i))) ∧
      (k<lam*((k:ℝ)-1) → ∀ B : ℝ,∃ z,ok z ∧ score z<B) := by
  classical
  intro ok score t Q; have pk : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  let loss := fun i x => (∑ a,w a*|x-y a|)+(1-2*t i)*x
  have split z (h : ok z) : score z=∑ i∈range k,loss i (z i) := by
    dsimp only [score,loss]; rw [spreadSum z k h,sum_add_distrib]
    have e i : (1-2*t i)*z i= -(lam/(2*(k:ℝ))*2)*((2*(i:ℝ)+1-k)*z i) := by
      dsimp only [t]; field_simp; ring
    simp_rw [e,←mul_sum]; ring
  constructor
  · intro sub
    have param i (hi : i<k) : t i∈Set.Icc (0:ℝ) 1 := by
      have ci : (i:ℝ)+1≤k := by exact_mod_cast hi
      dsimp only [t]; constructor <;> (field_simp) <;>
        nlinarith only [sub,mul_nonneg plam.le (Nat.cast_nonneg (α := ℝ) i),
          mul_nonneg plam.le (show 0≤(k:ℝ)-i-1 by linarith only [ci])]
    have th i (hi : i<k) := tilted w y pw one (t i) (param i hi)
    let z := fun i => if h : i<k then Classical.choose (th i h).2 else 0
    have best i (hi : i<k) : Q i (z i) := by simpa [z,hi] using Classical.choose_spec (th i hi).2
    have sorted : ok z := by
      intro i j le hj; rcases le.lt_or_eq with lt|rfl
      · by_contra! bad; have ti : t i<t j := by dsimp only [t]; gcongr
        have comp : (∑ a with y a≤z j,w a)≤∑ a with y a<z i,w a := sum_le_sum_of_subset_of_nonneg
          (fun a ha => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp ha).2.trans_lt bad)⟩)
            (fun a _ _ => (pw a).le)
        exact ti.not_ge ((best j hj).2.trans (comp.trans (best i (lt.trans hj)).1))
      · exact le_rfl
    refine ⟨⟨z,sorted,best⟩,?_⟩; intro u hu
    have coord i (hi : i<k) := (th i hi).1 (z i) |>.mp (best i hi)
    constructor
    · intro opt i hi; have sum := opt z sorted; rw [split _ hu,split _ sorted] at sum
      have eq := (sum_eq_sum_iff_of_le (fun j hj => coord j (mem_range.mp hj) (u j))).mp
        (le_antisymm (sum_le_sum fun j hj => coord j (mem_range.mp hj) (u j)) sum) i
          (mem_range.mpr hi)
      apply ((th i hi).1 _).mpr; intro x; exact eq ▸ coord i hi x
    · intro h v hv; rw [split _ hu,split _ hv]
      exact sum_le_sum fun i hi =>
        ((th i (mem_range.mp hi)).1 _).mp (h i (mem_range.mp hi)) _
  · intro large B; let j := k-1; let ray := fun (R : ℝ) (i : ℕ) => if i=j then R else 0
    have last : j+1=k := by dsimp only [j]; omega
    have slope : 2-2*t j<0 := by
      have e : (j:ℝ)+1=k := by exact_mod_cast last
      dsimp only [t]; field_simp; nlinarith only [large,congrArg (lam*·) e]
    let C := ∑ a,w a*|y a|; let R := max 0 ((B-k*C)/(2-2*t j)+1)
    have r0 : 0≤R := le_max_left ..
    have ord : ok (ray R) := by
      intro i l h hk; dsimp only [ray]; split_ifs <;> first | exact le_rfl | exact r0 | omega
    have est i : loss i (ray R i)≤C+(if i=j then (2-2*t j)*R else 0) := by
      by_cases h : i=j
      · subst i; simp only [ray,ite_true,loss]
        have each a : |R-y a|≤R+|y a| := by
          simpa [abs_of_nonneg r0] using abs_sub (R) (y a)
        have sum := sum_le_sum (s := univ) (fun a _ => mul_le_mul_of_nonneg_left (each a) (pw a).le)
        simp_rw [mul_add,sum_add_distrib,←sum_mul,one,one_mul] at sum
        dsimp only [C]; linarith only [sum]
      · simp [loss,ray,h,C]
    refine ⟨ray R,ord,lt_of_le_of_lt (split _ ord ▸ sum_le_sum (s := range k)
      (fun i _ => est i)) ?_⟩
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,sum_ite_eq',mem_range,
      show j<k by omega,ite_true]
    have e := mul_le_mul_of_nonpos_left (le_max_right 0 ((B-k*C)/(2-2*t j)+1)) slope.le
    have h := mul_div_cancel₀ (B-k*C) slope.ne; dsimp only [R] at *; nlinarith only [e,slope,h]

end MathlibExt.Probability
