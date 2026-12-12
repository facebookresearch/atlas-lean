/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Exact integer calibration splits for simultaneous coverage by two sample maxima.**
Within each of two independent strata, all calibration and future scores are jointly
iid from the same continuous law. The maximum of $n$ calibration scores covers the
entire batch of $m$ future scores with probability $n/(n+m)$: the largest score among
all observations must be a calibration score. Split $N\ge2$ calibration slots between
strata with positive batch sizes $a,b$, using positive calibration counts in both.
For split $i,N-i$ let $w_i=i/(N-i)$ and
$k=a(N+b)/[b(N+a)]$. Coverage at a larger split $j$ matches or exceeds coverage at $i$
exactly when $w_iw_j\le k$. The continuous optimum has odds $\sqrt k$. An interior integer
split is globally optimal exactly when neither available neighbor improves it, including ties.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334, poses a tail question for sums of uniform draws.
Proved here: the simultaneous batch-coverage frontier in exchangeable rank coordinates.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem stratified_batch_maximum_coverage (N : ℕ) (a b : ℝ) (ap : 0 < a) (bp : 0 < b)
    (hn : 2 ≤ N) :
    let n := (N:ℝ); let k := a*(n+b)/(b*(n+a)); let odds := fun x : ℝ => x/(n-x)
    let C := fun x : ℝ => x/(x+a)*((n-x)/(n-x+b)); let m := n*sqrt k/(1+sqrt k)
    (∀ x y : ℝ,0 < x → x < y → y < n → (C x≤C y ↔ odds x*odds y≤k)) ∧
      m∈Set.Ioo (0:ℝ) n ∧ (∀ x∈Set.Ioo (0:ℝ) n,C x≤C m ∧ (C x=C m ↔ x=m)) ∧
      ∀ i : ℕ,0 < i → i < N → ((∀ j : ℕ,0 < j → j < N → C j≤C i) ↔
        (i=1 ∨ odds ((i:ℝ)-1)*odds i≤k) ∧ (i+1=N ∨ k≤odds i*odds ((i:ℝ)+1))) := by
  intro n k odds C m; have np : 0 < n := by dsimp only [n]; exact_mod_cast (show 0 < N by omega)
  have kp : 0 < k := div_pos (mul_pos ap (add_pos np bp)) (mul_pos bp (add_pos np ap))
  have root := sq_sqrt kp.le; have sp := sqrt_pos.mpr kp
  have op x (xp : 0 < x) (xn : x < n) : 0 < odds x := div_pos xp (sub_pos.mpr xn)
  have mono x y (xp : 0 < x) (xy : x < y) (yn : y < n) : odds x < odds y := by
    dsimp only [odds]; rw [div_lt_div_iff₀ (sub_pos.mpr (xy.trans yn)) (sub_pos.mpr yn)]
    nlinarith only [mul_pos np (sub_pos.mpr xy)]
  have sign x y (xp : 0 < x) (xy : x < y) (yn : y < n) :
      (C x≤C y ↔ odds x*odds y≤k) ∧ (C y≤C x ↔ k≤odds x*odds y) := by
    have yp := xp.trans xy; have dx := sub_pos.mpr (xy.trans yn); have dy := sub_pos.mpr yn
    have den : 0 < n*(x+a)*(n-x+b)*(y+a)*(n-y+b) := by positivity
    let V := a*(n+b)*(n-x)*(n-y)-b*(n+a)*x*y
    have law : (C y-C x)*(n*(x+a)*(n-x+b)*(y+a)*(n-y+b))=(y-x)*V := by
      dsimp only [C,V]; field_simp; ring
    have iden : k-odds x*odds y=V/(b*(n+a)*(n-x)*(n-y)) := by dsimp only [k,odds,V]; field_simp
    have d₂ : 0 < b*(n+a)*(n-x)*(n-y) := by positivity
    have vpos : C x≤C y ↔ 0≤V := by
      rw [←sub_nonneg (a:=C y) (b:=C x),←mul_nonneg_iff_of_pos_right den,law,
        mul_nonneg_iff_of_pos_left (sub_pos.mpr xy)]
    have vneg : C y≤C x ↔ V≤0 := by
      constructor
      · intro h; apply nonpos_of_mul_nonpos_right (a:=y-x) _ (sub_pos.mpr xy)
        rw [←law]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) den.le
      · intro h; apply sub_nonpos.mp; apply nonpos_of_mul_nonpos_left (b:=_) _ den
        rw [law]; exact mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr xy).le h
    constructor
    · rw [vpos,←sub_nonneg (a:=k) (b:=odds x*odds y),iden,le_div_iff₀ d₂,zero_mul]
    · rw [vneg,←sub_nonpos (a:=k) (b:=odds x*odds y),iden,div_le_iff₀ d₂,zero_mul]
  have mp : 0 < m := div_pos (mul_pos np sp) (by positivity)
  have mn : m < n := (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [np])
  have om : odds m=sqrt k := by
    dsimp only [odds,m]
    have nz : 0 < n-n*sqrt k/(1+sqrt k) := sub_pos.mpr mn
    field_simp; ring
  refine ⟨fun x y xp xy yn => (sign x y xp xy yn).1,⟨mp,mn⟩,?_,?_⟩
  · intro x hx; rcases lt_trichotomy x m with lt|eq|gt
    · have lo : odds x*odds m < k := by
        calc
          _ < odds m*odds m := mul_lt_mul_of_pos_right (mono x m hx.1 lt mn) (op _ mp mn)
          _ = k := by rw [om,←pow_two,root]
      have z := sign x m hx.1 lt mn
      exact ⟨z.1.mpr lo.le,iff_of_false (fun e => lo.not_ge (z.2.mp e.ge)) lt.ne⟩
    · subst x; simp
    · have hi : k < odds m*odds x := by
        calc
          _ = odds m*odds m := by rw [om,←pow_two,root]
          _ < _ := mul_lt_mul_of_pos_left (mono m x mp gt hx.2) (op _ mp mn)
      have z := sign m x mp gt hx.2
      exact ⟨z.2.mpr hi.le,iff_of_false (fun e => hi.not_ge (z.1.mp e.ge)) gt.ne'⟩
  · intro i ip in₁; have ir : (0:ℝ) < i := by exact_mod_cast ip
    have irn : (i:ℝ) < n := by dsimp only [n]; exact_mod_cast in₁
    constructor
    · intro all; constructor
      · by_cases one : i=1
        · exact Or.inl one
        · right
          have j : 0 < i-1 := by omega
          have le : i-1 < i := by omega
          have z := (sign (i-1 : ℕ) i (by exact_mod_cast j) (by exact_mod_cast le) irn).1.mp
            (all _ j (le.trans in₁))
          simpa [Nat.cast_sub (show 1 ≤ i by omega)] using z
      · by_cases edge : i+1=N
        · exact Or.inl edge
        · right; have j : i+1 < N := by omega
          have z := (sign i (i+1 : ℕ) ir (by exact_mod_cast (Nat.lt_succ_self i))
            (by dsimp only [n]; exact_mod_cast j)).2.mp (all _ (by omega) j)
          simpa using z
    · rintro ⟨left,right⟩ j jp jn; have jr : (0:ℝ) < j := by exact_mod_cast jp
      have jrn : (j:ℝ) < n := by dsimp only [n]; exact_mod_cast jn
      rcases lt_trichotomy j i with ji|eq|ij
      · have hi := left.resolve_left (by omega)
        apply (sign j i jr (by exact_mod_cast ji) irn).1.mpr
        apply le_trans _ hi; apply mul_le_mul_of_nonneg_right _ (op _ ir irn).le
        by_cases e : j+1=i
        · have e' : (j:ℝ)=(i:ℝ)-1 := by exact_mod_cast (show (j:ℤ)=(i:ℤ)-1 by omega)
          rw [e']
        · apply le_of_lt; apply mono _ _ jr
          · exact_mod_cast (by omega : (j:ℤ) < i-1)
          · linarith only [irn]
      · subst j; rfl
      · have hi := right.resolve_left (by omega)
        apply (sign i j ir (by exact_mod_cast ij) jrn).2.mpr
        apply le_trans hi; apply mul_le_mul_of_nonneg_left _ (op _ ir irn).le
        by_cases e : i+1=j
        · rw [←e]; push_cast; rfl
        · apply le_of_lt
          apply mono _ _ (by positivity) (by exact_mod_cast (show i+1 < j by omega)) jrn

end InformationTheory
