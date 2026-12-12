/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BinaryKrawtchoukOrthogonality
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open MathlibExt.InformationTheory Polynomial Finset Filter
open scoped Topology

/-- **A Krawtchouk ratio gives the discounted first exit of a Hamming ball.**
Flip one uniform bit at each step in dimension $n$, stopping on reaching weight $R$,
where $0<R\le n$. For rational $0<z<1$, let $b_j$ be the degree-$j$ binary Krawtchouk
polynomial at $n(1-1/z)/2$, divided by $\binom nj$. From weight $j\le R$ the discounted
first-hit transform is $b_j/b_R$. Truncating at $t$ steps and scoring zero if the boundary
has not yet been reached underestimates it by at most $z^t$. The transform strictly
increases with starting weight and is the unique solution on the stopped interval.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.28(a–d), p. 137, treats binary Krawtchouk polynomials on
count layers. The discounted first exit transform for a Hamming ball is proved here. -/
theorem hamming_ball_exit_transform (n R : ℕ) (pR : 0 < R) (size : R ≤ n) (z : ℚ)
    (hz : z ∈ Set.Ioo (0 : ℚ) 1) :
    let x := (n:ℚ)*(1-1/z)/2
    let B := fun j => (binaryKrawtchouk n j).eval x/(n.choose j:ℚ)
    let G := fun j => B j/B R
    let T := fun (f : ℕ → ℚ) j => if R≤j then 1 else z*((j:ℚ)*f (j-1)+((n:ℚ)-j)*f (j+1))/n
    let start := fun j : ℕ => if R≤j then (1:ℚ) else 0
    StrictMonoOn G (Set.Iic R) ∧ (∀ j≤R,T G j=G j) ∧
      (∀ f : ℕ → ℚ,(∀ j≤R,T f j=f j) → ∀ j≤R,f j=G j) ∧
      ∀ j≤R,(∀ t,0≤G j-T^[t] start j ∧ G j-T^[t] start j≤z^t) ∧
        Tendsto (fun t => (T^[t] start j:ℝ)) atTop (𝓝 (G j:ℝ)) := by
  classical
  intro x B G T start
  have npos : (0:ℚ)<n := by exact_mod_cast (pR.trans_le size)
  have bin j (h : j≤n) : (0:ℚ)<n.choose j := by exact_mod_cast Nat.choose_pos h
  let K := fun j => (binaryKrawtchouk n j).eval x
  have link j (h : j≤n) : K j=B j*(n.choose j:ℚ) := (div_mul_cancel₀ _ (bin j h).ne').symm
  have recu j (h : j<n) : ((n:ℚ)-j)*B (j+1)=(n:ℚ)/z*B j-j*B (j-1) := by
    have arg : (n:ℚ)-2*x=n/z := by dsimp only [x]; ring
    cases j with
    | zero => simp [B,binaryKrawtchouk_one,binaryKrawtchouk_zero,arg]; field_simp [npos.ne']
    | succ j =>
      have eq := congrArg (Polynomial.eval x) (binaryKrawtchouk_recurrence n (k := j+1) (by omega))
      simp only [eval_mul,eval_C,eval_sub,eval_ofNat,eval_X,Nat.add_sub_cancel] at eq
      change ((j+1:ℕ)+1:ℚ)*K (j+1+1)=((n:ℚ)-2*x)*K (j+1)-((n:ℚ)-(j+1:ℕ)+1)*K j at eq
      rw [arg,link _ (by omega),link _ (by omega),link j (by omega)] at eq
      have adj k (lt : k<n) : (n.choose (k+1):ℚ)*((k:ℚ)+1)=(n.choose k:ℚ)*((n:ℚ)-k) := by
        rw [←Nat.cast_sub lt.le]; exact_mod_cast Nat.choose_succ_right_eq n k
      have a := adj j (by omega); have b := adj (j+1) h
      have nz := (bin (j+1) h.le).ne'; apply mul_right_cancel₀ nz
      simp only [Nat.add_sub_cancel]; push_cast at eq a b ⊢
      linear_combination eq-B (j+1+1)*b+B j*a
  have b0 : B 0=1 := by simp [B,binaryKrawtchouk_zero]
  have growth j (h : j≤n) : 0<B j ∧ (j<n → B j<B (j+1)) := by
    induction j with
    | zero =>
      rw [b0]; refine ⟨zero_lt_one,?_⟩; intro nr; have e := recu 0 nr; rw [b0] at e; push_cast at e
      have more : (n:ℚ)<n/z := (lt_div_iff₀ hz.1).mpr
        (by nlinarith only [mul_pos npos (sub_pos.mpr hz.2)])
      nlinarith only [e,more,npos]
    | succ j ih =>
      obtain ⟨p,step⟩ := ih (by omega); have inc := step (by omega); have p' := p.trans inc
      refine ⟨p',?_⟩; intro hj; have e := recu (j+1) hj
      rw [Nat.add_sub_cancel] at e; have den : 0<(n:ℚ)-(j+1:ℕ) := sub_pos.mpr (by exact_mod_cast hj)
      have high : (n:ℚ)<n/z := (lt_div_iff₀ hz.1).mpr
        (by nlinarith only [mul_pos npos (sub_pos.mpr hz.2)])
      by_contra! le; nlinarith only [e,mul_le_mul_of_nonneg_left le den.le,
        mul_pos (sub_pos.mpr high) p',
        mul_nonneg (Nat.cast_nonneg (α := ℚ) (j+1)) (sub_nonneg.mpr inc.le)]
  have br := (growth R size).1
  have mono : StrictMonoOn G (Set.Iic R) := by
    intro i hi j hj ij; apply div_lt_div_of_pos_right _ br
    induction j with
    | zero => omega
    | succ j ih =>
      have step := (growth j (by change j+1≤R at hj; omega)).2 (by change j+1≤R at hj; omega)
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ij) with l|rfl
      · exact (ih (by change j≤R; change j+1≤R at hj; omega) l).trans step
      · exact step
  have edge : G R=1 := div_self br.ne'
  have fix j (h : j≤R) : T G j=G j := by
    dsimp only [T]; split_ifs with hi
    · have e : j=R := by omega
      rw [e,edge]
    · have e := recu j (by omega); dsimp only [G]
      field_simp [hz.1.ne',npos.ne',br.ne'] at e ⊢; linear_combination e
  have contract (a b : ℕ → ℚ) (c : ℚ) (pc : 0≤c) (h : ∀ j≤R,|a j-b j|≤c) j (jr : j≤R) :
      |T a j-T b j|≤z*c := by
    dsimp only [T]; split_ifs with endp
    · simpa using mul_nonneg hz.1.le pc
    have high : 0≤(n:ℚ)-j := sub_nonneg.mpr (by exact_mod_cast (jr.trans size))
    have e : z*((j:ℚ)*a (j-1)+((n:ℚ)-j)*a (j+1))/n-z*((j:ℚ)*b (j-1)+((n:ℚ)-j)*b (j+1))/n=
        z/(n:ℚ)*((j:ℚ)*(a (j-1)-b (j-1))+((n:ℚ)-j)*(a (j+1)-b (j+1))) := by ring
    rw [e,abs_mul,abs_of_nonneg (div_nonneg hz.1.le npos.le)]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le ..) (div_nonneg hz.1.le npos.le))
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg high]
    have s := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (h (j-1) (by omega)) (Nat.cast_nonneg (α := ℚ) j))
        (mul_le_mul_of_nonneg_left (h (j+1) (by omega)) high)) (div_nonneg hz.1.le npos.le)
    apply s.trans_eq; field_simp; ring
  have gpos j (hj : j≤R) : 0≤G j := div_nonneg (growth j (hj.trans size)).1.le br.le
  have err t : ∀ j≤R,|G j-T^[t] start j|≤z^t ∧ T^[t] start j≤G j := by
    induction t with
    | zero =>
      intro j hj; dsimp only [Function.iterate_zero_apply,id_eq,start]; split_ifs with h
      · rw [show j=R by omega,edge]; norm_num
      · have le := mono.monotoneOn (show j∈Set.Iic R from hj) (Set.mem_Iic.mpr le_rfl) hj
        rw [edge] at le; simpa [abs_of_nonneg (gpos j hj)] using And.intro le (gpos j hj)
    | succ t ih =>
      intro j hj; rw [Function.iterate_succ_apply',←fix j hj]; refine ⟨?_,?_⟩
      · rw [pow_succ']; exact contract G (T^[t] start) (z^t) (pow_nonneg hz.1.le _)
          (fun j h => (ih j h).1) j hj
      · dsimp only [T]; split_ifs with h; · rfl
        have high : 0≤(n:ℚ)-j := sub_nonneg.mpr (by exact_mod_cast (hj.trans size))
        gcongr <;> first | exact (ih _ (by omega)).2 | exact hz.1.le
  refine ⟨mono,fix,?_,?_⟩
  · intro f h; let s := range (R+1)
    obtain ⟨j,mem,top⟩ := exists_max_image s (fun j => |f j-G j|) ⟨0,mem_range.mpr (by omega)⟩
    have jr : j≤R := by have := mem_range.mp mem; omega
    have e := contract f G _ (abs_nonneg _) (fun i hi => top i (mem_range.mpr (by omega))) j jr
    rw [h j jr,fix j jr] at e
    have zero : |f j-G j|=0 := by
      by_contra! ne; have pos := abs_pos.mpr (fun d => ne (abs_eq_zero.mpr d))
      nlinarith only [e,mul_pos pos (sub_pos.mpr hz.2)]
    intro i hi; exact sub_eq_zero.mp (abs_eq_zero.mp
      (le_antisymm ((top i (mem_range.mpr (by omega))).trans_eq zero) (abs_nonneg _)))
  · intro j jr; have b t := err t j jr
    refine ⟨fun t => ⟨sub_nonneg.mpr (b t).2,(le_abs_self _).trans (b t).1⟩,?_⟩
    have p : 0≤(z:ℝ) := by exact_mod_cast hz.1.le
    have l : (z:ℝ)<1 := by exact_mod_cast hz.2
    have lo t : 0≤(G j:ℝ)-(T^[t] start j:ℝ) := by exact_mod_cast sub_nonneg.mpr (b t).2
    have hi t : (G j:ℝ)-(T^[t] start j:ℝ)≤(z:ℝ)^t := by exact_mod_cast (le_abs_self _).trans (b t).1
    have lim := squeeze_zero lo hi (tendsto_pow_atTop_nhds_zero_of_lt_one p l)
    simpa using (tendsto_const_nhds (x := (G j:ℝ))).sub lim

end MathlibExt.Probability
