/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **A fourth overlap identifies the size of an unlabelled bank of shared parity inputs.**
From $n$ sites choose a uniform bank $S$ of $m$ shared inputs, with $3\le m<n$. For an
overlap $J$ of $j$ sites fixed independently of $S$, every shared overlap site multiplies
the common positive baseline by $1+t>1$. The reading is
$\mu(j)=b+g\,\mathbb E\prod_{i\in J}(1+t\mathbf{1}_{i\in S})$, with common offset $b$ and
effective gain $g>0$ absorbing the baseline. In the subset expansion each $k$-subset of
$J$ lies in $S$ with probability $(m)_{\underline{k}}/(n)_{\underline{k}}$ (falling
factorials). Thus the coefficient of $\binom jk$ is the forward difference
$\Delta^k\mu(0)=g t^k(m)_{\underline{k}}/(n)_{\underline{k}}$ for $k=1,\ldots,4$.
Let $A,B,C$ now denote the first three differences, all positive, and $h=CA/B^2$ with
$0<h<1$. Proposed integers $m,n$ fit them exactly when, writing $u=m-1$, one has
$u<1/(1-h)$ and $n-1=hu/(1-(1-h)u)$. The scale and effective gain are then unique, not
the baseline and gain separately. The roster list is finite, though not always a singleton.
A fourth difference identifies both integer sizes as well. The offset cancels throughout.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, gives the degree dependence of parity attenuation.
The shared-input bank census with an uncalibrated response is derived here. -/
theorem parity_overlap_bank_census (A B C : ℝ) (pA : 0 < A) (pB : 0 < B) (pC : 0 < C)
    (scatter : C * A < B ^ 2) :
    let h := C*A/B^2
    let D := fun (m n : ℕ) (t g : ℝ) =>
      let a := g*t*m/n; let b := a*t*((m:ℝ)-1)/((n:ℝ)-1)
      let c := b*t*((m:ℝ)-2)/((n:ℝ)-2)
      (a,b,c,c*t*((m:ℝ)-3)/((n:ℝ)-3))
    let fit := fun m n t g => 3≤m ∧ m<n ∧ 0<t ∧ 0<g ∧ (D m n t g).1=A ∧
      (D m n t g).2.1=B ∧ (D m n t g).2.2.1=C
    (∀ m n : ℕ,3≤m → m<n → let u := (m:ℝ)-1; let v := (n:ℝ)-1
      ((∃ t g,fit m n t g) ↔ u<1/(1-h) ∧ v=h*u/(1-(1-h)*u)) ∧
        ∀ t g,fit m n t g → t=B*v/(A*u) ∧ g=A*n/(t*m)) ∧
      ∀ m n t g M N T G,fit m n t g → fit M N T G → (D m n t g).2.2.2=(D M N T G).2.2.2 →
        m=M ∧ n=N ∧ t=T ∧ g=G := by
  intro h D fit
  have hp : 0<h := div_pos (mul_pos pC pA) (sq_pos_of_pos pB)
  have h1 : h<1 := (div_lt_one (sq_pos_of_pos pB)).mpr scatter
  have defh : h*B^2=C*A := div_mul_cancel₀ _ (sq_pos_of_pos pB).ne'
  have clear m n t g (f : fit m n t g) : g*t*m=A*n ∧ A*t*((m:ℝ)-1)=B*((n:ℝ)-1) ∧
      B*t*((m:ℝ)-2)=C*((n:ℝ)-2) := by
    obtain ⟨hm,mn,_,_,a,b,c⟩ := f; dsimp only [D] at a b c; rw [a] at b c; rw [b] at c
    have n4 : (4:ℝ)≤n := by exact_mod_cast (show 4≤n by omega)
    exact ⟨(div_eq_iff (by linarith only [n4])).mp a,(div_eq_iff (by linarith only [n4])).mp b,
      (div_eq_iff (by linarith only [n4])).mp c⟩
  constructor
  · intro m n hm mn u v
    have um : 0<u := by
      dsimp only [u]; have e : 3≤(m:ℝ) := by exact_mod_cast hm
      linarith
    have uv : u<v := by dsimp only [u,v]; exact sub_lt_sub_right (by exact_mod_cast mn) 1
    have vp := um.trans uv; have vv : 0<v-1 := by
      dsimp only [v]; have e : 4≤(n:ℝ) := by exact_mod_cast (show 4≤n by omega)
      linarith
    have posm : 0<(m:ℝ) := by dsimp only [u] at um; linarith
    have posn : 0<(n:ℝ) := by dsimp only [v] at vp; linarith
    have id t g (f : fit m n t g) : t=B*v/(A*u) ∧ g=A*n/(t*m) := by
      obtain ⟨one,two,_⟩ := clear _ _ _ _ f
      exact ⟨(eq_div_iff (mul_pos pA um).ne').mpr (by linear_combination two),
        (eq_div_iff (mul_pos f.2.2.1 posm).ne').mpr (by linear_combination one)⟩
    refine ⟨?_,id⟩; constructor
    · rintro ⟨t,g,f⟩; obtain ⟨_,two,three⟩ := clear _ _ _ _ f
      change A*t*u=B*v at two
      have eq : B*t*(u-1)=C*(v-1) := by dsimp only [u,v]; linear_combination three
      have cross : (1-(1-h)*u)*v=h*u := by
        apply mul_right_cancel₀ (sq_pos_of_pos pB).ne'
        linear_combination -A*u*eq+(u-1)*B*two+(v-1)*u*defh
      have den : 0<1-(1-h)*u := pos_of_mul_pos_left (cross ▸ mul_pos hp um) vp.le
      exact ⟨(lt_div_iff₀ (sub_pos.mpr h1)).mpr (by linarith only [den]),
        (eq_div_iff den.ne').mpr (by linear_combination cross)⟩
    · rintro ⟨lt,eq⟩; have den : 0<1-(1-h)*u := by
        nlinarith only [(lt_div_iff₀ (sub_pos.mpr h1)).mp lt]
      have cross := (eq_div_iff den.ne').mp eq
      let t := B*v/(A*u); let g := A*n/(t*m)
      have pt : 0<t := div_pos (mul_pos pB vp) (mul_pos pA um)
      have e : t*(A*u)=B*v := div_mul_cancel₀ _ (mul_pos pA um).ne'
      have f : g*(t*m)=A*n := div_mul_cancel₀ _ (mul_pos pt posm).ne'
      have a : g*t*m/n=A := (div_eq_iff posn.ne').mpr (by linear_combination f)
      have b : A*t*u/v=B := (div_eq_iff vp.ne').mpr (by linear_combination e)
      have c : B*t*(u-1)/(v-1)=C := (div_eq_iff vv.ne').mpr (by
        apply mul_right_cancel₀ (mul_pos pA um).ne'
        linear_combination B*(u-1)*e-B^2*cross+(v-1)*u*defh)
      refine ⟨t,g,hm,mn,pt,div_pos (mul_pos pA posn) (mul_pos pt posm),a,?_,?_⟩
      · change (g*t*m/n)*t*u/v=B; rw [a,b]
      · dsimp only [D]; rw [a,b]; convert c using 2 <;> dsimp [u,v] <;> ring
  · intro m n t g M N T G f F eq
    obtain ⟨a,b,c⟩ := clear _ _ _ _ f; obtain ⟨a',b',c'⟩ := clear _ _ _ _ F
    have ratios j (U V : ℝ) (p : U≠0) (e : U*t*((m:ℝ)-j)=V*((n:ℝ)-j))
        (e' : U*T*((M:ℝ)-j)=V*((N:ℝ)-j)) : t*((m:ℝ)-j)*((N:ℝ)-j)=T*((M:ℝ)-j)*((n:ℝ)-j) := by
      apply mul_left_cancel₀ p; linear_combination ((N:ℝ)-j)*e-((n:ℝ)-j)*e'
    have e1 := ratios 1 A B pA.ne' b b'; have e2 := ratios 2 B C pB.ne' c c'
    dsimp only [D] at eq
    change (D m n t g).2.2.1*t*((m:ℝ)-3)/((n:ℝ)-3)=(D M N T G).2.2.1*T*((M:ℝ)-3)/((N:ℝ)-3) at eq
    rw [f.2.2.2.2.2.2,F.2.2.2.2.2.2] at eq
    have hmn := f.1.trans_lt f.2.1; have hMN := F.1.trans_lt F.2.1
    have ne : (n:ℝ)-3≠0 := by exact_mod_cast (show (n:ℤ)-3≠0 by omega)
    have nE : (N:ℝ)-3≠0 := by exact_mod_cast (show (N:ℤ)-3≠0 by omega)
    have z := (div_eq_div_iff ne nE).mp eq
    have e3 : t*((m:ℝ)-3)*((N:ℝ)-3)=T*((M:ℝ)-3)*((n:ℝ)-3) := by
      apply mul_left_cancel₀ pC.ne'; linear_combination z
    have tt : t=T := by linear_combination e1/2-e2+e3/2
    subst T; have line i (e : t*((m:ℝ)-i)*((N:ℝ)-i)=t*((M:ℝ)-i)*((n:ℝ)-i)) :
        ((m:ℝ)-i)*((N:ℝ)-i)=((M:ℝ)-i)*((n:ℝ)-i) := by
      apply mul_left_cancel₀ f.2.2.1.ne'; linear_combination e
    have p := line 1 e1; have q := line 2 e2
    have cut : ((n:ℝ)-m)*((M:ℝ)-m)=0 := by linear_combination ((m:ℝ)-2)*p-((m:ℝ)-1)*q
    have Nm : M=m := by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp cut).resolve_left
      (sub_ne_zero.mpr (by exact_mod_cast f.2.1.ne')))
    subst M; have nN : (n:ℝ)=(N:ℝ) := by linarith only [p,q]
    have nEq : n=N := by exact_mod_cast nN
    subst N; have gm : t*(m:ℝ)≠0 := mul_ne_zero f.2.2.1.ne' (by positivity [f.1])
    exact ⟨rfl,rfl,rfl,mul_right_cancel₀ gm (by linear_combination a-a')⟩

end MathlibExt.Probability
