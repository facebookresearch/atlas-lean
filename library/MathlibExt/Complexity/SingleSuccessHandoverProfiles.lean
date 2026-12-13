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
open Set

/-- **An isolated success identifies the handover probabilities but not the failure scale.**
Start the two-state chain in its stationary distribution. Given the current state and the past,
draw a fresh emission with that state's failure probability, $u$ or $v$, where $0<u<v<1$.
A failure keeps the current state. On success make a fresh handover draw: the first source
hands over with probability $h$ and the second with probability $k$, both in $(0,1]$.
For a word with one success and $n$ failures, measure
the frequency at each success position relative to that at the boundary; the total word
frequency can be lost separately for each $n$. For $n=3,4$ these profiles identify $v/u$
and both handover probabilities. Conversely those three numbers determine every such
profile, at every length, even with different absolute failure probabilities. One ordinary
stationary success frequency fixes the remaining scale. In the formula below $a=1/h$,
$b=1/k$; stationarity makes the two directional handover flows equal. The regression uses
actual two-state emission and transition weights for two different failure scales.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate draws.
The stationary handover and isolated-success calibration is derived here. -/
theorem single_success_handover_profiles (u v U V a b A B : ℝ)
    (valid : 0 < u ∧ u < v ∧ v < 1) (rival : 0 < U ∧ U < V ∧ V < 1)
    (pos : 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ A ∧ 1 ≤ B) :
    let word := fun u v a b : ℝ => fun i j : ℕ =>
      a*u^(i+j)+b*v^(i+j)-(u^i-v^i)*(u^j-v^j)
    let read := fun u v a b i j => 1-word u v a b i j/word u v a b 0 (i+j)
    let same := fun i j => read u v a b i j=read U V A B i j
    let fit := same 1 2 ∧ same 1 3 ∧ same 2 2
    let freq := fun u v a b : ℝ => (a+b)/(a/(1-u)+b/(1-v))
    (fit ↔ v/u=V/U ∧ a=A ∧ b=B) ∧ (fit ↔ ∀ i j,same i j) ∧
      ((fit ∧ freq u v a b=freq U V A B) ↔ u=U ∧ v=V ∧ a=A ∧ b=B) := by
  intro word read same fit freq
  let z := v/u; let Z := V/U
  have pz : 1<z := (one_lt_div valid.1).mpr valid.2.1
  have pZ : 1<Z := (one_lt_div rival.1).mpr rival.2.1
  have pa := zero_lt_one.trans_le pos.1; have pb := zero_lt_one.trans_le pos.2.1
  have pA := zero_lt_one.trans_le pos.2.2.1; have pB := zero_lt_one.trans_le pos.2.2.2
  let obs := fun (z a b : ℝ) (i j : ℕ) => (z^i-1)*(z^j-1)/(a+b*z^(i+j))
  have norm (x y a b : ℝ) (px : 0<x) (py : 0<y) (pa : 0<a) (pb : 0<b) (i j : ℕ) :
      read x y a b i j=obs (y/x) a b i j := by
    let t := y/x; have pt : 0<t := div_pos py px; have eq : y=t*x := (div_mul_cancel₀ _ px.ne').symm
    change read x y a b i j=obs t a b i j; rw [eq]; dsimp only [read,word,obs]
    simp only [pow_zero,sub_self,zero_mul,sub_zero,zero_add,mul_pow,pow_add]
    field_simp [px.ne',(pow_pos px i).ne',(pow_pos px j).ne',
      (show 0<a+b*(t^i*t^j) by positivity).ne']; ring
  have translate i j : same i j ↔ obs z a b i j=obs Z A B i j := by
    dsimp only [same]; rw [norm u v a b valid.1 (valid.1.trans valid.2.1) pa pb,
      norm U V A B rival.1 (rival.1.trans rival.2.1) pA pB]
  have ratio (x a b : ℝ) (px : 1<x) (pa : 0<a) (pb : 0<b) :
      obs x a b 1 3/obs x a b 2 2=(1+x+x^2)/(1+x)^2 := by
    have xx : 0<x := zero_lt_one.trans px
    have nn : x^2-1≠0 := by nlinarith only [mul_pos (sub_pos.mpr px) (add_pos xx zero_lt_one)]
    dsimp only [obs]; norm_num only [Nat.reduceAdd,pow_one]
    field_simp [nn,(show 0<a+b*x^4 by positivity).ne',(show 0<1+x by positivity).ne']; ring
  have exactFit : fit ↔ z=Z ∧ a=A ∧ b=B := by
    constructor
    · rintro ⟨r,s,t⟩; replace r := (translate 1 2).mp r; replace s := (translate 1 3).mp s
      replace t := (translate 2 2).mp t
      have e := ratio z a b pz pa pb; rw [s,t,ratio Z A B pZ pA pB] at e
      have eq := (div_eq_div_iff (by positivity : (1+Z)^2≠0) (by positivity : (1+z)^2≠0)).mp e
      have sep : (Z-z)*(Z*z-1)=0 := by linear_combination eq
      have zz : Z=z := sub_eq_zero.mp ((mul_eq_zero.mp sep).resolve_right (by
        nlinarith only [mul_pos (sub_pos.mpr pZ) (sub_pos.mpr pz),pz,pZ]))
      rw [zz] at r s; have zpos := zero_lt_one.trans pz
      have recover (n : ℕ) (nn : 0<n) (h : obs z a b 1 n=obs z A B 1 n) :
          a+b*z^(1+n)=A+B*z^(1+n) := by
        dsimp only [obs] at h; simp only [pow_one] at h
        have e := (div_eq_div_iff (by positivity : a+b*z^(1+n)≠0)
          (by positivity : A+B*z^(1+n)≠0)).mp h
        exact mul_left_cancel₀ (mul_ne_zero (sub_pos.mpr pz).ne'
          (sub_pos.mpr (one_lt_pow₀ pz nn.ne')).ne') e.symm
      have c := recover 2 (by decide) r; have d := recover 3 (by decide) s
      have bb : b=B := by
        apply mul_right_cancel₀ (mul_pos (pow_pos zpos 3) (sub_pos.mpr pz)).ne'
        linear_combination d-c
      exact ⟨zz.symm,by rw [bb] at c; linarith only [c],bb⟩
    · rintro ⟨zz,rfl,rfl⟩; exact ⟨(translate ..).mpr (by rw [zz]),
        (translate ..).mpr (by rw [zz]),
        (translate ..).mpr (by rw [zz])⟩
  have extend (h : fit) i j : same i j := by
    obtain ⟨zz,rfl,rfl⟩ := exactFit.mp h; apply (translate i j).mpr; rw [zz]
  refine ⟨exactFit,⟨extend,fun h => ⟨h 1 2,h 1 3,h 2 2⟩⟩,?_⟩; constructor
  · rintro ⟨h,f⟩; obtain ⟨zz,rfl,rfl⟩ := exactFit.mp h
    have e : v*U=V*u := (div_eq_div_iff valid.1.ne' rival.1.ne').mp zz
    have uniq (u v U V : ℝ) (l : u<U) (r : v<V) (v1 : v<1) (V1 : V<1) (u1 : u<1) (U1 : U<1) :
        freq U V a b<freq u v a b := by
      have l' := div_lt_div_of_pos_left pa (sub_pos.mpr U1) (sub_lt_sub_left l 1)
      have r' := div_lt_div_of_pos_left pb (sub_pos.mpr V1) (sub_lt_sub_left r 1)
      exact div_lt_div_of_pos_left (add_pos pa pb) (add_pos (div_pos pa (sub_pos.mpr u1))
        (div_pos pb (sub_pos.mpr v1))) (add_lt_add l' r')
    rcases lt_trichotomy u U with l|l|l
    · have vlt : v<V := by
        apply lt_of_mul_lt_mul_right (a:=u) _ valid.1.le
        nlinarith only [e,mul_pos (valid.1.trans valid.2.1) (sub_pos.mpr l)]
      exact ((uniq _ _ _ _ l vlt valid.2.2 rival.2.2 (valid.2.1.trans valid.2.2)
        (rival.2.1.trans rival.2.2)).ne f.symm).elim
    · subst U; exact ⟨rfl,mul_right_cancel₀ valid.1.ne' e,rfl,rfl⟩
    · have vlt : V<v := by
        apply lt_of_mul_lt_mul_right (a:=U) _ rival.1.le
        nlinarith only [e,mul_pos (rival.1.trans rival.2.1) (sub_pos.mpr l)]
      exact ((uniq _ _ _ _ l vlt rival.2.2 valid.2.2 (rival.2.1.trans rival.2.2)
        (valid.2.1.trans valid.2.2)).ne f).elim
  · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨exactFit.mpr ⟨rfl,rfl,rfl⟩,rfl⟩

end MathlibExt.Probability
