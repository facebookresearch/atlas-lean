/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Three all-success rates identify a beta panel with an inactive fraction.**
Assume a strictly positive active fraction $f≤1$, so the depth-one and depth-two rates
are positive. An item has zero success probability when inactive. Among active items the beta shape
parameters are positive, and replicate answers are independent conditional on the item bias.
From the all-success fractions at depths one, two and three, form the two successive ratios
$u,v$. They are feasible exactly when $0<u<v<1$, $v(1+u)<2u$, and the inferred active
fraction is at most one. Every feasible triple determines both beta shapes and the active
fraction uniquely, and therefore fixes the all-success probability of a fourth replicate.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662 (conditional Bernoulli samples).
Proved here: the inactive beta-mixture inverse and feasibility test from replicate moments.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem inactive_beta_panel_identification (m n k : ℝ) (mp : 0 < m) (np : 0 < n) :
    let u := n/m; let v := k/n
    let S := (1+u-2*v)/(v-u); let A := u*(S+1)-1; let B := S-A; let F := m*S/A
    let fits := fun (a b f : ℝ) => 0<a ∧ 0<b ∧ 0<f ∧ f≤1 ∧ m=f*a/(a+b) ∧
      n=m*(a+1)/(a+b+1) ∧ k=n*(a+2)/(a+b+2)
    let feas := u<v ∧ v<1 ∧ v*(1+u)<2*u ∧ F≤1
    ((∃ a b f,fits a b f) ↔ feas) ∧ (feas → fits A B F) ∧
      ∀ a b f,fits a b f → a=A ∧ b=B ∧ f=F ∧ k*(a+3)/(a+b+3)=k*(A+3)/(S+3) := by
  intro u v S A B F fits feas
  have up : 0<u := div_pos np mp
  have uniq a b f (h : fits a b f) : a=A ∧ b=B ∧ f=F ∧ feas := by
    obtain ⟨ap,bp,fp,fu,one,two,three⟩ := h
    have e : u*(a+b+1)=a+1 := by dsimp only [u]; rw [two]; field_simp
    have g : v*(a+b+2)=a+2 := by dsimp only [v]; rw [three]; field_simp
    have vu : v<1 := by
      by_contra! no
      nlinarith only [g,bp,mul_nonneg (by linarith : 0≤v-1) (by positivity : 0≤a+b+2)]
    have id : (v-u)*(a+b+1)=1-v := by linarith only [e,g]
    have lt : u<v := by
      by_contra! no
      nlinarith only [id,vu,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr no)
        (by positivity : 0≤a+b+1)]
    have size : a+b=S := (eq_div_iff (sub_pos.mpr lt).ne').mpr (by linarith only [id])
    have shape : a=A := by dsimp only [A]; rw [←size]; linarith only [e]
    have rest : b=B := by dsimp only [B]; rw [←size,←shape]; ring
    have mix : f=F := by dsimp only [F]; rw [←size,←shape]; apply (eq_div_iff ap.ne').mpr
                         linarith only [(eq_div_iff (by positivity : a+b≠0)).mp one]
    have lim : v*(1+u)<2*u := by
      have j : a*(v-u)=2*u-v*(1+u) := by linear_combination u*id-(v-u)*e
      nlinarith only [j,mul_pos ap (sub_pos.mpr lt)]
    exact ⟨shape,rest,mix,lt,vu,lim,mix ▸ fu⟩
  have build (h : feas) : fits A B F := by
    obtain ⟨lt,vu,cap,fu⟩ := h; have delta := sub_pos.mpr lt
    have e : S*(v-u)=1+u-2*v := (div_mul_cancel₀ _ delta.ne')
    have e1 : (S+1)*(v-u)=1-v := by linarith only [e]
    have spos : 0<S+1 := by
      by_contra! no
      nlinarith only [e1,vu,mul_nonpos_of_nonpos_of_nonneg no delta.le]
    have uu := lt.trans vu
    have posA : 0<A := by
      dsimp only [A]; by_contra! no
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg no delta.le,e1,cap,
                             congrArg (fun z : ℝ => u*z) e1]
    have posB : 0<B := by dsimp only [B,A]; nlinarith only [mul_pos (sub_pos.mpr uu) spos]
    have sum : A+B=S := by dsimp only [B]; ring
    have posS : 0<S := sum ▸ add_pos posA posB
    refine ⟨posA,posB,div_pos (mul_pos mp posS) posA,fu,?_,?_,?_⟩
    · rw [sum]; dsimp only [F]; field_simp
    · rw [sum]; apply (eq_div_iff spos.ne').mpr
      have j : A+1=u*(S+1) := by dsimp only [A]; ring
      rw [j]; dsimp only [u]; field_simp
    · rw [sum]; apply (eq_div_iff (by positivity : S+2≠0)).mpr
      have j : A+2=v*(S+2) := by dsimp only [A]; linarith only [e1]
      rw [j]; dsimp only [v]; field_simp
  refine ⟨⟨?_,fun h => ⟨A,B,F,build h⟩⟩,build,?_⟩
  · rintro ⟨a,b,f,h⟩; exact (uniq a b f h).2.2.2
  · intro a b f h; obtain ⟨rfl,rfl,rfl,_⟩ := uniq a b f h
    refine ⟨rfl,rfl,rfl,?_⟩; dsimp only [B]; ring

end InformationTheory
