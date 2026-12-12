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

private noncomputable def binAvg (p : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  Nat.rec (fun a : ℕ → ℝ => a 0)
    (fun _ prev a => (1-p)*prev a+p*prev (fun j => a (j+1))) n f

private theorem avg_linear (p A B : ℝ) (n : ℕ) (f h : ℕ → ℝ) :
    binAvg p n (fun j => A*f j+B*h j)=A*binAvg p n f+B*binAvg p n h := by
  induction n generalizing f h with
  | zero => rfl
  | succ n ih =>
    change (1-p)*binAvg p n _+p*binAvg p n _=_
    rw [ih f h,ih (fun j => f (j+1)) (fun j => h (j+1))]; dsimp only [binAvg,Nat.rec]; ring

private theorem size_shift (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    binAvg p (n+1) (fun j => j*f j)=((n:ℝ)+1)*p*binAvg p n (fun j => f (j+1)) := by
  induction n generalizing f with
  | zero => simp [binAvg]
  | succ n ih =>
    let g := fun j => f (j+1)
    have shift : (fun j : ℕ => ((j+1:ℕ):ℝ)*f (j+1))=fun j => 1*(j*g j)+1*g j := by
      funext j; dsimp only [g]; push_cast; ring
    change (1-p)*binAvg p (n+1) _+p*binAvg p (n+1) _=_
    rw [ih f,shift,avg_linear,ih g]; dsimp only [binAvg,Nat.rec,g]; push_cast; ring

/-- **Bias of the naive pooled proportion after a count-based pilot stop.**
After $n+1$ independent Bernoulli($p$) pilot trials, stop with probability $h_j\in[0,1]$ if
there were $j$ successes; otherwise take another $m$ independent Bernoulli($p$) trials,
independent of the pilot and of the stopping decision. The expected pooled proportion
minus $p$ is $m p(1-p)/(n+1+m)$ times the mean increment $h_{j+1}-h_j$ under $n$ independent
Bernoulli($p$) trials. For a nondecreasing rule, positive follow-up size and interior
$p$, the bias vanishes exactly when all stopping probabilities on the support are equal.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, pp. 662–663 (estimation from Bernoulli trials).
Proved here: the two-stage stop-bias identity and the monotone-rule equality criterion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binomial_pilot_stop_bias (p : ℝ) (n m : ℕ) (hm : 0 < m) (hp : p ∈ Set.Ioo 0 1)
    (h : ℕ → ℝ) :
    let E := fun (k : ℕ) (f : ℕ → ℝ) => Nat.rec (fun a : ℕ → ℝ => a 0)
      (fun _ prev a => (1-p)*prev a+p*prev (fun j => a (j+1))) k f
    let N := (n:ℝ)+1
    let bias := E (n+1) (fun j => h j*j/N+(1-h j)*(j+m*p)/(N+m))-p
    bias=m/(N+m)*p*(1-p)*E n (fun j => h (j+1)-h j) ∧
      ((∀ j≤n,h j≤h (j+1)) → 0≤bias ∧ (bias=0 ↔ ∀ j≤n,h j=h (j+1))) := by
  intro E N bias
  have mass k : binAvg p k (fun _ => 1)=1 := by
    induction k with
    | zero => rfl
    | succ k ih => change (1-p)*binAvg p k (fun _ => 1)+p*binAvg p k (fun _ => 1)=1
                   rw [ih]; ring
  have first := size_shift p n (fun _ => 1); simp only [mul_one,mass] at first
  let A := (m:ℝ)/(N*(N+m)); let B := -(m*p)/(N+m)
  have pos : 0<N := by dsimp [N]; positivity
  have den : 0<N+m := by positivity
  have pt (j : ℕ) : h j*j/N+(1-h j)*(j+m*p)/(N+m)=
      1*(A*(j*h j)+B*h j)+1*((1/(N+m))*j+((m*p)/(N+m))*1) := by
    dsimp only [A,B]; field_simp [pos.ne',den.ne']; ring
  have delta := avg_linear p 1 (-1) n (fun j => h (j+1)) h
  have dif : binAvg p n (fun j => h (j+1)-h j)=binAvg p n (fun j => h (j+1))-binAvg p n h := by
    simpa only [one_mul,neg_one_mul,←sub_eq_add_neg] using delta
  have id : bias=m/(N+m)*p*(1-p)*E n (fun j => h (j+1)-h j) := by
    dsimp only [bias]; change binAvg p (n+1) _-p=_*binAvg p n _
    simp_rw [pt]; rw [avg_linear,avg_linear,avg_linear,size_shift,first,mass,dif]
    change _*(_+B*((1-p)*binAvg p n h+p*binAvg p n (fun j => h (j+1))))+_-p=_
    dsimp only [A,B,N]; field_simp; ring
  have faithful (k : ℕ) (f : ℕ → ℝ) (nn : ∀ j≤k,0≤f j) :
      0≤binAvg p k f ∧ (binAvg p k f=0 ↔ ∀ j≤k,f j=0) := by
    induction k generalizing f with
    | zero => simp [binAvg,nn]
    | succ k ih =>
      have a := ih f (fun j hj => nn j (by omega))
      have b := ih (fun j => f (j+1)) (fun j hj => nn _ (by omega))
      let g := fun j => f (j+1)
      change 0≤(1-p)*binAvg p k f+p*binAvg p k g ∧ ((1-p)*binAvg p k f+p*binAvg p k g=0 ↔ _)
      have qp := sub_pos.mpr hp.2
      refine ⟨add_nonneg (mul_nonneg qp.le a.1) (mul_nonneg hp.1.le b.1),?_⟩
      rw [add_eq_zero_iff_of_nonneg (mul_nonneg qp.le a.1) (mul_nonneg hp.1.le b.1),mul_eq_zero,
        or_iff_right qp.ne',mul_eq_zero,or_iff_right hp.1.ne',a.2,b.2]
      constructor
      · intro both j le; cases j with
        | zero => exact both.1 0 (by omega)
        | succ j => exact both.2 j (by omega)
      · intro all; exact ⟨fun j le => all _ (by omega),fun j le => all _ (by omega)⟩
  refine ⟨id,?_⟩; intro mono
  have d := faithful n (fun j => h (j+1)-h j) (fun j le => sub_nonneg.mpr (mono j le))
  have cp : 0<(m:ℝ)/(N+m)*p*(1-p) :=
    mul_pos (mul_pos (div_pos (by exact_mod_cast hm) den) hp.1) (sub_pos.mpr hp.2)
  rw [id]; refine ⟨mul_nonneg cp.le d.1,?_⟩
  rw [mul_eq_zero,or_iff_right cp.ne',show E n _=binAvg p n _ from rfl,d.2]
  simp [eq_comm,sub_eq_zero]

end InformationTheory
