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
open Finset Set
open scoped BigOperators

/-- **Sparse longitudinal moments identify a noisy single-onset curve.**
A hidden state turns on once. Given its onset time, distinct binary readings are
independent with response probabilities $a$ before onset and $b>a$ afterwards. At
time $t$ write $F_t$ for the probability of having turned on. For $i<j<k$, assume
$F_i>0$ and $F_j<F_k$. The mean curve and the two cross-time covariances $C_{ij},C_{ik}$
uniquely determine both emission probabilities and every $F_t$. No pure pre-onset or
post-onset observation time is required. Times or subjects need not be equally spaced.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, specifies independent binary coordinates with
individual biases. Joint recovery of two unknown response levels and all onset probabilities
from sparse longitudinal moments is proved here. -/
theorem noisy_onset_moment_inverse (a b : ℝ) (ab : a < b) (F : ℕ → ℝ) (i j k : ℕ)
    (ij : i < j) (jk : j < k) (pi : 0 < F i) (grow : F j < F k) :
    let M := fun (p q : ℝ) (G : ℕ → ℝ) t => (1-G t)*p+G t*q
    let J := fun (p q : ℝ) (G : ℕ → ℝ) h l =>
      if h<l then G h*q^2+(G l-G h)*p*q+(1-G l)*p^2 else 0
    let C := fun p q G h l => J p q G h l-M p q G h*M p q G l
    let m := M a b F; let u := C a b F i j; let v := C a b F i k
    let d := (u-v)/(m k-m j); let A := m i-d; let B := m j+u/d
    A=a ∧ B=b ∧ (∀ l,(m l-A)/(B-A)=F l) ∧ ∀ p q G,
      (M p q G=m ∧ C p q G i j=u ∧ C p q G i k=v) ↔ (p=a ∧ q=b ∧ G=F) := by
  intro M J C m u v d A B
  have fac p q G h l (lt : h<l) : C p q G h l=(M p q G h-p)*(q-M p q G l) := by
    dsimp only [C,J,M]; rw [ite_eq_left lt]; ring
  have sep : 0<m k-m j := by
    dsimp only [m,M]; nlinarith only [mul_pos (sub_pos.mpr ab) (sub_pos.mpr grow)]
  have gap : d=m i-a := by
    apply (div_eq_iff sep.ne').mpr; dsimp only [u,v]
    rw [fac _ _ _ _ _ ij,fac _ _ _ _ _ (ij.trans jk)]; dsimp only [m]; ring
  have pd : 0<d := by rw [gap]; dsimp only [m,M]; nlinarith only [mul_pos pi (sub_pos.mpr ab)]
  have one : A=a := by dsimp only [A]; rw [gap]; ring
  have two : B=b := by dsimp only [B,u]; rw [fac _ _ _ _ _ ij,←gap]; field_simp [pd.ne']; ring
  have inv l : (m l-A)/(B-A)=F l := by
    rw [one,two]; apply (div_eq_iff (sub_pos.mpr ab).ne').mpr; dsimp only [m,M]; ring
  refine ⟨one,two,inv,fun p q G => ⟨?_,?_⟩⟩
  · rintro ⟨eq,c1,c2⟩; rw [fac _ _ _ _ _ ij,eq] at c1; rw [fac _ _ _ _ _ (ij.trans jk),eq] at c2
    have pe : d=m i-p := (div_eq_iff sep.ne').mpr (by linarith only [c1,c2])
    have e : p=a := by linarith only [pe,gap]
    have qe : q=b := by
      apply mul_left_cancel₀ pd.ne'; dsimp only [B] at two; rw [←pe] at c1
      field_simp [pd.ne'] at two; linarith only [c1,two]
    subst p; subst q; refine ⟨rfl,rfl,funext fun l => ?_⟩; have z := congrFun eq l
    dsimp only [M,m] at z; apply mul_left_cancel₀ (sub_pos.mpr ab).ne'; linarith only [z]
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

end MathlibExt.Probability
