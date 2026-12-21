/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FDivergence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi

namespace InformationTheory

open Finset Real MathlibExt.InformationTheory.FDivergence

/-- **The all-erased mask gives the sharp block erasure contraction factor.**
Encode a finite source into length-$n$ words over a finite alphabet. Each coordinate is erased
independently with probability $t\in[0,1]$; the receiver knows which coordinates remain. For
a source law $P$ and a strictly positive reference law $Q$, the mean divergence of the
revealed data conditional on the mask is at most $(1-t^n)D_f(P\Vert Q)$, for every convex
real generator on nonnegative arguments with $f(1)=0$. Here $D_f$ sums $Q f(P/Q)$ over the
alphabet. Since the mask has the same law in both experiments, the conditional mean is the
joint output divergence. Equality holds if each coordinate determines the source symbol,
in particular for repetition encoding. The source alphabet is nonempty.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.3, Corollary 33.9 and its erasure sharpness statement, pp. 636–637,
for the KL case. The generator extension is proved for the stated finite experiment.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem erasure_mask_contraction {Z X : Type*} [Fintype Z] [Fintype X]
    [DecidableEq X] (n : ℕ) (w : Z → Fin n → X) (P Q : Z → ℝ) (hp : ∀ z, 0 ≤ P z)
    (hq : ∀ z, 0 < Q z) (pn : ∑ z, P z = 1) (qn : ∑ z, Q z = 1) (f : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ici 0) f) (f1 : f 1 = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    let r := fun b : Fin n → Bool => ∏ i, if b i then 1-t else t
    let g := fun (b : Fin n → Bool) z i => if b i then some (w z i) else none
    let D := fun b => fDiv f (lump (g b) P) (lump (g b) Q)
    let joint := fun (T : Z → ℝ) (y : (Fin n → Bool) × (Fin n → Option X)) =>
      r y.1*lump (g y.1) T y.2
    fDiv f (joint P) (joint Q) = (∑ b, r b*D b) ∧ (∑ b, r b*D b) ≤ (1-t^n)*fDiv f P Q ∧
      ((∀ i, Function.Injective (fun z => w z i)) → (∑ b, r b*D b) = (1-t^n)*fDiv f P Q) := by
  classical
  intro r g D joint
  constructor
  · dsimp only [joint,fDiv]; rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro b _
    dsimp only [D,fDiv]; rw [mul_sum]; apply sum_congr rfl; intro y _
    by_cases h : r b=0
    · simp [h]
    · rw [mul_div_mul_left _ _ h]; ring
  let empty := fun _ : Fin n => false
  have norm : ∑ b, r b=1 := by
    dsimp only [r]; rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Bool) => if a then 1-t else t)]
    simp
  have r0 b : 0 ≤ r b := prod_nonneg fun i _ => by cases h : b i <;> simp [ht.1,ht.2]
  have re : r empty = t^n := by simp [r,empty]
  have ce : D empty=0 := by
    have law (A : Z → ℝ) (an : ∑ z, A z=1) y : lump (g empty) A y =
        if (fun _ => none)=y then 1 else 0 := by
      by_cases h : (fun _ : Fin n => (none : Option X))=y <;> simp [lump,g,empty,h,an]
    dsimp only [D,fDiv]; simp_rw [law P pn,law Q qn]
    apply sum_eq_zero; intro y _; split <;> simp [f1]
  have inj {b} (h : Function.Injective (g b)) : D b = fDiv f P Q := by
    have e (a : Z → ℝ) z : lump (g b) a (g b z)=a z := by
      simp [lump,h.eq_iff,Finset.sum_filter]
    dsimp only [D,fDiv]; rw [← sum_subset (s₁ := univ.image (g b)) (s₂ := univ) (subset_univ _)]
    · rw [Finset.sum_image (fun _ _ _ _ eq => h eq)]; simp only [e]
    · intro y _ hy; have nonez z : g b z ≠ y := fun he => hy (mem_image.mpr ⟨z,mem_univ _,he⟩)
      simp [lump,nonez]
  have weight : (∑ b, if b=empty then 0 else r b) = 1-t^n := by
    have h b : (if b=empty then 0 else r b)+(if b=empty then r empty else 0) = r b := by
      split <;> simp_all
    have h' := sum_congr (s₁ := univ) rfl fun b _ => h b
    rw [sum_add_distrib,norm] at h'; simp [re] at h'; linarith
  let bound := (1-t^n)*fDiv f P Q
  have eq : bound = ∑ b, (if b=empty then 0 else r b)*fDiv f P Q := by
    dsimp [bound]; rw [← sum_mul,weight]
  dsimp only [bound] at eq
  constructor
  · rw [eq]; apply sum_le_sum; intro b _; by_cases h : b=empty
    · simp [h,ce]
    · simp only [h,ite_false]; exact mul_le_mul_of_nonneg_left (fDiv_map_le hf hp hq (g b)) (r0 b)
  · intro H; rw [eq]; apply sum_congr rfl; intro b _; by_cases h : b=empty
    · simp [h,ce]
    · have ex : ∃ i, b i=true := by by_contra! he; apply h; funext i; simpa [empty] using he i
      obtain ⟨i,hi⟩ := ex; have gb : Function.Injective (g b) := by
        intro z z' eq'; apply H i; have hh := congrFun eq' i; simpa [g,hi] using hh
      simp [h,inj gb]

end InformationTheory
