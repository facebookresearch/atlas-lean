/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private lemma sumQuotients (N : ℕ) (hN : 0 < N) (a : ℕ) :
    (∑ z∈range N,(a+z)/N)=a := by
  induction a with
  | zero => apply sum_eq_zero; intro z hz; simp [Nat.div_eq_of_lt (mem_range.mp hz)]
  | succ a ih =>
    let g := fun z => (a+z)/N
    have eq := (sum_range_succ' g N).symm.trans (sum_range_succ g N)
    dsimp only [g] at eq; simp only [Nat.add_zero,Nat.add_div_right _ hN,ih] at eq
    simpa only [Nat.succ_add, Nat.add_succ] using (show (∑ k∈range N,(a+(k+1))/N)=a+1 by omega)

/-- **One cyclic offset minimizes the count variance of every contiguous bit block.**
Specify probabilities by integer cumulative counts $C_k$ with successive increments in
$[0,N]$ for a positive denominator $N$. Draw one uniform offset $z$ in $0,\ldots,N-1$ and
output successive differences of $\lfloor(C_k+z)/N\rfloor$. These are bits with the right
margins. For each contiguous block its count takes only the floor of its mean or that floor
plus one. Its variance is $r(1-r)$ for fractional part $r$ of the block mean. Any sampler
with the same marginal counts on $N$ equiprobable seeds has this variance plus the average
of $(H-q)(H-q-1)$, where $H$ is its block count and $q$ the floor of its mean.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, relates several ways of sampling bits,
including levels along a path. The cyclic-offset construction and its exact marginals are
ordered systematic sampling with unequal probabilities, which Y. Tillé, *Sampling Algorithms*,
Springer, 2006, §7.1, p. 124, attributes to Madow (1949). The block-count and variance clauses
are proved here, without a claim that they are new. -/
theorem cyclic_offset_block_variance (N : ℕ) (hN : 0 < N) (C : ℕ → ℕ) (mono : Monotone C)
    (step : ∀ i, C (i + 1) - C i ≤ N) :
    let X := fun i z => (C (i+1)+z)/N-(C i+z)/N
    let H := fun (Y : ℕ → ℕ → ℕ) l r z => ∑ i∈Ico l r,Y i z
    let valid := fun Y : ℕ → ℕ → ℕ => (∀ i z,z<N → Y i z≤1) ∧
      ∀ i,(∑ z∈range N,Y i z)=C (i+1)-C i
    let E := fun f : ℕ → ℝ => (∑ z∈range N,f z)/(N:ℝ)
    valid X ∧ ∀ l r : ℕ,l≤r →
      let D := C r-C l; let q := D/N; let m := (D:ℝ)/N; let v := (m-q)*(1-(m-q))
      (∀ z,H X l r z=q ∨ H X l r z=q+1) ∧ E (fun z => ((H X l r z:ℝ)-m)^2)=v ∧
        ∀ Y,valid Y →
          E (fun z => ((H Y l r z:ℝ)-m)^2)=v+E (fun z => ((H Y l r z:ℝ)-q)*(H Y l r z-(q:ℝ)-1)) ∧
          v≤E (fun z => ((H Y l r z:ℝ)-m)^2) := by
  classical
  intro X H valid E
  have inc l r (h : l≤r) z : (C l+z)/N≤(C r+z)/N :=
    Nat.div_le_div_right (Nat.add_le_add_right (mono h) z)
  have telescope (g : ℕ → ℕ) (hg : Monotone g) l r (le : l≤r) :
      (∑ k∈Ico l r,(g (k+1)-g k))=g r-g l := by
    induction r,le using Nat.le_induction with
    | base => simp
    | succ r le ih =>
      rw [sum_Ico_succ_top le,ih]
      change g r-g l+(g (r+1)-g r)=g (r+1)-g l
      have h₁ := hg le; have h₂ : g r≤g (r+1) := hg (Nat.le_succ r); omega
  have near l r (le : l≤r) z :
      let d := C r-C l; (C r+z)/N-(C l+z)/N=d/N ∨ (C r+z)/N-(C l+z)/N=d/N+1 := by
    intro d; have rep : C r+z=(C l+z)+d := by dsimp only [d]; have := mono le; omega
    have eq := Nat.add_div (a := C l+z) (b := d) hN
    rw [←rep] at eq; simp only [eq]; split_ifs <;> simp [Nat.add_assoc]
  have good : valid X := by
    constructor
    · intro i z _; change (C (i+1)+z)/N-(C i+z)/N≤1
      have le : C (i+1)+z≤(C i+z)+N := by have := step i; omega
      have order : (C (i+1)+z)/N≤((C i+z)+N)/N := Nat.div_le_div_right le
      rw [Nat.add_div_right _ hN] at order; omega
    · intro i; dsimp only [X]
      rw [sum_tsub_distrib _ (fun z _ => inc i (i+1) (Nat.le_succ i) z),
        sumQuotients N hN,sumQuotients N hN]
  refine ⟨good,?_⟩; intro l r le D q m v
  have adj z : H X l r z=q ∨ H X l r z=q+1 := by
    dsimp only [H,X]; rw [telescope (fun i => (C i+z)/N) (fun i j le => inc i j le z) l r le]
    exact near l r le z
  have sumY Y (ok : valid Y) : (∑ z∈range N,H Y l r z)=D := by
    dsimp only [H]; rw [sum_comm]; simp_rw [ok.2]; exact telescope C mono l r le
  have moment Y (ok : valid Y) : E (fun z => ((H Y l r z:ℝ)-m)^2)=
      v+E (fun z => ((H Y l r z:ℝ)-q)*(H Y l r z-(q:ℝ)-1)) := by
    have id z : ((H Y l r z:ℝ)-m)^2=((H Y l r z:ℝ)-q)*(H Y l r z-(q:ℝ)-1)+
        (2*q+1-2*m)*(H Y l r z:ℝ)+(m^2-(q:ℝ)^2-q) := by ring
    have mean : (∑ z∈range N,(H Y l r z:ℝ))=D := by exact_mod_cast sumY Y ok
    dsimp only [E]
    simp_rw [id,sum_add_distrib,←mul_sum,mean,sum_const,card_range,nsmul_eq_mul]
    dsimp only [v,m]; field_simp [(Nat.cast_pos.mpr hN : 0<(N:ℝ)).ne']; ring
  have opt := moment X good
  have van z : ((H X l r z:ℝ)-q)*(H X l r z-(q:ℝ)-1)=0 := by
    rcases adj z with a|a <;> simp [a]
  refine ⟨adj,by simpa [van,E] using opt,?_⟩
  intro Y ok; refine ⟨moment Y ok,?_⟩; rw [moment Y ok]; apply le_add_of_nonneg_right
  apply div_nonneg _ (Nat.cast_nonneg _); apply sum_nonneg; intro z _
  by_cases low : H Y l r z≤q
  · have h : (H Y l r z:ℝ)≤q := by exact_mod_cast low
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (by linarith)
  · have h : (q:ℝ)+1≤H Y l r z := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge low)
    exact mul_nonneg (by linarith) (by linarith)

end MathlibExt.Probability
