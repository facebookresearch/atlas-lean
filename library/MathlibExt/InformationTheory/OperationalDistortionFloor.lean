/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

namespace InformationTheory

open Finset

private lemma blockGap {A : Type*} {n : ℕ} (d : A → A → ℝ) {b δ : ℝ}
    (diag : ∀ a, d a a = b) (hδ : 0 ≤ δ) (sep : ∀ a c, a ≠ c → b + δ ≤ d a c)
    (x y : Fin n → A) : 0 ≤ (∑ i, (d (x i) (y i) - b)) ∧
      (x ≠ y → δ ≤ ∑ i, (d (x i) (y i) - b)) := by
  have pos i : 0 ≤ d (x i) (y i) - b := by
    by_cases e : x i = y i
    · rw [e, diag, sub_self]
    · linarith [sep _ _ e]
  refine ⟨sum_nonneg (fun i _ => pos i), ?_⟩
  intro ne; obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  exact le_trans (by linarith [sep _ _ hi] : δ ≤ d (x i) (y i) - b)
    (single_le_sum (fun j _ => pos j) (mem_univ i))

/-- **At the distortion floor a full-support source needs a separate message for every word.**
Suppose a correct symbol costs $b$, every incorrect one costs at least $b+\delta$ with
$\delta>0$, and every length-$n$ word has probability at least $m>0$. For a deterministic
code on $M$ messages, expected total excess above $nb$ is at least
$m\delta\max\{|A|^n-M,0\}$. Zero excess is attainable exactly when $M\ge|A|^n$.
The source need not be memoryless, and no positivity assumption on $b$ is needed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.5, p. 546, asks for the operational rate at the
minimum distortion and its right limit for a full-support iid source. The finite-block gap
bound and exact code size are proved here; no right-limit formula is asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem operational_distortion_floor {A : Type*} [Fintype A] {n M : ℕ}
    (p : PMF (Fin n → A)) (d : A → A → ℝ) {b δ m : ℝ}
    (hm : 0 < m) (hp : ∀ x, m ≤ (p x).toReal) (hδ : 0 < δ)
    (hd : ∀ a, d a a = b) (hsep : ∀ a c, a ≠ c → b + δ ≤ d a c) :
    let L := fun (f : (Fin n → A) → Fin M) (g : Fin M → Fin n → A) =>
      ∑ x : Fin n → A, (p x).toReal * ∑ i, (d (x i) (g (f x) i) - b)
    (∀ f g, (((Fintype.card A) ^ n - M : ℕ) : ℝ) * (m * δ) ≤ L f g) ∧
      ((∃ f g, L f g ≤ 0) ↔ (Fintype.card A) ^ n ≤ M) := by
  classical
  intro L
  have bound (f : (Fin n → A) → Fin M) (g : Fin M → Fin n → A) :
      (((Fintype.card A) ^ n - M : ℕ) : ℝ) * (m * δ) ≤ L f g := by
    let v := fun x : Fin n → A => (p x).toReal * ∑ i, (d (x i) (g (f x) i) - b)
    have gap x := blockGap d hd hδ.le hsep x (g (f x))
    let S := univ.image g
    have size : S.card ≤ M := by simpa [S] using (card_image_le (s := univ) (f := g))
    have miss : Fintype.card A ^ n - M ≤ Sᶜ.card := by
      rw [card_compl, Fintype.card_fun, Fintype.card_fin]; omega
    calc _ ≤ (Sᶜ.card : ℝ) * (m * δ) :=
           mul_le_mul_of_nonneg_right (by exact_mod_cast miss) (mul_nonneg hm.le hδ.le)
         _ = ∑ _x ∈ Sᶜ, m * δ := by simp [nsmul_eq_mul]
         _ ≤ ∑ x ∈ Sᶜ, v x := by
           apply sum_le_sum; intro x hx
           have ne : x ≠ g (f x) := fun e => (mem_compl.mp hx) (mem_image.mpr ⟨_,mem_univ _,e.symm⟩)
           exact mul_le_mul (hp x) ((gap x).2 ne) hδ.le ENNReal.toReal_nonneg
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
           mul_nonneg ENNReal.toReal_nonneg (gap x).1
  refine ⟨bound, ?_⟩
  constructor
  · rintro ⟨f,g,h⟩; by_contra! ne
    have z : (0:ℝ) < (((Fintype.card A)^n-M : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ne
    exact (mul_pos z (mul_pos hm hδ)).not_ge ((bound f g).trans h)
  · intro h
    have size : Fintype.card (Fin n → A) ≤ Fintype.card (Fin M) := by
      simpa only [Fintype.card_fun, Fintype.card_fin] using h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
    let _ : Nonempty (Fin n → A) := ⟨p.support_nonempty.choose⟩
    refine ⟨e, Function.invFun e, ?_⟩
    have left (x : Fin n → A) : Function.invFun e (e x) = x :=
      Function.leftInverse_invFun e.injective x
    simp [L, left, hd]

end InformationTheory
