/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Robust weighted cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Vadhan defines the unweighted cut
objective and asks for a largest cut. Interval perturbations of edge weights and the stability
certificate are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.MultiplicativeCutStability
open Finset
variable {E V : Type*} [Fintype E] [DecidableEq E]

/-- **Crossing edge indices.** A bipartition is represented by a Boolean choice on vertices.
Keep each edge index whose endpoints have opposite choices. Parallel edges retain their
separate weights; loops never contribute.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Vadhan defines cuts of loopless
unweighted graphs. Indexed edges and arbitrary weights are used here. -/
def crossing (a b : E → V) (c : V → Bool) := univ.filter fun i ↦ c (a i) ≠ c (b i)

/-- **Worst simultaneous perturbation.** For a proposed crossing set, leave its own edge
weights unchanged and multiply every outside weight by the allowed factor. For nonnegative
weights and factor at least one this is a legal perturbation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. The source defines the ordinary
cut objective, not a perturbation model. This weight table is defined here. -/
noncomputable def stress (S : Finset E) (w : E → ℝ) (γ : ℝ) (e : E) :=
  if e ∈ S then w e else γ * w e

omit [Fintype E] in
private lemma delta (S T : Finset E) (w : E → ℝ) :
    (∑ i ∈ S, w i) - ∑ i ∈ T, w i = (∑ i ∈ S \ T, w i) - ∑ i ∈ T \ S, w i := by
  have a := sum_sdiff (f := w) (inter_subset_left (s₁ := S) (s₂ := T))
  have b := sum_sdiff (f := w) (inter_subset_right (s₁ := S) (s₂ := T))
  have e₁ : S \ (S ∩ T) = S \ T := by ext i; simp
  have e₂ : T \ (S ∩ T) = T \ S := by ext i; simp
  rw [e₁] at a; rw [e₂] at b; linarith

omit [Fintype E] in
/-- **One adversarial table attains every pairwise loss.** Fix finite sets `S` (the
candidate) and `T` (a competitor) of edge indices, nonnegative weights `w i ≥ 0` for every
index, and a cap `γ ≥ 1`. Consider all price tables `p` with `w i ≤ p i ≤ γ * w i` for every
index. The least value of `∑ i ∈ S, p i - ∑ i ∈ T, p i` over these tables exists and equals
`∑ i ∈ S \ T, w i - γ * ∑ i ∈ T \ S, w i`. It is attained by the table `stress S w γ`, which
does not depend on `T`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. The unweighted cut definition is
the source context. This interval-robust advantage and its common witness are derived here. -/
theorem worst (S T : Finset E) (w : E → ℝ) (hw : ∀ i, 0 ≤ w i) (γ : ℝ) (hγ : 1 ≤ γ) :
    let g := fun p : E → ℝ ↦ (∑ i ∈ S, p i) - ∑ i ∈ T, p i
    let v := (∑ i ∈ S \ T, w i) - γ * ∑ i ∈ T \ S, w i
    g (stress S w γ) = v ∧ IsLeast {z | ∃ p, (∀ i, w i ≤ p i ∧ p i ≤ γ*w i) ∧ z = g p} v := by
  intro g v
  have ok i : w i ≤ γ*w i := by nlinarith [mul_nonneg (sub_nonneg.mpr hγ) (hw i)]
  have a : ∑ i ∈ S \ T, stress S w γ i = ∑ i ∈ S \ T, w i := by
    apply sum_congr rfl; intro i hi; simp [stress,(mem_sdiff.mp hi).1]
  have b : ∑ i ∈ T \ S, stress S w γ i = γ * ∑ i ∈ T \ S, w i := by
    rw [mul_sum]; apply sum_congr rfl; intro i hi; simp [stress,(mem_sdiff.mp hi).2]
  have eq : g (stress S w γ) = v := by dsimp [g,v]; rw [delta,a,b]
  refine ⟨eq,⟨⟨stress S w γ,fun i ↦ ?_,eq.symm⟩,?_⟩⟩
  · unfold stress; split_ifs <;> simp [ok]
  · rintro _ ⟨p,h,rfl⟩; dsimp [g,v]; rw [delta S T p,mul_sum]; apply sub_le_sub
    · exact sum_le_sum fun i _ ↦ (h i).1
    · exact sum_le_sum fun i _ ↦ (h i).2

/-- **Exact stability certificate for a graph cut.** With nonnegative weights on finitely
many edges and a scaling cap `γ ≥ 1`, a cut stays optimal for every weight table `p` with
`w i ≤ p i ≤ γ * w i` for every edge `i` (so no weight decreases) precisely when each
competitor's exclusive nominal weight, scaled by the cap, is at most the candidate's exclusive
nominal weight. Ties count as optimal and complementary vertex colorings represent the same
crossing set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Computational Problem 2.38 asks
for an unweighted maximum cut. This necessary and sufficient robust criterion is proved here. -/
theorem certificate (a b : E → V) (c : V → Bool) (w : E → ℝ) (hw : ∀ i, 0 ≤ w i)
    (γ : ℝ) (hγ : 1 ≤ γ) :
    let S := crossing a b c
    (∀ p : E → ℝ, (∀ i, w i ≤ p i ∧ p i ≤ γ*w i) → ∀ d : V → Bool,
      (∑ i ∈ crossing a b d, p i) ≤ ∑ i ∈ S, p i) ↔
      ∀ d : V → Bool, γ*(∑ i ∈ crossing a b d \ S, w i) ≤ ∑ i ∈ S \ crossing a b d, w i := by
  intro S; constructor
  · intro h d; obtain ⟨_,⟨p,hp,eq⟩,_⟩ := worst S (crossing a b d) w hw γ hγ
    have H := h p hp d; linarith
  · intro h p hp d; have H := (worst S (crossing a b d) w hw γ hγ).2.2 ⟨p,hp,rfl⟩
    have hd := h d; linarith

end MathlibExt.Combinatorics.MultiplicativeCutStability
