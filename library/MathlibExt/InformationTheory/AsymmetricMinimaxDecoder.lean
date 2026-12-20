/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace InformationTheory

/-- **An asymmetric binary channel whose unique minimax decoder must randomize.**
Transmit a bit through a channel with output-one probabilities $p$ and $q$ for the first
and second message respectively, where $0<q<p$ and $p+q<1$. The two decoder parameters
are its probabilities of announcing the first message after output zero and output one.
The unique minimax choice is $((1-p-q)/(2-p-q),1)$; it equalizes the two errors at
$(1-p)/(2-p-q)$. In contrast, the least worst-case error of a deterministic decoder is
$1-p$, strictly larger. The fixed encoder uses a different input for each message.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.2(a), p. 460, asks for the optimal maximal-error decoder
with row biases $1/2$ and $1/3$. The parameter regime, sharp deterministic comparison and
uniqueness statement are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem asymmetric_minimax_decoder (p q : ℝ) (hq : 0 < q) (hp : q < p)
    (hs : p + q < 1) :
    let A := fun u v : ℝ => (1-p)*(1-u) + p*(1-v)
    let B := fun u v : ℝ => (1-q)*u + q*v
    let R := fun u v => max (A u v) (B u v)
    let u₀ := (1-p-q)/(2-p-q)
    let r := (1-p)/(2-p-q)
    u₀ ∈ Set.Ioo 0 1 ∧ A u₀ 1 = r ∧ B u₀ 1 = r ∧
      (∀ u v : ℝ, u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 →
        r ≤ R u v ∧ (R u v = r ↔ u = u₀ ∧ v = 1)) ∧
      (IsLeast {z | ∃ u v : Bool, R (if u then 1 else 0) (if v then 1 else 0) = z} (1-p)) ∧
      r < 1-p := by
  intro A B R u₀ r
  have den : 0 < 2-p-q := by linarith
  have h₁ : 0 < 1-p := by linarith
  have h₂ : 0 < 1-q := by linarith
  have hu : u₀ ∈ Set.Ioo 0 1 := ⟨div_pos (by linarith) den,(div_lt_one den).2 (by linarith)⟩
  have eqA : A u₀ 1 = r := by dsimp only [A,u₀,r]; field_simp [den.ne']; ring
  have eqB : B u₀ 1 = r := by dsimp only [B,u₀,r]; field_simp [den.ne']; ring
  refine ⟨hu,eqA,eqB,?_,?_,?_⟩
  · intro u v _ hv
    have id : (1-q)*A u v + (1-p)*B u v = (2-p-q)*r + (p-q)*(1-v) := by
      dsimp only [A,B,r]; rw [mul_div_cancel₀ _ den.ne']; ring
    have slack := mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hv.2)
    have a := mul_le_mul_of_nonneg_left (le_max_left (A u v) (B u v)) h₂.le
    have b := mul_le_mul_of_nonneg_left (le_max_right (A u v) (B u v)) h₁.le
    have lower : r ≤ R u v := by
      apply le_of_mul_le_mul_left (a := 2-p-q) _ den
      dsimp only [R]; nlinarith only [a,b,id,slack]
    refine ⟨lower, ⟨?_,?_⟩⟩
    · intro eq
      have ha : A u v ≤ r := (le_max_left _ _).trans_eq eq
      have hb : B u v ≤ r := (le_max_right _ _).trans_eq eq
      have wa := mul_le_mul_of_nonneg_left ha h₂.le
      have wb := mul_le_mul_of_nonneg_left hb h₁.le
      have zero : (p-q)*(1-v) = 0 := by linarith only [wa,wb,id,slack]
      have ve : v = 1 := by rcases mul_eq_zero.mp zero with h|h <;> linarith
      subst v
      have le : u ≤ u₀ := by
        rw [←eqB] at hb; dsimp only [B] at hb
        apply le_of_mul_le_mul_left (a := 1-q) _ h₂; linarith only [hb]
      have ge : u₀ ≤ u := by
        rw [←eqA] at ha; dsimp only [A] at ha
        apply le_of_mul_le_mul_left (a := 1-p) _ h₁; linarith only [ha]
      exact ⟨le_antisymm le ge,rfl⟩
    · rintro ⟨rfl,rfl⟩; simp only [R,eqA,eqB,max_self]
  · refine ⟨⟨false,true,?_⟩,?_⟩
    · simp [R,A,B, max_eq_left (show q ≤ 1-p by linarith)]
    · rintro _ ⟨u,v,rfl⟩
      cases u <;> cases v <;> simp [R,A,B] <;>
        linarith [le_max_right p (1-q)]
  · apply (div_lt_iff₀ den).2
    nlinarith only [mul_pos h₁ (show 0 < 1-p-q by linarith)]

end InformationTheory
