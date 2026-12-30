/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.VinogradovMeanValue.Improvement

open VinogradovMeanValue Polynomial

-- At the limiting scale 1 * 2 = (2 - 1 + 1) * 1 the second digit still carries the
-- original functions. The weight can even vanish.
example {ι Ω : Type} (x : ι → ℤ) (f : ι → Ω → ℂ) (A B T : Finset ι)
    (hT : System 3 2 2 x f T) (hA : A ⊆ T) (hB : B ⊆ T)
    (hc : OnCap 3 1 x A 0) (hd : OnCap 3 1 x B 1) :
    System 3 1 1 (zoom 3 1 x 0) (weighted f B (fun u ↦ (u : ℂ) ^ 2)) A :=
  hT.restrict_weighted (h := 2) (by decide) hA hB hc hd (by simp) le_rfl
    (by decide) le_rfl (by decide) le_rfl _

-- The second jet can be empty, and the lifting precision need not equal the degree.
example (u : ℕ → ℤ) : ∃ Q : ℤ[X], ∀ i, 1 ≤ i → i ≤ 2 →
    (3 : ℤ) ^ 5 ∣ (taylor 0 Q).coeff i - u i := by
  have h (P : (ZMod 3)[X]) (_ : P.natDegree ≤ 2 + 0) :
      ∃ Q ∈ (⊤ : AddSubgroup ℤ[X]), Q.map (Int.castRingHom (ZMod 3)) = P := by
    obtain ⟨Q, hQ⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod 3))
      (fun z ↦ ⟨(z.val : ℤ), by simp⟩) P
    exact ⟨Q, AddSubgroup.mem_top _, hQ⟩
  obtain ⟨Q, _, hQ, _⟩ := lift_jets (p := 3) (a := 2) (b := 0) ⊤ (by decide) h 0 1
    (by simp) 5 u 0
  exact ⟨Q, hQ⟩

-- Repeated negative labels form one class, regardless of cancellation in the sum.
example {ι Ω : Type} [Fintype Ω] (f : ι → Ω → ℂ) (A : Finset ι) (n : ℕ) :
    budget 3 2 n (fun _ ↦ -2) f A = square 2 f A := by
  have hc : OnCap 3 n (fun _ ↦ -2) A (-2) := fun _ _ ↦ by simp
  exact hc.sum _ (square_empty (by decide : 1 ≤ 2) f)
