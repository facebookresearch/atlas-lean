/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.GoldfeldConditionC3Product

/-!
# Goldfeld's condition (C3) for a product: API checks

The product lemma applies to two completed `L`-functions, the four conclusions of the abstract
theorem fill the (C3) slots of Oesterlé's fundamental identity, the abstract theorem applies to
the degenerate instance `Λ₁ = Λ₂ = H = 0`, and the cusp-form theorem gives the symmetry of
`Λ(f, s) Λ(g, s)`.
-/

@[expose] public section

open Complex CongruenceSubgroup MetaMathlibExt.OesterleFundamentalIdentity

example (N Q : ℕ) [NeZero N] [NeZero Q] (f : CuspForm (Gamma0 N) 2)
    (g : CuspForm (Gamma0 Q) 2) :
    RapidDecayInStrips
      (fun s => CuspForm.completedLFunction N f s * CuspForm.completedLFunction Q g s)
      Set.univ :=
  (CuspForm.rapidDecayInStrips_completedLFunction N f).mul
    (CuspForm.rapidDecayInStrips_completedLFunction Q g)

example {d M : ℝ} {ψ g : ℕ → ℂ} {α β α' β' : ℕ → ℂ} (hd : 0 < d) (hM : 0 < M)
    (hψ : ∀ s : ℂ, 1 < s.re → LSeriesSummable ψ s)
    (hg : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s)
    (hprod : ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s))
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (Λ₁ Λ₂ H : ℂ → ℂ) (ε₁ ε₂ : ℂ)
    (h₁ : Differentiable ℂ Λ₁) (h₂ : Differentiable ℂ Λ₂)
    (hd₁ : RapidDecayInStrips Λ₁ Set.univ) (hd₂ : RapidDecayInStrips Λ₂ Set.univ)
    (hfe₁ : ∀ s, Λ₁ (2 - s) = ε₁ * Λ₁ s) (hfe₂ : ∀ s, Λ₂ (2 - s) = ε₂ * Λ₂ s)
    (hε : ε₁ * ε₂ = 1) (hH : Differentiable ℂ H) (hz : ∀ s, Λ₁ s = (s - 1) ^ 3 * H s)
    (hFeq : ∀ s : ℂ, 3 / 2 < s.re →
      Λ₁ s * Λ₂ s = (d : ℂ) ^ s * ((M : ℂ) ^ s * Gamma s ^ 2) * LSeries ψ s * LSeries g s)
    (hC4 : ∃ (V : Set ℂ) (Ψ' : ℂ → ℂ), IsOpen V ∧ {s | 1 ≤ s.re} ⊆ V ∧ DifferentiableOn ℂ Ψ' V ∧
      (∀ s, 1 < s.re → Ψ' s = LSeries ψ s) ∧
      RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Set.Ici 1))
    {σ : ℝ} (hσ : 3 / 2 < σ) :
    oesterleIntegral d M ψ (LSeries g) σ = 0 := by
  obtain ⟨hFd, hFdec, hsymm, hzero⟩ :=
    MetaMathlibExt.goldfeld_conditionC3_of_mul Λ₁ Λ₂ H ε₁ ε₂ h₁ h₂ hd₁ hd₂ hfe₁ hfe₂ hε hH hz
  exact (oesterle_fundamental_identity hd hM hψ hg hprod hC2 (fun s => Λ₁ s * Λ₂ s) hFd hFeq
    hFdec hsymm hzero hC4 hσ).1

example : ∀ s : ℂ, (fun _ : ℂ => (0 : ℂ)) (2 - s) * (fun _ : ℂ => (0 : ℂ)) (2 - s) =
    (fun _ : ℂ => (0 : ℂ)) s * (fun _ : ℂ => (0 : ℂ)) s := by
  have h0 : RapidDecayInStrips (fun _ : ℂ => (0 : ℂ)) Set.univ :=
    fun _ _ _ _ => ⟨0, 0, fun _ _ _ _ => by simp⟩
  exact (MetaMathlibExt.goldfeld_conditionC3_of_mul (fun _ => 0) (fun _ => 0) (fun _ => 0) 1 1
    (differentiable_const 0) (differentiable_const 0) h0 h0 (fun _ => by simp)
    (fun _ => by simp) (by simp) (differentiable_const 0) (fun _ => by simp)).2.2.1

example (N Q : ℕ) [NeZero N] [NeZero Q] (f : CuspForm (Gamma0 N) 2)
    (g : CuspForm (Gamma0 Q) 2) (εf εg : ℂ) (hf : CuspForm.fricke N 2 f = εf • f)
    (hg : CuspForm.fricke Q 2 g = εg • g) (hε : εf * εg = 1) (H : ℂ → ℂ)
    (hH : Differentiable ℂ H) (hz : ∀ s, CuspForm.completedLFunction N f s = (s - 1) ^ 3 * H s)
    (s : ℂ) :
    CuspForm.completedLFunction N f (2 - s) * CuspForm.completedLFunction Q g (2 - s) =
      CuspForm.completedLFunction N f s * CuspForm.completedLFunction Q g s :=
  (CuspForm.goldfeld_conditionC3_completedLFunction_mul N Q f g εf εg hf hg hε H hH hz).2.2.1 s
