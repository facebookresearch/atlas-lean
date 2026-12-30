/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.FrickeCuspForm
public import MathlibExt.NumberTheory.ModularForms.Gamma0PrimeCosets
public import MathlibExt.NumberTheory.ModularForms.HeckeOperator
import MathlibExt.NumberTheory.ModularForms.ValueAtCuspsGammaN
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.Tactic

/-!
# Two cusp tests at prime level

The identity and the matrices `S T^j` suffice to test boundedness.
At weight zero we use constancy on the compactification. At weight two
we reduce a common limiting value to the corresponding result at
principal level by restriction.
-/

open UpperHalfPlane ModularForm Matrix ModularGroup Filter CongruenceSubgroup
open scoped MatrixGroups Manifold Topology

namespace MathlibExt.PartitionCongruences

/-- The substitution `z ↦ -1/(pz)` for nonzero `p`, written as a
composition of the diagonal Hecke action and inversion. -/
@[expose] public noncomputable def frickeArg (p : ℕ) (z : ℍ) : ℍ :=
  S • (heckeDiagMatrix p • z)

variable {p : ℕ} {f : ℍ → ℂ} {k : ℤ}

/-- At nonzero level the composite substitution equals the Fricke
matrix action, by `UpperHalfPlane.coe_frickeGL_smul`. -/
public theorem fricke_matrix (hp : p ≠ 0) (z : ℍ) :
    frickeArg p z = @frickeGL p ⟨hp⟩ • z := by
  have : NeZero p := ⟨hp⟩
  apply UpperHalfPlane.ext
  rw [frickeArg, modular_S_smul, coe_frickeGL_smul]
  simp [coe_heckeDiagMatrix_smul hp, neg_div]

/-- At any nonzero level, composing the `j`th upper Hecke branch with
the Fricke substitution gives the action of `S T^j`. -/
public theorem fricke_branch (hp : p ≠ 0) (j : ℕ) (z : ℍ) :
    frickeArg p (heckeUpperMatrix p j • z) = (S * T ^ (j : ℤ)) • z := by
  rw [frickeArg, mul_smul, modular_T_zpow_smul]
  congr 1
  apply UpperHalfPlane.ext
  rw [coe_heckeDiagMatrix_smul hp, coe_heckeUpperMatrix_smul hp, coe_vadd]
  push_cast
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  field_simp
  ring

/-- For `p ≠ 0` the branch `z ↦ (z+j)/p` tends to infinity with `z`. -/
public theorem branch_tendsto (hp : p ≠ 0) (j : ℕ) :
    Tendsto (fun z : ℍ ↦ heckeUpperMatrix p j • z) atImInfty atImInfty :=
  tendsto_smul_atImInfty (by simp [val_heckeUpperMatrix hp])

private theorem cusp_limits [Fact p.Prime] {a b : ℂ}
    (hg : ∀ γ ∈ Gamma0 p, f ∣[k] γ = f)
    (hi : Tendsto f atImInfty (𝓝 a))
    (ho : Tendsto (fun z : ℍ ↦ f (frickeArg p z) * ((p : ℂ) * z) ^ (-k))
      atImInfty (𝓝 b)) (γ : SL(2, ℤ)) :
    Tendsto (f ∣[k] γ) atImInfty (𝓝 a) ∨ Tendsto (f ∣[k] γ) atImInfty (𝓝 b) := by
  have hp := NeZero.ne p
  obtain ⟨j, hj, _⟩ := existsUnique_mul_inv_mem_Gamma0_prime p γ
  cases j with
  | none =>
    simp only [Option.elim_none, inv_one, mul_one] at hj
    exact Or.inl ((hg _ hj).symm ▸ hi)
  | some j =>
    right
    let u := S * T ^ (j.val : ℤ)
    have he : f ∣[k] γ = f ∣[k] u := by
      calc f ∣[k] γ = f ∣[k] ((γ * u⁻¹) * u) := by rw [inv_mul_cancel_right]
           _ = _ := by rw [SlashAction.slash_mul, hg (γ * u⁻¹) hj]
    rw [he]
    refine (ho.comp (branch_tendsto hp j.val)).congr' (Eventually.of_forall fun z ↦ ?_)
    rw [Function.comp_apply, fricke_branch hp, coe_heckeUpperMatrix_smul hp, SL_slash_apply,
      denom_apply]
    have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp
    simp [u, coe_S, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two,
      mul_div_cancel₀ _ hn]

/-- A holomorphic `Γ₀(p)`-invariant function for prime `p` that tends to
zero at infinity and has a finite limit after the Fricke substitution
is identically zero, by `ModularForm.eq_const_of_weight_zero`. -/
public theorem zero_of_two_cusps [Fact p.Prime] {b : ℂ}
    (hg : ∀ γ ∈ Gamma0 p, ∀ z : ℍ, f (γ • z) = f z) (hd : MDiff f)
    (hi : Tendsto f atImInfty (𝓝 0))
    (ho : Tendsto (fun z ↦ f (frickeArg p z)) atImInfty (𝓝 b)) : f = 0 := by
  have hs (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 p) : f ∣[(0 : ℤ)] γ = f := by
    funext z
    rw [SL_slash_apply, hg γ hγ, neg_zero, zpow_zero, mul_one]
  let F : ModularForm (Gamma0 p) 0 :=
    { toFun := f
      slash_action_eq' := fun _ h ↦ by
        obtain ⟨g, hmem, rfl⟩ := h
        exact hs g hmem
      holo' := hd
      bdd_at_cusps' := fun {c} hc ↦ by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rcases cusp_limits (b := b) hs hi (by simpa using ho) γ with h | h <;>
          exact h.isBigO_one ℝ }
  obtain ⟨a, ha⟩ := eq_const_of_weight_zero F
  change f = Function.const ℍ a at ha
  rw [ha] at hi ⊢
  rw [show a = 0 from tendsto_nhds_unique tendsto_const_nhds hi]
  rfl

/-- For prime `p` a holomorphic function transforming with weight two
under `Γ₀(p)` has common limit zero if `f(z)` and `f(-1/(pz))/(pz)²`
have the same finite limit at infinity. This uses
`ModularForm.eq_zero_of_forall_valueAtInfty_slash_eq` at principal level. -/
public theorem common_limit [Fact p.Prime] {a : ℂ}
    (hg : ∀ γ ∈ Gamma0 p, f ∣[(2 : ℤ)] γ = f) (hd : MDiff f)
    (hi : Tendsto f atImInfty (𝓝 a))
    (ho : Tendsto (fun z : ℍ ↦ f (frickeArg p z) / ((p : ℂ) * z) ^ 2)
      atImInfty (𝓝 a)) : a = 0 := by
  have hs (γ : SL(2, ℤ)) : Tendsto (f ∣[(2 : ℤ)] γ) atImInfty (𝓝 a) := by
    have he := cusp_limits (b := a) hg hi (by simpa [div_eq_mul_inv] using ho) γ
    exact he.elim id id
  let F : ModularForm (Gamma p) 2 :=
    { toFun := f
      slash_action_eq' := fun _ h ↦ by
        obtain ⟨g, hmem, rfl⟩ := h
        exact hg g (Gamma0_mem.mpr (Gamma_mem.mp hmem).2.2.1)
      holo' := hd
      bdd_at_cusps' := fun {c} hc ↦ by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        exact fun γ _ ↦ (hs γ).isBigO_one ℝ }
  exact eq_zero_of_forall_valueAtInfty_slash_eq F a fun γ ↦ (hs γ).limUnder_eq

end MathlibExt.PartitionCongruences
