/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Equations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Symmetry and coercivity of the shifted difference operator

The same negative norm on both components turns the chemotactic couplings into
transposes. The chemical potential identity supplies the remaining symmetric term.
-/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev

open WithLp Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {χ : ℝ}

/-- Two copies of the ambient Hilbert sum, with the Hilbert product norm. -/
public abbrev Pair (Ω : Set (E n)) := WithLp 2 (V Ω × V Ω)

/-- Project both value coordinates into the weak gradient graph. -/
@[expose] public def project (z s : H Ω) : Pair Ω := toLp 2 (J Ω z, J Ω s)

/-- Shift used to absorb the cross term for chemotaxis coefficient `χ`. -/
@[expose] public def shift (χ : ℝ) : ℝ := 1 + 4 * χ ^ 4

/-- Shifted principal part on phase, chemical potential, nutrient and potential derivative
jets `Z,U,S,G`. The first component uses the chemical potential in place of a Laplacian. -/
@[expose] public def principal (χ : ℝ) (Z U S G : V Ω) : Pair Ω :=
  toLp 2 (U + Z - G + shift χ • J Ω Z.fst, S - χ • Z + shift χ • J Ω S.fst)

/-- The graph constraints, including the chemical potential identity, on four jet
differences and the two evolution equations on derivative and source differences. -/
public structure Difference (χ : ℝ) (Z U S G : V Ω) (Y W R C : H Ω) : Prop where
  /-- The phase difference lies in the graph. -/
  phase : Z ∈ graph Ω
  /-- The chemical potential difference lies in the graph. -/
  potential : U ∈ graph Ω
  /-- The nutrient difference lies in the graph. -/
  nutrient : S ∈ graph Ω
  /-- The difference of the derivatives of the potential lies in the graph. -/
  nonlinear : G ∈ graph Ω
  /-- The chemical potential equation after projection. -/
  chem : J Ω U.fst = J Ω G.fst - χ • J Ω S.fst + Z - J Ω Z.fst
  /-- Evolution of the phase. -/
  first : J Ω Y + U = J Ω R - J Ω C + J Ω U.fst
  /-- Evolution of the nutrient. -/
  second : J Ω W + (S - χ • Z) = -J Ω R - χ • J Ω Z.fst

/-- Subtract two projected systems with all four jets in the weak gradient graph and
the same chemotaxis coefficient. The constant nutrient source cancels. -/
public theorem Equations.difference {Z₁ U₁ S₁ G₁ Z₂ U₂ S₂ G₂ : V Ω}
    {Y₁ W₁ R₁ C₁ Y₂ W₂ R₂ C₂ : H Ω}
    (h₁ : Equations χ Z₁ U₁ S₁ Y₁ W₁ R₁ C₁ G₁.fst)
    (h₂ : Equations χ Z₂ U₂ S₂ Y₂ W₂ R₂ C₂ G₂.fst)
    (hz₁ : Z₁ ∈ graph Ω) (hu₁ : U₁ ∈ graph Ω) (hs₁ : S₁ ∈ graph Ω) (hg₁ : G₁ ∈ graph Ω)
    (hz₂ : Z₂ ∈ graph Ω) (hu₂ : U₂ ∈ graph Ω) (hs₂ : S₂ ∈ graph Ω) (hg₂ : G₂ ∈ graph Ω) :
    Difference χ (Z₁ - Z₂) (U₁ - U₂) (S₁ - S₂) (G₁ - G₂)
      (Y₁ - Y₂) (W₁ - W₂) (R₁ - R₂) (C₁ - C₂) := by
  refine ⟨(graph Ω).sub_mem hz₁ hz₂, (graph Ω).sub_mem hu₁ hu₂, (graph Ω).sub_mem hs₁ hs₂,
    (graph Ω).sub_mem hg₁ hg₂, ?_, ?_, ?_⟩
  · have a := h₁.2.1
    have b := h₂.2.1
    simp only [sub_fst, map_sub, map_smul, smul_sub] at a b ⊢
    rw [← a, ← b]
    abel
  · have a := sub_eq_iff_eq_add.mp h₁.1
    have b := sub_eq_iff_eq_add.mp h₂.1
    simp only [sub_fst, map_sub] at a b ⊢
    rw [sub_add_sub_comm, a, b]
    abel
  · have a := sub_eq_iff_eq_add.mp h₁.2.2
    have b := sub_eq_iff_eq_add.mp h₂.2.2
    simp only [sub_fst, smul_fst, map_sub, map_smul, map_add, map_neg, smul_sub] at a b ⊢
    rw [sub_sub_sub_comm S₁ S₂, sub_add_sub_comm, a, b]
    abel

variable {Z U S G Z' U' S' G' : V Ω} {Y W R C Y' W' R' C' : H Ω}

private lemma Difference.mixed (h : Difference χ Z U S G Y W R C)
    (hz : Z' ∈ graph Ω) :
    ⟪principal χ Z U S G, project Z'.fst S'.fst⟫ = ⟪Z, Z'⟫ + ⟪S.fst, S'.fst⟫ -
      χ * (⟪S.fst, Z'.fst⟫ + ⟪Z.fst, S'.fst⟫) +
      shift χ * ⟪project Z.fst S.fst, project Z'.fst S'.fst⟫ := by
  have hc := congrArg (fun x => ⟪x, Z'⟫) h.chem
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, J_inner _ hz] at hc
  have pair (w : V Ω) (hw : w ∈ graph Ω) (f : H Ω) : ⟪w, J Ω f⟫ = ⟪w.fst, f⟫ := by
    rw [real_inner_comm, J_inner _ hw, real_inner_comm]
  rw [prod_inner_apply, prod_inner_apply (project Z.fst S.fst)]
  simp only [principal, project, ofLp_toLp, inner_sub_left, inner_add_left,
    real_inner_smul_left, pair _ h.phase, pair _ h.nutrient, pair _ h.nonlinear,
    pair _ h.potential, hc]
  ring

/-- The shifted principal part pairs symmetrically with the projected values of any
two difference systems on the same domain with the same `χ`. -/
public theorem Difference.symmetric (h : Difference χ Z U S G Y W R C)
    (h' : Difference χ Z' U' S' G' Y' W' R' C') :
    ⟪principal χ Z U S G, project Z'.fst S'.fst⟫ =
      ⟪principal χ Z' U' S' G', project Z.fst S.fst⟫ := by
  rw [h.mixed (S' := S') h'.phase, h'.mixed (S' := S) h.phase,
    real_inner_comm Z Z', real_inner_comm S.fst S'.fst, real_inner_comm S.fst Z'.fst,
    real_inner_comm Z.fst S'.fst, real_inner_comm (project Z.fst S.fst) (project Z'.fst S'.fst)]
  ring

private lemma scalar_bound (χ z w j k v r : ℝ) (hi : z ^ 2 ≤ j * v) (hr : |r| ≤ z * w) :
    (v ^ 2 + w ^ 2) / 2 + (j ^ 2 + k ^ 2) ≤
      v ^ 2 + w ^ 2 - 2 * χ * r + shift χ * (j ^ 2 + k ^ 2) := by
  have hb : χ * r ≤ |χ| * z * w := by
    rw [mul_assoc]
    exact (le_abs_self _).trans ((abs_mul χ r).le.trans
      (mul_le_mul_of_nonneg_left hr (abs_nonneg _)))
  have hc : 2 * χ * r ≤ w ^ 2 / 2 + 2 * χ ^ 2 * z ^ 2 := by
    have ht := sq_nonneg (w - 2 * |χ| * z)
    nlinarith [congrArg (fun t : ℝ => t * z ^ 2) (sq_abs χ)]
  have hd := mul_le_mul_of_nonneg_left hi (sq_nonneg χ)
  unfold shift
  nlinarith [sq_nonneg (v - 2 * χ ^ 2 * j), sq_nonneg (χ ^ 2 * j), sq_nonneg (χ ^ 2 * k)]

/-- For a difference system, the shifted pairing controls the squared projected norm
plus half the sum of the squared phase graph norm and squared nutrient `L²` norm. -/
public theorem Difference.coercive (h : Difference χ Z U S G Y W R C) :
    (‖Z‖ ^ 2 + ‖S.fst‖ ^ 2) / 2 + ‖project Z.fst S.fst‖ ^ 2 ≤
      ⟪principal χ Z U S G, project Z.fst S.fst⟫ := by
  rw [h.mixed (S' := S) h.phase, real_inner_comm Z.fst S.fst]
  simp only [real_inner_self_eq_norm_sq]
  rw [prod_norm_sq_eq_of_L2 (project Z.fst S.fst)]
  simp only [project, toLp_fst, toLp_snd]
  have hb := scalar_bound χ _ _ _ ‖J Ω S.fst‖ _ _ (interpolation h.phase)
    (abs_real_inner_le_norm Z.fst S.fst)
  linarith only [hb]

end

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
