/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Operator.Bilinear


/-!
# Strang's second lemma for nonconforming finite element methods

## Main results

* `MathlibExt.Analysis.InnerProductSpace.StrangLemma.strang_second_lemma`
  bounds the error in a common normed space by the best-approximation error
  and the normalized consistency residual. The continuous space `V` is a real
  inner product space with an arbitrary linear map `JV : V →ₗ[ℝ] H`; the
  discrete space `Vh` is a real normed space with a linear isometry
  `Jh : Vh →ₗᵢ[ℝ] H`, and `Fh : Vh →L[ℝ] ℝ` is continuous linear (neither
  completeness, finite dimension, nor injectivity of `JV` is required). The
  bilinear form is bounded with a positive constant and coercive on `Vh` with
  a positive constant, and the discrete solution satisfies its variational
  equation. The proof bounds the residual supremum, estimates the error for
  each competitor using coercivity, and passes to the infimum.

See S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element
Methods*, 3rd ed., (10.1.1) Lemma, p. 272, which states this estimate when `H`
is a Hilbert space containing `V` and `Vh`; the statement here generalises it to
a normed space `H`. See also P. G. Ciarlet, *The Finite Element Method for
Elliptic Problems*, Theorem 4.2.2.
-/

public section

namespace MathlibExt.Analysis.InnerProductSpace.StrangLemma

/-- **Strang's second lemma for nonconforming finite element methods.** Let `V`
be a real inner product space, let `Vh` and `H` be real normed spaces (neither
completeness nor finite dimension is required), let `JV : V →ₗ[ℝ] H` be a
linear map (not required to be injective), and let `Jh : Vh →ₗᵢ[ℝ] H` be a
linear isometry. Let `ah : H →L[ℝ] H →L[ℝ] ℝ` be bounded on `H` with constant
`M > 0` and uniformly coercive on `Vh` with constant `α > 0`, let
`Fh : Vh →L[ℝ] ℝ` be continuous linear, and let `uh ∈ Vh` solve the discrete
equation `ah (Jh uh) (Jh vh) = Fh vh` for all `vh ∈ Vh`. Then for every `u ∈ V`
the error `‖JV u - Jh uh‖` in `H` is bounded by the
best-approximation error plus the nonconforming consistency error:
`‖JV u - Jh uh‖ ≤ (1 + M / α) * ⨅ vh, ‖JV u - Jh vh‖ + (1 / α) * ⨆ wh ≠ 0, ‖ah (JV u) (Jh wh) - Fh
wh‖ / ‖Jh wh‖` (when `Vh = {0}`, the residual supremum is taken to be zero).

See S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element
Methods*, 3rd ed., (10.1.1) Lemma, p. 272, which states this estimate when `H`
is a Hilbert space containing `V` and `Vh`; the statement here generalises it to
a normed space `H`. See also P. G. Ciarlet, *The Finite Element Method for
Elliptic Problems*, Theorem 4.2.2. -/
public theorem strang_second_lemma
    {V Vh H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Vh] [NormedSpace ℝ Vh]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (JV : V →ₗ[ℝ] H) (Jh : Vh →ₗᵢ[ℝ] H)
    (ah : H →L[ℝ] H →L[ℝ] ℝ) (Fh : Vh →L[ℝ] ℝ)
    {M α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hbound : ∀ v w, ‖ah v w‖ ≤ M * ‖v‖ * ‖w‖)
    (hco : ∀ vh : Vh, α * ‖Jh vh‖ * ‖Jh vh‖ ≤ ah (Jh vh) (Jh vh))
    {u : V} {uh : Vh} (huh : ∀ vh, ah (Jh uh) (Jh vh) = Fh vh) :
    ‖JV u - Jh uh‖ ≤ (1 + M / α) * (⨅ vh : Vh, ‖JV u - Jh vh‖)
      + (1 / α) * ⨆ (wh : Vh) (_ : wh ≠ 0), ‖ah (JV u) (Jh wh) - Fh wh‖ / ‖Jh wh‖
    := by
  classical
  let R : Vh →L[ℝ] ℝ := (ah (JV u)).comp Jh.toContinuousLinearMap - Fh
  let S := ⨆ (wh : Vh) (_ : wh ≠ 0), ‖ah (JV u) (Jh wh) - Fh wh‖ / ‖Jh wh‖
  have hR (wh : Vh) : R wh = ah (JV u) (Jh wh) - Fh wh := by
    simp [R, ContinuousLinearMap.comp_apply]
  have hratio (wh : Vh) : ‖ah (JV u) (Jh wh) - Fh wh‖ / ‖Jh wh‖ ≤ ‖R‖ := by
    by_cases hw : ‖Jh wh‖ = 0
    · simp [hw]
    · have hwpos : 0 < ‖Jh wh‖ := lt_of_le_of_ne' (norm_nonneg _) hw
      apply (div_le_iff₀ hwpos).2
      simpa only [hR, Jh.norm_map] using R.le_opNorm wh
  have hSbdd : BddAbove (Set.range fun wh : Vh =>
      ⨆ (_ : wh ≠ 0), ‖ah (JV u) (Jh wh) - Fh wh‖ / ‖Jh wh‖) := by
    refine ⟨‖R‖, ?_⟩
    rintro _ ⟨wh, rfl⟩
    exact Real.iSup_le (fun _ => hratio wh) (norm_nonneg _)
  have hSnonneg : 0 ≤ S :=
    Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => by positivity
  have hres (wh : Vh) : ‖ah (JV u) (Jh wh) - Fh wh‖ ≤ S * ‖Jh wh‖ := by
    by_cases hw : wh = 0
    · subst wh
      simp
    · have hwpos : 0 < ‖Jh wh‖ := by
        rw [Jh.norm_map]
        exact norm_pos_iff.mpr hw
      apply (div_le_iff₀ hwpos).1
      calc ‖ah (JV u) (Jh wh) - Fh wh‖ / ‖Jh wh‖
          = ⨆ (_ : wh ≠ 0), ‖ah (JV u) (Jh wh) - Fh wh‖ / ‖Jh wh‖ :=
            by rw [ciSup_pos hw]
        _ ≤ S := le_ciSup hSbdd wh
  have hpoint (vh : Vh) : ‖JV u - Jh uh‖
      ≤ (1 + M / α) * ‖JV u - Jh vh‖ + (1 / α) * S := by
    have hleft : ah (Jh (uh - vh)) (Jh (uh - vh))
        = Fh (uh - vh) - ah (Jh vh) (Jh (uh - vh)) := by
      calc ah (Jh (uh - vh)) (Jh (uh - vh))
          = ah (Jh uh - Jh vh) (Jh (uh - vh)) :=
            congrArg (fun x => ah x (Jh (uh - vh))) (map_sub Jh uh vh)
        _ = Fh (uh - vh) - ah (Jh vh) (Jh (uh - vh)) := by
          rw [map_sub ah, sub_apply, huh]
    have happrox : ah (JV u - Jh vh) (Jh (uh - vh))
        = ah (JV u) (Jh (uh - vh)) - ah (Jh vh) (Jh (uh - vh)) := by
      rw [map_sub ah, sub_apply]
    have hident : ah (Jh (uh - vh)) (Jh (uh - vh))
        = ah (JV u - Jh vh) (Jh (uh - vh))
          - (ah (JV u) (Jh (uh - vh)) - Fh (uh - vh)) := by
      rw [hleft, happrox]
      ring
    have hupper : ah (Jh (uh - vh)) (Jh (uh - vh))
        ≤ (M * ‖JV u - Jh vh‖ + S) * ‖Jh (uh - vh)‖ := by
      calc ah (Jh (uh - vh)) (Jh (uh - vh))
          ≤ ‖ah (Jh (uh - vh)) (Jh (uh - vh))‖ := Real.le_norm_self _
        _ = ‖ah (JV u - Jh vh) (Jh (uh - vh))
            - (ah (JV u) (Jh (uh - vh)) - Fh (uh - vh))‖ := by rw [hident]
        _ ≤ ‖ah (JV u - Jh vh) (Jh (uh - vh))‖
            + ‖ah (JV u) (Jh (uh - vh)) - Fh (uh - vh)‖ := norm_sub_le _ _
        _ ≤ M * ‖JV u - Jh vh‖ * ‖Jh (uh - vh)‖ + S * ‖Jh (uh - vh)‖ :=
          add_le_add (hbound _ _) (hres _)
        _ = (M * ‖JV u - Jh vh‖ + S) * ‖Jh (uh - vh)‖ := by ring
    have hαw : α * ‖Jh (uh - vh)‖ ≤ M * ‖JV u - Jh vh‖ + S := by
      by_cases hw : ‖Jh (uh - vh)‖ = 0
      · rw [hw, mul_zero]
        positivity
      · have hwpos : 0 < ‖Jh (uh - vh)‖ := lt_of_le_of_ne' (norm_nonneg _) hw
        exact le_of_mul_le_mul_right ((hco _).trans hupper) hwpos
    calc ‖JV u - Jh uh‖ ≤ ‖JV u - Jh vh‖ + ‖Jh (uh - vh)‖ := by
          have hsplit : JV u - Jh uh = (JV u - Jh vh) - Jh (uh - vh) := by
            rw [map_sub Jh]
            abel
          rw [hsplit]
          exact norm_sub_le _ _
      _ ≤ ‖JV u - Jh vh‖ + (M * ‖JV u - Jh vh‖ + S) / α := by
          apply add_le_add le_rfl
          apply (le_div_iff₀ hα).2
          simpa only [mul_comm] using hαw
      _ = (1 + M / α) * ‖JV u - Jh vh‖ + (1 / α) * S := by ring
  have hA : 0 ≤ 1 + M / α := by positivity
  have hmain : ‖JV u - Jh uh‖ - (1 / α) * S
      ≤ (1 + M / α) * ⨅ vh : Vh, ‖JV u - Jh vh‖ := by
    rw [Real.mul_iInf_of_nonneg hA]
    refine le_ciInf fun vh => ?_
    linarith [hpoint vh]
  exact sub_le_iff_le_add.mp hmain

end MathlibExt.Analysis.InnerProductSpace.StrangLemma
