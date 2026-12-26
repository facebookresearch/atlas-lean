/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Stoichiometric four-subspace decomposition and conservation pools

For a metabolic network with stoichiometric matrix `S`, the steady-state flux
subspace `ker S` and `range Sᵀ` are orthogonal complements in flux space, and
`range S` and the left nullspace `ker Sᵀ` of conserved-moiety pools are
orthogonal complements in concentration space.

This module proves `stoichiometricFourSubspace_conservationPools`: for
`1 ≤ m`, `1 ≤ r` and `S : Matrix (Fin m) (Fin r) ℝ`, the steady-state flux
subspace `ker S` has dimension `r - S.rank` and the left nullspace `ker Sᵀ`
has dimension `m - S.rank`; `ker S` and `range Sᵀ` are complementary
orthogonal subspaces of flux space, as are `range S` and `ker Sᵀ` of
concentration space; and every pool `c ∈ ker Sᵀ` is time-invariant along every
trajectory solving `ẋ = S v` componentwise (`HasDerivWithinAt` on
`Set.Icc 0 T`) with `0 ≤ T`, one-sided derivatives allowed at the endpoints,
with `x t - x 0 ∈ range S`.

Sources: B. Ø. Palsson, _Systems Biology: Constraint-based Reconstruction and
Analysis_, Cambridge University Press (2015), Part III,
https://doi.org/10.1017/cbo9781139854610; R. Heinrich and S. Schuster,
_The Regulation of Cellular Systems_, Springer (1996), Ch. 2, §§2.2–2.3,
https://doi.org/10.1007/978-1-4613-1161-4.
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.Matrix.FourSubspaces

open _root_.Matrix

/-- Rank-nullity for the steady-state flux subspace:
`finrank (ker S.mulVecLin) = r - S.rank`, from
`LinearMap.finrank_range_add_finrank_ker` and `Module.finrank_fin_fun`. -/
private theorem finrank_ker_mulVecLin (m r : ℕ) (S : Matrix (Fin m) (Fin r) ℝ) :
    Module.finrank ℝ (LinearMap.ker S.mulVecLin) = r - S.rank := by
  have hrn := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
  rw [Module.finrank_fin_fun ℝ] at hrn
  have hrank : S.rank = Module.finrank ℝ (LinearMap.range S.mulVecLin) :=
    (Matrix.finrank_range_mulVecLin S).symm
  omega

/-- Rank-nullity for the left nullspace:
`finrank (ker Sᵀ.mulVecLin) = m - S.rank`, from the flux case applied to `Sᵀ`
and `Matrix.rank_transpose`. -/
private theorem finrank_ker_transpose_mulVecLin (m r : ℕ)
    (S : Matrix (Fin m) (Fin r) ℝ) :
    Module.finrank ℝ (LinearMap.ker Sᵀ.mulVecLin) = m - S.rank := by
  have h := finrank_ker_mulVecLin r m Sᵀ
  rwa [Matrix.rank_transpose] at h

/-- Flux-space orthogonality: every `x ∈ ker S.mulVecLin` is orthogonal to
every `y ∈ range Sᵀ.mulVecLin`, since
`x ⬝ᵥ (Sᵀ *ᵥ z) = z ⬝ᵥ (S *ᵥ x) = 0`. -/
private theorem orth_flux (m r : ℕ) (S : Matrix (Fin m) (Fin r) ℝ)
    (x : Fin r → ℝ) (hx : x ∈ LinearMap.ker S.mulVecLin)
    (y : Fin r → ℝ) (hy : y ∈ LinearMap.range Sᵀ.mulVecLin) :
    x ⬝ᵥ y = 0 := by
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hy
  have hx0 : S *ᵥ x = 0 := by
    simpa only [Matrix.mulVecLin_apply] using LinearMap.mem_ker.mp hx
  rw [← hz, Matrix.mulVecLin_apply, Matrix.dotProduct_transpose_mulVec, hx0,
    dotProduct_zero]

/-- Concentration-space orthogonality: every `u ∈ range S.mulVecLin` is
orthogonal to every `w ∈ ker Sᵀ.mulVecLin`, from the flux case applied to
`Sᵀ`. -/
private theorem orth_conc (m r : ℕ) (S : Matrix (Fin m) (Fin r) ℝ)
    (u : Fin m → ℝ) (hu : u ∈ LinearMap.range S.mulVecLin)
    (w : Fin m → ℝ) (hw : w ∈ LinearMap.ker Sᵀ.mulVecLin) :
    u ⬝ᵥ w = 0 := by
  have hu' : u ∈ LinearMap.range (Sᵀ)ᵀ.mulVecLin := by
    rwa [Matrix.transpose_transpose]
  have h := orth_flux r m Sᵀ w hw u hu'
  rwa [dotProduct_comm] at h

/-- The flux subspaces meet trivially:
`ker S.mulVecLin ⊓ range Sᵀ.mulVecLin = ⊥`, since a common vector is
orthogonal to itself. -/
private theorem inf_flux_eq_bot (m r : ℕ) (S : Matrix (Fin m) (Fin r) ℝ) :
    LinearMap.ker S.mulVecLin ⊓ LinearMap.range Sᵀ.mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨hxk, hxr⟩ := Submodule.mem_inf.mp hx
  exact dotProduct_self_eq_zero.mp (orth_flux m r S x hxk x hxr)

/-- The flux subspaces span:
`ker S.mulVecLin ⊔ range Sᵀ.mulVecLin = ⊤`, by dimension counting with
`Submodule.finrank_sup_add_finrank_inf_eq`. -/
private theorem sup_flux_eq_top (m r : ℕ) (S : Matrix (Fin m) (Fin r) ℝ) :
    LinearMap.ker S.mulVecLin ⊔ LinearMap.range Sᵀ.mulVecLin = ⊤ := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker S.mulVecLin) (LinearMap.range Sᵀ.mulVecLin)
  have hinf := inf_flux_eq_bot m r S
  rw [hinf, finrank_bot, finrank_ker_mulVecLin m r S] at hsup
  have hrange : Module.finrank ℝ (LinearMap.range Sᵀ.mulVecLin) = S.rank := by
    have hrank : Sᵀ.rank = Module.finrank ℝ (LinearMap.range Sᵀ.mulVecLin) :=
      (Matrix.finrank_range_mulVecLin Sᵀ).symm
    have htrans : Sᵀ.rank = S.rank := Matrix.rank_transpose S
    omega
  rw [hrange] at hsup
  have hfin : Module.finrank ℝ ↥(LinearMap.ker S.mulVecLin ⊔ LinearMap.range Sᵀ.mulVecLin)
      = Module.finrank ℝ (Fin r → ℝ) := by
    rw [Module.finrank_fin_fun ℝ]
    have hrn := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
    rw [Module.finrank_fin_fun ℝ] at hrn
    have hrank : S.rank = Module.finrank ℝ (LinearMap.range S.mulVecLin) :=
      (Matrix.finrank_range_mulVecLin S).symm
    omega
  exact Submodule.eq_top_of_finrank_eq hfin

/-- Flux-space four-subspace decomposition:
`IsCompl (ker S.mulVecLin) (range Sᵀ.mulVecLin)`. -/
private theorem isCompl_flux (m r : ℕ) (S : Matrix (Fin m) (Fin r) ℝ) :
    IsCompl (LinearMap.ker S.mulVecLin) (LinearMap.range Sᵀ.mulVecLin) := by
  have hinf := inf_flux_eq_bot m r S
  have hsup := sup_flux_eq_top m r S
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · simp only [hinf, le_refl]
  · simp only [hsup, le_refl]

/-- Concentration-space four-subspace decomposition:
`IsCompl (range S.mulVecLin) (ker Sᵀ.mulVecLin)`, from the flux case applied
to `Sᵀ`. -/
private theorem isCompl_conc (m r : ℕ) (S : Matrix (Fin m) (Fin r) ℝ) :
    IsCompl (LinearMap.range S.mulVecLin) (LinearMap.ker Sᵀ.mulVecLin) := by
  have h := (isCompl_flux r m Sᵀ).symm
  rwa [Matrix.transpose_transpose] at h

/-- Conservation pools: for `c ∈ ker Sᵀ.mulVecLin` and a trajectory with
`HasDerivWithinAt (fun s => x s i) ((S *ᵥ v t) i)` on `Set.Icc 0 T` at every
`t ∈ Set.Icc 0 T`, the pool `c ⬝ᵥ x t` equals `c ⬝ᵥ x 0`. The pool has zero
derivative, hence is constant by `Convex.is_const_of_fderivWithin_eq_zero`;
the `T = 0` case is trivial. -/
private theorem pool_invariant (m r : ℕ) (S : Matrix (Fin m) (Fin r) ℝ)
    (c : Fin m → ℝ) (hc : c ∈ LinearMap.ker Sᵀ.mulVecLin)
    (T : ℝ) (hT : 0 ≤ T)
    (x : ℝ → Fin m → ℝ) (v : ℝ → Fin r → ℝ)
    (hderiv : ∀ t ∈ Set.Icc 0 T, ∀ i,
      HasDerivWithinAt (fun s => x s i) ((S *ᵥ v t) i) (Set.Icc 0 T) t)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    c ⬝ᵥ x t = c ⬝ᵥ x 0 := by
  have hc0 : Sᵀ *ᵥ c = 0 := by
    simpa only [Matrix.mulVecLin_apply] using LinearMap.mem_ker.mp hc
  have horth : ∀ s : ℝ, c ⬝ᵥ (S *ᵥ v s) = 0 := by
    intro s
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hc0,
      zero_dotProduct]
  have hzero : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s => c ⬝ᵥ x s) 0 (Set.Icc 0 T) s := by
    intro s hs
    have h1 : ∀ i, HasDerivWithinAt (fun s => c i * x s i) (c i * (S *ᵥ v s) i)
        (Set.Icc 0 T) s :=
      fun i => HasDerivWithinAt.const_mul (c i) (hderiv s hs i)
    have h2 := HasDerivWithinAt.fun_sum (fun i (_ : i ∈ Finset.univ) => h1 i)
    have h3 : (∑ i, c i * (S *ᵥ v s) i) = 0 := horth s
    simpa only [dotProduct, h3] using h2
  rcases eq_or_lt_of_le hT with rfl | hpos
  · have ht0 : t = 0 := by
      obtain ⟨htl, htr⟩ := Set.mem_Icc.mp ht
      exact le_antisymm htr htl
    rw [ht0]
  · have h0mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.mem_Icc.mpr ⟨le_rfl, hT⟩
    have hdiff : DifferentiableOn ℝ (fun s => c ⬝ᵥ x s) (Set.Icc 0 T) :=
      fun s hs => (hzero s hs).differentiableWithinAt
    have hf' : ∀ s ∈ Set.Icc 0 T,
        fderivWithin ℝ (fun s => c ⬝ᵥ x s) (Set.Icc 0 T) s = 0 := by
      intro s hs
      have hU := (uniqueDiffOn_Icc hpos).uniqueDiffWithinAt hs
      have hF := (hzero s hs).hasFDerivWithinAt.fderivWithin hU
      simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hF
    exact (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero hdiff hf' ht h0mem

/-- **Stoichiometric rank–nullity and conservation pools** (Palsson 2015, Part III;
Heinrich–Schuster 1996, Ch. 2, §§2.2–2.3). For a metabolic network of `m ≥ 1`
internal metabolites and `r ≥ 1` reactions with stoichiometric matrix
`S : Matrix (Fin m) (Fin r) ℝ` of rank `ρ = S.rank`: the steady-state flux
subspace `ker S` has dimension `r - ρ`; the left nullspace `ker Sᵀ` of linear
conserved-moiety pools has dimension `m - ρ`; `ker S` and `im Sᵀ` are
complementary orthogonal subspaces of flux space, as are `im S` and `ker Sᵀ`
of concentration space, with orthogonality in the standard Euclidean inner
product (`dotProduct`); and every pool `c ∈ ker Sᵀ` is time-invariant along
every trajectory solving `ẋ = S v` on `[0, T]`, with `x t - x 0 ∈ im S`.
Differentiability is stated componentwise, with one-sided derivatives allowed
at the endpoints (`HasDerivWithinAt` on `Set.Icc 0 T`); `0 ≤ T` fixes the
nonempty-horizon regime.

Sources: B. Ø. Palsson, _Systems Biology: Constraint-based Reconstruction and
Analysis_, Cambridge University Press (2015), Part III,
https://doi.org/10.1017/cbo9781139854610; R. Heinrich and S. Schuster,
_The Regulation of Cellular Systems_, Springer (1996), Ch. 2, §§2.2–2.3,
https://doi.org/10.1007/978-1-4613-1161-4. -/
public theorem stoichiometricFourSubspace_conservationPools
    (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) (S : Matrix (Fin m) (Fin r) ℝ) :
    (Module.finrank ℝ (LinearMap.ker S.mulVecLin) = r - S.rank ∧
      Module.finrank ℝ (LinearMap.ker Sᵀ.mulVecLin) = m - S.rank) ∧
    (IsCompl (LinearMap.ker S.mulVecLin) (LinearMap.range Sᵀ.mulVecLin) ∧
      (∀ x ∈ LinearMap.ker S.mulVecLin, ∀ y ∈ LinearMap.range Sᵀ.mulVecLin,
        x ⬝ᵥ y = 0)) ∧
    (IsCompl (LinearMap.range S.mulVecLin) (LinearMap.ker Sᵀ.mulVecLin) ∧
      (∀ u ∈ LinearMap.range S.mulVecLin, ∀ w ∈ LinearMap.ker Sᵀ.mulVecLin,
        u ⬝ᵥ w = 0)) ∧
    ∀ (c : Fin m → ℝ), c ∈ LinearMap.ker Sᵀ.mulVecLin →
      ∀ (T : ℝ), 0 ≤ T →
        ∀ (x : ℝ → Fin m → ℝ) (v : ℝ → Fin r → ℝ),
          (∀ t ∈ Set.Icc 0 T, ∀ i,
            HasDerivWithinAt (fun s => x s i) ((S *ᵥ v t) i) (Set.Icc 0 T) t) →
          ∀ t ∈ Set.Icc 0 T, c ⬝ᵥ x t = c ⬝ᵥ x 0 ∧ x t - x 0 ∈ LinearMap.range S.mulVecLin := by
  -- The pinned statement requires `1 ≤ m` and `1 ≤ r`, though the proof below
  -- needs no lower bound on the dimensions.
  have _ : 0 < m := hm
  have _ : 0 < r := hr
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact finrank_ker_mulVecLin m r S
  · exact finrank_ker_transpose_mulVecLin m r S
  · exact isCompl_flux m r S
  · exact orth_flux m r S
  · exact isCompl_conc m r S
  · exact orth_conc m r S
  · intro c hc T hT x v hderiv t ht
    have hcons : ∀ w ∈ LinearMap.ker Sᵀ.mulVecLin, w ⬝ᵥ x t = w ⬝ᵥ x 0 :=
      fun w hw => pool_invariant m r S w hw T hT x v hderiv t ht
    refine ⟨hcons c hc, ?_⟩
    have hsup := IsCompl.sup_eq_top (isCompl_conc m r S)
    have htop : x t - x 0 ∈ LinearMap.range S.mulVecLin ⊔ LinearMap.ker Sᵀ.mulVecLin := by
      rw [hsup]
      exact Submodule.mem_top
    obtain ⟨u, hu, w, hw, huv⟩ := Submodule.mem_sup.mp htop
    have hyw : (x t - x 0) ⬝ᵥ w = 0 := by
      rw [sub_dotProduct, dotProduct_comm (x t) w,
        dotProduct_comm (x 0) w, hcons w hw, sub_self]
    have huw0 : u ⬝ᵥ w = 0 := orth_conc m r S u hu w hw
    have hww : w ⬝ᵥ w = 0 := by
      have hw_eq : w = (x t - x 0) - u := by rw [← huv, add_sub_cancel_left]
      nth_rewrite 1 [hw_eq]
      rw [sub_dotProduct, hyw, huw0, sub_self]
    have hw0 : w = 0 := dotProduct_self_eq_zero.mp hww
    rw [← huv, hw0, add_zero]
    exact hu

end MathlibExt.LinearAlgebra.Matrix.FourSubspaces
