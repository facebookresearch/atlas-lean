/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.Stoichiometry.Balance
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Open elemental balance

In an open reactor whose species amounts change by stream flows and by reactions, every balance
coordinate that each reaction conserves (an element, the charge, or any row annihilating the
stoichiometric matrix) changes only through the streams.

## Main results

* `open_elemental_balance`: the balance amounts `A *ᵥ n t` have derivative `A *ᵥ (fIn t - fOut t)`;
  a closed reactor keeps them constant on an interval, and at a steady state the amounts entering
  equal those leaving.

## Conventions

The species amounts are `n t : ι → ℝ` and the balance coordinates are indexed by a finite type
`κ`. Derivatives are taken within the time set `I`. The balance hypothesis says that every column
of the stoichiometric matrix `N` is balanced for `A` in the sense of
`Chemistry.Stoichiometry.IsBalanced`, which makes `A * N = 0`; a single conserved row `ℓ` is the
case of a matrix `A` with one row.

-/

namespace Domains.Chemistry.ProcessBalances.OpenElementalBalance

open Matrix

/-- **Open elemental balance.** Let the balance coordinates, the species and the reactions be
indexed by finite sets. Let $A$ be a real matrix whose rows are balance coordinates, for instance
the composition matrix, with $A_{bs}$ the amount of element (or charge) $b$ in one formula unit of
species $s$, or a single row $\ell^{\mathsf T}$. Let $N$ be a stoichiometric matrix each of whose
columns is a reaction balanced for $A$, so that $AN = 0$. Let $I$ be an
interval of times, and let the species amounts $n(t)$ of an open reactor have, at every
$t \in I$, the derivative within $I$

$$n'(t) = F_{\mathrm{in}}(t) - F_{\mathrm{out}}(t) + N\,w(t)$$

for stream flows $F_{\mathrm{in}}$, $F_{\mathrm{out}}$ and reaction rates $w$. Then:

1. at every $t \in I$, the balance amounts $A\,n(t)$ have the derivative within $I$

    $$\frac{d}{dt}\,A\,n(t) = A\bigl(F_{\mathrm{in}}(t) - F_{\mathrm{out}}(t)\bigr);$$

2. a closed reactor, with $F_{\mathrm{in}} = F_{\mathrm{out}} = 0$ on $I$, keeps $A\,n$ constant
   on $I$;
3. at a steady state, where $F_{\mathrm{in}}(t) - F_{\mathrm{out}}(t) + N\,w(t) = 0$, the balance
   amounts entering equal those leaving: $A\,F_{\mathrm{in}}(t) = A\,F_{\mathrm{out}}(t)$.

Source: Derived here from the [open elemental balance](https://github.com/facebookresearch/atlas-lean/blob/0400680878d0e6a9dc821c54d24b46cc51be8085/graph/roadmap/Chemistry/amounts-and-stoichiometry/process-material-balances/open-elemental-balance.md). -/
public theorem open_elemental_balance {κ ι ρ : Type*} [Finite κ] [Fintype ι] [Fintype ρ]
    (A : Matrix κ ι ℝ) (N : Matrix ι ρ ℝ)
    (hN : ∀ r, Chemistry.Stoichiometry.IsBalanced A (fun s => N s r))
    {I : Set ℝ} (hI : Convex ℝ I) {n fIn fOut : ℝ → ι → ℝ} {w : ℝ → ρ → ℝ}
    (hn : ∀ t ∈ I, HasDerivWithinAt n (fIn t - fOut t + N *ᵥ w t) I t) :
    (∀ t ∈ I, HasDerivWithinAt (fun t => A *ᵥ n t) (A *ᵥ (fIn t - fOut t)) I t) ∧
      ((∀ t ∈ I, fIn t = 0 ∧ fOut t = 0) → ∀ t ∈ I, ∀ t' ∈ I, A *ᵥ n t = A *ᵥ n t') ∧
      (∀ t, fIn t - fOut t + N *ᵥ w t = 0 → A *ᵥ fIn t = A *ᵥ fOut t) := by
  have := Fintype.ofFinite κ
  -- Every reaction is balanced, so `A` kills every combination of the columns of `N`.
  have hAN : A * N = 0 := by
    ext b r
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hN r) b
  have hkey : ∀ v, A *ᵥ (N *ᵥ v) = 0 := fun v => by
    rw [Matrix.mulVec_mulVec, hAN, Matrix.zero_mulVec]
  -- Differentiate the continuous linear map `v ↦ A *ᵥ v` along `n`.
  have h1 : ∀ t ∈ I, HasDerivWithinAt (fun t => A *ᵥ n t) (A *ᵥ (fIn t - fOut t)) I t := by
    intro t ht
    let L : (ι → ℝ) →L[ℝ] (κ → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
    have hL : ∀ v, L v = A *ᵥ v := fun v => rfl
    have := HasFDerivAt.comp_hasDerivWithinAt t L.hasFDerivAt (hn t ht)
    simpa [Function.comp_def, hL, Matrix.mulVec_add, hkey] using this
  refine ⟨h1, fun hclosed t ht t' ht' => ?_, fun t hss => ?_⟩
  · -- Closed reactor: the derivative vanishes on the interval.
    have hd : ∀ s ∈ I, HasDerivWithinAt (fun t => A *ᵥ n t) 0 I s := fun s hs => by
      simpa [(hclosed s hs).1, (hclosed s hs).2] using h1 s hs
    have h0 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun _ _ => (norm_zero (E := κ → ℝ)).le) hI ht' ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h0
    exact h0
  · -- Steady state: apply `A` to the vanishing right-hand side.
    have h := congrArg (A *ᵥ ·) hss
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, hkey, add_zero, Matrix.mulVec_zero] at h
    exact sub_eq_zero.1 h

end Domains.Chemistry.ProcessBalances.OpenElementalBalance
