/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.ContinuousMapZero

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Economics.Finance

open MeasureTheory
open scoped ContinuousMapZero

/-- **Dense range of a weighted Riemann–Liouville operator.** Let $0<v<T$ and $0<H<1/2$.
On real continuous functions on $[v,T]$ vanishing at $v$, give the domain and codomain the
uniform topology. For $(\gamma,\beta)$ equal to either $(1/2-H,H-1/2)$ or
$(2H,1/2-H)$, multiply a path $f$ by $s^\beta$, extend by zero below $v$, and apply the
Riemann–Liouville integral of order $\gamma$ from $0$ to $t$. The integral is well-defined;
the resulting map takes values in the same path space, is continuous and has dense range.

The left endpoint serves as `0` in Mathlib's `ContinuousMapZero`. `IntervalIntegrable`
requires that the integral actually exists; its value is unchanged by the convention for
`Real.rpow` at the single point $s=t$. Both exponent pairs have $\gamma-1>-1$.

Source: P. Guasoni, M. Rásonyi and W. Schachermayer, *Consistent price systems and face-lifting
pricing under transaction costs*, Ann. Appl. Probab. 18(2) (2008), 491–520,
[§4.2, Lemmas 4.3 and 4.4](https://arxiv.org/pdf/0803.4416) (pp. 23–24 of the electronic
reprint). The normalized integral is defined immediately before Lemma 4.3. -/
theorem_wanted weighted_riemannLiouville_denseRange (v T H : ℝ)
    (hv : 0 < v) (hvT : v < T) (hH : 0 < H) (hHhalf : H < 1 / 2)
    (γ β : ℝ) (hpair : (γ, β) = (1 / 2 - H, H - 1 / 2) ∨ (γ, β) = (2 * H, 1 / 2 - H)) :
    letI : Zero (Set.Icc v T) := ⟨⟨v, le_rfl, hvT.le⟩⟩
    let kernel (f : C(Set.Icc v T, ℝ)₀) (t : Set.Icc v T) (s : ℝ) : ℝ :=
      (t.val - s) ^ (γ - 1) *
        (if hs : s ∈ Set.Icc v T then s ^ β * f ⟨s, hs⟩ else 0)
    (∀ (f : C(Set.Icc v T, ℝ)₀) (t : Set.Icc v T),
      IntervalIntegrable (kernel f t) volume 0 t.val) ∧
    ∃ L : C(Set.Icc v T, ℝ)₀ → C(Set.Icc v T, ℝ)₀,
      (∀ f t, L f t = (Real.Gamma γ)⁻¹ * ∫ s in 0..t.val, kernel f t s) ∧
      Continuous L ∧ DenseRange L

end WantedExt.Economics.Finance
