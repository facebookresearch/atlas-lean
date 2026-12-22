/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NLagrangeSpectrumIsClosedNMarkoffSpectrum
import Mathlib.Topology.Order.Basic

open MetaMathlibExt Filter Topology

-- The classical Markoff spectrum is closed.
example : IsClosed (nMarkoffSpectrum 1) :=
  isClosed_nMarkoffSpectrum 1 le_rfl

-- Taking the closure of the $6$-Markoff spectrum adds no new points.
example : closure (nMarkoffSpectrum 6) = nMarkoffSpectrum 6 :=
  (isClosed_nMarkoffSpectrum 6 (by norm_num)).closure_eq

-- A limit of approximabilities of distinct irrational pairs is again such an approximability.
example (ξ ξ' : ℕ → ℝ) (x : ℕ → ℝ) (α : ℝ) (hξ : ∀ k, Irrational (ξ k))
    (hξ' : ∀ k, Irrational (ξ' k)) (hne : ∀ k, ξ k ≠ ξ' k)
    (hx : ∀ k, nMarkoffApproximability 3 (ξ k) (ξ' k) = x k)
    (hlim : Tendsto x atTop (𝓝 α)) :
    ∃ η η' : ℝ, Irrational η ∧ Irrational η' ∧ η ≠ η' ∧
      nMarkoffApproximability 3 η η' = α :=
  (isClosed_nMarkoffSpectrum 3 (by norm_num)).mem_of_tendsto hlim
    (Eventually.of_forall fun k => ⟨ξ k, ξ' k, hξ k, hξ' k, hne k, hx k⟩)

-- Together with divisibility, limits of points of $M_{12}$ lie in $M_4$.
example (x : ℕ → ℝ) (α : ℝ) (hx : ∀ k, x k ∈ nMarkoffSpectrum 12)
    (hlim : Tendsto x atTop (𝓝 α)) : α ∈ nMarkoffSpectrum 4 :=
  (isClosed_nMarkoffSpectrum 4 (by norm_num)).mem_of_tendsto hlim (Eventually.of_forall fun k =>
    (nSpectrum_subset_of_dvd 4 12 (by norm_num) (by norm_num) (by norm_num)).1.2 (hx k))

-- The values not in $M_2$ form an open set.
example : IsOpen (nMarkoffSpectrum 2)ᶜ :=
  (isClosed_nMarkoffSpectrum 2 (by norm_num)).isOpen_compl
