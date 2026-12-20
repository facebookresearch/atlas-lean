/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.OrdinalInvariance
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max

/-! # Focus-weighted utility -/

@[expose] public section

namespace Domains.Economics.Preference.Focusing

/-- **Consumption utility.** For an option `c ∈ ℝ^K` (as `Fin K → ℝ`) and attribute utilities
`u k : ℝ → ℝ`, the consumption utility is `U(c) = ∑ₖ u k (c k)`, the unweighted sum of the
option's attribute utilities. By Assumption 2, welfare is consumption utility.

Source: B. Kőszegi and A. Szeidl, *A model of focusing in economic choice*, QJE 128(1) (2013),
§II.A, p. 57 (the definition of `U`), and p. 58, Assumption 2,
<https://doi.org/10.1093/qje/qjs049>. -/
def consumptionUtility {K : ℕ} (u : Fin K → ℝ → ℝ) (c : Fin K → ℝ) : ℝ :=
  ∑ k, u k (c k)

open Classical in
/-- **Attribute utility range.** For a finite nonempty menu `C`, the range `Δₖ(C)` is the maximum
minus the minimum of the values `u k (c k)` for `c ∈ C`. Its value lies in `[0, ∞)`.

Source: B. Kőszegi and A. Szeidl, *A model of focusing in economic choice*, QJE 128(1) (2013),
§II.A, p. 57, Assumption 1, <https://doi.org/10.1093/qje/qjs049>. -/
noncomputable def attributeRange {K : ℕ} (u : Fin K → ℝ → ℝ) (C : Finset (Fin K → ℝ))
    (hC : C.Nonempty) (k : Fin K) : Set.Ici (0 : ℝ) :=
  let values := C.image fun c => u k (c k)
  have hv : values.Nonempty := hC.image _
  ⟨values.max' hv - values.min' hv, sub_nonneg.mpr (Finset.min'_le_max' values hv)⟩

/-- **Focus-weighted utility.** Let `C` be a finite nonempty menu in `ℝ^K`, with real attribute
utilities `u k`. A strictly increasing focus function `g` assigns a real weight to each
nonnegative utility range. For an option `c ∈ C`, its focus-weighted utility is
`Ũ(c, C) = ∑ₖ g (Δₖ(C)) * u k (c k)`, where `Δₖ(C)` is the range of attribute `k`'s utility over
the menu: the maximum minus the minimum of `u k (c' k)` for `c' ∈ C`. Welfare is instead the
consumption utility `U(c) = ∑ₖ u k (c k)`. The hypothesis `_hg` is the model's strict increase
assumption; evaluating the sum does not use its proof.

Source: B. Kőszegi and A. Szeidl, *A model of focusing in economic choice*, QJE 128(1) (2013),
§II.A, pp. 57–58, Eq. (1) and Assumptions 1–2, <https://doi.org/10.1093/qje/qjs049>. -/
noncomputable def focusWeightedUtility {K : ℕ} (u : Fin K → ℝ → ℝ)
    (g : Set.Ici (0 : ℝ) → ℝ) (_hg : StrictMono g) (C : Finset (Fin K → ℝ))
    (hC : C.Nonempty) (c : C) : ℝ :=
  ∑ k, g (attributeRange u C hC k) * u k (c.val k)

/-- **Choice by focus-weighted utility.** Let `C` be a finite nonempty menu in `ℝ^K`, with real
attribute utilities `u k` and a strictly increasing focus function `g` on `[0, ∞)`. The chosen
set consists of the options `c ∈ C` that maximize `Ũ(c, C) = ∑ₖ g (Δₖ(C)) * u k (c k)` over `C`,
where `Δₖ(C)` is the maximum minus the minimum of `u k (c' k)` for `c' ∈ C`. Every maximizer is
kept, and no tie-breaking rule is imposed.

Source: B. Kőszegi and A. Szeidl, *A model of focusing in economic choice*, QJE 128(1) (2013),
§II.A, p. 57, Eq. (1), <https://doi.org/10.1093/qje/qjs049>, states the maximization criterion.
The set of all maximizers expresses that criterion without specifying how to select one. -/
noncomputable def focusChoice {K : ℕ} (u : Fin K → ℝ → ℝ)
    (g : Set.Ici (0 : ℝ) → ℝ) (hg : StrictMono g) (C : Finset (Fin K → ℝ))
    (hC : C.Nonempty) : Set (Fin K → ℝ) :=
  Subtype.val '' MathlibExt.Economics.utilityChoice (focusWeightedUtility u g hg C hC) Set.univ

end Domains.Economics.Preference.Focusing
