/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.StringTheory.NambuGotoPolyakov

/-!
# Variational equations of the Nambu–Goto and Polyakov actions

The first-variation statements for the Nambu–Goto and Polyakov actions, in the single-chart
setting of `PhyslibExt.StringTheory.NambuGotoPolyakov`: the variation of the Polyakov action in
the inverse metric, its matter equation, the Nambu–Goto equation of motion, and the classical
equivalence of the critical points of the two actions.

## References

* [D. Tong, *Lectures on String Theory* (§1.2.2, (1.21); §1.3, (1.23)–(1.25))][tong2012string].
-/

open MeasureTheory Set
open scoped ContDiff

namespace WantedExt.Physics.NambuGotoPolyakov

open PhyslibExt.StringTheory

variable {d : ℕ}

/-- **The variation of the Polyakov action in the inverse metric.** Let $U$ be open, $K \subseteq U$
compact, $X$ smooth on $U$ and $h$ a Lorentzian metric on $U$. For every field $\delta g$ of
symmetric $2 \times 2$ matrices with smooth entries and closed support in the interior of $K$, the
map $\varepsilon \mapsto S_{\mathrm P}[X, (h^{-1} + \varepsilon\,\delta g)^{-1}]$ over $K$ has
derivative $-\frac T2\int_K\sqrt{-\det h}\,T_{ab}\,\delta g^{ab}\,d^2\sigma$ at $\varepsilon = 0$,
where $T_{ab}$ is the stress tensor of $(X, h)$ and $\delta g$ is the variation $\delta h^{ab}$ of
the inverse metric.

Source: [D. Tong, *Lectures on String Theory* (§1.3, (1.24))][tong2012string]. -/
public theorem_wanted polyakovAction_hasDerivAt_inverseMetric (T : ℝ) {U K : Set (Fin 2 → ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)}
    (hX : ContDiffOn ℝ ∞ X U) {h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hh : IsLorentzianMetricOn U h) {δg : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hδg : ∀ a b, ContDiff ℝ ∞ fun σ => δg σ a b) (hsupp : tsupport δg ⊆ interior K)
    (hsymm : ∀ σ, (δg σ).IsSymm) :
    HasDerivAt (fun ε : ℝ => polyakovAction T K X (fun σ => ((h σ)⁻¹ + ε • δg σ)⁻¹))
      (-(T / 2) * ∫ σ in K, √(-(h σ).det) * ∑ a, ∑ b, stressTensor X h σ a b * δg σ a b) 0

/-- **The matter equation of the Polyakov action.** Let $T > 0$, $U$ open, $X$ smooth on $U$ and $h$
a Lorentzian metric on $U$. The map
$\varepsilon \mapsto S_{\mathrm P}[X + \varepsilon\,\delta X, h]$ over $K$ has derivative $0$ at
$\varepsilon = 0$ for every compact $K \subseteq U$ and every smooth $\delta X$ with closed support
in the interior of $K$ exactly when
$\partial_a\bigl(\sqrt{-\det h}\,h^{ab}\partial_bX^\mu\bigr) = 0$ at every point of $U$, for every
$\mu$.

Source: [D. Tong, *Lectures on String Theory* (§1.3, (1.23))][tong2012string]. -/
public theorem_wanted polyakov_matterEquation {T : ℝ} (hT : 0 < T) {U : Set (Fin 2 → ℝ)}
    (hU : IsOpen U) {X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)} (hX : ContDiffOn ℝ ∞ X U)
    {h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} (hh : IsLorentzianMetricOn U h) :
    (∀ K : Set (Fin 2 → ℝ), IsCompact K → K ⊆ U → ∀ δX : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ),
      ContDiff ℝ ∞ δX → tsupport δX ⊆ interior K →
        HasDerivAt (fun ε : ℝ => polyakovAction T K (X + ε • δX) h) 0 0) ↔
      ∀ σ ∈ U, waveOperator X h σ = 0

/-- **The Nambu–Goto equation of motion.** Let $T > 0$, $U$ open and $X$ a timelike immersion on
$U$, with induced metric $\gamma$. Then $X$ is a critical point of the Nambu–Goto action on $U$
exactly when $\partial_a\bigl(\sqrt{-\det\gamma}\,\gamma^{ab}\partial_bX^\mu\bigr) = 0$ at every
point of $U$, for every $\mu$.

Source: [D. Tong, *Lectures on String Theory* (§1.2.2, (1.21))][tong2012string]. -/
public theorem_wanted nambuGoto_criticalOn_iff {T : ℝ} (hT : 0 < T) {U : Set (Fin 2 → ℝ)}
    (hU : IsOpen U) {X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)} (hX : IsTimelikeImmersionOn U X) :
    IsNambuGotoCriticalOn T U X ↔ ∀ σ ∈ U, waveOperator X (inducedMetric X) σ = 0

/-- **Classical equivalence of the critical points.** Let $T > 0$, $U$ open, $X$ a timelike
immersion on $U$ with induced metric $\gamma$, and $h$ a Lorentzian metric on $U$. Then $(X, h)$ is
a critical point of the Polyakov action on $U$ exactly when $h = \mu\gamma$ on $U$ for a function
$\mu$ that is smooth on $U$ with no zero in $U$, and $X$ is a critical point of the Nambu–Goto
action on $U$.

Source: the ATLAS roadmap page *Nambu–Goto and Polyakov string actions* (item 4), which follows
[D. Tong, *Lectures on String Theory* (§1.3, (1.23)–(1.25) and the paragraph after
them)][tong2012string]. -/
public theorem_wanted polyakov_criticalOn_iff {T : ℝ} (hT : 0 < T) {U : Set (Fin 2 → ℝ)}
    (hU : IsOpen U) {X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)} (hX : IsTimelikeImmersionOn U X)
    {h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} (hh : IsLorentzianMetricOn U h) :
    IsPolyakovCriticalOn T U X h ↔
      (∃ μ : (Fin 2 → ℝ) → ℝ, ContDiffOn ℝ ∞ μ U ∧ (∀ σ ∈ U, μ σ ≠ 0) ∧
        ∀ σ ∈ U, h σ = μ σ • inducedMetric X σ) ∧ IsNambuGotoCriticalOn T U X

/-- **Critical points of the Polyakov action from those of the Nambu–Goto action.** Let $T > 0$, $U$
open and $X$ a timelike immersion on $U$ with induced metric $\gamma$ that is a critical point of
the Nambu–Goto action on $U$. For every function $\mu$ that is smooth on $U$ with no zero in $U$,
$(X, \mu\gamma)$ is a critical point of the Polyakov action on $U$.

Source: the ATLAS roadmap page *Nambu–Goto and Polyakov string actions* (item 4), which follows
[D. Tong, *Lectures on String Theory* (§1.3, (1.23)–(1.25) and the paragraph after
them)][tong2012string]. -/
public theorem_wanted polyakov_criticalOn_conformal {T : ℝ} (hT : 0 < T) {U : Set (Fin 2 → ℝ)}
    (hU : IsOpen U) {X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)} (hX : IsTimelikeImmersionOn U X)
    (hNG : IsNambuGotoCriticalOn T U X) {μ : (Fin 2 → ℝ) → ℝ} (hμ : ContDiffOn ℝ ∞ μ U)
    (hμ0 : ∀ σ ∈ U, μ σ ≠ 0) :
    IsPolyakovCriticalOn T U X (fun σ => μ σ • inducedMetric X σ)

end WantedExt.Physics.NambuGotoPolyakov
