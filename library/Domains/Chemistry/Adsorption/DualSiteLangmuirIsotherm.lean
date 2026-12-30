/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.Adsorption.LangmuirIsotherm
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Dual-site Langmuir adsorption

Two independent populations of sites contribute to the loading at the same pressure.
Their saturation capacities add, as do their initial slopes. Equal affinities make
both populations have the same fractional occupancy at each pressure.
-/

namespace Domains.Chemistry.Adsorption.DualSiteLangmuirIsotherm

open Filter Topology LangmuirIsotherm

/-- **Dual-site Langmuir isotherm.** At pressure $P$, two independent populations of sites
with capacities $M_1,M_2$ and affinities $K_1,K_2$ have total loading
$L(P)=M_1\frac{K_1P}{1+K_1P}+M_2\frac{K_2P}{1+K_2P}$.
The physical model assumes positive capacities and affinities and $P\ge 0$; the formula
extends to all real inputs by taking a quotient with zero denominator to be zero.

Source: [C. M. Simon, *pyIAST Documentation* (ch. 7, DSLangmuir model, p. 21)][simon2018pyiast]. -/
@[expose] public noncomputable def dualSiteLangmuir (M₁ K₁ M₂ K₂ P : ℝ) : ℝ :=
  langmuirLoading M₁ K₁ P + langmuirLoading M₂ K₂ P

/-- **Strict increase of dual-site loading.** For positive site capacities and affinities,
loading is strictly increasing with pressure on $[0,\infty)$. -/
public theorem dualSiteLangmuir_strictMonoOn {M₁ K₁ M₂ K₂ : ℝ}
    (hM₁ : 0 < M₁) (hK₁ : 0 < K₁) (hM₂ : 0 < M₂) (hK₂ : 0 < K₂) :
    StrictMonoOn (dualSiteLangmuir M₁ K₁ M₂ K₂) (Set.Ici 0) :=
  (langmuirLoading_strictMonoOn hM₁ hK₁).add (langmuirLoading_strictMonoOn hM₂ hK₂)

/-- **Saturation of dual-site loading.** For $K_1,K_2>0$, loading tends to $M_1+M_2$
as $P\to+\infty$. This limit holds for arbitrary real $M_1,M_2$. -/
public theorem tendsto_dualSiteLangmuir_atTop (M₁ M₂ : ℝ) {K₁ K₂ : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    Tendsto (dualSiteLangmuir M₁ K₁ M₂ K₂) atTop (𝓝 (M₁ + M₂)) :=
  (tendsto_langmuirLoading_atTop M₁ hK₁).add (tendsto_langmuirLoading_atTop M₂ hK₂)

/-- **Henry constant for two sites.** The real extension has derivative
$L'(0)=M_1K_1+M_2K_2$ for all real parameters. In the physical regime this initial
slope is the Henry constant. -/
public theorem hasDerivAt_dualSiteLangmuir_zero (M₁ K₁ M₂ K₂ : ℝ) :
    HasDerivAt (dualSiteLangmuir M₁ K₁ M₂ K₂) (M₁ * K₁ + M₂ * K₂) 0 :=
  (hasDerivAt_langmuirLoading_zero M₁ K₁).add (hasDerivAt_langmuirLoading_zero M₂ K₂)

/-- **Single-site reduction at equal affinities.** If both affinities equal $K$, the two-site
loading is $(M_1+M_2)\frac{KP}{1+KP}$, the single-site law with the combined capacity.
This identity holds for all real $M_1,M_2,K,P$. -/
public theorem dualSiteLangmuir_same_affinity (M₁ M₂ K P : ℝ) :
    dualSiteLangmuir M₁ K M₂ K P = (M₁ + M₂) * (K * P / (1 + K * P)) :=
  (add_mul M₁ M₂ (langmuirCoverage K P)).symm

end Domains.Chemistry.Adsorption.DualSiteLangmuirIsotherm
