/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

namespace Domains.Biology.Physiology.KNDyNetwork

open scoped NNReal

/-- **KNDy network equations with prescribed basal input.** For nonnegative dynorphin and
neurokinin B concentrations $D$ and $N$ (nM) and nonnegative mean firing rate $v$ (spikes/min),
return $(dD/dt,dN/dt,dv/dt)$, in that order, with time measured in minutes.

The three rates are $f_D(v)-d_DD$, $f_N(v,D)-d_NN$, and $f_v(v,N)-d_vv$, where

$$
f_D(v)=k_D\frac{v^2}{v^2+K_v^2},\qquad
f_N(v,D)=k_N\frac{v^2}{v^2+K_v^2}\frac{K_D^2}{D^2+K_D^2}.
$$

The firing-rate drive is $f_v(v,N)=v_0(1-\exp(-I))/(1+\exp(-I))$, with
$I=I_0+k_v(e+N^2/(N^2+K_N^2))v$. The three decay coefficients $d_D,d_N,d_v$, the two signalling
strengths $k_D,k_N$, the half-maximal levels $K_v,K_D,K_N$, the maximum rate of firing-rate increase
$v_0$, the network excitability $k_v$, and the prescribed basal input $I_0$ are strictly positive.
The NKB-independent contribution $e$ is an arbitrary real constant. The rates are signed; this
is a definition of the field, not a claim about existence of trajectories or inferred parameters.

Source: Voliotis et al., *Modulation of pulsatile GnRH dynamics across the ovarian cycle via
changes in the network excitability and basal activity of the arcuate kisspeptin network*,
eLife 10 (2021), e71252, [doi:10.7554/eLife.71252](https://doi.org/10.7554/eLife.71252),
“Mathematical model of the KNDy network”, Eqs. (1)–(3) and the subsequent rate formulas (p. 13),
and Table 1 (p. 14) for parameter meanings and units. The positive basal constant is prescribed
here in place of the source's expression in the basal-activity parameter $b$; the stated
positivity and nonnegativity restrictions are those of this formulation. -/
noncomputable def vectorField
    (dD dN dv kD kN Kv KD KN v₀ kv I₀ : Set.Ioi (0 : ℝ)) (e : ℝ)
    (D N v : ℝ≥0) : ℝ × ℝ × ℝ :=
  let d : ℝ := D
  let n : ℝ := N
  let r : ℝ := v
  let activity := r ^ 2 / (r ^ 2 + (Kv : ℝ) ^ 2)
  let dynorphinFactor := (KD : ℝ) ^ 2 / (d ^ 2 + (KD : ℝ) ^ 2)
  let neurokininFactor := n ^ 2 / (n ^ 2 + (KN : ℝ) ^ 2)
  let input := (I₀ : ℝ) + (kv : ℝ) * (e + neurokininFactor) * r
  let drive := (v₀ : ℝ) * ((1 - Real.exp (-input)) / (1 + Real.exp (-input)))
  ((kD : ℝ) * activity - (dD : ℝ) * d,
    (kN : ℝ) * activity * dynorphinFactor - (dN : ℝ) * n,
    drive - (dv : ℝ) * r)

end Domains.Biology.Physiology.KNDyNetwork
