/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.StieltjesRSIntegral
public import Mathlib.Topology.ContinuousOn

@[expose] public section

namespace MathlibExt.Analysis.Integration.ImproperRiemannIntegralWanted

open Filter Set Topology

def HasImproperRiemannIntegralAt (f : ℝ → ℝ) (a b c I : ℝ) : Prop :=
  (c = b ∧ Tendsto (fun t : ℝ => rsIntegral f id a t) (𝓝[<] b) (𝓝 I)) ∨
  (c = a ∧ Tendsto (fun t : ℝ => rsIntegral f id t b) (𝓝[>] a) (𝓝 I)) ∨
  (a < c ∧ c < b ∧ ∃ L R : ℝ,
    Tendsto (fun s : ℝ => rsIntegral f id a s) (𝓝[<] c) (𝓝 L) ∧
    Tendsto (fun t : ℝ => rsIntegral f id t b) (𝓝[>] c) (𝓝 R) ∧ I = L + R)

/-- **Improper Riemann integral at a finite singularity.** Let `a < b`, let
`c ∈ [a, b]`, and let `f : ℝ → ℝ` be continuous on `[a, b] \ {c}` with its
subspace topology. The integral is an `Option ℝ`: `some I` means convergence
with value `I`, and `none` means divergence.

For `c = b`, continuity is on `[a, b)` and `I = lim_{t → b⁻} ∫_a^t f(x) dx`.
For `c = a`, continuity is on `(a, b]` and `I = lim_{t → a⁺} ∫_t^b f(x) dx`.
For `a < c < b`, the two finite real limits
`L = lim_{s → c⁻} ∫_a^s f(x) dx` and `R = lim_{t → c⁺} ∫_t^b f(x) dx`
must exist separately, and `I = L + R`. In each case the integral diverges
exactly when the required finite limits do not exist. Each proper integral
is `rsIntegral f id`, the Riemann–Stieltjes integral with identity integrator.

Source: Gilbert Strang and Edwin Herman, *Calculus Volume 2*, OpenStax (2016),
publisher's online edition, content version `8dbc2ce`, §3.7, “Improper Integrals,”
definition, equations (3.19)–(3.21):
https://openstax.org/books/calculus-volume-2/pages/3-7-improper-integrals#fs-id1165042333401.
-/
def_wanted improperRiemannIntegralAt (f : ℝ → ℝ) (a b c : ℝ) (hab : a < b)
    (hc : c ∈ Icc a b) (hf : Continuous (fun x : ↥(Icc a b \ {c}) => f x)) :
    {value : Option ℝ //
      (∀ I : ℝ, value = some I ↔ HasImproperRiemannIntegralAt f a b c I) ∧
      (value = none ↔ ¬ ∃ I : ℝ, HasImproperRiemannIntegralAt f a b c I)}

end MathlibExt.Analysis.Integration.ImproperRiemannIntegralWanted
