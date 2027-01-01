/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.HigherPartials
public import Mathlib.Data.Fin.VecNotation

namespace WantedExt.Physics.FixedEndStringWanted

open MetaMathlibExt

@[expose] public def IsFixedEndStringSolution (L a : ℝ) (f g : ℝ → ℝ)
    (u : (Fin 2 → ℝ) → ℝ) : Prop :=
  ContinuousOn u {p : Fin 2 → ℝ | p 0 ∈ Set.Icc 0 L ∧ 0 < p 1} ∧
  (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioi (0 : ℝ), ∀ i : Fin 2,
    DifferentiableAt ℝ
      (fun s : ℝ => u (![x, t] + s • Pi.single i (1 : ℝ))) 0 ∧
    DifferentiableAt ℝ
      (fun s : ℝ => partialDeriv u i (![x, t] + s • Pi.single i (1 : ℝ))) 0) ∧
  (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioi (0 : ℝ),
    partialDeriv (partialDeriv u 1) 1 ![x, t] =
      a ^ 2 * partialDeriv (partialDeriv u 0) 0 ![x, t]) ∧
  (∀ t ∈ Set.Ioi (0 : ℝ), u ![0, t] = 0 ∧ u ![L, t] = 0) ∧
  (∀ x ∈ Set.Ioo 0 L, u ![x, 0] = f x) ∧
  (∀ x ∈ Set.Ioo 0 L,
    HasDerivWithinAt (fun s : ℝ => u (![x, 0] + s • Pi.single 1 (1 : ℝ))) (g x) (Set.Ici 0) 0)

/-- **Fixed-end string problem with prescribed displacement and velocity.**
For length `L > 0`, wave speed `a > 0`, and real initial profiles `f` and `g`,
specifies a predicate `P : ((Fin 2 → ℝ) → ℝ) → Prop` by
`∀ u, P u ↔ IsFixedEndStringSolution L a f g u`. Thus `P u` holds exactly when
the supplied displacement `u`, with space in coordinate `0` and time in coordinate `1`,
satisfies all of the following defining conditions:

* `u` is continuous on the closed spatial strip `0 ≤ x ≤ L`, `t > 0`, including
  its endpoints, so the boundary values are linked to the interior.
* At `0 < x < L` and `t > 0`, the first space and time coordinate derivatives and
  their respective iterated second coordinate derivatives exist.
* At `0 < x < L` and `t > 0`, the wave equation is `u_tt = a² * u_xx`.
* For `t > 0`, the endpoints are stationary: `u(0,t) = u(L,t) = 0`.
* At `0 < x < L`, the initial displacement is `u(x,0) = f(x)`.
* At `0 < x < L`, the initial velocity is `g(x)`: the right derivative of `u(x,t)` in time
  at `t = 0` exists and equals `g(x)`.

The derivatives at `t > 0` are ordinary two-sided derivatives of coordinate-axis slices. At time
zero only the times `t ≥ 0` count, so the values of `u` at negative times are unused.
Explicit existence conditions prevent the totalized `partialDeriv` from
standing in for a missing derivative. The profiles and displacement are represented by
total real functions; profile values outside `(0,L)` are unused. No continuity of second
derivatives or joint `C²` regularity is required, and no endpoint condition is imposed at
time zero. The returned subtype specifies a predicate, not a displacement; it makes no
claim that a solution exists for arbitrary profiles.

Source: Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*]
(https://www.jirka.org/diffyqs/diffyqs.pdf), edition 6, version 6.11, §4.7,
pp. 243–244, equation (4.13); §4.8, p. 252, equations (4.15)–(4.16). -/
public def_wanted fixed_end_string_problem (L a : ℝ) (hL : 0 < L) (ha : 0 < a)
    (f g : ℝ → ℝ) :
    {P : ((Fin 2 → ℝ) → ℝ) → Prop //
      ∀ u : (Fin 2 → ℝ) → ℝ, P u ↔ IsFixedEndStringSolution L a f g u}

end WantedExt.Physics.FixedEndStringWanted
