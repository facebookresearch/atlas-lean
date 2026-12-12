/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.EffectiveResistanceModulus

/-!
# Effective conductance, modulus and the metric property of effective resistance

Ericson, Poggi-Corradini and Zhang relate the effective resistance of a finite connected graph to
the modulus of the family of paths between two vertices. The statements below are:

* `modulus_eq_effectiveConductance`: `Mod(a, b) = C_eff(a, b)`;
* `effectiveResistance_pos`, `effectiveResistance_triangle`: `R_eff` is positive on distinct
  vertices of a connected graph and satisfies the triangle inequality (the other properties of a
  metric, `R_eff(a, a) = 0` and the symmetry, are `SimpleGraph.effectiveResistance_self` and
  `SimpleGraph.effectiveResistance_comm`).

The source states the first for distinct vertices of a connected graph; with Lean's conventions
for the infimum over the empty set (see the module documentation of
`MathlibExt.Combinatorics.SimpleGraph.EffectiveResistanceModulus`) both sides vanish for `a = b`
and for vertices of different components, so the identity holds for all `a` and `b`.

## References

* J. Ericson, P. Poggi-Corradini and H. Zhang, *Effective resistance on graphs and the Epidemic
  quasimetric*, Involve 7 (2014) 97–124, doi:10.2140/involve.2014.7.97 (arXiv:1210.1460):
  Sections 5 and 6; theorem numbers follow arXiv:1210.1460.
-/

@[expose] public section

namespace WantedExt.GraphTheory.EffectiveResistanceModulusWanted

/-- **The modulus of the paths between two vertices is the effective conductance** (Ericson,
Poggi-Corradini and Zhang, Proposition 6.2 and Theorem 6.3, where the effective conductance is the
capacity). The source states it for distinct vertices of a finite connected graph; for `a = b` and
for vertices of different components both sides are `0`.

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 6 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
theorem_wanted modulus_eq_effectiveConductance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    G.modulus a b = G.effectiveConductance a b

/-- **The effective resistance is positive on distinct vertices** of a finite connected graph (the
separation property of a metric, Ericson, Poggi-Corradini and Zhang, Proposition 5.7).

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 5 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
theorem_wanted effectiveResistance_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) {a b : V} (hab : a ≠ b) :
    0 < G.effectiveResistance a b

/-- **The triangle inequality for the effective resistance** in a finite connected graph (Ericson,
Poggi-Corradini and Zhang, Proposition 5.7).

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 5 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
theorem_wanted effectiveResistance_triangle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (a b c : V) :
    G.effectiveResistance a c ≤ G.effectiveResistance a b + G.effectiveResistance b c

end WantedExt.GraphTheory.EffectiveResistanceModulusWanted
