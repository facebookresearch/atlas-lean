/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Trade.MelitzIndustryEquilibrium

/-!
# The survival cutoff in a closed Melitz sector

A firm pays an entry cost fE to draw productivity φ and a fixed cost f to produce.
Both costs are positive and measured in input units. Take an input price w > 0 and
elasticity σ > 1. The productivity law G has a density that vanishes on (−∞, 0] and
a finite moment of order σ − 1.

At a positive cutoff c, let J(c) integrate (φ/c)^(σ−1) − 1 over [c, ∞) against G.
The cutoff and normalized demand B/w are determined by f J(c) = fE and B/w = f c^(1−σ).
The relevant strict decrease of J is confined to cutoffs with positive probability above
them. For a bounded distribution, J can vanish on an entire upper interval.

## References

* [M. J. Melitz and S. J. Redding, *Heterogeneous firms and trade* (§3, p. 9, (3)–(4),
  and §4.1, p. 10, (5) and the following discussion)][melitz2014heterogeneous].
-/
