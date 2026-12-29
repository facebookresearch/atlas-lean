/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Steady mixing efficiency of an emptying–filling box

## i. Overview

A dense plume descends from a point source of pure buoyancy. Ambient fluid enters at
the top of a box of height `H` and occupies the upper layer of depth `h`. The denser
mixed layer discharges through the bottom. The two-layer budget neglects the volume
of the plume.

In steady exchange, irreversible mixing replaces the background potential energy
removed by ventilation. The efficiency compares this replacement rate with the
power supplied by the buoyancy source.

## ii. Key results

The mixing efficiency equals the fraction `1 - h / H` of the box occupied by the
mixed layer.

## iii. Table of contents

- A. Steady buoyancy and energy balances

## iv. References

- [M. S. Davies Wykes, C. Hogg, J. Partridge and G. O. Hughes,
  *Energetics of mixing for the filling box and the emptying-filling box*,
  arXiv:1804.02933v2 (2018, Fig. 1 on p. 3, (4) on p. 4 and §3.1, (12)–(14)
  on p. 7)][davieswykes2018energetics].
-/
