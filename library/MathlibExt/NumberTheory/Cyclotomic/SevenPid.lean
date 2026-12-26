/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from Anthropic's `fermats-last-theorem` project, at
revision `6e837e75355538c7f80bab5b956861e86c4eacc2`:

* `Theorems/Thm_IsCyclotomicExtension_Rat_seven_pid.lean` (statement)
* `P2M/Sol/S_IsCyclotomicExtension_Rat_seven_pid.lean` (Minkowski-bound reduction,
  residue-order calculations, and proof outline)

Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Anthropic (project attribution in `formalization.yaml`; no per-file author list).

Anthropic's `ATTRIBUTION.md` (§3) credits two `flt-regular` sources for the class-number
calculation: `FltRegular/SmallNumbers/PID.lean` and `FltRegular/SmallNumbers/Seven/Seven.lean`.
Copyright (c) the flt-regular authors, as recorded in that repository.
Licensed under the Apache License, Version 2.0.
Project authors: Alex J. Best, Christopher Birkbeck, Riccardo Brasca, Eric Rodriguez Boidi,
Ruben Van de Velde, Andrew Yang.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Principality of the seventh cyclotomic ring of integers

The theorem `IsCyclotomicExtension.Rat.seven_pid` is supplied by Mathlib. This file
keeps the original import path. The references below record the earlier Atlas proof.

The Minkowski bound is less than `5`. The only rational primes to check are `2` and `3`,
whose primes above them have norms `2 ^ 3` and `3 ^ 6`, respectively. Thus no prime ideal
needs to be shown principal individually.

## References

* Anthropic, [the exponent-seven arithmetic proof][seven-proof], lines 20–77, for the
  Minkowski and residue-degree route. Only an upper bound is needed here.
* Anthropic's [pinned attribution notes][seven-attribution], §3, record the original
  regular-prime Fermat project files used in the class-number computation.

[seven-proof]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_IsCyclotomicExtension_Rat_seven_pid.lean#L20-L77
[seven-attribution]: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/ATTRIBUTION.md#L127-L134
-/
