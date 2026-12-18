/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Circuit.MinimumCircuitSize
public import CSLibExt.Computability.Complexity.ShannonHardFunction
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Boolean.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Equiv.Defs

/-!
# Circuit complexity of a Boolean function and truth tables

This module holds no wanted statement. It re-exports
`CSLibExt.Computability.Circuit.MinimumCircuitSize`, which defines the lexicographic order of
assignments, truth tables, De Morgan formulas and their leaf size, constructs circuit complexity
over the De Morgan basis (`Cslib.CircuitComplexityWanted.circuitComplexity`) and defines the
Minimum Circuit Size Problem, together with the modules it imported, for the modules that import
it.
-/
