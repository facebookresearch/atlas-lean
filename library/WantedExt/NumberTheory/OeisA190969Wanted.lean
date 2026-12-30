/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright 2026 The Formal Conjectures Authors.
Apache License, Version 2.0; original third-party terms are retained in
NOTICE.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers only adaptation and integration changes.
Original upstream code retains its original notice and license above.
-/

module

/-
# Recurrence supercongruences

Reference-guided adaptation of the upstream Formal Conjectures statements.
Mathematical source: https://oeis.org/A190969. Targets below are propositions, with no proofs claimed.

Original mathematical references and credits:


OEIS entry credits: _Vladimir Joseph Stephan Orlovsky_, May 24 2011

Proved targets (`squareModulusCongruence_holds`) are re-exported via the `public import` below.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.NumberTheory.OeisA190969SquareModulusCongruenceHolds
public import MathlibExt.NumberTheory.OeisA190969CubeModulusCongruenceHolds

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA190969Wanted

/-- a(n + 2) = 5a(n + 1) − 8a(n) for every n. -/
theorem a_succ_succ (n : ℕ) : a (n + 2) = 5 * a (n + 1) - 8 * a n := rfl

end MathlibExt.NumberTheory.OeisA190969Wanted
