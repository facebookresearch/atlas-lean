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
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers integration and adaptation changes.
Upstream portions retain the notices and license terms above.
-/

module
public import Mathlib.Data.Nat.Digits.Defs
public import Batteries.Util.ProofWanted

/-!
# OEIS A103662

Source: https://oeis.org/A103662
Attribution: Hugo Pfoertner (2005); M. F. Hasler (2014). Finiteness is a separate historical
problem.

The fortieth-power target records the possible nonexistence discussed by
M. F. Hasler; no nonexistence has been established.

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA103662Wanted
/-- A base greater than one whose indicated power has no zero decimal digit. -/
def IsValidZerolessPower (n b : ℕ) : Prop :=
  b > 1 ∧ 0 ∉ Nat.digits 10 (b ^ n)

/-- Possible nonexistence of zeroless decimal fortieth powers with base greater than one. -/
def noZerolessFortiethPower : Prop :=
  ¬ ∃ (b : ℕ), IsValidZerolessPower 40 b

/-- Possible nonexistence of zeroless decimal fortieth powers with base greater than one.

Moved from `OpenConjectures/NumberTheory/OeisA103662`. -/
public theorem_wanted noZerolessFortiethPower_holds : noZerolessFortiethPower
end MathlibExt.NumberTheory.OeisA103662Wanted
