/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Pell3431CompactUnitIdentity

open MetaMathlibExt

example : IsUnit (⟨152009690466840, 2595140740627⟩ : ℤ√3431) :=
  pell_3431_compact_unit_identity.2.1
