/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberFieldIdeleClassGroupNoncompact

open MetaMathlibExt NumberField

example : ¬CompactSpace (TopologicalIdeleClassGroup (𝓞 ℚ) ℚ) :=
  number_field_idele_class_group_noncompact ℚ
