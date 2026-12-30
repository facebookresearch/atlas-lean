/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.TraceTime

/-!
# Polynomial-time verification on typed inputs

Use the public raw bound to obtain the typed polynomial-time statement.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

example : MetaMathlibExt.ComplexityTheory.IsPolyTime verify := verify_time.isPolyTime
