/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TypeClassUniversalPrefix

open InformationTheory

-- Includes the empty binary block, whose sole type and word need no overhead bits.
example := type_class_universal_prefix (A := Bool) 0
