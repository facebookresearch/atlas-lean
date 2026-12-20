/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PadicTranscendenceDegreeUncountable

open MetaMathlibExt

example : Cardinal.aleph0 < Algebra.trdeg ℚ ℚ_[3] := padic_transcendence_degree_uncountable 3
