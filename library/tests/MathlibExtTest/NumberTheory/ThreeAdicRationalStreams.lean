/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeAdicRationalStreams

open MetaMathlibExt

example (n : ℕ) : (10 : ℤ_[3]).padicDigit (n+3) = 0 := by
  obtain ⟨_,_,_,_,_,_,h⟩ := three_adic_five_rational_digit_streams
  simpa using (h (n+3)).1
