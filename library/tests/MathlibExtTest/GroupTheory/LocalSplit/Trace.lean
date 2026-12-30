/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.LocalSplit.Trace

open LocalSplit

example : LinearMap.trace K _ (act residue plus * weight residue 3) =
    LinearMap.trace K _ (act residue plus * weight residue 9) := trace_transfer plus_idem

example : IsIdempotentElem (act residue alt * weight residue 3) :=
  weighted_idem _ (by decide) alt_idem
