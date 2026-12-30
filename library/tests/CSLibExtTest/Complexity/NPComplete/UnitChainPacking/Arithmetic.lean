/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Arithmetic

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open Cslib.Complexity.PolynomialEncoding

example : PolyCount (fun s => limit (cuts (vertices s) (edges s).length)
    (target (cuts (vertices s) (edges s).length) (quota (vertices s) (edges s).length))) := by
  have hp := poly_cuts poly_vertices poly_edges_length
  exact poly_limit hp (poly_target hp (poly_quota poly_vertices poly_edges_length))
