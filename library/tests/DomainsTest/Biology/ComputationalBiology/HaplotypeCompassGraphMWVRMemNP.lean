/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMWVRMemNP

/-! # Tests for the vertex removal verifier -/

open WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

example : mwvrDec ∈ Cslib.Complexity.NP := mwvr_mem_NP

-- Opposite calls need opposite phases. Missing calls create no constraint.
example : verify (((3, [[0, 1, 2]], 0), [1, 1, 1]), ([], [false, true])) = true := by decide
example : verify (((2, [[0, 1]], 0), [1, 1]), ([], [])) = false := by decide

-- A tied bridge has no majority. Deleting its cheaper endpoint costs two.
example : verify (((2, [[0, 0], [0, 1]], 2), [2, 3]), ([], [])) = false := by decide
example : verify (((2, [[0, 0], [0, 1]], 2), [2, 3]), ([true], [])) = true := by decide
example : verify (((2, [[0, 0], [0, 1]], 2), [2, 3]), ([false, true], [])) = false := by decide

-- A missing weight or invalid call rejects an otherwise unconstrained instance.
example : verify (((1, [], 0), []), ([], [])) = false := by decide
example : verify (((1, [[3]], 0), [1]), ([], [])) = false := by decide
