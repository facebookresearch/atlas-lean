/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.PuncturedCheckRank

open LinearMap Module InformationTheory

-- A fully hidden scalar syndrome can cancel any visible scalar syndrome.
example := (punctured_check_rank (LinearMap.id : ℚ →ₗ[ℚ] ℚ) LinearMap.id).1 (1 : ℚ)
