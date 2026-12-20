/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MarkovFamilyKLProjection

open InformationTheory Real Finset

-- The best Markov approximation exists even when the middle alphabet is a singleton.
example := (markov_family_kl_projection (fun (_ : Bool) (_ : Unit) (_ : Bool) => (1 : ℝ) / 4)
  (by norm_num) (by norm_num)).1
