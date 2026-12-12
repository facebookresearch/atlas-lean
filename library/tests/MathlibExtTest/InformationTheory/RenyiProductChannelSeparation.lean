/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RenyiProductChannelSeparation

open InformationTheory

-- Four constant binary rows give a product instance at order two, without fixing input laws.
example := renyi_product_channel_separation (X := Bool) (Y := Bool)
  (fun _ _ => (1:ℝ)/2) (fun _ _ => (1:ℝ)/2) (fun _ _ => (1:ℝ)/2) (fun _ _ => (1:ℝ)/2)
  (by intro K h; simp at h; subst K; norm_num) (by intro K h; simp at h; subst K; norm_num)
  (by norm_num : (1:ℝ) < 2)
