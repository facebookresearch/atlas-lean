/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.IdealSolitonRelease

-- With eight remaining packets, the degree-two class contributes one expected release.
example := (InformationTheory.ideal_soliton_release 8 (by decide)).2.2.1 (by decide)
