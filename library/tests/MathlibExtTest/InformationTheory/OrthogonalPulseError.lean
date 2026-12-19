/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.OrthogonalPulseError

-- A pulse against three independent competitors, with variance four.
example := (InformationTheory.orthogonal_pulse_error 3 2 4 (by norm_num)).2.2
