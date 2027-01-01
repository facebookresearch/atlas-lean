/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.BinaryTemplateSeparatingProbeCodes
public meta import CSLibExt.Computability.Languages.BinaryTemplateSeparatingProbeCodes

open TermProbes
example : run (fun _ : Unit => true) (.var ()) = run (fun _ : Unit => false) (.fork .leaf .leaf) := by decide
