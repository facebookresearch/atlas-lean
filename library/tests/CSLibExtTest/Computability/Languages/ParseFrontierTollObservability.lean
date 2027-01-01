/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseFrontierTollObservability
public meta import CSLibExt.Computability.Languages.ParseFrontierTollObservability

open FrontierToll
#guard bill (fun a => a.length) [] (.fork .leaf (.fork .leaf .leaf)) == 5
#guard defect (fun _ => 2) [] == 2
