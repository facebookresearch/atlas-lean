/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.MarkedTrackInspectionTour
public meta import MathlibExt.Computability.MarkedTrackInspectionTour

open TrackTour
#guard cost 4 1 [2,3,7] == 13
#guard cost 4 1 [7,3,2] == 9
#guard cost 4 4 [4,4] == 0
