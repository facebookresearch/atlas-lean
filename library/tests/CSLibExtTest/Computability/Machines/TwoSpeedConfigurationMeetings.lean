/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.TwoSpeedConfigurationMeetings
public meta import CSLibExt.Computability.Machines.TwoSpeedConfigurationMeetings

open OrbitMeeting
#guard first 5 3 == 6
#guard first 0 4 == 4
#guard atTime 0 4 2 == atTime 0 4 6
#guard atTime 0 4 0 != atTime 0 4 2
