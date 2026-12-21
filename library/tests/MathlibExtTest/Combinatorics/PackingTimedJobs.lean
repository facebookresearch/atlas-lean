/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PackingTimedJobs
public meta import MathlibExt.Combinatorics.PackingTimedJobs

open PackingJobs
private def jobs : List (Bool × Nat) := [(false,3),(true,7),(false,0),(false,4)]
#guard timetable (fun _ => 0) jobs == [0,0,3,3]
#guard load false jobs == 7
#guard load true jobs == 7
example : feasible 9 (fun _ => 0) jobs [1,2,4,5] := by simp [jobs,feasible,Function.update]
example : ¬feasible 6 (fun _ => 0) jobs [0,0,3,3] := by simp [jobs,feasible,Function.update]
