/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HotPageRecencyGain
import Mathlib.Tactic

-- Ordered slot states. Propagate every request ticket through the actual cache,
-- checking exact stationarity before reading the long-run miss count.
private def states : List (ℕ × ℕ) := [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]
private def moves (r : Bool) (s : ℕ × ℕ) (k : ℕ) :=
  if k=s.1 then [s,s] else if k=s.2 then if r then [s.swap,s.swap] else [s,s]
  else if r then [(k,s.1),(k,s.1)] else [(k,s.2),(s.1,k)]
private def audit (r : Bool) (req w : List ℕ) (num den : ℕ) :=
  let rows := states.zip w; let ticks := (List.range 3).zip req
  let arrivals := fun t => (rows.map fun (s,m) => m*(ticks.map fun (k,n) =>
    n*(moves r s k).count t).sum).sum
  let misses := (rows.map fun (s,m) => m*(ticks.map fun (k,n) =>
    if k≠s.1 ∧ k≠s.2 then n else 0).sum).sum
  rows.all (fun (t,m) => arrivals t==2*req.sum*m) && (den*misses==num*w.sum*req.sum)

example : (audit false [2,1,1] [2,2,2,1,2,1] 3 10 && audit true [2,1,1] [3,3,2,1,2,1] 7 24)=true ∧
    (audit false [3,2,1] [6,3,6,2,3,2] 3 11 && audit true [3,2,1] [20,10,15,5,6,4] 47 180)=true := by decide
