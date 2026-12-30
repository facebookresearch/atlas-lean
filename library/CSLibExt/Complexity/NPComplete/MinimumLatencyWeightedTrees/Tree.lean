/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTreesDefs
public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

/-!
# The weighted-tree instances for cumulative loads
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

/-- The mass, depth and parent of a job, or the two ends and the length of an edge. -/
abbrev Job := ℕ × ℕ × ℕ

/-- The `2 * m + 1` jobs of mass `u` for item `i`; all but the first have the first as parent. -/
def arm (m i u : ℕ) : List Job :=
  (List.range (2 * m + 1)).map fun k =>
    (u, 2 * k, if k = 0 then 0 else i * (2 * m + 1) + 1)

/-- The factor `1 + 8 * m * (s + 1) ^ 2` in the mass of the final job. -/
def terminalScale (m s : ℕ) : ℕ := 1 + 8 * m * (s + 1) ^ 2

/-- The mass `1 + terminalScale m s * ((m + 1) * s + 1)` of each guard job. -/
def guardWeight (m s : ℕ) : ℕ := 1 + terminalScale m s * ((m + 1) * s + 1)

/-- The marker and guard jobs at the four depths from `4 * t + 1` to `4 * t + 4`. -/
def marks (m s b t : ℕ) : List Job :=
  let x := (t + 1) * b
  let e := guardWeight m s
  [(2 * (1 + x), 4 * t + 1, 0), (e, 4 * t + 2, 0),
   (2 * (1 + (s - x)), 4 * t + 3, 0), (e, 4 * t + 4, 0)]

/-- All jobs except the final one: an arm for each item, then the marks for each `t < m`. -/
def regular (m b : ℕ) (us : List ℕ) : List Job :=
  (us.zipIdx.flatMap fun p => arm m p.2 p.1) ++ (List.range m).flatMap (marks m us.sum b)

/-- The sum of the masses of a list of jobs. -/
def total (jobs : List Job) : ℕ := (jobs.map Prod.fst).sum

/-- The factor `(1 + W) * (1 + (m + 1) * s) + 1` applied to depths in edge lengths. -/
def unitScale (m s W : ℕ) : ℕ := (1 + W) * (1 + (m + 1) * s) + 1

/-- The complete job list: the regular jobs followed by the heavy final job. -/
def roster (m b : ℕ) (us : List ℕ) : List Job :=
  let jobs := regular m b us
  let P := unitScale m us.sum (total jobs)
  jobs ++ [(P * terminalScale m us.sum, 4 * m + 2, 0)]

/-- The sum, over ordered pairs of jobs, of the product of masses times the smaller depth. -/
def minimumCost (jobs : List Job) : ℕ :=
  (jobs.map fun j => (jobs.map fun k => j.1 * k.1 * min j.2.1 k.2.1).sum).sum

/-- The number `s ^ 2 + 2 * s + 2 * x * (s - x)`, allowed as the penalty at target `x`. -/
def allowance (s x : ℕ) : ℕ := s ^ 2 + 2 * s + 2 * x * (s - x)

/-- The sum of the allowances at the targets `(t + 1) * b` for `t < m`. -/
def excess (m s b : ℕ) : ℕ :=
  ((List.range m).map fun t => allowance s ((t + 1) * b)).sum

/-- The latency bound written into the tree instance, computed from the job list and the scales. -/
def limit (m b : ℕ) (us : List ℕ) (P C : ℕ) (jobs : List Job) : ℕ :=
  let s := us.sum
  let credit := m * (us.map (fun u => u ^ 2)).sum
  let cost := (m + 1) * s * terminalScale m s + excess m s b
  C * P * (minimumCost jobs + 2 * cost + 2) - C * P * 2 * credit - 1

/-- The parents of the extra leaves: a job of mass `a` occurs `a - 1` times. -/
def cloneParents (jobs : List Job) : List ℕ :=
  jobs.zipIdx.flatMap fun p => List.replicate (p.1.1 - 1) (p.2 + 1)

/-- The candidate instance with root `0`, an edge to each job from its listed parent, and
unit-length leaves for the remaining mass. For arbitrary input the edges need not form a tree; they
do when `jobs` has a `Catalog`, which asks for valid parents and positive masses and scales, by
`Catalog.data` and `graph_valid`. -/
def tree (jobs : List Job) (P C K : ℕ) : MinimumLatencyWeightedTreesInstance :=
  let parents := cloneParents jobs
  let main := jobs.zipIdx.map fun p =>
    let j := p.1
    let d := if j.2.1 = 0 then j.1 else P * j.2.1 * j.1
    (j.2.2, p.2 + 1, C * d)
  let extra := parents.zipIdx.map fun p => (p.1, jobs.length + p.2 + 1, 1)
  (jobs.length + parents.length + 1, main ++ extra, 0, K)

/-- The candidate instance (see `tree`) built from `m` groups, target `b` and item weights `us`. -/
def instanceOf (m b : ℕ) (us : List ℕ) : MinimumLatencyWeightedTreesInstance :=
  let jobs := roster m b us
  let P := unitScale m us.sum (total (regular m b us))
  let C := 1 + 2 * (total jobs) ^ 2
  tree jobs P C (limit m b us P C jobs)

/-- The scaled weights of all items of `l`, as a list. -/
def weights (l : List ℕ) : List ℕ := l.map fun a => 1 + (l.length + 4) * a

/-- The map from 3-PARTITION to latency instances; a wrong length or sum gives an empty instance. -/
def run (l : List ℕ) (B : ℕ) : MinimumLatencyWeightedTreesInstance :=
  let m := l.length / 3
  let b := quota l B
  let us := weights l
  if l.length = 3 * m ∧ us.sum = m * b then instanceOf m b us else (0, [], 0, 0)

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
