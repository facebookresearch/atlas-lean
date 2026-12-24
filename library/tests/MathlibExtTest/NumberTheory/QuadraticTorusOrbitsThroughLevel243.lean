/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticTorusOrbitsThroughLevel243
meta import MathlibExt.NumberTheory.QuadraticTorusOrbitsThroughLevel243

open MetaMathlibExt.GrossTori

/-- The point index `i` at exponent index `e`, if it exists. -/
def ix (e : E) (i : ℕ) : Option (L e) := (List.finRange _)[i]?

-- Level 3 (index `e = 0`): the chart, norms and conductors.
#guard (ix 0 0).map (pt 0) == some (1, 0) && (ix 0 3).map (pt 0) == some (0, 1)
#guard norm 2 (1, 1) == 3
#guard [0, 1, 2].map (fun i => (ix 0 i).map (cond 2 0)) == [some 3, some 1, some 3]
#guard (ix 0 0).map (cond 0 0) == some 3
-- In the inert ring ($w^2=-1$), $(1+w)\cdot w=-1+w$, so the line $[0:1]$ goes to $[2:1]=[1:2]$.
#guard (ix 0 1).map (fun g => decide (unit 1 0 g) && !decide (unit 2 0 g)) == some true
#guard (do let g ← ix 0 1; let x ← ix 0 0; pure (prodP 1 0 g x)) == some (1, 1)
#guard (do let g ← ix 0 1; let x ← ix 0 3; pure (action 1 0 g x).val) == some 2
-- In the split ring ($w^2=-2$), $(1+w)^2=-1+2w$, so the line $[1:1]$ is fixed.
#guard (do let g ← ix 0 1; pure (action 0 0 g g).val) == some 1
-- The ramified ring at level 3 has an orbit of size 3 at conductor 3 and one fixed line.
#guard sizes 2 0 == [3, 1] && conductors 2 0 == [3, 1] && labelOf 2 0 3 == 0

#print axioms MetaMathlibExt.three_quadratic_torus_actions_on_projective_lines_through_level_243
