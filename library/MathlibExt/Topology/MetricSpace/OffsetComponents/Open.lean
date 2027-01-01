/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.OffsetComponents.Cover
public import MathlibExt.Topology.MetricSpace.OffsetComponents.Links
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-!
# The actual components of open offsets
-/

public noncomputable section
open Set Metric Relation MathlibExt.Topology.TDA
namespace Topology.OffsetComponents

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {r : ℝ}

omit [NormedSpace ℝ E] in
private lemma all_balls : (⋃ i : S, ball (i : E) r) = thickening r S := by
  rw [thickening_eq_biUnion_ball, iUnion_subtype]

omit [NormedSpace ℝ E] in
private lemma some_balls (P : Set S) :
    (⋃ i ∈ P, ball (i : E) r) = thickening r (Subtype.val '' P) := by
  ext x; simp only [mem_iUnion, mem_ball, mem_thickening_iff, exists_mem_image, exists_prop]

/-- **An open offset component is the offset of a strict single-linkage cluster.**
Let $S$ be any subset of a real seminormed vector space, let $r>0$ and let $a\in S$. In the open
$r$-neighborhood of $S$, both the connected component and the path component containing $a$ are
the open $r$-neighborhood of the centers whose single-linkage distance from $a$ within $S$ is
strictly less than $2r$. This does not require $S$ to be finite, compact or closed.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problem 14.17, printed p. 79. -/
theorem open_component (hr : 0 < r) (a : S) :
    let P := thickening r (Subtype.val '' {b : S | slDist dist a b < 2 * r})
    connectedComponentIn (thickening r S) a.val = P ∧
      pathComponentIn (thickening r S) a.val = P := by
  have h := cover_components (fun i : S => ball (i : E) r) Subtype.val (fun _ => mem_ball_self hr)
    (fun i => (convex_ball (i : E) r).isPathConnected ⟨i.val, mem_ball_self hr⟩) a
    (fun _ => isOpen_ball)
  simpa only [all_balls, open_links hr, some_balls] using h

/-- **Two marked centers in an open offset join strictly above half their linkage distance.**
Let $S$ be a subset of a real seminormed vector space, and let $r>0$. Two centers in $S$ can be
joined by a path inside its open $r$-neighborhood exactly when their single-linkage distance
within $S$ is strictly less than $2r$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problem 14.17, printed p. 79. -/
theorem open_join (hr : 0 < r) (a b : S) :
    JoinedIn (thickening r S) a.val b.val ↔ slDist dist a b < 2 * r := by
  change b.val ∈ pathComponentIn _ _ ↔ _; rw [(open_component hr a).2, mem_thickening_iff]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩
    have k : dist c b < 2 * r := by rw [dist_comm]; change dist b.val c.val < 2 * r; linarith
    exact (slDist_le_max dist a c b).trans_lt (max_lt hc ((slDist_le (dist_nonneg)).trans_lt k))
  · intro h; exact ⟨b.val, ⟨b, h, rfl⟩, by simpa using hr⟩

lemma open_at (hr : 0 < r) (a : S) {x : E} (hx : x ∈ ball a.val r) :
    connectedComponentIn (thickening r S) x = connectedComponentIn (thickening r S) a.val ∧
      pathComponentIn (thickening r S) x = pathComponentIn (thickening r S) a.val := by
  have p := (convex_ball a.val r).isPathConnected ⟨a.val, mem_ball_self hr⟩
  have sub := ball_subset_thickening a.property r
  exact ⟨(connectedComponentIn_eq (p.isConnected.2.subset_connectedComponentIn
    (mem_ball_self hr) sub hx)).symm, pathComponentIn_congr (p.subset_pathComponentIn
    (mem_ball_self hr) sub hx)⟩

end Topology.OffsetComponents
