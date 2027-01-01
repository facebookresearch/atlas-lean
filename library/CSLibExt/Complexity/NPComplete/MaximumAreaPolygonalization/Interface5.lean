/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.BundleGraph
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.WestLead.Clearance
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.LocalWords.Words

/-!
# Reading a wire locally and extending the first pin
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets

open Lanes Switch Tiles

/-- One table indexed by the local flags, arm index, and contact kind
gives the endpoints and interior of every wire and the two polygon
neighbors of each endpoint, up to translation by the cell origin. -/
theorem local_words :
    ∃ f : (a : Mode) → Token a → Kind → Z × List Z × Z × Z × Z × Z × Z,
      ∀ (m k : ℕ) (b : List Bool) (u : Positions.Box m k)
        (t : Token (flags b u)) (q : Kind) (v : Z),
        let g := diagram m k b
        let p := (Cable.bundles v (route (m := m) (k := k) (b := b))).paths g
        let i := (q, lineAt b u t)
        let w := v + vector (offset u)
        let (x, l, y, a, c, d, e) := f (flags b u) t q
        p.first i = w + x ∧ p.mid i = l.map (w + ·) ∧ p.second (g.disk i) = w + y ∧
        p.second i = w + a ∧ p.second ((Medial.advance g).symm i) = w + c ∧
        p.first (Medial.advance g (g.disk i)) = w + d ∧ p.first (g.disk i) = w + e := by
  exact ⟨LocalWords.table, fun _ _ b u t q v => LocalWords.table_spec b u t q v⟩

/-- For shares within the district bounds, place the grid at
`(x, 1702500)` with `x ≥ 10000`. The horizontal segment from the
origin to the first pin's exit misses each template segment whose
endpoints avoid both the old marker and the exit. -/
theorem west_clear {m k : ℕ} {l : Multiset Stamp} {x : ℤ} {a c : Z}
    (hx : 10000 ≤ x) (h : ∀ s ∈ l, district m k s)
    (he : Ink l (x, 1702500) a c)
    (ha : a ≠ (x - 1000, 0)) (hc : c ≠ (x - 1000, 0))
    (ha' : a ≠ (x + 10000, 0)) (hc' : c ≠ (x + 10000, 0)) :
    Disjoint (trace ((0, 0), (x + 10000, 0))) (trace (a, c)) := by
  exact west_lead_disjoint (by omega) h he ha hc ha' hc'

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets
