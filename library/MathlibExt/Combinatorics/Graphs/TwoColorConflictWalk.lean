/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic

/-! # An odd closed walk extracted from an equal-color scan conflict -/

@[expose] public section
namespace ColorConflict
open SimpleGraph

/-- **Join two propagation paths across the conflicting edge and return to their root.**
The paths start at the same root and end at adjacent vertices. The walk need not be a
cycle: if the paths share a stem, it may traverse that stem in both directions.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.2.1, 2-coloring and Figure 6.2, pp. 200–203,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This records an
explicit certificate for the equal-color rejection in the scan. -/
def witness {V : Type*} {G : SimpleGraph V} {r u v : V} (p : G.Walk r u) (edge : G.Adj u v)
    (q : G.Walk r v) : G.Walk r r := (p.concat edge).append q.reverse

/-- **Length of the joined walk.** Joining walks $p$ and $q$ from a common root across an
edge gives a closed walk of length $|p|+1+|q|$.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.2.1, 2-coloring and Figure 6.2, pp. 200–203,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The length count of
the certificate is proved here. -/
theorem witness_length {V : Type*} {G : SimpleGraph V} {r u v : V} (p : G.Walk r u)
    (edge : G.Adj u v) (q : G.Walk r v) :
    (witness p edge q).length = p.length + 1 + q.length := by
  simp [witness, Walk.concat]

private theorem along {V : Type*} {G : SimpleGraph V} (f : V → Bool)
    (proper : ∀ {x y}, G.Adj x y → f x ≠ f y) {x y : V} (w : G.Walk x y) :
    f y = (if w.length%2=0 then f x else !(f x)) := by
  induction w with
  | nil => simp
  | cons edge w ih =>
    have flip := proper edge
    cases ex : f _ <;> cases ey : f _ <;> simp_all [Walk.length_cons] <;> omega

/-- **Equal parity across a scanned edge produces a verifiable obstruction to two-coloring.**
Suppose each vertex has a recorded walk from the root of its component, and adjacent
vertices have the same assigned root. A proper Boolean coloring exists exactly when every
edge joins opposite recorded parities. Otherwise the two walks on a conflicting edge, joined
across the edge, have odd total length and equal endpoints. No proper Boolean coloring can exist.
The length is the sum of the two recorded lengths plus one; no simple-cycle claim is made.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.2.1, 2-coloring and Figure 6.2, pp. 200–203,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source's scan
rejects an edge with equal endpoint colors. The path-backed certificate and its exact length
are proved here, assuming the propagation paths are given. -/
theorem check {V : Type*} (G : SimpleGraph V) (root : V → V) (paths : ∀ v, G.Walk (root v) v)
    (common : ∀ {u v}, G.Adj u v → root u = root v) :
    ((∃ f : V → Bool, ∀ {u v}, G.Adj u v → f u ≠ f v) ↔
      ∀ {u v}, G.Adj u v → (paths u).length%2 ≠ (paths v).length%2) ∧
    ∀ u v (e : G.Adj u v), (paths u).length%2=(paths v).length%2 →
      let w := witness (paths u) e ((paths v).copy (common e).symm rfl)
      w.length=(paths u).length+1+(paths v).length ∧ w.length%2=1 := by
  have recWalk (u v : V) (e : G.Adj u v) : ∃ w : G.Walk (root u) (root u),
      w.length=(paths u).length+1+(paths v).length := by
    let q := (paths v).copy (common e).symm rfl
    refine ⟨witness (paths u) e q,?_⟩; simp [witness,q,Walk.concat]
  constructor
  · constructor
    · rintro ⟨f,h⟩ u v e eq
      obtain ⟨w,l⟩ := recWalk u v e
      have odd : w.length%2 ≠ 0 := by omega
      have z := along f h w; simp [odd] at z
    · intro ok; refine ⟨fun v => decide ((paths v).length%2=0),?_⟩
      intro u v e same; have ne := ok e; simp at same; omega
  · intro u v e same w
    have l : w.length=(paths u).length+1+(paths v).length := by
      simp [w, witness_length]
    exact ⟨l,by omega⟩

end ColorConflict
