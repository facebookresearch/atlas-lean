/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Circuits

/-!
# Traces of consecutive links

Use the ordered pairs on a path rather than a list with repeated endpoints. This makes
intermediate vertices available separately when counting the switches of a circuit.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces

variable {V : Type*} {F : V → V → V → Prop} {c d : V → V → Prop}
    {u v w : V} {m n : V → Prop}

/-- An oriented path in a triangular map, described by its step relation `c`, endpoints
`u,v` and intermediate vertex predicate `m`. -/
structure Trace (F : V → V → V → Prop) (c : V → V → Prop) (u v : V) (m : V → Prop) : Prop where
  ne : u ≠ v
  start : ¬m u
  stop : ¬m v
  edge : ∀ ⦃i j⦄, c i j → Edge F i j
  asymm : ∀ ⦃i j⦄, c i j → ¬c j i
  next : ∀ ⦃i j k⦄, c i j → c i k → j = k
  prev : ∀ ⦃i j k⦄, c j i → c k i → j = k
  src : ∀ i, (∃ j, c i j) ↔ i = u ∨ m i
  dst : ∀ i, (∃ j, c j i) ↔ i = v ∨ m i
  conn : ∀ P : V → Prop, (∀ i j, c i j → (P i ↔ P j)) →
    ∀ i, i = v ∨ m i → (P u ↔ P i)

namespace Trace

/-- A step starts at the first vertex or an intermediate one. -/
theorem left (A : Trace F c u v m) {i j : V} (e : c i j) : i = u ∨ m i :=
  (A.src i).mp ⟨j, e⟩

/-- A step ends at the last vertex or an intermediate one. -/
theorem right (A : Trace F c u v m) {i j : V} (e : c i j) : j = v ∨ m j :=
  (A.dst j).mp ⟨i, e⟩

/-- Two paths meeting only at their common endpoint concatenate, with that endpoint
becoming an intermediate vertex. -/
theorem append (A : Trace F c u v m) (B : Trace F d v w n) (ne : u ≠ w)
    (out : ¬m w) (inn : ¬n u) (dis : ∀ i, m i → ¬n i) :
    Trace F (fun i j => c i j ∨ d i j) u w (fun i => i = v ∨ m i ∨ n i) := by
  have av := A.stop
  have bv := B.start
  have au := A.start
  have bw := B.stop
  have sources {i j l} (e : c i j) (f : d i l) : False := by
    have := A.left e
    have := B.left f
    have := A.ne
    have := dis i
    grind
  have targets {i j l} (e : c j i) (f : d l i) : False := by
    have := A.right e
    have := B.right f
    have := B.ne
    have := dis i
    grind
  have rev {i j} (e : c i j) (f : d j i) : False := by
    have := A.left e
    have := B.right f
    have := dis i
    grind
  refine ⟨ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := A.ne; grind
  · have := B.ne; grind
  · rintro i j (e | e)
    · exact A.edge e
    · exact B.edge e
  · rintro i j (e | e) (f | f)
    exacts [A.asymm e f, rev e f, rev f e, B.asymm e f]
  · rintro i j l (e | e) (f | f)
    exacts [A.next e f, (sources e f).elim, (sources f e).elim, B.next e f]
  · rintro i j l (e | e) (f | f)
    exacts [A.prev e f, (targets e f).elim, (targets f e).elim, B.prev e f]
  · intro i; rw [exists_or, A.src, B.src]; grind
  · intro i; rw [exists_or, A.dst, B.dst]; grind
  · intro P h i hi
    have a := A.conn P (fun j k e => h j k (.inl e))
    have b := B.conn P (fun j k e => h j k (.inr e))
    rcases hi with rfl | rfl | e | e
    · exact (a _ (.inl rfl)).trans (b _ (.inl rfl))
    · exact a _ (.inl rfl)
    · exact a _ (.inr e)
    · exact (a _ (.inl rfl)).trans (b _ (.inr e))

/-- Two internally disjoint paths with the same endpoints in a spherical triangular map,
the first without a direct step from start to end, give a circuit on reversing the second. -/
theorem close (S : Sphere F) (A : Trace F c u w m) (B : Trace F d u w n)
    (skip : ¬c u w) (dis : ∀ i, m i → ¬n i) : Circuit F (fun i j => c i j ∨ d j i) := by
  have au := A.start
  have aw := A.stop
  have bu := B.start
  have bw := B.stop
  have uw := A.ne
  let L (i j : V) := c i j ∨ d j i
  have sources {i j l} (e : c i j) (f : d l i) : False := by
    have := A.left e
    have := B.right f
    have := dis i
    grind
  have targets {i j l} (e : c j i) (f : d i l) : False := by
    have := A.right e
    have := B.left f
    have := dis i
    grind
  have rev {i j} (e : c i j) (f : d i j) : False := by
    have := A.left e
    have := B.left f
    have := A.right e
    have := B.right f
    have := dis i
    have := dis j
    grind
  have src (i : V) : (∃ j, L i j) ↔ (i = u ∨ m i) ∨ i = w ∨ n i := by
    unfold L; rw [exists_or, A.src, B.dst]
  have dst (i : V) : (∃ j, L j i) ↔ (i = u ∨ m i) ∨ i = w ∨ n i := by
    unfold L; rw [exists_or, A.dst, B.src]; grind
  refine ⟨⟨u, (src u).mpr (.inl (.inl rfl))⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i j (e | e)
    · exact A.edge e
    · exact S.rev (B.edge e)
  · rintro i j (e | e) (f | f)
    exacts [A.asymm e f, rev e f, rev f e, B.asymm e f]
  · rintro i j l (e | e) (f | f)
    exacts [A.next e f, (sources e f).elim, (sources f e).elim, B.prev e f]
  · rintro i j l (e | e) (f | f)
    exacts [A.prev e f, (targets e f).elim, (targets f e).elim, B.next e f]
  · exact fun i j e => ⟨(dst i).mpr ((src i).mp ⟨j, e⟩), (src j).mpr ((dst j).mp ⟨i, e⟩)⟩
  · intro P h i j l k e f
    have key (a b) (g : L a b) : P u ↔ P a := by
      rcases (src a).mp ⟨b, g⟩ with (rfl | d) | m
      · rfl
      · exact A.conn P (fun x y w => h x y (.inl w)) a (.inr d)
      · exact B.conn P (fun x y w => (h y x (.inr w)).symm) a m
    exact (key i j e).symm.trans (key l k f)

end Trace

end SimpleGraph.UpwardFaces
