/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Mosaic

/-!
# A minimality criterion for two incident faces

In a finite offending diagram of ordinary tiles, read two distinct faces from
their common edge. Removing the edge concatenates the tails and prepends each
leading turn to the start of the other tail. If this reading admits a mosaic, the
diagram was not minimal among offending diagrams of ordinary tiles.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open Equiv Equiv.Perm MulOpposite

variable {D G C L : Type*} {F J : Perm D} {s : Finset D} {a b x y d : D}
  {t : D → Bool} {w : D → G} {xs ys : List D} {R : Bool → G → List G → Prop}

variable [Finite D]

private theorem apart (l : Circuit F a xs) (r : Circuit F b ys) (ne : ¬F.SameCycle a b)
    (x) (hx : x ∈ a :: xs) (y) (hy : y ∈ b :: ys) : x ≠ y := by
  rintro rfl
  exact ne ((l.mem_iff.mp hx).trans (r.mem_iff.mp hy).symm)

/-- On a finite dart type, removing the initial darts of distinct cycles and
crossing the ends of their nonempty tails gives one circuit of the bypass
permutation. -/
theorem Circuit.bypass [DecidableEq D] (l : Circuit F a (x :: xs)) (r : Circuit F b (y :: ys))
    (ne : ¬F.SameCycle a b) : Circuit (bypass F a b) x (xs ++ y :: ys) := by
  have ax : F a = x := l.route.1
  have by' : F b = y := r.route.1
  have dis := apart l r ne
  have hn : ((x :: xs) ++ y :: ys).Nodup := List.nodup_append.mpr
    ⟨l.nodup.of_cons, r.nodup.of_cons, fun i hi j hj =>
      dis i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)⟩
  let P := swap b x * swap a y
  have pa : P a = y := by
    rw [show P = _ from rfl, Perm.mul_apply, swap_apply_left,
      swap_apply_of_ne_of_ne (fun e => r.nodup.notMem (by simp [e]))
        (dis x (by simp) y (by simp)).symm]
  have pb : P b = x := by
    have n : b ≠ y := fun e => r.nodup.notMem (by simp [e])
    rw [show P = _ from rfl, Perm.mul_apply,
      swap_apply_of_ne_of_ne (dis a (by simp) b (by simp)).symm n, swap_apply_left]
  have step (z) (nz : z ≠ a) (nx : z ≠ x) (nb : z ≠ b) (ny : z ≠ y) : P z = z := by
    rw [show P = _ from rfl, Perm.mul_apply, swap_apply_of_ne_of_ne nz ny,
      swap_apply_of_ne_of_ne nb nx]
  refine ⟨hn, segment_append.mpr ?_⟩
  rw [PeriodicStabilizer.bypass, ax, by', ← mul_assoc]
  change Segment (P * F) x xs y ∧ Segment (P * F) y ys x
  constructor
  · rw [← pa]
    apply Segment.redirect (show Segment F x xs a from l.route.2)
    intro z hz
    have hz' : z ∈ a :: x :: xs := by simp [hz]
    exact step z (fun e => l.nodup.notMem (by simp [← e, hz]))
      (fun e => l.nodup.of_cons.notMem (e ▸ hz)) (dis _ hz' _ (by simp)) (dis _ hz' _ (by simp))
  rw [← pb]
  apply Segment.redirect (show Segment F y ys b from r.route.2)
  intro z hz
  have hz' : z ∈ b :: y :: ys := by simp [hz]
  exact step z (dis a (by simp) _ hz').symm (dis x (by simp) _ hz').symm
    (fun e => r.nodup.notMem (by simp [← e, hz])) (fun e => r.nodup.of_cons.notMem (e ▸ hz))

variable [Group G] [MulAction Gᵐᵒᵖ C] {v : Bool → C → L} {p : D → C}

private theorem bypass_cover [DecidableEq D] (all : ∀ d ∈ s, Reads R F t w d)
    (l : Circuit F a (x :: xs)) (r : Circuit F b (y :: ys)) (ne : ¬F.SameCycle a b)
    (m : Mosaic R v (t x) (w b * w x) (xs.map w ++ (w a * w y) :: ys.map w)) :
    ∀ d ∈ (s.erase a).erase b, Reads (Mosaic R v) (bypass F a b) t
      (combine b (F a) (combine a (F b) w)) d := by
  let u := combine b (F a) (combine a (F b) w)
  have ax : F a = x := l.route.1
  have by' : F b = y := r.route.1
  have dis := apart l r ne
  have clean (z) (za : z ≠ a) (zb : z ≠ b) (zx : z ≠ x) (zy : z ≠ y) : u z = w z := by
    simp [u, combine, ax, by', za, zb, zx, zy]
  have ea : a ≠ x := fun e => l.nodup.notMem (by simp [e])
  have eb : b ≠ y := fun e => r.nodup.notMem (by simp [e])
  have ab := dis a (by simp) b (by simp)
  have xb := dis x (by simp) b (by simp)
  have ay := dis a (by simp) y (by simp)
  have xy := dis x (by simp) y (by simp)
  have ux : u x = w b * w x := by
    simp [u, combine, ax, by', xb, ab.symm, eb, ea.symm, xy]
  have uy : u y = w a * w y := by simp [u, combine, ax, by', eb.symm, xy.symm, ay.symm]
  have ul : xs.map u = xs.map w := by
    apply List.map_inj_left.mpr
    intro z hz
    have hz' : z ∈ a :: x :: xs := by simp [hz]
    exact clean z (fun e => l.nodup.notMem (by simp [← e, hz])) (dis _ hz' _ (by simp))
      (fun e => l.nodup.of_cons.notMem (e ▸ hz)) (dis _ hz' _ (by simp))
  have ur : ys.map u = ys.map w := by
    apply List.map_inj_left.mpr
    intro z hz
    have hz' : z ∈ b :: y :: ys := by simp [hz]
    exact clean z (dis a (by simp) _ hz').symm (fun e => r.nodup.notMem (by simp [← e, hz]))
      (dis x (by simp) _ hz').symm (fun e => r.nodup.of_cons.notMem (e ▸ hz))
  have c := l.bypass r ne
  intro d hd
  obtain ⟨db, hd⟩ := Finset.mem_erase.mp hd
  obtain ⟨da, hd⟩ := Finset.mem_erase.mp hd
  by_cases near : F.SameCycle a d ∨ F.SameCycle b d
  · have hmem : d ∈ x :: (xs ++ y :: ys) := by
      change d ∈ (x :: xs) ++ y :: ys
      rw [List.mem_append]
      exact near.imp (fun h => (List.mem_cons.mp (l.mem_iff.mpr h)).resolve_left da)
        (fun h => (List.mem_cons.mp (r.mem_iff.mpr h)).resolve_left db)
    refine ⟨x, _, c, (c.mem_iff.mp hmem).symm, ?_⟩
    change Mosaic R v (t x) (u x) ((xs ++ y :: ys).map u)
    rwa [ux, List.map_append, List.map_cons, uy, ul, ur]
  have old : Reads (Mosaic R v) F t w d := by
    obtain ⟨i, j, k, e, f⟩ := all d hd
    exact ⟨i, j, k, e, .tile f⟩
  have far (z) (hz : F.SameCycle d z) : z ≠ a ∧ z ≠ b ∧ z ≠ x ∧ z ≠ y :=
    ⟨fun e => near (.inl (e ▸ hz.symm)), fun e => near (.inr (e ▸ hz.symm)),
      fun e => near (.inl (SameCycle.of_apply_left ((e.trans ax.symm) ▸ hz.symm))),
      fun e => near (.inr (SameCycle.of_apply_left ((e.trans by'.symm) ▸ hz.symm)))⟩
  apply old.keep
  intro z hz
  obtain ⟨za, zb, zx, zy⟩ := far z hz
  obtain ⟨na, nb, nx, ny⟩ := far _ hz.apply_right
  exact ⟨by rw [bypass, ax, by', Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne na ny,
    swap_apply_of_ne_of_ne nb nx], clean z za zb zx zy⟩

/-- An offending diagram of ordinary tiles minimizing the number of
active darts, with partner permutation, types, colors and value rule fixed. -/
structure Minimal (R : Bool → G → List G → Prop) (v : Bool → C → L) (s : Finset D)
    (F J : Perm D) (t : D → Bool) (p : D → C) (w : D → G) : Prop
    extends Diagram s F J t p (values v t p) w where
  /-- Every face is an ordinary tile in some cyclic reading. -/
  tiles : ∀ d ∈ s, Reads R F t w d
  /-- Every other such diagram has at least as many darts. -/
  least : ∀ q P u, Diagram q P J t p (values v t p) u →
    (∀ d ∈ q, Reads R P t u d) → s.card ≤ q.card

/-- From a finite offending diagram of mosaics obtain a minimal offending diagram
of ordinary tiles, allowing both cuts and edge removal. -/
theorem Diagram.minimize (h : Diagram s F J t p (values v t p) w)
    (cov : ∀ d ∈ s, Reads (Mosaic R v) F t w d) : ∃ q P u, Minimal R v q P J t p u := by
  classical
  let good (n : ℕ) := ∃ q P u, q.card = n ∧ Diagram q P J t p (values v t p) u ∧
    ∀ d ∈ q, Reads R P t u d
  have ex : ∃ n, good n := by
    obtain ⟨q, P, u, _, hq, hc⟩ := h.normalize cov
    exact ⟨q.card, q, P, u, rfl, hq, hc⟩
  obtain ⟨q, P, u, eq, hq, hc⟩ := Nat.find_spec ex
  exact ⟨q, P, u, hq, hc, fun l K g d e => eq.le.trans (Nat.find_min' ex ⟨l, K, g, rfl, d, e⟩)⟩

/-- In a finite minimal diagram, if the combined reading at selected partner darts
is a mosaic, the two darts lie on the same face. -/
theorem Minimal.same_face (h : Minimal R v s F J t p w) (ha : a ∈ s) (hj : J a = b)
    (l : Circuit F a (x :: xs)) (r : Circuit F b (y :: ys))
    (m : Mosaic R v (t x) (w b * w x) (xs.map w ++ (w a * w y) :: ys.map w)) :
    F.SameCycle a b := by
  classical
  by_contra ne
  obtain ⟨q, P, u, le, hq, hc⟩ := (h.toDiagram.remove ha hj ne).normalize
    (bypass_cover h.tiles l r ne m)
  have lt : ((s.erase a).erase b).card < s.card :=
    Finset.card_erase_le.trans_lt (Finset.card_erase_lt_of_mem ha)
  exact lt.not_ge ((h.least q P u hq hc).trans le)

end MathlibExt.GroupTheory.PeriodicStabilizer
