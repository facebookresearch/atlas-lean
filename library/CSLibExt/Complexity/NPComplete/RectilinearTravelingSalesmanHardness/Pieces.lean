/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Tiles
public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Cloud

/-!
# Joining the routes on a board

A piece is a route together with a placement and a traversal direction. To
specify the contacts between pieces we only need the checks within each cell
and the prescribed joins across cells. In particular it suffices to exhibit
one outside join for each endpoint that lacks strict clearance. Uniqueness of
outside neighbors then rules out every unintended join.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open Equiv BitstringEncoding

private theorem contact_of_wire {l : List Diamond} (h : Wire l)
    (i j : Fin l.length) (hne : i ≠ j) :
    Contact (l.get i) (l.get j) (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  have aux (s t : Fin l.length) (hlt : s < t) :
      Contact (l.get s) (l.get t) (s.val + 1 = t.val ∨ t.val + 1 = s.val) := by
    have hw := h s.val t.val s.isLt t.isLt hlt
    split at hw
    · exact ⟨fun _ => hw, fun hn => (hn (by omega)).elim⟩
    · exact ⟨fun he => by omega, fun _ => hw⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact aux i j hlt
  · rw [or_comm]
    exact (aux j i hlt).symm

private theorem placed {x y : Diamond} {E : Prop} (c : Cell) (d : Fin 4)
    (h : Contact x y E) : Contact (place c d x) (place c d y) E := by
  simp only [Contact, Diamond.Tight, Diamond.Far, dist_place]
  exact h

private theorem far_flip {x y : Diamond} (h : x.Far y) : y.Far x :=
  (Contact.symm (E := False) ⟨False.elim, fun _ => h⟩).2 id

@[expose] public section

/-- An oriented route in a placed tile. -/
structure Piece where
  /-- Grid position. -/
  cell : Cell
  /-- Rotation of the tile. -/
  rot : Fin 4
  /-- Route in unrotated coordinates. -/
  path : Route
  /-- Traverse from last to first if true. -/
  rev : Bool

namespace Piece

/-- The initial (`false`) or final (`true`) point in traversal order. -/
def tip (p : Piece) (b : Bool) : Diamond :=
  place p.cell p.rot (if b = p.rev then p.path.first else p.path.last)

/-- Number of points, independent of traversal direction. -/
abbrev size (p : Piece) := p.path.points.length

/-- Require a checked path with at least one interior run and fitting endpoints. -/
def Valid (p : Piece) : Prop :=
  p.path.check ∧ p.path.body ≠ [] ∧ ∀ b, Fits p.cell (p.tip b)

/-- A connection of endpoints according to a directed relation `R` on pieces.
The Booleans specify the final (`true`) or initial (`false`) endpoints. -/
def Join {K : Type*} (R : K → K → Prop) (i : K) (b : Bool) (j : K) (d : Bool) : Prop :=
  (b = true ∧ d = false ∧ R i j) ∨ (d = true ∧ b = false ∧ R j i)

/-- Local and seam conditions on an indexed family of pieces. At each cell
the rotation agrees and distinct routes pass the directed cross check.
Only the two local first points can meet there. Every prescribed join is
tight across distinct cells. Every endpoint without strict clearance has
such an outside join. There is no join from a piece to itself. -/
structure Layout {K : Type*} (p : K → Piece) (R : K → K → Prop) : Prop where
  /-- Each route and its endpoints pass their checks. -/
  valid : ∀ i, (p i).Valid
  /-- No piece loops to itself. -/
  loopless : ∀ i, ¬R i i
  /-- The local contact bit is prescribed by the joins of the local first points. -/
  within : ∀ i j, i ≠ j → (p i).cell = (p j).cell →
    (p i).rot = (p j).rot ∧ ∃ meet, (p i).path.cross (p j).path meet ∧
      ∀ b d, Join R i b j d ↔ b = (p i).rev ∧ d = (p j).rev ∧ meet = true
  /-- All prescribed directed joins between cells are tight. -/
  seam : ∀ i j, (p i).cell ≠ (p j).cell → R i j → ((p i).tip true).Tight ((p j).tip false)
  /-- Each tip either lies strictly inside or joins a tip in another cell. -/
  covered : ∀ i b, Inside (p i).cell ((p i).tip b) ∨
    ∃ j d, (p i).cell ≠ (p j).cell ∧ Join R i b j d

end Piece
end

namespace Piece

variable {a : Piece} {K : Type*} {p : K → Piece} {R : K → K → Prop}

private theorem long (h : a.Valid) : 3 ≤ a.size := by
  have hm := h.2.1
  obtain ⟨r, l, he⟩ := List.exists_cons_of_ne_nil hm
  have hn : 0 < r.points.length := by simp [Run.points]
  simp only [size, Route.points, he, List.length_cons, List.length_append,
    List.flatMap_cons, List.length_nil]
  omega

private def endAt (a : Piece) (b : Bool) : Fin a.size :=
  ⟨if b then a.size - 1 else 0, by
    have : 0 < a.size := by simp [size, Route.points]
    split <;> omega⟩

private def idx (a : Piece) (i : Fin a.size) : Fin a.size := if a.rev then i.rev else i

private def get (a : Piece) (i : Fin a.size) := a.path.points.get (a.idx i)

private def sample (a : Piece) (i : Fin a.size) := place a.cell a.rot (a.get i)

private theorem on_path (h : a.Valid) (i j : Fin a.size) (hne : i ≠ j) :
    Contact (a.sample i) (a.sample j) (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  have hd : a.idx i ≠ a.idx j := by unfold idx; split <;> simp [hne]
  have hc := contact_of_wire (Route.wire h.1) _ _ hd
  apply placed
  unfold get
  rw [show (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔
    ((a.idx i).val + 1 = (a.idx j).val ∨ (a.idx j).val + 1 = (a.idx i).val) by
      unfold idx
      split <;> simp only [Fin.val_rev]; omega]
  exact hc

private theorem at_end (a : Piece) (b : Bool) : a.sample (a.endAt b) = a.tip b := by
  have he : (a.idx (a.endAt b)).val = if b = a.rev then 0 else a.size - 1 := by
    have : 0 < a.size := by simp [size, Route.points]
    cases b <;> cases ha : a.rev <;> simp [endAt, idx, ha, Fin.val_rev]; omega
  unfold sample get tip
  congr 1
  generalize hi : a.idx (a.endAt b) = i at *
  obtain ⟨j, hj⟩ := i
  change j = _ at he
  split at he
  · next h => rw [ite_eq_left h]; subst j; rfl
  · next h =>
    rw [ite_eq_right h]
    simp only [size, Route.points, List.length_cons,
      List.length_append, List.length_nil, Nat.add_sub_cancel] at he
    subst j
    change (a.path.body.flatMap Run.points ++ [a.path.last])[(a.path.body.flatMap
      Run.points).length]'(by simp) = _
    simp

private theorem tail_of_ne (i : Fin a.size) (hi : i ≠ a.endAt a.rev) :
    a.get i ∈ a.path.body.flatMap Run.points ++ [a.path.last] := by
  have hn : (a.idx i).val ≠ 0 := by
    intro he
    apply hi
    apply Fin.ext
    cases h : a.rev <;> simp [idx, endAt, h, Fin.val_rev] at * <;> omega
  unfold get
  generalize a.idx i = j at *
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero => exact (hn rfl).elim
  | succ j =>
    exact List.getElem_mem (l := a.path.body.flatMap Run.points ++ [a.path.last])
      (n := j) (by simpa [size, Route.points] using hj)

private theorem interior (ha : a.Valid) (i : Fin a.size) (hi : ∀ b, i ≠ a.endAt b) :
    Inside a.cell (a.sample i) := by
  apply Route.inside ha.1
  have hl : 0 < (a.idx i).val ∧ (a.idx i).val + 1 < a.size := by
    have h₀ := hi false
    have h₁ := hi true
    simp only [endAt, ne_eq, Fin.ext_iff] at h₀ h₁
    unfold idx
    simp at h₀ h₁
    split <;> try simp only [Fin.val_rev]
    all_goals omega
  unfold get
  generalize a.idx i = j at *
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero => exact (Nat.lt_irrefl 0 hl.1).elim
  | succ j =>
    have hj' : j < (a.path.body.flatMap Run.points).length := by
      simp only [size, Route.points, List.length_cons, List.length_append, List.length_nil] at hl
      omega
    have ht : j < (a.path.body.flatMap Run.points ++ [a.path.last]).length := by
      rw [List.length_append]
      omega
    change (a.path.body.flatMap Run.points ++ [a.path.last])[j]'ht ∈ _
    rw [List.getElem_append_left hj']
    exact List.getElem_mem _

private abbrev Vertex (p : K → Piece) := Block.Index fun i => (p i).size

private def value (p : K → Piece) (x : Vertex p) : Diamond := (p x.1).sample x.2

private def endpoint (p : K → Piece) (i : K) (b : Bool) : Vertex p :=
  ⟨i, (p i).endAt b⟩

private theorem fits (h : Layout p R) (x : Vertex p) : Fits (p x.1).cell (value p x) := by
  obtain ⟨i, j⟩ := x
  by_cases he : ∃ b, j = (p i).endAt b
  · obtain ⟨b, rfl⟩ := he
    rw [value, at_end]
    exact (h.valid i).2.2 b
  · exact (interior (h.valid i) j (not_exists.mp he)).fits

private theorem adj_diff (x y : Vertex p) (hn : x.1 ≠ y.1) :
    Block.Adj R x y ↔
      ∃ b d, x.2 = (p x.1).endAt b ∧ y.2 = (p y.1).endAt d ∧ Join R x.1 b y.1 d := by
  have he (z : Vertex p) : z.2 = (p z.1).endAt true ↔ z.2.val + 1 = (p z.1).size := by
    simp [Fin.ext_iff, endAt]
    omega
  simp only [Block.Adj, Block.Next, hn, Ne.symm hn, false_and, false_or, Join]
  constructor
  · rintro (⟨hx, hy, hr⟩ | ⟨hy, hx, hr⟩)
    · exact ⟨true, false, (he x).mpr hx, Fin.ext hy, .inl ⟨rfl, rfl, hr⟩⟩
    · exact ⟨false, true, Fin.ext hx, (he y).mpr hy, .inr ⟨rfl, rfl, hr⟩⟩
  · rintro ⟨_, _, hx, hy, (⟨rfl, rfl, hr⟩ | ⟨rfl, rfl, hr⟩)⟩
    · exact .inl ⟨(he x).mp hx, congrArg Fin.val hy, hr⟩
    · exact .inr ⟨(he y).mp hy, congrArg Fin.val hx, hr⟩

private theorem tail_far (h : Layout p R) (x y : Vertex p)
    (hn : x.1 ≠ y.1) (he : (p x.1).cell = (p y.1).cell)
    (hx : x.2 ≠ (p x.1).endAt (p x.1).rev) : (value p x).Far (value p y) := by
  obtain ⟨hd, _, hc, _⟩ := h.within _ _ hn he
  have hf := Route.far (h.valid _).1 (h.valid _).1 hc (tail_of_ne _ hx)
    ((p y.1).path.points.get_mem ((p y.1).idx y.2))
  unfold value sample Diamond.Far
  rw [he, hd, dist_place]
  exact hf

private theorem local_spec (h : Layout p R) (x y : Vertex p) (hne : x ≠ y)
    (he : (p x.1).cell = (p y.1).cell) :
    Contact (value p x) (value p y) (Block.Adj R x y) := by
  by_cases hn : x.1 = y.1
  · obtain ⟨i, j⟩ := x
    obtain ⟨k, l⟩ := y
    change i = k at hn
    subst k
    simp only [Block.Adj, Block.Next, h.loopless, and_false, or_false, true_and]
    exact on_path (h.valid i) j l (fun e => hne (congrArg (Sigma.mk i) e))
  obtain ⟨hd, meet, hc, hjoin⟩ := h.within _ _ hn he
  rw [adj_diff x y hn]
  simp only [hjoin]
  have iff' : (∃ b d, x.2 = (p x.1).endAt b ∧ y.2 = (p y.1).endAt d ∧
      b = (p x.1).rev ∧ d = (p y.1).rev ∧ meet = true) ↔
      x.2 = (p x.1).endAt (p x.1).rev ∧ y.2 = (p y.1).endAt (p y.1).rev ∧ meet = true := by
    constructor
    · rintro ⟨_, _, hx, hy, rfl, rfl, hm⟩
      exact ⟨hx, hy, hm⟩
    · rintro ⟨hx, hy, hm⟩
      exact ⟨_, _, hx, hy, rfl, rfl, hm⟩
  rw [iff']
  by_cases hx : x.2 = (p x.1).endAt (p x.1).rev
  · by_cases hy : y.2 = (p y.1).endAt (p y.1).rev
    · simp only [hx, hy, true_and, value, at_end, tip, ite_true, he, hd]
      apply placed
      have hi := Route.initial hc
      split at hi
      · next hm => exact ⟨fun _ => hi, fun hf => (hf hm).elim⟩
      · next hm => exact ⟨fun ht => (hm ht).elim, fun _ => hi⟩
    · exact ⟨fun z => (hy z.2.1).elim, fun _ => far_flip (tail_far h y x (Ne.symm hn) he.symm hy)⟩
  · exact ⟨fun z => (hx z.1).elim, fun _ => tail_far h x y hn he hx⟩

private theorem seam_tight (h : Layout p R) {i j : K} {b d : Bool}
    (hne : (p i).cell ≠ (p j).cell) (hj : Join R i b j d) :
    ((p i).tip b).Tight ((p j).tip d) := by
  rcases hj with ⟨rfl, rfl, hr⟩ | ⟨rfl, rfl, hr⟩
  · exact h.seam i j hne hr
  · exact (Contact.symm (E := True) ⟨fun _ => h.seam j i hne.symm hr,
      fun hn => (hn trivial).elim⟩).1 trivial

private theorem global_spec (h : Layout p R) (x y : Vertex p) (hne : x ≠ y) :
    Contact (value p x) (value p y) (Block.Adj R x y) := by
  by_cases he : (p x.1).cell = (p y.1).cell
  · exact local_spec h x y hne he
  have hn : x.1 ≠ y.1 := fun e => he (by rw [e])
  rw [adj_diff x y hn]
  constructor
  · rintro ⟨b, d, hx, hy, hbd⟩
    rw [value, value, hx, hy, at_end, at_end]
    exact seam_tight h he hbd
  intro hno
  by_contra hf
  have hex : ∃ b, x.2 = (p x.1).endAt b := by
    by_contra H
    exact hf ((interior (h.valid _) x.2 (not_exists.mp H)).far (fits h y) he)
  obtain ⟨b, hb⟩ := hex
  have hx : value p x = (p x.1).tip b := by rw [value, hb, at_end]
  rw [hx] at hf
  rcases h.covered x.1 b with hi | ⟨j, d, hj, hd⟩
  · exact hf (hi.far (fits h y) he)
  have ht := seam_tight h hj hd
  have eq := ((h.valid _).2.2 b).unique (fits h y) ((h.valid j).2.2 d) he hj hf
    (by unfold Diamond.Far; rw [ht]; exact lt_irrefl _)
  have eq' : value p y = value p (endpoint p j d) := eq.trans (at_end _ _).symm
  have hy : y = endpoint p j d := by
    by_contra H
    have hloc := local_spec h y _ H ((fits h y).cell_eq (fits h _) (congrArg Diamond.pos eq'))
    have hp := (fits h y).1
    rw [← eq'] at hloc
    rcases em (Block.Adj R y (endpoint p j d)) with H | H
    · have ht := hloc.1 H
      simp [Diamond.Tight, rectilinearDist] at ht
      omega
    · have hf := hloc.2 H
      simp [Diamond.Far, rectilinearDist] at hf
  subst y
  exact hno ⟨b, d, hb, rfl, hd⟩

/-- A nonempty finite layout gives the block criterion for the encoded tour,
provided that its directed joins are exactly those given by `q` and `q * w`.
The emitted list must contain every placed point and have length the sum of
piece sizes. Its order is arbitrary. This applies `Block.cloud_iff`. -/
public theorem Layout.cloud_iff [Fintype K] [Nonempty K] (h : Layout p R)
    (q w : Perm K) (hr : ∀ i j, R i j ↔ j = q i ∨ j = q (w i))
    (l : List Diamond) (hl : l.length = ∑ i, (p i).size)
    (hm : ∀ i, ∀ x ∈ (p i).path.points, place (p i).cell (p i).rot x ∈ l) :
    rectilinearTravelingSalesmanDec (bitEncode (cloud l)) = true ↔
      ∃ a : Perm K, (∀ i, a i = i ∨ a i = w i) ∧ (a * q).IsCycleOn Set.univ := by
  have he : R = fun i j => j = q i ∨ j = q (w i) := funext fun i => funext fun j =>
    propext (hr i j)
  subst R
  apply Block.cloud_iff (fun i => long (h.valid i)) q w (value p)
    (fun i => (fits h i).1) (global_spec h) l hl
  exact fun i => hm i.1 _ (List.get_mem _ _)

end Piece

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
