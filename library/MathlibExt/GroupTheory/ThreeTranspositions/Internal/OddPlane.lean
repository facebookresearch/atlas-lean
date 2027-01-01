/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.FourGeometry
public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.TernaryGeometry
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Odd tetrahedra and affine planes in a 3-transposition geometry
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal

namespace Odd

variable {G : Type} [Group G] {D : Set G} {x y z t : G}

private def R (x y : G) : G := x * y * x⁻¹

private lemma reflect (a x y : G) : R a (R x y) = R (R a x) (R a y) := by
  simp [R, mul_assoc]

private lemma move (a x y : G) : Commute (R a x) (R a y) ↔ Commute x y := by
  change Commute (MulAut.conj a x) (MulAut.conj a y) ↔ _
  simp only [Commute, SemiconjBy, ← map_mul, EmbeddingLike.apply_eq_iff_eq]

private lemma canc {a x y : G} : R a x = R a y ↔ x = y := by simp [R]

private lemma fixed (x : G) : R x x = x := by simp [R]

private structure Laws (D : Set G) : Prop where
  stable : ∀ g, ∀ x ∈ D, R g x ∈ D
  sq : ∀ x ∈ D, x ^ 2 = 1
  swap : ∀ x ∈ D, ∀ y ∈ D, ¬ Commute x y → R x y = R y x

private def thin (x y z : G) := Commute (R x y) z ∧ R x y ≠ z

private structure Tet (D : Set G) (x y z t : G) : Prop where
  mx : x ∈ D
  my : y ∈ D
  mz : z ∈ D
  mt : t ∈ D
  xy : ¬ Commute x y
  xz : ¬ Commute x z
  yz : ¬ Commute y z
  xt : ¬ Commute x t
  yt : ¬ Commute y t
  zt : ¬ Commute z t

namespace Laws

variable (s : Laws D)
include s

private lemma twice (hx : x ∈ D) (y : G) : R x (R x y) = y := by
  change MulAut.conj x (MulAut.conj x y) = y
  rw [← MulAut.mul_apply, ← map_mul, ← pow_two, s.sq _ hx, map_one]
  rfl

private lemma opposite (hx : x ∈ D) : thin x y z ↔ thin x z y := by
  unfold thin
  rw [← move x (R x y), s.twice hx]
  have e : R x y = z ↔ y = R x z := by rw [← canc (a := x) (x := R x y), s.twice hx]
  exact and_congr ⟨Commute.symm, Commute.symm⟩ ((not_congr e).trans ne_comm)

private lemma side (hx : x ∈ D) (hy : y ∈ D) (xy : ¬ Commute x y) :
    thin x y z ↔ thin y x z := by rw [thin, thin, s.swap _ hx _ hy xy]

private lemma collinear (h : Tet D x y z t) (e : R x y = z) :
    ¬ thin x y t ∧ ¬ thin x z t ∧ ¬ thin y z t := by
  have a : R x z = y := by rw [← e, s.twice h.mx]
  have b : R y z = x := by rw [← e, s.swap _ h.mx _ h.my h.xy, s.twice h.my]
  simp only [thin, e, a, b, h.zt, h.yt, h.xt, false_and, not_false_eq_true, and_self]

private lemma not_three (h : Tet D x y z t) (a : thin y z t) (b : thin x z t)
    (c : thin x y t) (f : ¬ thin x y z) : False := by
  have zc : ¬ Commute (R x y) z := by
    intro e
    obtain rfl : R x y = z := by_contra fun m => f ⟨e, m⟩
    exact (s.collinear h rfl).1 c
  have xa : ¬ Commute x (R y z) := by
    intro e
    apply zc
    rw [s.swap _ h.mx _ h.my h.xy, ← move y (R y x), s.twice h.my]
    exact e
  have r : Commute (R (R y z) x) t := by
    rw [← s.swap _ h.mx (R y z) (s.stable _ _ h.mz) xa, reflect]
    exact (c.1.mul_left b.1).mul_left c.1.inv_left
  apply h.xt
  rw [← s.twice (s.stable y _ h.mz) x]
  exact (a.1.mul_left r).mul_left a.1.inv_left

end Laws

private lemma Tet.first (h : Tet D x y z t) : Tet D y x z t :=
  ⟨h.my, h.mx, h.mz, h.mt, fun c => h.xy c.symm, h.yz, h.xz, h.yt, h.xt, h.zt⟩

private lemma Tet.mid (h : Tet D x y z t) : Tet D x z y t :=
  ⟨h.mx, h.mz, h.my, h.mt, h.xz, h.xy, fun c => h.yz c.symm, h.xt, h.zt, h.yt⟩

private lemma Tet.last (h : Tet D x y z t) : Tet D x y t z :=
  ⟨h.mx, h.my, h.mt, h.mz, h.xy, h.xt, h.yt, h.xz, h.yz, fun c => h.zt c.symm⟩

private def One (D : Set G) :=
  ∃ x y z t, Tet D x y z t ∧ ¬ thin x y z ∧ thin y z t ∧ ¬ thin x z t ∧ ¬ thin x y t

namespace Laws

variable (s : Laws D)
include s

private lemma one_of_full (h : Tet D x y z t) (f : ¬ thin x y z)
    (odd : thin y z t ↔ (thin x z t ↔ thin x y t)) : One D := by
  by_cases ha : thin y z t
  · have n := s.not_three h ha
    exact ⟨x, y, z, t, h, f, ha, by tauto, by tauto⟩
  by_cases hb : thin x z t
  · refine ⟨y, x, z, t, h.first, ?_, hb, ha, ?_⟩
    · rwa [s.side h.my h.mx h.first.xy]
    · rw [s.side h.my h.mx h.first.xy]; tauto
  refine ⟨z, x, y, t, h.mid.first, ?_, by tauto, ?_, ?_⟩
  · rwa [s.side h.mz h.mx h.mid.first.xy, s.opposite h.mx]
  · rwa [s.side h.mz h.my h.mid.yz]
  · rwa [s.side h.mz h.mx h.mid.first.xy]

private lemma one (h : Tet D x y z t)
    (odd : ¬ (thin y z t ↔ (thin x y t ↔ (thin x y z ↔ thin x z t)))) : One D := by
  by_cases f : thin x y z
  · by_cases fc : thin x y t
    · by_cases fb : thin x z t
      · refine s.one_of_full h.first.mid.last (by tauto) ?_
        rw [s.opposite h.my (y := t) (z := x), s.side h.my h.mx h.first.xy,
          s.opposite h.mz (y := t) (z := x), s.side h.mz h.mx h.mid.first.xy,
          s.opposite h.my (y := z) (z := x), s.side h.my h.mx h.first.xy]
        tauto
      refine s.one_of_full h.mid.last fb ?_
      rw [s.opposite h.mz (y := t) (z := y), s.side h.mz h.my h.mid.yz,
        s.opposite h.mx (y := t) (z := y), s.opposite h.mx (y := z) (z := y)]
      tauto
    refine s.one_of_full h.last fc ?_
    rw [s.opposite h.my (y := t) (z := z), s.opposite h.mx (y := t) (z := z)]
    tauto
  exact s.one_of_full h f (by tauto)

end Laws

private abbrev V := ZMod 3 × ZMod 3

private def tab (x y z a b c p q r : G) (i : V) : G :=
  match i.1.val, i.2.val with
  | 0, 0 => x
  | 1, 0 => y
  | 0, 1 => z
  | 2, 2 => a
  | 0, 2 => b
  | 2, 0 => c
  | 1, 1 => p
  | 2, 1 => q
  | _, _ => r

private lemma nine {P : V → Prop} (x : P (0, 0)) (y : P (1, 0)) (z : P (0, 1))
    (a : P (2, 2)) (b : P (0, 2)) (c : P (2, 0)) (p : P (1, 1)) (q : P (2, 1))
    (r : P (1, 2)) : ∀ i, P i := by
  have cases : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rintro ⟨i, j⟩
  rcases cases i with rfl | rfl | rfl <;> rcases cases j with rfl | rfl | rfl <;> assumption

private lemma extend (f : V → G) (u v : V) (hu : ∀ i, R (f u) (f i) = f (-u - i))
    (hv : ∀ i, R (f v) (f i) = f (-v - i)) :
    ∀ i, R (f (-u - v)) (f i) = f (-(-u - v) - i) := by
  intro i
  calc
    _ = R (R (f u) (f v)) (R (f u) (f (-u - i))) := by
      rw [hu, hu, show -u - (-u - i) = i by abel]
    _ = _ := by
      rw [← reflect, hv, hu]; congr 1
      have e : u + u = -u := by
        have h : ∀ a : ZMod 3, a + a = -a := by decide
        ext <;> simp [h]
      rw [show -u - (-v - (-u - i)) = -(u + u) + v - i by abel, e]; abel

private def grid (x y z : G) := tab x y z (R y z) (R x z) (R x y) (R x (R y z))
  (R y (R x z)) (R z (R x y))

namespace Laws

variable (s : Laws D)
include s

private lemma rows (h : Tet D x y z t) (f : ¬ thin x y z) (a : thin y z t) :
    ∀ i j, R (grid x y z i) (grid x y z j) = grid x y z (-i - j) := by
  have no : ¬ Commute (R x y) z := by
    intro zc
    have eq : R x y = z := by_contra (fun ne => f ⟨zc, ne⟩)
    exact (s.collinear h eq).2.2 a
  have c := s.swap _ h.mx _ h.my h.xy
  have b := s.swap _ h.mx _ h.mz h.xz
  have d := s.swap _ h.my _ h.mz h.yz
  have cr := s.swap _ (s.stable x y h.my) _ h.mz no
  have bp : ¬ Commute (R x z) y := by
    intro m
    apply no
    rw [← move x (R x y), s.twice h.mx]
    exact m.symm
  have bq := s.swap _ (s.stable x z h.mz) _ h.my bp
  have xr : R x (R y (R x z)) = R z (R x y) := by
    rw [reflect, s.twice h.mx, cr]
  have yr : R y (R x (R y z)) = R z (R x y) := by
    rw [reflect, s.twice h.my, ← c, cr]
  have zq : R z (R x (R y z)) = R y (R x z) := by
    rw [d, reflect, s.twice h.mz, ← b, bq]
  have rev {a b c : G} (ha : a ∈ D) (e : R a b = c) : R a c = b := by
    rw [← e, s.twice ha]
  let P (i : V) := ∀ j, R (grid x y z i) (grid x y z j) = grid x y z (-i - j)
  have X : P (0, 0) := by
    unfold P
    apply nine
    · exact fixed x
    · rfl
    · rfl
    · rfl
    · exact s.twice h.mx z
    · exact s.twice h.mx y
    · exact s.twice h.mx (R y z)
    · exact xr
    · exact rev h.mx xr
  have Y : P (1, 0) := by
    unfold P
    apply nine
    · exact c.symm
    · exact fixed y
    · rfl
    · exact s.twice h.my z
    · rfl
    · exact rev h.my c.symm
    · exact yr
    · exact s.twice h.my (R x z)
    · exact rev h.my yr
  have Z : P (0, 1) := by
    unfold P
    apply nine
    · exact b.symm
    · exact d.symm
    · exact fixed z
    · exact rev h.mz d.symm
    · exact rev h.mz b.symm
    · rfl
    · exact zq
    · exact rev h.mz zq
    · exact s.twice h.mz (R x y)
  have more {u v : V} (a : P u) (b : P v) : P (-u - v) := extend _ _ _ a b
  exact nine (P := P) X Y Z (more Y Z) (more X Z) (more X Y) (more X (more Y Z))
    (more Y (more X Z)) (more Z (more X Y))

private lemma trace (h : Tet D x y z t) (f : ¬ thin x y z) (a : thin y z t)
    (b : ¬ thin x z t) (c : ¬ thin x y t) :
    ∀ i, Commute (grid x y z i) t → i = (2, 2) := by
  have get := s.rows h f a
  have nc : ¬ Commute (R x y) t := by
    intro m
    have e : R x y = t := by_contra fun ne => c ⟨m, ne⟩
    have l := (move y _ _).mpr a.1
    rw [← e, s.twice h.my, s.swap _ h.mx _ h.my h.xy, s.twice h.my] at l
    exact h.xz l.symm
  have nb : ¬ Commute (R x z) t := by
    intro m
    have e : R x z = t := by_contra fun ne => b ⟨m, ne⟩
    have l := (move z _ _).mpr a.1
    rw [← e, s.swap _ h.my _ h.mz h.yz, s.twice h.mz, s.swap _ h.mx _ h.mz h.xz,
      s.twice h.mz] at l
    exact h.xy l.symm
  have opp (i : V) (m : Commute (grid x y z i) t) :
      Commute (grid x y z (-(2, 2) - i)) t := by
    rw [← get]
    exact (a.1.mul_left m).mul_left a.1.inv_left
  apply nine
  · exact fun m => (h.xt m).elim
  · exact fun m => (h.yt m).elim
  · exact fun m => (h.zt m).elim
  · exact fun _ => rfl
  · exact fun m => (nb m).elim
  · exact fun m => (nc m).elim
  · exact fun m => (h.xt (opp (1, 1) m)).elim
  · exact fun m => (nc (opp (2, 1) m)).elim
  · exact fun m => (nb (opp (1, 2) m)).elim

end Laws

end Odd

/- A plane admitting an external point whose unique commuting point on the plane
is its origin. -/
@[expose] public def SingletonPlane {G : Type} [Group G] (D : Set G) : Prop :=
  ∃ t ∈ D, ∃ r : ZMod 3 × ZMod 3 → G, (∀ v, r v ∈ D) ∧
    (∀ x y, r x * r y * (r x)⁻¹ = r (-x - y)) ∧ Commute (r 0) t ∧ r 0 ≠ t ∧
    ∀ v, v ≠ 0 → ¬ Commute (r v) t

open _root_.MathlibExt.GroupTheory.ThreeTranspositions.Internal.Odd in
/- An odd number of non-full faces on a tetrahedron forces a singleton commuting
trace on an affine plane. -/
private lemma singletonPlaneOfOdd {G : Type} [Group G] {D : Set G}
    (stable : ∀ g, ∀ x ∈ D, g * x * g⁻¹ ∈ D) (sq : ∀ x ∈ D, x ^ 2 = 1)
    (exchange : ∀ x ∈ D, ∀ y ∈ D, ¬ Commute x y → x * y * x⁻¹ = y * x * y⁻¹)
    (odd : ∃ e ∈ D, ¬ EvenAt D e) : SingletonPlane D := by
  have s : Laws D := ⟨stable, sq, exchange⟩
  obtain ⟨e, he, h⟩ := odd
  unfold EvenAt at h
  push Not at h
  obtain ⟨p, hp, q, hq, u, hu, ep, eq, eu, pq, pu, qu, par⟩ := h
  obtain ⟨x, y, z, t, g, f, a, b, c⟩ := s.one ⟨he, hp, hq, hu, ep, eq, pq, eu, pu, qu⟩ par
  let o : V := (2, 2)
  let r (v : V) := grid x y z (o + v)
  have mem : ∀ i, grid x y z i ∈ D := by
    apply nine
    · exact g.mx
    · exact g.my
    · exact g.mz
    · exact s.stable y z g.mz
    · exact s.stable x z g.mz
    · exact s.stable x y g.my
    · exact s.stable x _ (s.stable y z g.mz)
    · exact s.stable y _ (s.stable x z g.mz)
    · exact s.stable z _ (s.stable x y g.my)
  have zero : r 0 = R y z := by unfold r; rw [add_zero]; rfl
  refine ⟨t, g.mt, r, fun i => mem _, ?_, zero.symm ▸ a.1, ?_, ?_⟩
  · intro i j
    change R (grid x y z (o + i)) (grid x y z (o + j)) = grid x y z (o + (-i - j))
    rw [s.rows g f a, show -(o + i) - (o + j) = (-o - o) + (-i - j) by abel,
      show -o - o = o by decide]
  · rw [zero]; exact a.2
  · intro i ne h
    exact ne (add_left_cancel (show o + i = o + 0 by rw [add_zero]; exact s.trace g f a b c _ h))

open Subgroup in
/- At a full triangle of an infinite finitely generated system with separating
rows, the ternary parity and four-colour compatibility tests must both fail if
the base normally generates the group and no point is central. -/
public theorem mixedObstructions {G : Type} [Group G] {D : Set G} {e : G} (he : e ∈ D)
    (stable : ∀ g : G, ∀ x ∈ D, g * x * g⁻¹ ∈ D)
    (sq : ∀ x ∈ D, x ^ 2 = 1)
    (cross : ∀ x ∈ D, ∀ y ∈ D, ¬ Commute x y → x * y * x⁻¹ = y * x * y⁻¹)
    (sep : ∀ strict : Prop, ∀ x ∈ D, ∀ y ∈ D, (∀ t ∈ D,
      (Commute x t ∧ (strict → x ≠ t)) ↔ (Commute y t ∧ (strict → y ≠ t))) → x = y)
    (gen : closure D = ⊤) (normal : ∀ H : Subgroup G, H.Normal → e ∈ H → H = ⊤)
    (move : ∀ x ∈ D, ∃ g : G, ¬ Commute x g)
    (support : ∀ N : Set G, closure N = ⊤ → ∃ S : Set G, S.Finite ∧ S ⊆ N ∧ closure S = ⊤)
    {a b : G} (ha : a ∈ D) (hb : b ∈ D) (ea : ¬ Commute e a) (eb : ¬ Commute e b)
    (ab : ¬ Commute a b) (et : ¬ Commute (e * a * e⁻¹) b) (inf : D.Infinite) :
    SingletonPlane D ∧ ∃ e ∈ D, ¬ FourRows.AlignedAt D e := by
  constructor
  · apply singletonPlaneOfOdd stable sq cross
    refine ⟨e, he, fun ok => inf (finiteEvenAt he stable sq cross ?_ gen normal move support
      ha hb ea eb ab et ok)⟩
    simpa only [true_implies] using sep True
  · refine ⟨e, he, ?_⟩
    intro ok
    obtain ⟨j, h⟩ := FourRows.coordinateOfAligned he stable sq cross ha hb ea eb ab et ok
    refine inf (FourRows.finiteOfCoordinate he stable sq cross ?_ gen normal move support h)
    simpa only [false_implies, and_true] using sep False

end MathlibExt.GroupTheory.ThreeTranspositions.Internal
