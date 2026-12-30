/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic.LinearCombination
public import MathlibExt.GroupTheory.MinimumConditionCountable.Stages

/-!
# Angular distance and the rotation criterion

Projection distances measured by detours around vertices and rotation systems on integer metrics.
-/

/-! ## Integer geodesic distances and the angular bypass relation -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Rotations.System

variable {I : Type}

/-- An integer geodesic metric with a specified four-point hyperbolicity bound. -/
public structure Net (I : Type) where
  /-- The integer distance between two vertices. -/
  D : I → I → ℕ
  /-- Distance is zero exactly for equal vertices. -/
  zero : ∀ x y, D x y = 0 ↔ x = y
  /-- The distance is symmetric. -/
  symm : ∀ x y, D x y = D y x
  /-- The distance satisfies the triangle inequality. -/
  tri : ∀ x y z, D x z ≤ D x y + D y z
  /-- Each pair admits a walk of steps of size at most one with length their distance. -/
  walk : ∀ x y, ∃ v : ℕ → I, v 0 = x ∧ v (D x y) = y ∧
    ∀ i < D x y, D (v i) (v (i + 1)) ≤ 1
  /-- A four-point hyperbolicity constant. -/
  δ : ℕ
  /-- The distance satisfies the four-point inequality with error `δ`. -/
  hyp : FourPoint D δ

namespace Net

variable (X : Net I) {x y z p a b : I} {m n : ℕ}

/-- The distance from a point to itself is zero. -/
public theorem self (x : I) : X.D x x = 0 := (X.zero _ _).mpr rfl

/-- Distinct points have positive distance. -/
public theorem pos (hx : x ≠ y) : 0 < X.D x y := Nat.pos_of_ne_zero (mt (X.zero _ _).mp hx)

/-- A segment has a point at every integer distance from zero to its length. -/
public theorem part (x y : I) (hi : n ≤ X.D x y) :
    ∃ z, X.D x z = n ∧ X.D z y = X.D x y - n := by
  obtain ⟨v, ha, hb, hc⟩ := X.walk x y
  have aux (i j : ℕ) (h : i ≤ j) (hj : j ≤ X.D x y) : X.D (v i) (v j) ≤ j - i := by
    induction j, h using Nat.le_induction with
    | base => simp [X.self]
    | succ j hij ih =>
      have hh := (X.tri (v i) (v j) (v (j+1))).trans
        (Nat.add_le_add (ih (by omega)) (hc j hj))
      omega
  have h1 := aux 0 n (by omega) hi
  have h2 := aux n _ hi le_rfl
  rw [ha] at h1
  rw [hb] at h2
  have h3 := X.tri x (v n) y
  exact ⟨v n, by omega, by omega⟩

/-- Distances add through the specified intermediate point. -/
@[expose] public def Between (x a y : I) : Prop := X.D x y = X.D x a + X.D a y

/-- A neighbour of `p` on a shortest path from `p` to `x`. -/
@[expose] public def Dir (p x a : I) : Prop := X.D p a = 1 ∧ X.Between p a x

/-- Every vertex distinct from `p` has a direction from `p`. -/
public theorem direction (hx : x ≠ p) : ∃ a, X.Dir p x a := by
  have hn := X.pos hx.symm
  obtain ⟨a, ha, hb⟩ := X.part p x (n := 1) hn
  exact ⟨a, ha, by unfold Between; omega⟩

/-- Detours avoiding the same point concatenate with lengths adding. -/
public theorem detour_join (h : Detour X.D p x m y) (k : Detour X.D p y n z) :
    Detour X.D p x (m + n) z := by
  induction k with
  | start _ => exact h
  | step _ he hd ih => exact .step ih he hd

/-- Both endpoints of a detour differ from the point it avoids. -/
public theorem detour_end (h : Detour X.D p x n y) : x ≠ p ∧ y ≠ p := by
  induction h with
  | start hx => exact ⟨hx, hx⟩
  | step _ hy _ ih => exact ⟨ih.1, hy⟩

/-- Reversing a detour preserves its length and the point it avoids. -/
public theorem detour_rev (h : Detour X.D p x n y) : Detour X.D p y n x := by
  induction h with
  | start hx => exact .start hx
  | @step n y z h hz he ih =>
    rw [Nat.add_comm]
    exact X.detour_join (.step (.start hz) (X.detour_end h).2 (by rwa [X.symm])) ih

private theorem bypass (h : X.D x y < X.D x p + X.D p y) : Detour X.D p x (X.D x y) y := by
  have h1 : x ≠ p := by rintro rfl; simp [X.self] at h
  have h2 : y ≠ p := by rintro rfl; simp [X.self] at h
  generalize hh : X.D x y = n
  induction n generalizing y with
  | zero => rw [← (X.zero _ _).mp hh]; exact .start h1
  | succ n ih =>
    obtain ⟨z, hz, hzy⟩ := X.part x y (n := n) (by omega)
    have ht := X.tri p z y
    have hl : X.D x z < X.D x p + X.D p z := by omega
    have hn : z ≠ p := by rintro rfl; simp [X.self] at hl
    exact .step (ih hl hn hz) h2 (by omega)

/-- A specified initial direction extends to every positive level of the segment. -/
public theorem from_direction (h : X.Dir p x a) (hx : x ≠ p) (hm : 0 < m) (hle : m ≤ X.D p x) :
    ∃ z, X.D p z = m ∧ X.D z x = X.D p x - m ∧ Detour X.D p a (m - 1) z := by
  obtain ⟨ha, hh⟩ := h
  unfold Between at hh
  obtain ⟨z, h1, h2⟩ := X.part a x (n := m - 1) (by omega)
  have h3 := X.tri p a z
  have h4 := X.tri p z x
  have h5 := X.symm a p
  have h6 := X.pos hx
  refine ⟨z, by omega, by omega, ?_⟩
  rw [← h1]
  exact X.bypass (by omega)

private theorem along (h : X.D x y < X.D x p + X.D p y) (ha : X.Between x a y)
    (hb : X.Between x b y) :
    ∃ u v, X.Between x u y ∧ X.Between x v y ∧ X.D x u = X.D x a ∧ X.D x v = X.D x b ∧
      Detour X.D p u (X.D u v) v := by
  unfold Between at *
  have step (i j : ℕ) (hij : i ≤ j) (hj : j ≤ X.D x y) :
      ∃ u v, X.D x y = X.D x u + X.D u y ∧ X.D x y = X.D x v + X.D v y ∧
        X.D x u = i ∧ X.D x v = j ∧ Detour X.D p u (X.D u v) v := by
    obtain ⟨v, hv, hv'⟩ := X.part x y hj
    obtain ⟨u, hu, hu'⟩ := X.part x v (n := i) (by omega)
    have h1 := X.tri x u y
    have h2 := X.tri u v y
    have h3 := X.tri x u p
    have h4 := X.tri p v y
    exact ⟨u, v, by omega, by omega, hu, hv, X.bypass (by omega)⟩
  rcases le_total (X.D x a) (X.D x b) with he | he
  · exact step _ _ he (by omega)
  · obtain ⟨v,u,hv,hu,hv',hu',hd⟩ := step _ _ he (by omega)
    exact ⟨u,v,hu,hv,hu',hv',by rw [X.symm]; exact X.detour_rev hd⟩

end Net
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Bounded angular distance on segments avoiding a vertex -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

open Rotations.System

variable {I : Type} (X : Net I) {p x y a b : I}

/-- The four-point inequality for the integer distance. -/
public theorem quad (a b x y : I) :
    X.D a b + X.D x y ≤ max (X.D a x + X.D b y) (X.D a y + X.D b x) + X.δ := by
  have h := X.hyp a x b y
  rwa [X.symm x b, X.symm y a, add_comm (X.D b x)] at h

private def depth (p x : I) := min (X.D p x) (3 * X.δ + 1)

/-- The bypass bound `20δ + 8`. -/
@[expose] public def angleBound := 20 * X.δ + 8

private theorem depth_pos (h : x ≠ p) : 0 < X.depth p x := by
  have := X.pos h.symm
  unfold depth
  omega

private theorem level (h : X.Dir p x a) (hx : x ≠ p) :
    ∃ u, X.D p u = X.depth p x ∧ X.D x u = X.D p x - X.depth p x ∧
      Detour X.D p a (X.depth p x - 1) u := by
  obtain ⟨u, hu, he, hd⟩ := X.from_direction h hx (X.depth_pos hx) (min_le_left _ _)
  exact ⟨u, hu, by rwa [X.symm], hd⟩

private theorem depth_far (ha : X.D p a = X.depth p x) (hb : X.D p b = X.depth p y)
    (hx : X.D x a = X.D p x - X.depth p x) (hy : X.D y b = X.D p y - X.depth p y)
    (hab : X.D p a + X.D p b ≤ X.D a b) : X.D p x + X.D p y ≤ X.D x y + 2 * X.δ := by
  have h := X.quad a b p x
  rw [X.symm a p, X.symm b p, X.symm a x, X.symm b x] at h
  have h' := X.quad x b p y
  rw [X.symm x p, X.symm b y, X.symm b p] at h'
  have h1 := X.tri p x y
  have h2 := X.tri p y x
  rw [X.symm y x] at h2
  unfold depth at *
  omega

private theorem depth_le (h : X.D p x + X.D p y ≤ X.D x y + 2 * X.δ) :
    X.D p x - X.depth p x ≤ X.D x y := by
  unfold depth
  omega

private theorem attach (h : X.D p x + X.D p y ≤ X.D x y + 2 * X.δ) (hx : x ≠ p)
    (ha : X.D p a = X.depth p x) (hxa : X.D x a = X.D p x - X.depth p x)
    (hb : X.Between x b y) (hxb : X.D x b = X.D p x - X.depth p x) :
    X.D p b ≤ 4 * X.δ + 1 ∧ X.D a b ≤ 2 * X.δ ∧ Detour X.D p a (X.D a b) b := by
  by_cases he : X.D p x ≤ 3 * X.δ + 1
  · have ht : X.depth p x = X.D p x := min_eq_left he
    have h1 := (X.zero x a).mp (by omega)
    have h2 := (X.zero x b).mp (by omega)
    subst a; subst b
    rw [X.self]
    exact ⟨by omega, by omega, .start hx⟩
  have ht : X.depth p x = 3 * X.δ + 1 := min_eq_right (le_of_not_ge he)
  have h1 := X.quad p b x y
  rw [X.symm b x] at h1
  have h2 := X.quad a b p x
  rw [X.symm a p, X.symm a x, X.symm b x, X.symm b p] at h2
  have h3 := X.symm a p
  unfold Between at hb
  exact ⟨by omega, by omega, X.bypass (by omega)⟩

/-- If the path through `p` is not shortest, any two initial directions admit a short detour. -/
public theorem avoid (hx : x ≠ p) (hy : y ≠ p) (hd : X.D x y < X.D x p + X.D p y)
    (ha : X.Dir p x a) (hb : X.Dir p y b) :
    ∃ n ≤ X.angleBound, Detour X.D p a n b := by
  obtain ⟨u, hu, hxu, hau⟩ := X.level ha hx
  obtain ⟨v, hv, hyv, hbv⟩ := X.level hb hy
  by_cases h : X.D u v < X.D p u + X.D p v
  · have he := X.bypass (x := u) (y := v) (p := p) (by rwa [X.symm u p])
    refine ⟨_, ?_, X.detour_join hau (X.detour_join he (X.detour_rev hbv))⟩
    unfold depth angleBound at *
    omega
  have hfar := X.depth_far hu hv hxu hyv (le_of_not_gt h)
  have hr : X.D p y + X.D p x ≤ X.D y x + 2 * X.δ := by rwa [X.symm y x, add_comm (X.D p y)]
  obtain ⟨c, hc, hc'⟩ := X.part x y (X.depth_le hfar)
  obtain ⟨d, he, he'⟩ := X.part y x (X.depth_le hr)
  rw [X.symm y x] at he'
  have h1 := X.symm c y
  have h2 := X.symm y d
  have h3 := X.symm d x
  have h4 := X.depth_le hfar
  have h5 := X.depth_le hr
  rw [X.symm y x] at h5
  have hcx : X.Between x c y := by unfold Between; omega
  have hdx : X.Between x d y := by unfold Between; omega
  obtain ⟨w, z, hw, hz, hw', hz', hwz⟩ := X.along hd hcx hdx
  have hzy : X.Between y z x := by
    unfold Between at hz ⊢
    rw [X.symm y x, X.symm y z, X.symm z x, add_comm]
    exact hz
  have hez : X.D y z = X.D p y - X.depth p y := by
    unfold Between at hzy
    rw [X.symm y x, X.symm z x] at hzy
    omega
  obtain ⟨hpw, huw, hdw⟩ := X.attach hfar hx hu hxu hw (hw'.trans hc)
  obtain ⟨hpz, hvz, hdz⟩ := X.attach hr hy hv hyv hzy hez
  have ht := X.tri w p z
  rw [X.symm w p] at ht
  refine ⟨_, ?_, X.detour_join (X.detour_join hau hdw)
    (X.detour_join hwz (X.detour_rev (X.detour_join hbv hdz)))⟩
  have he1 : X.depth p x ≤ 3 * X.δ + 1 := min_le_right _ _
  have he2 : X.depth p y ≤ 3 * X.δ + 1 := min_le_right _ _
  unfold angleBound
  omega

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

/-! ## The projection system of bypass distances -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

open Rotations.System ProjectionComplex
open scoped ENNReal NNReal

variable {I : Type} (X : Net I) {x y z p a b : I} {n : ℕ}

/-- All pairs of initial directions admit detours of length at most `n` around `p`. -/
@[expose] public def Small (p x y : I) (n : ℕ) := ∀ a b, X.Dir p x a → X.Dir p y b →
  ∃ m ≤ n, Detour X.D p a m b

/-- The least uniform bound on detour lengths between directions, or infinity if none exists. -/
@[expose] public noncomputable def angle (p x y : I) : ℝ≥0∞ := by
  classical
  exact if h : ∃ n, X.Small p x y n then (Nat.find h : ℝ≥0∞) else ⊤

/-- An angle is at most `n` exactly when all its direction pairs admit detours of length ≤ `n`. -/
public theorem angle_le : X.angle p x y ≤ n ↔ X.Small p x y n := by
  classical
  unfold angle
  split
  next h =>
    rw [Nat.cast_le]
    refine ⟨fun hn a b ha hb => ?_, fun h' => Nat.find_min' h h'⟩
    obtain ⟨m, hm, he⟩ := Nat.find_spec h a b ha hb
    exact ⟨m, hm.trans hn, he⟩
  next h =>
    exact iff_of_false (not_le.mpr (ENNReal.natCast_lt_top _)) (fun he => h ⟨n, he⟩)

private theorem angle_case (p x y : I) : X.angle p x y = ⊤ ∨ ∃ n : ℕ, X.angle p x y = n := by
  classical
  unfold angle
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

private theorem angle_compare {Y : Net I} {q u v : I}
    (h : ∀ n, Y.Small q u v n → X.Small p x y n) : X.angle p x y ≤ Y.angle q u v := by
  rcases Y.angle_case q u v with ht | ⟨m, hm⟩
  · rw [ht]; exact le_top
  · rw [hm]; exact X.angle_le.mpr (h m (Y.angle_le.mp hm.le))

/-- Angular distance is symmetric in the endpoints. -/
public theorem angle_symm (p x y : I) : X.angle p x y = X.angle p y x := by
  have aux (a b : I) : X.angle p a b ≤ X.angle p b a := by
    apply X.angle_compare
    intro n hn u v hu hv
    obtain ⟨m, hm, he⟩ := hn _ _ hv hu
    exact ⟨m, hm, X.detour_rev he⟩
  exact le_antisymm (aux x y) (aux y x)

/-- Angular distance satisfies the triangle inequality through any vertex but the centre. -/
public theorem angle_tri (hy : y ≠ p) (x z : I) :
    X.angle p x z ≤ X.angle p x y + X.angle p y z := by
  obtain ⟨v, hv⟩ := X.direction hy
  rcases X.angle_case p x y with he | ⟨m, hm⟩
  · simp [he]
  rcases X.angle_case p y z with he | ⟨n, hn⟩
  · simp [he]
  rw [hm, hn, ← Nat.cast_add]
  apply X.angle_le.mpr
  intro a b ha hb
  obtain ⟨i, hi, hai⟩ := X.angle_le.mp hm.le a v ha hv
  obtain ⟨j, hj, hjb⟩ := X.angle_le.mp hn.le v b hv hb
  exact ⟨_, Nat.add_le_add hi hj, X.detour_join hai hjb⟩

/-- A strict triangle inequality at the centre bounds the angle by `angleBound`. -/
public theorem angle_bypass (hx : x ≠ p) (hy : y ≠ p) (h : X.D x y < X.D x p + X.D p y) :
    X.angle p x y ≤ X.angleBound :=
  X.angle_le.mpr fun _ _ ha hb => X.avoid hx hy h ha hb

/-- For distinct centre and endpoints, an angle above `angleBound` forces additivity. -/
public theorem between_of_large (hx : x ≠ p) (hy : y ≠ p)
    (h : (X.angleBound : ℝ≥0∞) < X.angle p x y) : X.Between x p y :=
  le_antisymm (X.tri x p y) (le_of_not_gt fun he => h.not_ge (X.angle_bypass hx hy he))

/-- Twice the bypass bound. -/
@[expose] public def threshold := X.angleBound + X.angleBound

/-- The bypass bound is at most the angular threshold. -/
public theorem small_scale : (X.angleBound : ℝ≥0∞) ≤ X.threshold := by
  exact_mod_cast (show X.angleBound ≤ X.threshold from Nat.le_add_right _ _)

/-- Above the angular threshold, the centre is the unique segment point at its level. -/
public theorem mandatory (hx : x ≠ p) (hy : y ≠ p)
    (h : (X.threshold : ℝ≥0∞) < X.angle p x y) (hz : X.Between x z y)
    (he : X.D x z = X.D x p) : z = p := by
  by_contra hn
  have hp := X.between_of_large hx hy (X.small_scale.trans_lt h)
  have h1 := X.pos hn
  have h2 := X.symm p z
  unfold Between at hz hp
  have hl := X.angle_bypass (p := p) hx hn (by omega)
  have hr := X.angle_bypass (p := p) hn hy (by omega)
  exact h.not_ge ((X.angle_tri hn x y).trans ((add_le_add hl hr).trans_eq (Nat.cast_add _ _).symm))

/-- For fixed endpoints, only finitely many other vertices see angle above the threshold. -/
public theorem angle_finite (x y : I) :
    {p | p ≠ x ∧ p ≠ y ∧ (X.threshold : ℝ≥0∞) < X.angle p x y}.Finite := by
  let A := {p | p ≠ x ∧ p ≠ y ∧ (X.threshold : ℝ≥0∞) < X.angle p x y}
  have aux (p : I) (hp : p ∈ A) : X.Between x p y :=
    X.between_of_large hp.1.symm hp.2.1.symm (X.small_scale.trans_lt hp.2.2)
  have hinj : Set.InjOn (X.D x) A := by
    intro a ha b hb he
    exact X.mandatory hb.1.symm hb.2.1.symm hb.2.2 (aux a ha) he
  have hmap : Set.MapsTo (X.D x) A (Set.Iic (X.D x y)) := by
    intro a ha
    exact (Nat.le_add_right _ _).trans_eq (aux a ha).symm
  by_contra h
  exact (Set.infinite_of_injOn_mapsTo hinj hmap h) (Set.finite_Iic _)

/-- Angular distances satisfy the projection axioms with the indicated threshold. -/
public theorem coarse : ProjectionAxioms X.angle X.threshold := by
  refine ⟨?_, ?_, X.angle_finite, fun p x y _ _ => X.angle_symm p x y,
    fun p x y z _ hy _ => X.angle_tri hy x z⟩
  · intro p x hx
    exact (X.angle_bypass hx hx (by rw [X.self]; exact Nat.add_pos_left (X.pos hx) _)).trans
      X.small_scale
  · intro p x y hx hy hxy h
    have he := X.between_of_large hx hy (X.small_scale.trans_lt h)
    unfold Between at he
    have h1 := X.pos hx
    have h2 := X.symm y x
    exact (X.angle_bypass hx.symm hxy.symm (by omega)).trans X.small_scale

variable {G : Type} [Group G] [MulAction G I]

/-- Each group element preserves the integer distance. -/
@[expose] public def Isometric (G : Type) [Group G] [MulAction G I] : Prop :=
  ∀ (g : G) x y, X.D (g • x) (g • y) = X.D x y

variable {X}

private theorem Dir.move (h : X.Dir p x a) (hm : X.Isometric G) (g : G) :
    X.Dir (g • p) (g • x) (g • a) := by
  simpa only [Dir, Between, hm g] using h

/-- An isometric action transports a detour and the vertex it avoids. -/
public theorem move_detour (hm : X.Isometric G) (g : G) (h : Detour X.D p x n y) :
    Detour X.D (g • p) (g • x) n (g • y) := by
  induction h with
  | start hn => exact .start (fun he => hn (smul_left_cancel g he))
  | step _ hz he ih => exact .step ih (fun e => hz (smul_left_cancel g e)) ((hm g _ _).trans he)

private theorem move_small (hm : X.Isometric G) (g : G) (h : X.Small p x y n) :
    X.Small (g • p) (g • x) (g • y) n := by
  intro a b ha hb
  obtain ⟨m, hm', hd⟩ := h (g⁻¹ • a) (g⁻¹ • b)
    (by simpa using ha.move hm g⁻¹) (by simpa using hb.move hm g⁻¹)
  exact ⟨m, hm', by simpa using move_detour hm g hd⟩

/-- Isometric actions preserve angles under simultaneous translation. -/
public theorem angle_move (hm : X.Isometric G) (g : G) (p x y : I) :
    X.angle (g • p) (g • x) (g • y) = X.angle p x y := by
  apply le_antisymm
  · exact X.angle_compare fun _ h => move_small hm g h
  · exact X.angle_compare fun _ h => by simpa using move_small hm g⁻¹ h

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

/-! ## Rotation systems from long bypasses in an integer hyperbolic net -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Rotations.System ProjectionComplex
open scoped ENNReal NNReal

variable {I G H : Type} [Group G] [Group H] [MulAction G I] {X : Net I}

/-- Equivariant rotation groups with no short bypass for a nonidentity rotation. -/
public structure Fan (X : Net I) (R : I → Subgroup G) : Prop where
  /-- The group action preserves the integer metric. -/
  iso : X.Isometric G
  /-- Conjugation transports rotations to the translated centre. -/
  conj : ∀ (g : G) p r, r ∈ R p → g * r * g⁻¹ ∈ R (g • p)
  /-- A rotation fixes its centre. -/
  fix : ∀ p r, r ∈ R p → r • p = p
  /-- Nonidentity rotations move neighbours beyond the prescribed detour bound. -/
  long : ∀ p r, r ∈ R p → r ≠ 1 → ∀ a, X.D p a = 1 →
    ∀ n ≤ 3000 * X.threshold, ¬ Detour X.D p a n (r • a)

variable {R : I → Subgroup G}

private theorem Fan.far (h : Fan X R) {p : I} {r : G} (hr : r ∈ R p) (hn : r ≠ 1)
    {x : I} (hx : x ≠ p) : ↑(3000 * X.threshold : ℕ) < X.angle p x (r • x) := by
  obtain ⟨a, ha⟩ := X.direction hx
  have hb := ha.move h.iso r
  rw [h.fix p r hr] at hb
  by_contra! he
  obtain ⟨n, hle, hd⟩ := X.angle_le.mp he a (r • a) ha hb
  exact h.long p r hr hn a ha.1 n hle hd

/-- At a fine vertex `p` of an isometric action, only finitely many elements fixing `p` move a given
`x ≠ p` through an angle of at most `m` at `p`. -/
public theorem Net.finite_turns (hm : X.Isometric G) {p : I} (hp : FineAt G X.D p)
    (x : I) (hx : x ≠ p) (m : ℕ) : {g : G | g • p = p ∧ X.angle p x (g • x) ≤ m}.Finite := by
  obtain ⟨a, ha⟩ := X.direction hx
  have ha' : a ≠ p := by intro he; have hh := ha.1; rw [he, X.self] at hh; contradiction
  have hf := (Set.finite_Iic m).biUnion fun n _ => hp a ha' n
  apply hf.subset
  rintro g ⟨hg, he⟩
  have hh := ha.move hm g
  rw [hg] at hh
  obtain ⟨n, hn, hd⟩ := X.angle_le.mp he a (g • a) ha hh
  exact Set.mem_iUnion₂.mpr ⟨n, hn, hg, hd⟩

/- A strong projection system with the given rotations and the original length. -/
private theorem Fan.realize (h : Fan X R) {p : I} (hp : FineAt G X.D p) :
    ∃ (s : System G I) (L : s.Length), s.rot = R ∧ L.D = X.D ∧ s.Deep ∧ s.ProperAngle p := by
  classical
  let c : ℝ≥0 := X.threshold
  have ha : ProjectionAxioms X.angle (c : ℝ≥0∞) := by simpa [c] using X.coarse
  obtain ⟨d, hd, hb, he, -⟩ :=
    exists_strongProjectionDistances_of_projectionAxioms.{0, 0, 0} (fun _ : I => ℝ) c X.angle ha
  have hscale : (c : ℝ≥0∞) = X.threshold := by simp [c]
  have big (q : I) (r : G) (hr : r ∈ R q) (hn : r ≠ 1) (x : I) (hx : x ≠ q) :
      256 * (11 * (c : ℝ≥0∞)) < d q x (r • x) := by
    have hrx : r • x ≠ q := fun e => hx (smul_left_cancel r (e.trans (h.fix q r hr).symm))
    have hle := tsub_le_iff_right.mp (hb q x (r • x) hx hrx).1
    by_contra! he'
    apply (h.far hr hn hx).not_ge
    refine hle.trans ((add_le_add_left he' _).trans ?_)
    rw [hscale]
    push_cast
    calc
      _ = 2818 * (X.threshold : ℝ≥0∞) := by ring
      _ ≤ _ := by gcongr; norm_num
  let s : System G I :=
    { d := d
      t := 11 * (c : ℝ≥0∞)
      ax := hd
      equiv := fun g p x y => he (MulAction.toPerm g)
        (fun _ _ _ _ _ => Net.angle_move h.iso g _ _ _)
        p x y
      rot := R
      conj := h.conj
      fix := h.fix
      angle := fun q r hr hn x hx => lt_of_le_of_lt (by gcongr; norm_num) (big q r hr hn x hx) }
  have cut {y a b : I} (ha : a ≠ y) (hb' : b ≠ y) (hbig : 2 * s.t < s.d y a b) :
      X.D a b = X.D a y + X.D y b := by
    apply X.between_of_large ha hb'
    by_contra! hh
    apply hbig.not_ge
    change d y a b ≤ 2 * (11 * (c : ℝ≥0∞))
    refine (hb y a b ha hb').2.trans ((add_le_add_left (hh.trans X.small_scale) _).trans ?_)
    rw [hscale]
    calc
      _ = 3 * (X.threshold : ℝ≥0∞) := by ring
      _ ≤ _ := by rw [← mul_assoc]; gcongr; norm_num
  let L : s.Length := ⟨X.D, X.zero, X.symm, X.tri, h.iso, cut⟩
  refine ⟨s, L, rfl, rfl, big, ?_⟩
  intro x hx n
  apply (Net.finite_turns h.iso hp x hx ((n * 11 + 2) * X.threshold)).subset
  rintro g ⟨hg, hgn⟩
  have hne : g • x ≠ p := fun e => hx (smul_left_cancel g (e.trans hg.symm))
  change d p x (g • x) ≤ (n : ℝ≥0∞) * (11 * (c : ℝ≥0∞)) at hgn
  refine ⟨hg, (tsub_le_iff_right.mp (hb p x (g • x) hx hne).1).trans
    ((add_le_add_left hgn _).trans (le_of_eq ?_))⟩
  rw [hscale]
  push_cast
  ring

/-- A fan on a marked action with prescribed stabilizers modulo rotations. -/
public structure Blueprint (f : H →* G) (t : G) where
  /-- The vertex set. -/
  I : Type
  /-- The group action on vertices. -/
  action : MulAction G I
  /-- The hyperbolic integer metric on vertices. -/
  X : Net I
  /-- The distinguished base vertex. -/
  p : I
  /-- The rotation subgroups indexed by vertices. -/
  R : I → Subgroup G
  /-- The prescribed rotations form a fan for this metric. -/
  fan : Fan X R
  /-- The ordered edges have finitely many orbits. -/
  edges : EdgeFinite G X.D
  /-- The action is fine at the base vertex. -/
  fine : FineAt G X.D p
  /-- Only the identity fixes two distinct vertices. -/
  free : FreePairs G I
  /-- Every element of finite order fixes some vertex. -/
  torsion : ∀ u : G, IsOfFinOrder u → ∃ x : I, u • x = x
  /-- The base homomorphism is injective. -/
  inj : Function.Injective f
  /-- The image of the base group equals the stabilizer of the base vertex. -/
  base : MulAction.stabilizer G p = f.range
  /-- The marked element moves the base vertex by one edge. -/
  mark : X.D p (t • p) = 1
  /-- Off the base orbit, stabilizers modulo rotations are trivial or of odd prime order. -/
  small : ∀ y : I, (¬ ∃ g : G, g • p = y) → ∀ k : G, k • y = y → k ∉ R y →
    (∃ n : ℕ, Odd n ∧ k ^ n ∈ R y) ∧ ∀ u : G, u • y = y → ∃ i : ℤ, u / (k ^ i) ∈ R y
  /-- The base vertex has trivial rotation subgroup. -/
  inactive : R p = ⊥

attribute [instance] Blueprint.action

/-- A blueprint admits a plan whose kernel contains all the assigned rotation subgroups. -/
public theorem Blueprint.plan {f : H →* G} {t : G} (b : Blueprint f t) :
    ∃ d : Plan f t, ∀ p, b.R p ≤ d.s.kernel := by
  obtain ⟨s, L, hr, hd, he, hp⟩ := b.fan.realize b.fine
  have geo : L.Geodesic := by
    intro x y
    obtain ⟨u, hu, hv, hw⟩ := b.X.walk x y
    rw [← hd] at hv hw
    exact ⟨u, hu, hv, rfl, hw⟩
  have hsmall : SmallAt s b.p := by unfold SmallAt; rw [hr]; exact b.small
  let d : Plan f t := ⟨b.I, b.action, b.p, s, L, geo, ⟨b.X.δ, by rw [hd]; exact b.X.hyp⟩,
    by rw [hd]; exact b.edges, hp, he, b.free, b.torsion, b.inj, b.base,
    by rw [hd]; exact b.mark, hsmall, by rw [hr]; exact b.inactive⟩
  exact ⟨d, fun p => by rw [← hr]; exact s.rot_le (Set.mem_univ p)⟩

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Rotating a single orbit with cyclic stabilizers -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Rotations.System

variable {I G H : Type} [Group G] [Group H]

/-- A marked action with a second distinguished vertex orbit of cyclic stabilizers. -/
public structure Cusp (f : H →* G) (t a : G) where
  /-- The vertex set. -/
  I : Type
  /-- The group action on vertices. -/
  action : MulAction G I
  /-- The hyperbolic integer metric on vertices. -/
  X : Net I
  /-- The distinguished base vertex. -/
  p : I
  /-- The distinguished vertex with cyclic stabilizer. -/
  c : I
  /-- The group action preserves the integer metric. -/
  iso : X.Isometric G
  /-- The ordered edges have finitely many orbits. -/
  edges : EdgeFinite G X.D
  /-- The action is fine at the base vertex. -/
  fine : FineAt G X.D p
  /-- Only the identity fixes two distinct vertices. -/
  free : FreePairs G I
  /-- Every element of finite order fixes some vertex. -/
  torsion : ∀ u : G, IsOfFinOrder u → ∃ x : I, u • x = x
  /-- The base homomorphism is injective. -/
  inj : Function.Injective f
  /-- The image of the base group equals the stabilizer of the base vertex. -/
  base : MulAction.stabilizer G p = f.range
  /-- The marked element moves the base vertex by one edge. -/
  mark : X.D p (t • p) = 1
  /-- No group element moves the cusp vertex to the base vertex. -/
  different : ¬ ∃ g : G, g • c = p
  /-- The stabilizer of the cusp vertex is generated by `a`. -/
  axis : MulAction.stabilizer G c = Subgroup.zpowers a
  /-- Off both special orbits, nontrivial point stabilizers have odd prime order. -/
  small : ∀ y : I, (¬ ∃ g : G, g • p = y) → (¬ ∃ g : G, g • c = y) →
    ∀ k : G, k • y = y → k ≠ 1 →
      (∃ n : ℕ, Odd n ∧ k ^ n = 1) ∧ ∀ u : G, u • y = y → u ∈ Subgroup.zpowers k

attribute [instance] Cusp.action

namespace Cusp

variable {f : H →* G} {t a : G} (C : Cusp f t a) (m : ℕ)

/-- The cyclic subgroup generated by the `m`th power of `a`. -/
@[expose] public def Sub (a : G) (m : ℕ) := Subgroup.zpowers (a ^ m)

/-- The translates of `⟨aᵐ⟩` on the cusp orbit and the trivial subgroup elsewhere. -/
@[expose] public noncomputable def rotations (y : C.I) : Subgroup G := by
  classical
  exact if h : ∃ g : G, g • C.c = y then cj h.choose (Sub a m) else ⊥

/-- The rotation subgroup is trivial outside the cusp orbit. -/
public theorem absent {y : C.I} (h : ¬ ∃ g : G, g • C.c = y) : C.rotations m y = ⊥ := by
  simp [rotations, h]

private theorem test {g : G} {y : C.I} (hg : g • C.c = y) {r : G} :
    r ∈ C.rotations m y ↔ g⁻¹ * r * g ∈ Sub a m := by
  classical
  have he : ∃ g : G, g • C.c = y := ⟨g, hg⟩
  rw [rotations, dite_eq_left he, mem_cj]
  have hs : g⁻¹ * he.choose ∈ Subgroup.zpowers a := by
    rw [← C.axis, MulAction.mem_stabilizer_iff, mul_smul, he.choose_spec, ← hg, inv_smul_smul]
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hs
  have eq : he.choose = g * a ^ n := by rw [hn, mul_inv_cancel_left]
  have stable (v : G) (i : ℤ) (h : v ∈ Sub a m) : (a ^ i)⁻¹ * v * a ^ i ∈ Sub a m := by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
    have hc : Commute ((a ^ m) ^ k : G) (a ^ i) :=
      (((Commute.refl a).pow_left m).zpow_left k).zpow_right i
    rw [mul_assoc, hc.eq, inv_mul_cancel_left]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  constructor
  · intro h
    convert stable _ (-n) h using 1
    rw [eq, zpow_neg]; group
  · intro h
    convert stable _ n h using 1
    rw [eq]; group

/-- The rotation subgroup at the cusp is `⟨aᵐ⟩`. -/
public theorem at_centre : C.rotations m C.c = Sub a m := by
  ext r
  rw [C.test m (one_smul G C.c), inv_one, one_mul, mul_one]

/-- Conjugating a rotation gives a rotation at the translated vertex. -/
public theorem conjugate (g : G) (p : C.I) (r : G) (hr : r ∈ C.rotations m p) :
    g * r * g⁻¹ ∈ C.rotations m (g • p) := by
  by_cases h : ∃ u : G, u • C.c = p
  · obtain ⟨u, rfl⟩ := h
    rw [C.test m (mul_smul g u C.c)]
    rw [C.test m (g := u) rfl] at hr
    simpa [mul_assoc] using hr
  · rw [C.absent m h, Subgroup.mem_bot] at hr
    simp [hr]

/-- Every rotation fixes its centre. -/
public theorem fixes (p : C.I) (r : G) (hr : r ∈ C.rotations m p) : r • p = p := by
  by_cases h : ∃ u : G, u • C.c = p
  · obtain ⟨u, rfl⟩ := h
    rw [C.test m (g := u) rfl] at hr
    have he : Sub a m ≤ MulAction.stabilizer G C.c := by
      rw [C.axis]
      exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
    have hm := MulAction.mem_stabilizer_iff.mp (he hr)
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hm
  · rw [C.absent m h, Subgroup.mem_bot] at hr
    simp [hr]

/-- The allowed exponent is one or an odd prime. -/
@[expose] public def Index (m : ℕ) := m = 1 ∨ m.Prime ∧ Odd m

private theorem residue {k : G} (h : Index m) (hk : k ∈ Subgroup.zpowers a) (hn : k ∉ Sub a m) :
    (∃ n : ℕ, Odd n ∧ k ^ n ∈ Sub a m) ∧
      ∀ u ∈ Subgroup.zpowers a, ∃ i : ℤ, u / k ^ i ∈ Sub a m := by
  rcases h with rfl | ⟨hp, ho⟩
  · exact False.elim (hn (by simpa [Sub]))
  obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
  have hnd : ¬ (m : ℤ) ∣ b := by
    rintro ⟨l, rfl⟩
    exact hn (Subgroup.mem_zpowers_iff.mpr ⟨l, by rw [← zpow_natCast, ← zpow_mul]⟩)
  have hcop : Int.gcd b (m : ℤ) = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Nat.gcd_comm]
    exact (hp.coprime_iff_not_dvd.mpr fun hd => hnd
      (Int.natAbs_dvd_natAbs.mp (by simpa using hd))).gcd_eq_one
  have hbez := Int.gcd_eq_gcd_ab b (m : ℤ)
  rw [hcop, Nat.cast_one] at hbez
  refine ⟨⟨m, ho, Subgroup.mem_zpowers_iff.mpr ⟨b, ?_⟩⟩, ?_⟩
  · rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · intro u hu
    obtain ⟨c, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    refine ⟨Int.gcdA b m * c, Subgroup.mem_zpowers_iff.mpr ⟨Int.gcdB b m * c, ?_⟩⟩
    rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, div_eq_mul_inv, ← zpow_sub]
    congr 1
    linear_combination -c * hbez

/-- Let `m` be one or an odd prime and `y` a vertex outside the base orbit. If `k` fixes `y` but
is not in the rotation subgroup at `y`, some odd power of `k` lies in that subgroup, and every
element fixing `y` is a power of `k` modulo that subgroup. -/
public theorem small_mod (h : Index m) (y : C.I) (hy : ¬∃ g : G, g • C.p = y) (k : G)
    (hk : k • y = y) (hn : k ∉ C.rotations m y) :
    (∃ n : ℕ, Odd n ∧ k ^ n ∈ C.rotations m y) ∧
      ∀ u : G, u • y = y → ∃ i : ℤ, u / k ^ i ∈ C.rotations m y := by
  by_cases hc : ∃ g : G, g • C.c = y
  · obtain ⟨g, rfl⟩ := hc
    let e := (MulAut.conj g⁻¹).toMonoidHom
    have em (r : G) : r ∈ C.rotations m (g • C.c) ↔ e r ∈ Sub a m := by
      rw [C.test m (g := g) rfl]
      simp [e]
    have es (r : G) (hr : r • g • C.c = g • C.c) : e r ∈ Subgroup.zpowers a := by
      rw [← C.axis, MulAction.mem_stabilizer_iff]
      simp [e, mul_smul, hr]
    obtain ⟨⟨n, ho, he⟩, hall⟩ := residue m h (es k hk) (mt (em k).mpr hn)
    refine ⟨⟨n, ho, (em _).mpr (by rwa [map_pow])⟩, ?_⟩
    intro u hu
    obtain ⟨i, hi⟩ := hall _ (es u hu)
    exact ⟨i, (em _).mpr (by rwa [map_div, map_zpow])⟩
  · rw [C.absent m hc] at hn ⊢
    obtain ⟨⟨n, ho, he⟩, hall⟩ := C.small y hy hc k hk (mt Subgroup.mem_bot.mpr hn)
    refine ⟨⟨n, ho, Subgroup.mem_bot.mpr he⟩, ?_⟩
    intro u hu
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hall u hu)
    exact ⟨i, Subgroup.mem_bot.mpr (div_eq_one.mpr hi.symm)⟩

private def Long : Prop := ∀ r ∈ Sub a m, r ≠ 1 → ∀ b, C.X.D C.c b = 1 →
  ∀ n ≤ 3000 * C.X.threshold, ¬ Detour C.X.D C.c b n (r • b)

private theorem fan (h : C.Long m) : Fan C.X (C.rotations m) := by
  refine ⟨C.iso, C.conjugate m, C.fixes m, ?_⟩
  intro p r hr he b hb n hn hd
  by_cases hp : ∃ g : G, g • C.c = p
  · obtain ⟨g, rfl⟩ := hp
    have hi : g⁻¹ * r * g ≠ 1 := by
      intro e
      exact he (by simpa [mul_assoc] using congrArg (fun z => g * z * g⁻¹) e)
    have hl : C.X.D C.c (g⁻¹ • b) = 1 := by rwa [← C.iso g, smul_inv_smul]
    apply h _ ((C.test m (g := g) rfl).mp hr) hi _ hl n hn
    simpa [mul_smul] using Net.move_detour C.iso g⁻¹ hd
  · rw [C.absent m hp, Subgroup.mem_bot] at hr
    exact he hr

private theorem move (h : C.Long m) (hi : Index m) : ∃ d : Plan f t, a ^ m ∈ d.s.kernel := by
  let b : Blueprint f t := ⟨C.I, C.action, C.X, C.p, C.rotations m, C.fan m h,
    C.edges, C.fine, C.free, C.torsion, C.inj, C.base, C.mark, C.small_mod m hi,
    C.absent m C.different⟩
  obtain ⟨d, hd⟩ := b.plan
  refine ⟨d, hd C.c ?_⟩
  change a ^ m ∈ C.rotations m C.c
  rw [C.at_centre]
  exact Subgroup.mem_zpowers _

end Cusp
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Avoiding short bypasses at a cyclic vertex -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Rotations.System

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {c : I} {a : G}

namespace Net

variable {g : G}

/-- Distinct integer powers of an infinite-order element are distinct. -/
public theorem pow_injective {g : G} (hg : ¬IsOfFinOrder g) :
    Function.Injective (fun i : ℤ => g ^ i) := by
  intro i j he
  have h := orderOf_dvd_sub_iff_zpow_eq_zpow.mpr he
  rwa [orderOf_eq_zero_iff.mpr hg, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at h

/- A motion that moves some direction of a fixed edge orbit through a short bypass. -/
private def Fault (X : Net I) (c : I) (e : I × I) (n : ℕ) (r : G) : Prop :=
  r • c = c ∧ ∃ u : G, u • e.1 = c ∧ u • e.2 ≠ c ∧ Detour X.D c (u • e.2) n (r • u • e.2)

private theorem finite_fault (hi : X.Isometric G) (hc : FineAt G X.D c)
    (ha : MulAction.stabilizer G c = Subgroup.zpowers a) (e : I × I) (n : ℕ) :
    {r : G | X.Fault c e n r}.Finite := by
  by_cases he : {r : G | X.Fault c e n r}.Nonempty
  case neg => exact Set.not_nonempty_iff_eq_empty.mp he ▸ Set.finite_empty
  obtain ⟨_, _, u, hu, hu', -⟩ := he
  apply (hc (u • e.2) hu' n).subset
  rintro r ⟨hr,v,hv,-,hd⟩
  have hfix : (u*v⁻¹) • c = c := by rw [mul_smul, ← hv, inv_smul_smul, hu, hv]
  have comm : Commute (u*v⁻¹) r := by
    have h1 : u*v⁻¹ ∈ Subgroup.zpowers a := by rw [← ha]; exact hfix
    have h2 : r ∈ Subgroup.zpowers a := by rw [← ha]; exact hr
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h1
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp h2
    rw [← hk, ← hl]
    exact ((Commute.refl a).zpow_left _).zpow_right _
  have he' := move_detour hi (u*v⁻¹) hd
  rw [hfix, ← mul_smul (u*v⁻¹) r, comm.eq, mul_smul r (u*v⁻¹),
    mul_smul u v⁻¹, inv_smul_smul] at he'
  exact ⟨hr,he'⟩

/-- With finite edge orbits, a fine infinite cyclic stabilizer has powers with no short bypass. -/
public theorem many_turns (hi : X.Isometric G) (hc : FineAt G X.D c) (he : EdgeFinite G X.D)
    (ha : MulAction.stabilizer G c = Subgroup.zpowers a) (ho : ¬ IsOfFinOrder a) :
    ∃ m, Cusp.Index m ∧ ∀ r ∈ Cusp.Sub a m, r ≠ 1 → ∀ b, X.D c b = 1 →
      ∀ n ≤ 3000 * X.threshold, ¬ Detour X.D c b n (r • b) := by
  obtain ⟨E,hE,hrep⟩ := he
  let S := ⋃ e ∈ E, ⋃ i ∈ Set.Iic (3000 * X.threshold), {r : G | X.Fault c e i r}
  have hS : S.Finite := hE.biUnion fun e _ => (Set.finite_Iic _).biUnion fun i _ =>
    finite_fault hi hc ha e i
  have hp := hS.preimage (pow_injective ho).injOn
  obtain ⟨b, hb⟩ := (hp.image Int.natAbs).bddAbove
  obtain ⟨m, hm, hm'⟩ := Nat.exists_infinite_primes (b+3)
  refine ⟨m, Or.inr ⟨hm',hm'.odd_of_ne_two (by omega)⟩, ?_⟩
  intro r hr hn v hv i hle hd
  obtain ⟨e,he',g,h1,h2⟩ := hrep c v hv
  have hs : r ∈ MulAction.stabilizer G c := by
    rw [ha]
    exact (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) m)) hr
  have hmS : r ∈ S := Set.mem_iUnion₂.mpr ⟨e, he', Set.mem_iUnion₂.mpr
    ⟨i, hle, hs, g, h1, by rw [h2]; intro h; rw [h,X.self] at hv; contradiction, by rwa [h2]⟩⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hr
  have hk : k ≠ 0 := by intro h; exact hn (by rw [h,zpow_zero])
  rw [← zpow_natCast, ← zpow_mul] at hmS
  have hsize : ((m : ℤ) * k).natAbs ≤ b := hb (Set.mem_image_of_mem _ hmS)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hsize
  have := Nat.le_mul_of_pos_right m (Int.natAbs_pos.mpr hk)
  omega

end Net
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## A prime power avoiding all short detours -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Rotations.System FreeExtension

variable {G H : Type} [Group G] [Group H]

namespace Cusp

variable {f : H →* G} {t a : G} (C : Cusp f t a)

private theorem power_move {x : G} (hx : x ∈ Subgroup.zpowers a) (ho : ¬IsOfFinOrder x)
    (hc : FineAt G C.X.D C.c) : ∃ (d : Plan f t) (n : ℕ), 0 < n ∧ x ^ n ∈ d.s.kernel := by
  have ha : ¬IsOfFinOrder a := fun h => ho (h.of_mem_zpowers hx)
  obtain ⟨n, hn, hlong⟩ := Net.many_turns C.iso hc C.edges C.axis ha
  obtain ⟨d, hd⟩ := C.move n hlong hn
  have hpos : 0 < n := hn.elim (fun h => by omega) (fun h => h.1.pos)
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  refine ⟨d, n, hpos, ?_⟩
  convert d.s.kernel.zpow_mem hd k using 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

end Cusp

/-- A cyclic cusp for a marked quotient. -/
public abbrev AxisAt (s : Marked H) (a : s.G) := Cusp (s.q.comp (inc H)) (s.q (marker H)) a

/-- Every infinite-order motion of a picture lies in a fine cyclic cusp stabilizer. -/
@[expose] public def Axial (H : Type) [Group H] : Prop := ∀ s : Marked H, View s → ∀ x : s.G,
  ¬ IsOfFinOrder x → ∃ (a : s.G) (C : AxisAt s a), x ∈ Subgroup.zpowers a ∧ FineAt s.G C.X.D C.c

/-- The fine cyclic cusp condition implies the power condition. -/
public theorem Axial.powers (h : Axial H) : Powers H := by
  intro s hs x hx
  obtain ⟨a, C, he, hf⟩ := h s hs x hx
  exact C.power_move he hx hf

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations
