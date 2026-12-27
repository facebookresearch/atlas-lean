/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.FixedInertia.TreeProduct
public import MathlibExt.GroupTheory.FreeGroup.FixedInertia.OrbitResolution
public import Mathlib.Algebra.Field.ZMod

/-!
# Twisted translations and rotation of flags

On a product of Cayley trees indexed by residues modulo a prime, translate the
coordinates by successive iterates of an automorphism killed by that prime.
Rotation induces a permutation on orbits of flags, preserving the boundary.
-/

noncomputable section

namespace FreeGroup.FixedInertia

variable {P G J : Type} [Group G] {p : ℕ}

namespace Flag

variable {R : P → P → Prop} (f : P → P) (hf : Function.Injective f)
    (he : ∀ x y, R x y → R (f x) (f y))

/-- Apply an injective relation-preserving vertex map to a flag. -/
@[expose] public def image (n : ℕ) (t : Flag R n) : Flag R n :=
  ⟨t.val.map f, by simpa using t.property.1,
    List.pairwise_map.mpr (t.property.2.1.imp fun h => he _ _ h), t.property.2.2.map hf⟩

private theorem faces_map {M : Type} [AddCommGroup M] (e : List P → M) (l : List P) :
    faces (fun k => e (k.map f)) l = faces e (l.map f) := by
  induction l generalizing e with
  | nil => rfl
  | cons x l ih =>
    rw [faces, List.map_cons, faces]
    exact congrArg (_ - ·) (ih (fun k => e (f x :: k)))

/-- Applying an injective relation-preserving map to flags commutes with the
alternating boundary over any field. -/
public theorem boundary_image (k : Type) [Field k] (n : ℕ) (z : Chains k R (n + 1)) :
    boundary k R n (Finsupp.lmapDomain k k (image f hf he (n + 1)) z) =
      Finsupp.lmapDomain k k (image f hf he n) (boundary k R n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [_root_.map_add, hx, hy]
  | single t c =>
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, boundary,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul, map_faces]
    change c • faces (atom k R n) (t.val.map f) = _
    rw [← faces_map]
    congr 1
    apply faces_congr
    intro l hl hn
    have ht := t.property.1
    let u : Flag R n := ⟨l, by omega, t.property.2.1.sublist hl, t.property.2.2.sublist hl⟩
    change atom k R n (image f hf he n u).val =
      Finsupp.lmapDomain k k _ (atom k R n u.val)
    rw [atom_val, atom_val, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

end Flag

/-- A free basis together with an automorphism whose `p`th power is the identity. -/
public structure Twist (J G : Type) [Group G] (p : ℕ) where
  /-- The free basis used for positive edges. -/
  basis : FreeGroupBasis J G
  /-- The automorphism used for translations. -/
  aut : G ≃* G
  /-- The power giving the identity. -/
  order : aut ^ p = 1

namespace Twist

variable (A : Twist J G p)

/-- An `n`-dimensional flag of tuples in the product of the Cayley trees indexed
by residues modulo `p`. -/
public abbrev Cell (n : ℕ) := Flag (boxStep A.basis (I := ZMod p)) (n + 1)

/-- Left translation of coordinate `i` by `(A.aut ^ i.val) g`. At modulus zero,
`i.val` is the absolute value of the integer index. -/
@[expose] public def move (g : G) (x : ZMod p → G) (i : ZMod p) : G :=
  (A.aut ^ i.val) g * x i

/-- Translation by the iterates of one element is injective on tuples. -/
public theorem move_inj (g : G) : Function.Injective (A.move g) :=
  fun _ _ h => funext fun i => mul_left_cancel (congrFun h i)

/-- Translation by the iterates of one element preserves positive coordinate steps. -/
public theorem move_step (g : G) (x y : ZMod p → G) (h : boxStep A.basis x y) :
    boxStep A.basis (A.move g x) (A.move g y) := by
  intro i
  rcases h i with e | ⟨j, e⟩
  · exact Or.inl (by simp [move, e])
  · exact Or.inr ⟨j, by simp [move, e, mul_assoc]⟩

/-- The action applying `A.move g` to every vertex of a flag. -/
public instance cellAction (n : ℕ) : MulAction G (A.Cell n) where
  smul g := Flag.image (A.move g) (A.move_inj g) (A.move_step g) (n + 1)
  one_smul t := by
    apply Subtype.ext
    change t.val.map (A.move 1) = t.val
    rw [show A.move 1 = id by ext; simp [move], List.map_id]
  mul_smul g h t := by
    apply Subtype.ext
    change t.val.map (A.move (g * h)) = (t.val.map (A.move h)).map (A.move g)
    rw [List.map_map]
    congr 1
    ext
    simp [move, mul_assoc]

/-- Twisted translations on nonempty flags act freely. -/
public theorem free (n : ℕ) (t : A.Cell n) (g h : G) (e : g • t = h • t) : g = h := by
  have hm : t.val.map (A.move g) = t.val.map (A.move h) := congrArg Subtype.val e
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil t.val (show t.val ≠ [] by
    intro he
    have hl := t.property.1
    simp [he] at hl)
  exact (A.aut ^ (0 : ZMod p).val).injective
    (mul_right_cancel (congrFun (List.map_inj_left.mp hm x hx) 0))

/-- Over any field, the flag boundary is equivariant for twisted translations by
`Flag.boundary_image` applied to the action of `g`. -/
public theorem boundary_translate (k : Type) [Field k] (n : ℕ) (g : G) (z : A.Cell (n + 1) →₀ k) :
    Flag.boundary k (boxStep A.basis) (n + 1) (translate k g z) =
      translate k g (X := A.Cell n) (Flag.boundary k (boxStep A.basis) (n + 1) z) :=
  Flag.boundary_image _ (A.move_inj g) (A.move_step g) k (n + 1) z

/-- The orbits of whole flags of dimension `n` under twisted translation. -/
public abbrev Orbits (n : ℕ) := MulAction.orbitRel.Quotient G (A.Cell n)

/-- Projection of a flag to its twisted translation orbit. -/
@[expose] public def orbit {n : ℕ} (t : A.Cell n) : A.Orbits n :=
  Quotient.mk (MulAction.orbitRel G (A.Cell n)) t

/-- The boundary on twisted translation orbits of flags over the residue ring
of prime order `p`, from dimension `n + 1` to dimension `n`. -/
@[expose] public def d [Fact p.Prime] (n : ℕ) :
    (A.Orbits (n + 1) →₀ ZMod p) →ₗ[ZMod p] (A.Orbits n →₀ ZMod p) :=
  descend (ZMod p) G (X := A.Cell n) (Y := A.Cell (n + 1))
    (Flag.boundary _ _ (n + 1))

variable [Fact p.Prime]

/-- The orbit boundary over the prime field commutes with projection of flags,
by `descend_project` applied to the equivariant flag boundary. -/
public theorem d_project (n : ℕ) (z : A.Cell (n + 1) →₀ ZMod p) :
    A.d n (project G (ZMod p) z) =
      project G (ZMod p) (X := A.Cell n) (Flag.boundary _ _ (n + 1) z) :=
  descend_project _ _ (A.boundary_translate _ n) z

/-- On orbit flags over the prime field, successive boundaries compose to zero. -/
public theorem d_squared (n : ℕ) (x : A.Orbits (n + 2) →₀ ZMod p) :
    A.d n (A.d (n + 1) x) = 0 := by
  obtain ⟨z, rfl⟩ := project_surjective G (ZMod p) (X := A.Cell (n + 2)) x
  rw [d_project, d_project, Flag.boundary_sq _ _ (boxStep_antisymm A.basis), map_zero]

/-- If the free basis is finite, every cycle in dimension at least two on orbits
of flags over the prime field bounds. -/
public theorem d_exact [Finite J] (n : ℕ) (x : A.Orbits (n + 2) →₀ ZMod p)
    (hx : A.d (n + 1) x = 0) : ∃ y, A.d (n + 2) y = x :=
  orbit_exact (ZMod p) A.basis (A.free n)
    (Flag.boundary _ _ (n + 1)) (Flag.boundary _ _ (n + 2)) (Flag.boundary _ _ (n + 3))
    (A.boundary_translate _ n) (A.boundary_translate _ (n + 1)) (A.boundary_translate _ (n + 2))
    (Flag.boundary_sq _ _ (boxStep_antisymm A.basis) (n + 1))
    (box_exact A.basis _ n) (box_exact A.basis _ (n + 1)) x hx

/-- The dimensions of nonempty sets of orbits of flags are bounded for a product
indexed by residues modulo a prime. -/
public theorem bounded : ∃ L : ℕ, ∀ n ≥ L, IsEmpty (A.Orbits n) := by
  refine ⟨Fintype.card (Finset (ZMod p)), fun n hn => ⟨fun q => ?_⟩⟩
  exact Nat.not_succ_le_self n ((flag_length A.basis q.out).trans hn)

/-- Shift a tuple by taking the coordinate at `i + r` as the new coordinate at `i`. -/
@[expose] public def shift (r : ZMod p) (x : ZMod p → G) (i : ZMod p) := x (i + r)

omit [Group G] in
/-- Shifting the coordinates of a tuple is injective. -/
public theorem shift_inj (r : ZMod p) : Function.Injective (shift (G := G) r) := by
  intro x y h
  funext i
  simpa [shift] using congrFun h (i - r)

/-- A coordinate shift of a flag is a flag of the same dimension. -/
@[expose] public def shiftCell (r : ZMod p) (n : ℕ) : A.Cell n → A.Cell n :=
  Flag.image (shift r) (shift_inj r) (fun _ _ h i => h (i + r)) (n + 1)

private theorem power_add (i r : ZMod p) :
    A.aut ^ (i + r).val = A.aut ^ i.val * A.aut ^ r.val := by
  rw [ZMod.val_add, ← pow_add]
  have h (n : ℕ) : A.aut ^ n = A.aut ^ (n % p) := by
    conv_lhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, A.order, one_pow, mul_one]
  exact (h _).symm

private theorem shift_move (r : ZMod p) (n : ℕ) (g : G) (t : A.Cell n) :
    A.shiftCell r n (g • t) = (A.aut ^ r.val) g • A.shiftCell r n t := by
  apply Subtype.ext
  change (t.val.map (A.move g)).map (shift r) =
    (t.val.map (shift r)).map (A.move ((A.aut ^ r.val) g))
  rw [List.map_map, List.map_map]
  congr 1
  ext x i
  simp only [Function.comp_apply, shift, move, power_add]
  rfl

private def rot (r : ZMod p) (n : ℕ) : A.Orbits n → A.Orbits n :=
  Quotient.map (A.shiftCell r n) (by
    rintro x y ⟨g, rfl⟩
    exact ⟨_, (A.shift_move r n g y).symm⟩)

private theorem rot_add (r s : ZMod p) (n : ℕ) (x : A.Orbits n) :
    A.rot r n (A.rot s n x) = A.rot (r + s) n x := by
  induction x using Quotient.inductionOn with
  | _ t =>
    change A.orbit (A.shiftCell r n (A.shiftCell s n t)) = A.orbit (A.shiftCell (r + s) n t)
    congr 1
    apply Subtype.ext
    change (t.val.map (shift s)).map (shift r) = t.val.map (shift (r + s))
    rw [List.map_map]
    congr 1
    ext
    simp [shift, add_assoc]

private theorem rot_zero (n : ℕ) (x : A.Orbits n) : A.rot 0 n x = x := by
  induction x using Quotient.inductionOn with
  | _ t =>
    change A.orbit (A.shiftCell 0 n t) = A.orbit t
    congr 1
    apply Subtype.ext
    change t.val.map (shift 0) = t.val
    rw [show shift (G := G) (0 : ZMod p) = id by ext; simp [shift], List.map_id]

/-- Rotation through one coordinate on orbits of flags for a prime `p`. -/
public def rotation (n : ℕ) : Equiv.Perm (A.Orbits n) where
  toFun := A.rot 1 n
  invFun := A.rot (-1) n
  left_inv x := by rw [rot_add, neg_add_cancel, rot_zero]
  right_inv x := by rw [rot_add, add_neg_cancel, rot_zero]

/-- For prime `p`, rotation of an orbit is the orbit of the rotated flag. -/
public theorem rotation_orbit (n : ℕ) (t : A.Cell n) :
    A.rotation n (A.orbit t) = A.orbit (A.shiftCell 1 n t) := by rfl

/-- For prime `p`, rotating flag orbits `p` times is the identity. -/
public theorem rotation_pow (n : ℕ) : A.rotation n ^ p = 1 := by
  have h (m : ℕ) (x : A.Orbits n) : (A.rotation n ^ m) x = A.rot m n x := by
    induction m with
    | zero => rw [pow_zero, Nat.cast_zero, rot_zero]; rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_succ, add_comm]
      exact A.rot_add _ _ _ _
  ext x
  rw [h, ZMod.natCast_self, rot_zero]
  rfl

private theorem shift_project (n : ℕ) (x : A.Cell n →₀ ZMod p) :
    Finsupp.mapDomain (A.rotation n) (project G (ZMod p) x) =
      project G (ZMod p) (X := A.Cell n)
        (Finsupp.lmapDomain (ZMod p) (ZMod p) (A.shiftCell 1 n) x) := by
  simp only [project, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  rfl

/-- On flag orbit chains over the prime field the boundary commutes with rotation. -/
public theorem d_rotation (n : ℕ) (x : A.Orbits (n + 1) →₀ ZMod p) :
    A.d n (Finsupp.mapDomain (A.rotation (n + 1)) x) =
      Finsupp.mapDomain (A.rotation n) (A.d n x) := by
  obtain ⟨z, rfl⟩ := project_surjective G _ (X := A.Cell (n + 1)) x
  rw [shift_project, d_project, d_project, shift_project]
  exact congrArg (project G (ZMod p) (X := A.Cell n))
    (Flag.boundary_image _ (shift_inj 1) (fun _ _ h i => h (i + 1)) _ (n + 1) z)

private theorem same_zero {g : G} {x y : ZMod p → G} (hx : A.move g x = shift 1 x)
    (hy : A.move g y = shift 1 y) (he : x 0 = y 0) : x = y := by
  have h (n : ℕ) : x n = y n := by
    induction n with
    | zero => simpa using he
    | succ n ih =>
      rw [Nat.cast_succ]
      change shift 1 x n = shift 1 y n
      rw [← hx, ← hy, move, move, ih]
  exact funext fun i => by simpa using h i.val

/-- No orbit of a flag of dimension at least two is fixed by the rotation for
a prime `p`. -/
public theorem rotation_ne (n : ℕ) (q : A.Orbits (n + 2)) : A.rotation (n + 2) q ≠ q := by
  induction q using Quotient.inductionOn with
  | _ t =>
    intro h
    obtain ⟨g, hg⟩ : ∃ g : G, g • t = A.shiftCell 1 (n + 2) t := Quotient.exact h
    have he : t.val.map (A.move g) = t.val.map (shift 1) := congrArg Subtype.val hg
    have hn := t.property.1
    have hp := t.property.2
    match hl : t.val with
    | [] | [_] | [_, _] => simp [hl] at hn
    | x :: y :: z :: l =>
      rw [hl] at he hp
      have hf := List.map_inj_left.mp he
      have hx := hf x (by simp)
      have hy := hf y (by simp)
      have hz := hf z (by simp)
      obtain ⟨⟨h₁, h₂⟩, hd⟩ := (and_congr_left' List.pairwise_cons).mp hp
      have e := step_triangle A.basis (h₁ y (by simp) 0)
        ((List.pairwise_cons.mp h₂).1 z (by simp) 0) (h₁ z (by simp) 0)
      rcases e with e | e
      · exact (List.nodup_cons.mp hd).1 (by simp [A.same_zero hx hy e])
      · exact (List.nodup_cons.mp hd.of_cons).1 (by simp [A.same_zero hy hz e])

end Twist

end FreeGroup.FixedInertia
