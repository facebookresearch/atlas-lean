/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Ring

/-!
# Nilpotent groups with isomorphic automorphism groups (Kourovka Notebook Problem 4.49)

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.49 (V. N.
Remeslennikov). UnsolvedMath record UM-00700256 (`KOU-4.49`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Give integer triples the Heisenberg product with alternating term `m * (x * y' - y * x')`.
For `m = 2` every commutator is a fourth power; for `m = 1` the commutator of the first two
basis vectors is the square of the third, but not a fourth power. Nevertheless, the two group
laws have the same automorphisms: a power of a product in one law is a word in the other law,
and taking that power is injective.
-/

namespace MathlibExt.GroupTheory.NilpotentAutomorphismGroupIsomorphismKourovka4Problem49Wanted

/-- Kourovka 4.49 (V. N. Remeslennikov): finitely generated torsion-free nilpotent groups `G`, `H`
with isomorphic automorphism groups are isomorphic. -/
@[expose] public def isomorphicAutomorphismGroupsImplyIsomorphic : Prop :=
  ∀ (G H : Type) [Group G] [Group H], Group.FG G → Group.FG H → Group.IsNilpotent G →
    Group.IsNilpotent H → (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) →
    (∀ h : H, h ≠ 1 → ¬ IsOfFinOrder h) → Nonempty (MulAut G ≃* MulAut H) →
    Nonempty (G ≃* H)

private structure SymHeis (m : ℕ) where
  x : ℤ
  y : ℤ
  z : ℤ

private theorem coords_ext {m : ℕ} {g h : SymHeis m}
    (hx : g.x = h.x) (hy : g.y = h.y) (hz : g.z = h.z) : g = h := by
  cases g; cases h; simp_all

private def prodCoords {m : ℕ} (g h : SymHeis m) : SymHeis m :=
  ⟨g.x + h.x, g.y + h.y, g.z + h.z + m * (g.x * h.y - g.y * h.x)⟩

private def negCoords {m : ℕ} (g : SymHeis m) : SymHeis m := ⟨-g.x, -g.y, -g.z⟩

private instance {m : ℕ} : Group (SymHeis m) where
  mul := prodCoords
  one := ⟨0, 0, 0⟩
  inv := negCoords
  mul_assoc g h k := by
    change prodCoords (prodCoords g h) k = prodCoords g (prodCoords h k)
    apply coords_ext <;> dsimp [prodCoords] <;> ring
  one_mul g := by
    change prodCoords ⟨0, 0, 0⟩ g = g
    apply coords_ext <;> dsimp [prodCoords] <;> ring
  mul_one g := by
    change prodCoords g ⟨0, 0, 0⟩ = g
    apply coords_ext <;> dsimp [prodCoords] <;> ring
  inv_mul_cancel g := by
    change prodCoords (negCoords g) g = ⟨0, 0, 0⟩
    apply coords_ext <;> dsimp [prodCoords, negCoords] <;> ring

private theorem mul_coords {m : ℕ} (g h : SymHeis m) : g * h = prodCoords g h := rfl

private theorem inv_coords {m : ℕ} (g : SymHeis m) : g⁻¹ = negCoords g := rfl

private def scale {m : ℕ} (k : ℤ) (g : SymHeis m) : SymHeis m := ⟨k * g.x, k * g.y, k * g.z⟩

private theorem nat_power {m : ℕ} (g : SymHeis m) (k : ℕ) : g ^ k = scale k g := by
  induction k with
  | zero =>
    rw [pow_zero]
    change (⟨0, 0, 0⟩ : SymHeis m) = _
    simp [scale]
  | succ k ih =>
    rw [pow_succ, ih, mul_coords]
    apply coords_ext <;> simp only [prodCoords, scale, Nat.cast_succ] <;> ring

private theorem int_power {m : ℕ} (g : SymHeis m) (k : ℤ) : g ^ k = scale k g := by
  cases k with
  | ofNat k => exact (zpow_natCast g k).trans (nat_power g k)
  | negSucc k =>
    change g ^ (-((k + 1 : ℕ) : ℤ)) = scale (-((k + 1 : ℕ) : ℤ)) g
    rw [zpow_neg, zpow_natCast, nat_power, inv_coords]
    apply coords_ext <;> dsimp [scale, negCoords] <;> ring

private theorem power_injective {m : ℕ} {k : ℤ} (hk : k ≠ 0) :
    Function.Injective (fun g : SymHeis m => g ^ k) := by
  intro g h e
  change g ^ k = h ^ k at e
  rw [int_power, int_power] at e
  exact coords_ext (mul_left_cancel₀ hk (congrArg SymHeis.x e))
    (mul_left_cancel₀ hk (congrArg SymHeis.y e)) (mul_left_cancel₀ hk (congrArg SymHeis.z e))

private theorem torsion_free {m : ℕ} (g : SymHeis m) (hg : g ≠ 1) : ¬ IsOfFinOrder g := by
  intro h
  obtain ⟨k, hk, he⟩ := h.exists_pow_eq_one
  apply hg
  apply power_injective (k := (k : ℤ)) (by exact_mod_cast hk.ne')
  simpa only [zpow_natCast, one_pow] using he

private def basisX (m : ℕ) : SymHeis m := ⟨1, 0, 0⟩
private def basisY (m : ℕ) : SymHeis m := ⟨0, 1, 0⟩
private def central (m : ℕ) (z : ℤ) : SymHeis m := ⟨0, 0, z⟩

private theorem finitely_generated (m : ℕ) : Group.FG (SymHeis m) := by
  let S : Set (SymHeis m) := {basisX m, basisY m, central m 1}
  let K := Subgroup.closure S
  refine Group.fg_iff.mpr ⟨S, top_unique (fun g _ => ?_), by simp [S]⟩
  have hx : basisX m ∈ K := Subgroup.subset_closure (by simp [S])
  have hy : basisY m ∈ K := Subgroup.subset_closure (by simp [S])
  have hz : central m 1 ∈ K := Subgroup.subset_closure (by simp [S])
  have decompose : basisX m ^ g.x * basisY m ^ g.y * central m 1 ^ (g.z - m * g.x * g.y) = g := by
    simp only [int_power, mul_coords]
    apply coords_ext <;> dsimp [prodCoords, scale, basisX, basisY, central] <;> ring
  exact decompose ▸ K.mul_mem (K.mul_mem (K.zpow_mem hx g.x) (K.zpow_mem hy g.y)) (K.zpow_mem hz _)

open scoped commutatorElement

private theorem comm_coords {m : ℕ} (g h : SymHeis m) :
    ⁅g, h⁆ = central m (2 * m * (g.x * h.y - g.y * h.x)) := by
  simp only [commutatorElement_def, mul_coords, inv_coords]
  apply coords_ext <;> dsimp [prodCoords, negCoords, central] <;> ring

private theorem nilpotent (m : ℕ) : Group.IsNilpotent (SymHeis m) := by
  refine ⟨2, top_unique fun g _ => Subgroup.mem_upperCentralSeries_succ_iff.mpr fun h => ?_⟩
  rw [Subgroup.upperCentralSeries_one, comm_coords]
  apply Subgroup.mem_center_iff.mpr
  intro k
  apply coords_ext <;> simp only [mul_coords, prodCoords, central] <;> ring

-- Fourth powers distinguish the groups without a computation of their derived subgroups.
private theorem not_isomorphic : ¬ Nonempty (SymHeis 1 ≃* SymHeis 2) := by
  rintro ⟨e⟩
  let a := e (basisX 1)
  let b := e (basisY 1)
  let t := central 2 (a.x * b.y - a.y * b.x)
  have first : ⁅basisX 1, basisY 1⁆ = central 1 2 := by
    rw [comm_coords]; rfl
  have fourth : t ^ (4 : ℤ) = ⁅a, b⁆ := by
    rw [int_power, comm_coords]
    apply coords_ext <;> dsimp [scale, central, t]
  obtain ⟨r, hr⟩ := e.surjective t
  have eq : r ^ (4 : ℤ) = central 1 2 := by
    apply e.injective
    rw [map_zpow, hr, fourth, ← first, map_commutatorElement]
  have hz := congrArg SymHeis.z eq
  rw [int_power] at hz
  change 4 * r.z = 2 at hz
  omega

private def retag {m : ℕ} (n : ℕ) (g : SymHeis m) : SymHeis n := ⟨g.x, g.y, g.z⟩

private theorem retag_back {m : ℕ} (n : ℕ) (g : SymHeis m) : retag m (retag n g) = g := rfl

-- Multiplying in law n, then taking a (2m)-th power, is expressible in law m alone.
-- The products in the two orders have identical horizontal coordinates and opposite twists.
private theorem product_word {m n : ℕ} (g h : SymHeis n) :
    retag m (g * h) ^ (2 * (m : ℤ)) =
      (retag m g * retag m h) ^ ((m : ℤ) + n) * (retag m h * retag m g) ^ ((m : ℤ) - n) := by
  simp only [int_power, mul_coords]
  apply coords_ext <;> dsimp [prodCoords, scale, retag] <;> ring

private theorem transport_mul {m n : ℕ} (hm : m ≠ 0) (f : MulAut (SymHeis m)) (g h : SymHeis n) :
    f (retag m (g * h)) = retag m (retag n (f (retag m g)) * retag n (f (retag m h))) := by
  apply power_injective (k := 2 * (m : ℤ)) (mul_ne_zero (by decide) (by exact_mod_cast hm))
  change f (retag m (g * h)) ^ (2 * (m : ℤ)) =
    retag m (retag n (f (retag m g)) * retag n (f (retag m h))) ^ (2 * (m : ℤ))
  rw [← map_zpow, product_word, product_word]
  simp only [map_mul, map_zpow, retag_back]

private def transport {m : ℕ} (n : ℕ) (hm : m ≠ 0) (f : MulAut (SymHeis m)) :
    MulAut (SymHeis n) where
  toFun g := retag n (f (retag m g))
  invFun g := retag n (f.symm (retag m g))
  left_inv g := by change retag n (f.symm (f (retag m g))) = g; rw [f.symm_apply_apply]; rfl
  right_inv g := by change retag n (f (f.symm (retag m g))) = g; rw [f.apply_symm_apply]; rfl
  map_mul' g h := congrArg (retag n) (transport_mul hm f g h)

private def aut_equiv : MulAut (SymHeis 1) ≃* MulAut (SymHeis 2) where
  toFun := transport 2 (by decide)
  invFun := transport 1 (by decide)
  left_inv _ := MulEquiv.ext fun _ => rfl
  right_inv _ := MulEquiv.ext fun _ => rfl
  map_mul' _ _ := MulEquiv.ext fun _ => rfl

/--
Resolved false: Noskov and Roman'kov construct non-isomorphic finitely generated torsion-free
nilpotent groups with isomorphic automorphism groups; the Kourovka Archive answers 4.49 "No".
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.49 (V. N.
Remeslennikov); resolution: G. A. Noskov and V. A. Roman'kov, On nilpotent groups with close groups
of automorphisms, Algebra and Logic 13 (1974), 306-311, Kourovka Archive of Solved Problems, Problem
4.49: No, https://doi.org/10.1007/BF01463202.
-/
public theorem isomorphicAutomorphismGroupsImplyIsomorphic_refuted :
    ¬ isomorphicAutomorphismGroupsImplyIsomorphic := by
  intro h
  exact not_isomorphic (h _ _ (finitely_generated 1) (finitely_generated 2) (nilpotent 1)
    (nilpotent 2) torsion_free torsion_free ⟨aut_equiv⟩)

end MathlibExt.GroupTheory.NilpotentAutomorphismGroupIsomorphismKourovka4Problem49Wanted
