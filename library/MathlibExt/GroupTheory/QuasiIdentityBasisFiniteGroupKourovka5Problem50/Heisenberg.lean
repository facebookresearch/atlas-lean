/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Ambient
import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Diagrams
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A finite obstruction for the ternary Heisenberg group

The central product of two copies of the group contains two mutually commuting pairs with the
same nontrivial commutator. In one copy the determinant identity in dimension two forces such a
commutator to be trivial. Thus the central product does not satisfy the theory of one copy.
-/

namespace MathlibExt.GroupTheory.GroupQuasiIdentityBasis

open MathlibExt.GroupTheory.QuasivarietyMaximalSubquasivarietiesKourovka14Problem25Wanted
open scoped commutatorElement

/-- **Finite Heisenberg group.** Its points are triples $(x,y,z)$ of two $n$-component vectors
and a scalar over the field of three elements. Multiplication adds the respective components
and adds $x\cdot y'$ to the central component. -/
public structure Heis (n : ℕ) where
  /-- **First vector.** The $n$-component vector $x$ in the triple $(x,y,z)$. -/
  x : Fin n → ZMod 3
  /-- **Second vector.** The $n$-component vector $y$ in the triple $(x,y,z)$. -/
  y : Fin n → ZMod 3
  /-- **Central coordinate.** The scalar $z$ in the triple $(x,y,z)$. -/
  z : ZMod 3

namespace Heis

variable {n : ℕ}

@[ext] private theorem ext {a b : Heis n} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) :
    a = b := by
  cases a
  cases b
  congr

private def dot (x y : Fin n → ZMod 3) := ∑ i, x i * y i

private def mul (a b : Heis n) : Heis n := ⟨a.x + b.x, a.y + b.y, a.z + b.z + dot a.x b.y⟩

private def inv (a : Heis n) : Heis n := ⟨-a.x, -a.y, -a.z + dot a.x a.y⟩

public instance instGroup : Group (Heis n) where
  one := ⟨0, 0, 0⟩
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + ∑ i, a.x i * b.y i⟩
  inv a := ⟨-a.x, -a.y, -a.z + ∑ i, a.x i * a.y i⟩
  mul_assoc a b c := by
    change mul (mul a b) c = mul a (mul b c)
    ext <;> simp [mul, dot, add_assoc, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  one_mul a := by
    change mul ⟨0, 0, 0⟩ a = a
    ext <;> simp [mul, dot]
  mul_one a := by
    change mul a ⟨0, 0, 0⟩ = a
    ext <;> simp [mul, dot]
  inv_mul_cancel a := by
    change mul (inv a) a = ⟨0, 0, 0⟩
    ext <;> simp [mul, inv, dot]

/-- **Finiteness.** The ternary Heisenberg group on $n$ pairs of coordinates is finite. -/
public instance instFinite : Finite (Heis n) :=
  Finite.of_injective (fun a : Heis n => (a.x, a.y, a.z)) fun _ _ h =>
    Heis.ext (congrArg Prod.fst h) (congrArg (fun t => t.2.1) h) (congrArg (fun t => t.2.2) h)

private abbrev central (z : ZMod 3) : Heis n := ⟨0, 0, z⟩

private theorem one_def : (1 : Heis n) = ⟨0, 0, 0⟩ := rfl

private theorem comm_eq (a b : Heis n) : ⁅a, b⁆ = central (dot a.x b.y - dot b.x a.y) := by
  rw [commutatorElement_def, mul_assoc, ← mul_inv_rev, mul_inv_eq_iff_eq_mul]
  change mul a b = mul (central (dot a.x b.y - dot b.x a.y)) (mul b a)
  ext <;> simp [mul, dot, add_comm]

/-- **Exponent and central commutators.** Every ternary Heisenberg group has exponent dividing
three and class at most two. -/
public theorem models_ambient (n : ℕ) : Models (↑ambientLaws) (Heis n) := by
  apply models_ambient_iff.2
  have triple (t : ZMod 3) : t + t + t = 0 := by
    have h : (3 : ZMod 3) = 0 := by decide
    linear_combination t * h
  constructor
  · intro a
    rw [pow_succ, pow_two, one_def]
    change mul (mul a a) a = ⟨0, 0, 0⟩
    ext <;> simp [mul, dot, add_mul, Finset.sum_add_distrib, triple]
    linear_combination triple a.z + triple (∑ i, a.x i * a.y i)
  · intro a b c
    rw [comm_eq]
    let t := central (n := n) (dot a.x b.y - dot b.x a.y)
    change mul t c = mul c t
    ext <;> simp [t, mul, dot, add_comm]

private def row (i : Fin n) : Heis n := ⟨Pi.single i 1, 0, 0⟩

private def col (i : Fin n) : Heis n := ⟨0, Pi.single i 1, 0⟩

private lemma rank_one_rule (a b c d : Heis 1) (hac : Commute a c) (had : Commute a d)
    (he : ⁅a, b⁆ = ⁅c, d⁆) : Commute a b := by
  let det (u v : Heis 1) := u.x 0 * v.y 0 - v.x 0 * u.y 0
  have val (u v : Heis 1) : ⁅u, v⁆ = central (det u v) := by simp [comm_eq, dot, det]
  have eqz (u v : Heis 1) : Commute u v ↔ det u v = 0 := by
    rw [← commutatorElement_eq_one_iff_commute, val, one_def]
    exact ⟨fun h => congrArg z h, fun h => congrArg central h⟩
  have h := congrArg z he
  simp only [val] at h
  have key : det a b * det c d - det a c * det b d + det a d * det b c = 0 := by
    unfold det
    ring
  simp only [← h, (eqz ..).1 hac, (eqz ..).1 had, zero_mul, sub_zero, add_zero] at key
  exact (eqz ..).2 (mul_self_eq_zero.mp key)

/-- **A central product outside the quasivariety.** The ternary Heisenberg group on two pairs
of vector coordinates violates a quasi-identity of the one-pair group. -/
public theorem two_not_model_one : ¬ Models (quasiTheory (Heis 1)) (Heis 2) := by
  intro hm
  have hrow (i : Fin 2) : ⁅row i, col i⁆ = central 1 := by
    fin_cases i <;> simp [comm_eq, row, col, dot, Pi.single_apply]
  have hne : (central 1 : Heis 2) ≠ 1 := fun h => one_ne_zero (congrArg z h)
  obtain ⟨f, hf⟩ := models_quasiTheory_iff_separated.1 hm _ hne
  have maps (a b : Heis 2) (h : Commute a b) : Commute (f a) (f b) := h.map f
  have cross : Commute (row (0 : Fin 2)) (col 1) := by
    rw [← commutatorElement_eq_one_iff_commute, comm_eq, one_def]
    simp [row, col, dot, central, Pi.single_apply]
  have sameRow : Commute (row (0 : Fin 2)) (row 1) := by
    rw [← commutatorElement_eq_one_iff_commute, comm_eq, one_def]
    simp [row, dot, central]
  have hc := rank_one_rule (f (row 0)) (f (col 0)) (f (row 1)) (f (col 1))
    (maps _ _ sameRow) (maps _ _ cross)
    (by rw [← map_commutatorElement, ← map_commutatorElement, hrow, hrow])
  exact hf (by rw [← hrow 0, map_commutatorElement, commutatorElement_eq_one_iff_commute]; exact hc)

end Heis

end MathlibExt.GroupTheory.GroupQuasiIdentityBasis
