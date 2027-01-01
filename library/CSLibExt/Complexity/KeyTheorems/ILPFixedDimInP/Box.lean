/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: a box containing a solution
-/
module

public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInPDefs
public import CSLibExt.Complexity.IntegralWitness
import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.IntArith
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Integer linear programming in fixed dimension: a box containing a solution

A feasible instance in dimension `N` has an integer solution whose coordinates have magnitude
below `2 ^ boxW N i` (`exists_small_solution`), where `boxW N i` is the width of the small-witness
bound `Cslib.Complexity.IntegralWitness.width` for the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.IntegralWitness (System Feasible Bounded width short_certificate check_iff)

/-- **Bit width of the solution box.** For a natural number $N$ and an instance with $m$ rows whose
canonical encoding has $L$ bits, the natural number $m (N + m + 3 + L (N + 2))$. -/
def boxW (N : ℕ) (i : Inst) : ℕ := width i.1.length N (bitEncode i).length

-- The instance read as a rational system in `N` unknowns.
private def toSystem (N : ℕ) (i : Inst) : System i.1.length N := fun r v =>
  match v with
  | none => (rhs i r : ℚ)
  | some j => (ent i r j : ℚ)

-- A magnitude is at most two to the length of the encoding of its pair.
private theorem mag_le_two_pow (p : ℕ × Bool) {L : ℕ} (h : (bitEncode p).length ≤ L) :
    p.1 ≤ 2 ^ L := by
  rw [length_bitEncode_prod, MetaMathlibExt.BinaryNatEncoding.length_bitEncode] at h
  exact (Nat.lt_size_self p.1).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

-- An entry read from a list with a default is an element of the list or the default.
private theorem getD_mem_or {α : Type} (l : List α) (k : ℕ) (d : α) :
    l.getD k d ∈ l ∨ l.getD k d = d := by
  by_cases h : k < l.length
  · exact Or.inl (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ (by omega))

private theorem natAbs_ent_le (i : Inst) (r j : ℕ) :
    (ent i r j).natAbs ≤ 2 ^ (bitEncode i).length := by
  rw [ent, natAbs_decodeIntILP]
  rcases getD_mem_or i.1 r [] with hr | hr
  · rcases getD_mem_or (i.1.getD r []) j (0, true) with hj | hj
    · have h1 := length_bitEncode_le_of_mem hj
      have h2 := length_bitEncode_le_of_mem hr
      refine mag_le_two_pow _ ?_
      rw [length_bitEncode_prod i]
      omega
    · rw [hj]
      exact Nat.zero_le _
  · rw [hr]
    simp

private theorem natAbs_rhs_le (i : Inst) (r : ℕ) : (rhs i r).natAbs ≤ 2 ^ (bitEncode i).length := by
  rw [rhs, natAbs_decodeIntILP]
  rcases getD_mem_or i.2 r (0, true) with hr | hr
  · have h1 := length_bitEncode_le_of_mem hr
    refine mag_le_two_pow _ ?_
    rw [length_bitEncode_prod i]
    omega
  · rw [hr]
    exact Nat.zero_le _

private theorem bounded_toSystem (N : ℕ) (i : Inst) :
    Bounded (toSystem N i) (bitEncode i).length := by
  have key : ∀ z : ℤ, z.natAbs ≤ 2 ^ (bitEncode i).length →
      |(z : ℚ).num| ≤ (2 : ℤ) ^ (bitEncode i).length ∧ (z : ℚ).den ≤ 2 ^ (bitEncode i).length := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [Rat.num_intCast, Int.abs_eq_natAbs]
      exact_mod_cast hz
    · rw [Rat.den_intCast]
      exact Nat.one_le_two_pow
  intro r v
  cases v with
  | none => exact key _ (natAbs_rhs_le i r)
  | some j => exact key _ (natAbs_ent_le i r j)

-- The constraint sums of `Sat` and of the rational system agree.
private theorem sum_toSystem (N : ℕ) (i : Inst) (r : Fin i.1.length) (z : Fin N → ℤ) :
    (Finset.univ.sum fun j : Fin N => toSystem N i r (some j) * (z j : ℚ)) =
      (((Finset.range N).sum fun j => ent i r j * (List.ofFn z).getD j 0 : ℤ) : ℚ) := by
  rw [Int.cast_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp [toSystem]

/-- **A feasible instance has a solution in a box of polynomial bit width.** For a natural number
$N$ and an instance with $m$ rows whose canonical encoding has $L$ bits, if some integer vector of
length $N$ satisfies every constraint of the instance, then so does one whose coordinates have
absolute value below $2^w$ with $w = m (N + m + 3 + L (N + 2))$. -/
theorem exists_small_solution {N : ℕ} {i : Inst} (h : Feas N i) :
    ∃ x : List ℤ, x.length = N ∧ Sat N i x ∧ ∀ z ∈ x, z.natAbs < 2 ^ boxW N i := by
  obtain ⟨x, hx, hsat⟩ := h
  have hfeas : Feasible (toSystem N i) := by
    refine ⟨fun j => x.getD j 0, fun r => ?_⟩
    have e : List.ofFn (fun j : Fin N => x.getD j 0) = x :=
      List.ext_getElem (by simp [hx]) fun k h1 h2 => by
        simp [List.getElem?_eq_getElem h2]
    have := sum_toSystem N i r (fun j => x.getD j 0)
    rw [e] at this
    rw [this]
    simp only [toSystem]
    exact_mod_cast hsat r r.isLt
  obtain ⟨z, hz, hcheck⟩ := (short_certificate _ (bounded_toSystem N i)).mp hfeas
  have hz' := (check_iff _ z).mp hcheck
  refine ⟨List.ofFn z, by simp, fun r hr => ?_, fun w hw => ?_⟩
  · have := hz' ⟨r, hr⟩
    rw [sum_toSystem] at this
    simp only [toSystem] at this
    exact_mod_cast this
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    exact hz j

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
