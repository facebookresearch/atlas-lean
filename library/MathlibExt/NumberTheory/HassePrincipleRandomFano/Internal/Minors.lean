/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Span

/-!
# Minors and greatest common divisors of integer evaluation vectors
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open Finset

variable {d n : ℕ}

/-- The value lattice of a pair of points. -/
noncomputable def valLat (x y : Fin (n + 1) → ℤ) : AddSubgroup (ℤ × ℤ) :=
  (show Vec d n →+ ℤ × ℤ from
    { toFun := fun g => (ev d n g x, ev d n g y)
      map_zero' := by simp [ev]
      map_add' := fun g g' => by simp [ev, add_mul, Finset.sum_add_distrib] }).range

/-- A pair is in the value lattice exactly when some integer coefficient vector realises it. -/
lemma mem_valLat {x y : Fin (n + 1) → ℤ} {s t : ℤ} :
    (s, t) ∈ valLat (d := d) x y ↔ ∃ g : Vec d n, ev d n g x = s ∧ ev d n g y = t := by
  unfold valLat
  rw [AddMonoidHom.mem_range]
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq]

/-- The two-by-two minors of the monomial vectors. -/
def vminor (x y : Fin (n + 1) → ℤ) (p : Mon d n × Mon d n) : ℤ :=
  nu x p.1 * nu y p.2 - nu x p.2 * nu y p.1

private lemma vminor_mem (x y : Fin (n + 1) → ℤ) (p : Mon d n × Mon d n) :
    (vminor x y p, 0) ∈ valLat (d := d) x y ∧ (0, vminor x y p) ∈ valLat (d := d) x y := by
  classical
  constructor
  · rw [mem_valLat]
    by_cases hp : p.1 = p.2
    · refine ⟨0, by simp [ev, vminor, hp], by simp [ev]⟩
    refine ⟨fun m => (if m = p.1 then nu y p.2 else 0) - (if m = p.2 then nu y p.1 else 0), ?_, ?_⟩
    · simp only [ev_eq_sum, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, vminor]
      ring
    · simp only [ev_eq_sum, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
  · rw [mem_valLat]
    by_cases hp : p.1 = p.2
    · refine ⟨0, by simp [ev], by simp [ev, vminor, hp]⟩
    refine ⟨fun m => (if m = p.2 then nu x p.1 else 0) - (if m = p.1 then nu x p.2 else 0), ?_, ?_⟩
    · simp only [ev_eq_sum, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · simp only [ev_eq_sum, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, vminor]

/-- A subgroup of `ℤ` containing every value of `f` on a finset contains their gcd. -/
private lemma gcd_mem {ι : Type*} (S : AddSubgroup ℤ) (s : Finset ι) (f : ι → ℤ)
    (h : ∀ i ∈ s, f i ∈ S) : s.gcd f ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.gcd_insert]
    have h1 : f a ∈ S := h a (Finset.mem_insert_self a s)
    have h2 : s.gcd f ∈ S := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [show GCDMonoid.gcd (f a) (s.gcd f) = (Int.gcd (f a) (s.gcd f) : ℤ) by rfl,
      Int.gcd_eq_gcd_ab]
    have e1 : f a * Int.gcdA (f a) (s.gcd f) ∈ S := by
      have := S.zsmul_mem h1 (Int.gcdA (f a) (s.gcd f)); simpa [mul_comm] using this
    have e2 : s.gcd f * Int.gcdB (f a) (s.gcd f) ∈ S := by
      have := S.zsmul_mem h2 (Int.gcdB (f a) (s.gcd f)); simpa [mul_comm] using this
    exact S.add_mem e1 e2

/-- The gcd of the minors of the monomial vectors. -/
noncomputable def vgcd (x y : Fin (n + 1) → ℤ) : ℤ :=
  (Finset.univ : Finset (Mon d n × Mon d n)).gcd (vminor x y)

private lemma vgcd_mem (x y : Fin (n + 1) → ℤ) :
    (vgcd (d := d) x y, 0) ∈ valLat (d := d) x y ∧
      (0, vgcd (d := d) x y) ∈ valLat (d := d) x y := by
  constructor
  · let S : AddSubgroup ℤ := (valLat (d := d) x y).comap (AddMonoidHom.inl ℤ ℤ)
    exact gcd_mem S _ _ fun p _ => (vminor_mem x y p).1
  · let S : AddSubgroup ℤ := (valLat (d := d) x y).comap (AddMonoidHom.inr ℤ ℤ)
    exact gcd_mem S _ _ fun p _ => (vminor_mem x y p).2

/-- Values divisible by `vgcd` are attained. -/
lemma exists_preimage {x y : Fin (n + 1) → ℤ} {s t : ℤ} (hs : vgcd (d := d) x y ∣ s)
    (ht : vgcd (d := d) x y ∣ t) : ∃ g : Vec d n, ev d n g x = s ∧ ev d n g y = t := by
  obtain ⟨a, rfl⟩ := hs
  obtain ⟨b, rfl⟩ := ht
  rw [← mem_valLat]
  have h := (valLat (d := d) x y).add_mem ((valLat (d := d) x y).zsmul_mem (vgcd_mem x y).1 a)
    ((valLat (d := d) x y).zsmul_mem (vgcd_mem x y).2 b)
  convert h using 1
  ext <;> simp [mul_comm]

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
