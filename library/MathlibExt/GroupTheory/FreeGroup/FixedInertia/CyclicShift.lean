/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Ring.GeomSum

/-!
# Boundary descent for prime-order permutations

For permutations of prime order acting freely on the basis of chains over the
corresponding prime field, the norm and generator difference give an exact
two-periodic sequence. Alternating these operators while lifting cycles through
a bounded complex detects boundaries supported on fixed one-dimensional cells.
-/

noncomputable section

namespace FreeGroup.FixedInertia

variable {p : ℕ} [Fact p.Prime] {X Y : Type}

private theorem select_orbits (τ : Equiv.Perm X) (hp : τ ^ p = 1) (hf : ∀ x, τ x ≠ x) :
    ∃ R : X → Prop, ∀ x : X, ∃! i, i ∈ Finset.range p ∧ R ((τ ^ i) x) := by
  let O (x : X) := Set.range (fun i : ℕ => (τ ^ i) x)
  have hn (x : X) : (O x).Nonempty := ⟨x, 0, rfl⟩
  have hO (x : X) : O (τ x) = O x := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      exact ⟨i + 1, by dsimp only; rw [pow_succ]; rfl⟩
    · rintro _ ⟨i, rfl⟩
      refine ⟨i + p - 1, ?_⟩
      have := (Fact.out : Nat.Prime p).pos
      dsimp only
      rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (by omega), pow_add, hp, mul_one]
  have hc (x : X) (i : ℕ) : O ((τ ^ i) x) = O x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hO, ih]
  let r (x : X) := (hn x).some
  have hr (x : X) (i : ℕ) : r ((τ ^ i) x) = r x := by
    unfold r
    congr 1
    exact hc x i
  refine ⟨fun x => x = r x, fun x => ?_⟩
  have hper : Function.IsPeriodicPt τ p x := by
    change (⇑τ)^[p] x = x
    rw [← Equiv.Perm.coe_pow, hp]
    rfl
  have hm := Function.minimalPeriod_eq_prime hper (hf x)
  obtain ⟨i, hi⟩ : r x ∈ O x := (hn x).some_mem
  have hi' : (τ ^ (i % p)) x = r x := by
    rw [Equiv.Perm.coe_pow, ← hm, Function.iterate_mod_minimalPeriod_eq,
      ← Equiv.Perm.coe_pow]
    exact hi
  have hlt := Nat.mod_lt i (Fact.out : Nat.Prime p).pos
  refine ⟨i % p, ⟨Finset.mem_range.mpr hlt, hi'.trans (hr _ _).symm⟩, ?_⟩
  rintro j ⟨hj, hj'⟩
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := τ) (x := x)
  rw [hm] at hinj
  apply hinj (Finset.mem_range.mp hj) hlt
  dsimp only
  rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, hi']
  exact hj'.trans (hr _ _)

private def shift (p : ℕ) (τ : Equiv.Perm X) : Module.End (ZMod p) (X →₀ ZMod p) :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) τ

omit [Fact p.Prime] in
private theorem shift_pow (τ : Equiv.Perm X) (n : ℕ) (x : X →₀ ZMod p) :
    (shift p τ ^ n) x = Finsupp.mapDomain (τ ^ n) x := by
  induction n with
  | zero => exact Finsupp.mapDomain_id.symm
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
    exact Finsupp.mapDomain_comp.symm

private theorem orbit_projection (τ : Equiv.Perm X) (hp : τ ^ p = 1) (hf : ∀ x, τ x ≠ x) :
    ∃ S : Module.End (ZMod p) (X →₀ ZMod p), ∀ x,
      ∑ i ∈ Finset.range p, (shift p τ ^ (p - 1 - i)) (S ((shift p τ ^ i) x)) =
        (shift p τ ^ (p - 1)) x := by
  classical
  obtain ⟨R, hR⟩ := select_orbits τ hp hf
  let S := Finsupp.linearCombination (ZMod p)
    (fun x => if R x then Finsupp.single x (1 : ZMod p) else 0)
  refine ⟨S, fun x => ?_⟩
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  | single x c =>
    obtain ⟨i, ⟨hi, h⟩, hu⟩ := hR x
    rw [Finset.sum_eq_single_of_mem i hi]
    · have hi' := Finset.mem_range.mp hi
      have he : S ((shift p τ ^ i) (Finsupp.single x c)) =
          (shift p τ ^ i) (Finsupp.single x c) := by
        simp [S, shift_pow, h, Finsupp.smul_single]
      rw [he, ← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel (by omega)]
    · intro j hj hji
      have h' : ¬R ((τ ^ j) x) := fun e => hji (hu _ ⟨hj, e⟩)
      simp [S, shift_pow, h']

private def alternating (p : ℕ) (τ : Equiv.Perm X) (b : Bool) :
    Module.End (ZMod p) (X →₀ ZMod p) :=
  if b then ∑ i ∈ Finset.range p, shift p τ ^ i else shift p τ - 1

private theorem alternating_exact (τ : Equiv.Perm X) (hp : τ ^ p = 1)
    (hf : ∀ x, τ x ≠ x) (b : Bool) (x : X →₀ ZMod p) (hx : alternating p τ b x = 0) :
    ∃ y, alternating p τ (!b) y = x := by
  obtain ⟨S, hS⟩ := orbit_projection τ hp hf
  have ht := hS x
  cases b with
  | false =>
    have h : shift p τ x = x := sub_eq_zero.mp hx
    have he (i : ℕ) : (shift p τ ^ i) x = x := by
      rw [pow_apply_eq_iterate]
      exact Function.IsFixedPt.iterate h i
    simp only [he] at ht
    refine ⟨S x, ?_⟩
    simp only [alternating, Bool.not_false, ite_true, LinearMap.sum_apply]
    rw [← Finset.sum_range_reflect (fun i => (shift p τ ^ i) (S x))]
    exact ht
  | true =>
    let D := shift p τ - 1
    have hr (n : ℕ) (z : X →₀ ZMod p) : (shift p τ ^ n) z - z ∈ LinearMap.range D := by
      refine ⟨(∑ i ∈ Finset.range n, shift p τ ^ i) z, ?_⟩
      rw [← mul_apply_eq_comp]
      exact DFunLike.congr_fun (mul_geom_sum (shift p τ) n) z
    have hs := Submodule.sum_mem (LinearMap.range D)
      (t := Finset.range p) (fun i _ => hr (p - 1 - i) (S ((shift p τ ^ i) x)))
    simp only [alternating, ite_true, LinearMap.sum_apply] at hx
    rw [Finset.sum_sub_distrib, ht, ← map_sum, hx, map_zero, sub_zero] at hs
    have h := (LinearMap.range D).sub_mem hs (hr (p - 1) x)
    rw [sub_sub_cancel] at h
    exact h

omit [Fact p.Prime] in
private theorem alternating_zero (τ : Equiv.Perm X) (hp : τ ^ p = 1) (b : Bool)
    (x : X →₀ ZMod p) : alternating p τ (!b) (alternating p τ b x) = 0 := by
  have he : (shift p τ ^ p - 1) x = 0 := by
    rw [LinearMap.sub_apply, shift_pow, hp]
    exact sub_eq_zero.mpr Finsupp.mapDomain_id
  rw [← mul_apply_eq_comp]
  cases b
  · exact (DFunLike.congr_fun (geom_sum_mul (shift p τ) p) x).trans he
  · exact (DFunLike.congr_fun (mul_geom_sum (shift p τ) p) x).trans he

omit [Fact p.Prime] in
private theorem alternating_map (τ : Equiv.Perm X) (σ : Equiv.Perm Y)
    (d : (X →₀ ZMod p) →ₗ[ZMod p] (Y →₀ ZMod p))
    (hc : ∀ x, d (Finsupp.mapDomain τ x) = Finsupp.mapDomain σ (d x))
    (b : Bool) (x : X →₀ ZMod p) :
    d (alternating p τ b x) = alternating p σ b (d x) := by
  have he (i : ℕ) : d ((shift p τ ^ i) x) = (shift p σ ^ i) (d x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
      exact hc _
  cases b
  · change d (shift p τ x - x) = shift p σ (d x) - d x
    rw [_root_.map_sub, show d (shift p τ x) = shift p σ (d x) from hc x]
  · simp only [alternating, ite_true, LinearMap.sum_apply, map_sum, he]

/-- In a complex of permutation modules over the prime field, assume the permutations
have order dividing `p` and commute with the boundary. Assume exactness in degrees at
least two, a finite upper bound on degrees, and no fixed basis elements in degrees at
least two. A one-boundary supported on fixed basis elements is zero. Here `d n` has
source degree `n + 1`. -/
public theorem cyclic_descent {p : ℕ} [Fact p.Prime] (C : ℕ → Type)
    (d : ∀ n, (C (n + 1) →₀ ZMod p) →ₗ[ZMod p] (C n →₀ ZMod p))
    (τ : ∀ n, Equiv.Perm (C n)) (hp : ∀ n, τ n ^ p = 1)
    (hc : ∀ n x, d n (Finsupp.mapDomain (τ (n + 1)) x) = Finsupp.mapDomain (τ n) (d n x))
    (hd : ∀ n x, d n (d (n + 1) x) = 0)
    (he : ∀ n x, d (n + 1) x = 0 → ∃ y, d (n + 2) y = x)
    (hl : ∃ L : ℕ, ∀ n ≥ L, IsEmpty (C n))
    (hf : ∀ n (i : C (n + 2)), τ (n + 2) i ≠ i)
    (x : C 2 →₀ ZMod p) (hx : ∀ i, τ 1 i ≠ i → d 1 x i = 0) : d 1 x = 0 := by
  obtain ⟨L, hL⟩ := hl
  have descend (k n : ℕ) (hk : L ≤ n + 2 + k) (b : Bool) (y : C (n + 2) →₀ ZMod p)
      (hy : alternating p (τ (n + 1)) b (d (n + 1) y) = 0) :
      ∃ w, alternating p (τ (n + 1)) (!b) (d (n + 1) w) = d (n + 1) y := by
    induction k generalizing n b with
    | zero =>
      let := hL (n + 2) hk
      rw [show y = 0 from Subsingleton.elim _ _]
      exact ⟨0, by simp⟩
    | succ k ih =>
      rw [← alternating_map _ _ _ (hc _) b y] at hy
      obtain ⟨u, hu⟩ := he n _ hy
      obtain ⟨z, hz⟩ := ih (n + 1) (by omega) (!b) u
        (by rw [hu]; exact alternating_zero _ (hp _) _ _)
      rw [Bool.not_not, hu] at hz
      obtain ⟨w, hw⟩ := alternating_exact _ (hp _) (hf n) b (y - d (n + 2) z)
        (by rw [_root_.map_sub, hz, sub_self])
      refine ⟨w, ?_⟩
      rw [← alternating_map _ _ _ (hc _), hw, _root_.map_sub, hd, sub_zero]
  have ha : alternating p (τ 1) false (d 1 x) = 0 := by
    apply sub_eq_zero.mpr
    ext i
    change Finsupp.mapDomain (τ 1) (d 1 x) i = d 1 x i
    obtain ⟨j, rfl⟩ := (τ 1).surjective i
    rw [Finsupp.mapDomain_apply_of_injective (τ 1).injective]
    by_cases hj : τ 1 j = j
    · rw [hj]
    · rw [hx j hj, hx (τ 1 j) (fun h => hj ((τ 1).injective h))]
  obtain ⟨w, hw⟩ := descend L 0 (by omega) false x ha
  ext i
  by_cases hi : τ 1 i = i
  · change d 1 x i = 0
    rw [← hw]
    have hei (j : ℕ) : (shift p (τ 1) ^ j) (d 1 w) i = d 1 w i := by
      have hij : (τ 1 ^ j) i = i := by
        rw [Equiv.Perm.coe_pow]
        exact Function.IsFixedPt.iterate hi j
      rw [shift_pow]
      simpa only [hij] using Finsupp.mapDomain_apply_of_injective (τ 1 ^ j).injective (d 1 w) i
    simp [alternating, LinearMap.sum_apply, Finsupp.finsetSum_apply, hei, nsmul_eq_mul]
  · exact hx i hi

end FreeGroup.FixedInertia
