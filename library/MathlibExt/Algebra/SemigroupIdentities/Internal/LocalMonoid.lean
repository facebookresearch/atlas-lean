/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.RingTheory.Idempotents

/-!
# Local monoids

For an idempotent `e` of a semigroup, the elements `a` with `e a = a = a e` form a monoid with unit
`e`. Let `w` be positive, let all powers `x ^ w` in `S` be idempotent, and let the product of the
local monoids of `S` have a basis of identities in few letters. Then the identities of this product
pass to the local monoids at the powers `c ^ w` in every semigroup that satisfies the identities of
`S` in sufficiently many letters.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

open Subsemigroup (corner mem_corner_iff)

-- The product of the local monoids `e S e` over all idempotents `e` of `S`.
abbrev LocalProd (S : Type) [Semigroup S] : Type := ∀ e : {e : S // e * e = e}, corner e.1

-- A product of semigroups over a nonempty index type satisfies every identity that holds in all
-- factors.
theorem sat_pi {ι : Type} {R : ι → Type} [∀ i, Semigroup (R i)] [Nonempty ι] {u v : List ℕ}
    (h : ∀ i, Sat (R i) u v) : Sat (∀ i, R i) u v := by
  intro x
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have key : ∀ i, WithOne.mapMulHom (Pi.evalMulHom R i) (ev x u) =
      WithOne.mapMulHom (Pi.evalMulHom R i) (ev x v) := by
    intro i
    rw [← ev_mulHom, ← ev_mulHom]
    exact h i _
  revert key
  induction ev x u using WithOne.cases_on with
  | one =>
    induction ev x v using WithOne.cases_on with
    | one => exact fun _ => rfl
    | coe b => exact fun key => absurd (key i₀) (by simp)
  | coe a =>
    induction ev x v using WithOne.cases_on with
    | one => exact fun key => absurd (key i₀) (by simp)
    | coe b =>
      intro key
      congr 1
      funext i
      have := key i
      rw [WithOne.mapMulHom_coe, WithOne.mapMulHom_coe] at this
      exact WithOne.coe_injective this

private theorem ev_sandwich (z : ℕ → S) (w : ℕ) (r : List ℕ) :
    ev z (r.flatMap fun i => List.replicate w 0 ++ (i + 1) :: List.replicate w 0) =
      (r.map fun i => (z 0 : WithOne S) ^ w * z (i + 1) * (z 0 : WithOne S) ^ w).prod := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [List.flatMap_cons, ev_append, ih, List.map_cons, List.prod_cons]
    simp [mul_assoc]

-- For `0 < w` the power `x ^ w` of an element `x` of `S` lies in `S`.
theorem exists_pow_eq (x : S) {w : ℕ} (hw : 0 < w) : ∃ g : S, (x : WithOne S) ^ w = g := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [pow_succ']
  exact exists_coe_mul _ _

-- Let `0 < w` and let all powers `x ^ w` in `S` be idempotent. If `T` satisfies the identities of
-- `S` in `N + 1` letters, then its local monoid at a power `c ^ w` satisfies the identities of
-- `LocalProd S` in `N` letters.
private theorem follows_corner {N w : ℕ} (hw : 0 < w)
    (hid : ∀ x : S, (x : WithOne S) ^ w * (x : WithOne S) ^ w = (x : WithOne S) ^ w)
    (hT : Follows (N + 1) S T) {c g : T} (hg : (c : WithOne T) ^ w = g) :
    Follows N (LocalProd S) (corner g) := by
  intro u v hu hv huv
  have hgg : g * g = g := by
    have h1 := hT (List.replicate w 0 ++ List.replicate w 0) (List.replicate w 0) (by simp)
      (by simp) (fun z => by rw [ev_append, ev_replicate, hid]) fun _ => c
    simp only [ev_append, ev_replicate, hg] at h1
    exact_mod_cast h1
  have hS : Sat S (u.flatMap fun i => List.replicate w 0 ++ (i + 1) :: List.replicate w 0)
      (v.flatMap fun i => List.replicate w 0 ++ (i + 1) :: List.replicate w 0) := by
    intro z
    obtain ⟨e, he⟩ := exists_pow_eq (z 0) hw
    have hee : e * e = e := by
      have := hid (z 0)
      rw [he] at this
      exact_mod_cast this
    let a : ℕ → LocalProd S := fun i f => ⟨f.1 * z (i + 1) * f.1, z (i + 1), rfl⟩
    let φ : LocalProd S →ₙ* S := (MulMemClass.subtype (corner e)).comp
      (Pi.evalMulHom (fun e : {e : S // e * e = e} => corner e.1) ⟨e, hee⟩)
    have h2 := congrArg (WithOne.mapMulHom φ) (huv a)
    rw [ev_sandwich, ev_sandwich, he]
    exact (ev_mulHom φ a u).trans (h2.trans (ev_mulHom φ a v).symm)
  have hl : ∀ r : List ℕ, (∀ i ∈ r, i < N) →
      ∀ i ∈ r.flatMap fun i => List.replicate w 0 ++ (i + 1) :: List.replicate w 0, i < N + 1 := by
    intro r hr i hi
    obtain ⟨j, hj, hij⟩ := List.mem_flatMap.1 hi
    have := hr j hj
    simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hij
    omega
  have hTuv := hT _ _ (hl u hu) (hl v hv) hS
  intro a
  have h1 := hTuv fun i => match i with
    | 0 => c
    | i + 1 => (a i).1
  rw [ev_sandwich, ev_sandwich, hg] at h1
  let ι : corner g →ₙ* T := MulMemClass.subtype (corner g)
  apply WithOne.mapMulHom_injective (f := ι) Subtype.val_injective
  refine (ev_mulHom ι a u).symm.trans (Eq.trans ?_ (ev_mulHom ι a v))
  have h2 : ∀ i, (g : WithOne T) * ((a i).1 : WithOne T) * g = (a i).1 := by
    intro i
    obtain ⟨h3, h4⟩ := (mem_corner_iff hgg).1 (a i).2
    rw [← WithOne.coe_mul, ← WithOne.coe_mul, h3, h4]
  simp only [h2] at h1
  exact h1

-- If `0 < w` and all powers `x ^ w` in a nonempty semigroup are idempotent, then the semigroup
-- contains an idempotent.
theorem nonempty_idempotent [Nonempty S] {w : ℕ} (hw : 0 < w)
    (hid : ∀ x : S, (x : WithOne S) ^ w * (x : WithOne S) ^ w = (x : WithOne S) ^ w) :
    Nonempty {e : S // e * e = e} := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨e, he⟩ := exists_pow_eq s hw
  refine ⟨⟨e, ?_⟩⟩
  have := hid s
  rw [he] at this
  exact_mod_cast this

-- Let `0 < w`, let all powers `x ^ w` in `S` be idempotent, and let `LocalProd S` have a basis of
-- identities in few letters. Then for some `N` every semigroup `T` that satisfies the identities of
-- `S` in the letters `0, …, N - 1` satisfies the identities of `LocalProd S` at all assignments
-- whose values are fixed by multiplication with `g` on both sides, where `g` is an element of `T`
-- that equals `c ^ w` in `WithOne T` for some `c` in `T`.
theorem local_sat {w : ℕ} (hw : 0 < w)
    (hid : ∀ x : S, (x : WithOne S) ^ w * (x : WithOne S) ^ w = (x : WithOne S) ^ w)
    (hL : FewLetterBased (LocalProd S)) :
    ∃ N : ℕ, ∀ (T : Type) [Semigroup T], Follows N S T → ∀ u v, Sat (LocalProd S) u v →
      ∀ (c g : T), (c : WithOne T) ^ w = g → ∀ t : ℕ → T, (∀ i, g * t i = t i ∧ t i * g = t i) →
        ev t u = ev t v := by
  obtain ⟨N, hN⟩ := hL
  refine ⟨N + 1, fun T _ hT u v huv c g hg t ht => ?_⟩
  let a : ℕ → corner g := fun i => ⟨t i, t i, (congrArg (· * g) (ht i).1).trans (ht i).2⟩
  let ι : corner g →ₙ* T := MulMemClass.subtype (corner g)
  have h1 := hN (corner g) (follows_corner hw hid hT hg) u v huv a
  exact (ev_mulHom ι a u).trans ((congrArg _ h1).trans (ev_mulHom ι a v).symm)

end MathlibExt.Algebra.SemigroupIdentities.Internal
