/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.EquivariantCharacters
public import Mathlib.Tactic.Group

/-!
# A weighted five-orbit commutator word in the derived subgroup of a key group
-/

@[expose] public section

namespace HeinekenWitness.Orbit

open Key
open Remak (base pr)
open Subgroup hiding commutator
open scoped commutatorElement
variable {G L : Type*} [Group G] [Group L]

/-- The product of the first five iterates of `x`, raised respectively to powers `1, 3, 9, 27,
81`. -/
def word (a : MulAut G) (x : G) : G := x * (a x) ^ 3 * (a (a x)) ^ 9 *
  (a (a (a x))) ^ 27 * (a (a (a (a x)))) ^ 81

/-- A homomorphism intertwining two operators also intertwines their weighted words. -/
theorem map_word (f : G →* L) (a : MulAut G) (b : MulAut L) (h : ∀ x, f (a x) = b (f x)) (x : G) :
    f (word a x) = word b (f x) := by simp only [word, map_mul, map_pow, h]

private theorem reduce_pow {X : Type*} [Monoid X] (x : X) (hx : x ^ 11 = 1) (n :
    ℕ) : x ^ n = x ^ (n % 11) := calc
  _ = x ^ (n % 11 + 11 * (n/11)) := congrArg (x^·) (Nat.mod_add_div n 11).symm
  _ = _ := by rw [pow_add, pow_mul, hx, one_pow, mul_one]

/-- In an exponent-eleven group the weighted product is a fourth-power eigenvector modulo
the derived subgroup for an order-five operator. -/
theorem word_eigen (a : MulAut G) (h₅ : a ^ 5 = 1) (h₁₁ : ∀ x : G, x ^ 11 = 1) (x :
    G) : eigen a (word a x) := by
  let f : G →* Group.Abelianization G := Group.Abelianization.of
  have hp (t : G) : f t ^ 11 = 1 := by rw [← map_pow, h₁₁, map_one]
  have hcycle : a (a (a (a (a x)))) = x := DFunLike.congr_fun h₅ x
  change _ ∈ _root_.commutator G
  apply (QuotientGroup.eq_one_iff _).mp
  change f (_ * _⁻¹) = 1
  rw [map_mul, map_inv, mul_inv_eq_one]
  simp only [word, map_mul, map_pow, hcycle, mul_pow, ← pow_mul]
  rw [reduce_pow (f x) (hp x) 81, reduce_pow _ (hp _) (3 * 4), reduce_pow _ (hp _) (9 * 4),
    reduce_pow _ (hp _) (27 * 4), reduce_pow _ (hp _) (81 * 4)]
  change f (a x) * f (a (a x)) ^ 3 * f (a (a (a x))) ^ 9 * f (a (a (a (a x)))) ^ 27 * f x ^ 4 =
    f x ^ 4 * f (a x) ^ 1 * f (a (a x)) ^ 3 * f (a (a (a x))) ^ 9 * f (a (a (a (a x)))) ^ 5
  rw [reduce_pow _ (hp _) 27, pow_one]; ac_rfl

/-- The second side of the five-cycle test: for arbitrary members of the derived subgroup,
two weighted words with the same operator have vanishing fourfold commutator. -/
theorem key_word_vanish (h : Member G) (g : G) (hg : g ^ 5 = 1) {x y v w : G}
    (hx : x ∈ Key.R G) (hy : y ∈ Key.R G) (hv : v ∈ Key.R G) (hw : w ∈ Key.R G) :
    ⁅⁅⁅word (MulAut.conj g) x, word (MulAut.conj g) y⁆, v⁆, w⁆ = 1 := by
  obtain ⟨t⟩ := equivariant_test h g hg
  let inst := t.group
  have ha : t.a ^ 5 = 1 := by
    have hpow (x : t.L) (n : ℕ) : t.f ((t.a ^ n) x) = ((MulAut.conj (pr g)) ^ n) (t.f x) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', pow_succ' (MulAut.conj _), MulAut.mul_apply,
          MulAut.mul_apply, t.intertwine, ih]
    apply MulEquiv.ext; intro x; apply t.inj
    have h' := hpow x 5
    rwa [← map_pow, ← map_pow, hg, map_one, map_one] at h'
  have hpre {p : G} (hp : p ∈ Key.R G) : ∃ z : t.L, t.f z = pr p := by
    change pr p ∈ t.f.range; rw [t.image]; exact mem_map_of_mem pr hp
  obtain ⟨x', ex⟩ := hpre hx; obtain ⟨y', ey⟩ := hpre hy; obtain ⟨v', ev⟩ := hpre hv
  let X := word (MulAut.conj g) x; let Y := word (MulAut.conj g) y
  have hword (p : G) (z : t.L) (he : t.f z = pr p) :
    t.f (word t.a z) = pr (word (MulAut.conj g) p) := by
    rw [map_word t.f _ _ t.intertwine, he]; exact (map_word pr _ _ (fun x =>
      by simp [MulAut.conj_apply]) _).symm
  have hx' : t.f (word t.a x') = pr X := hword _ _ ex
  have hy' : t.f (word t.a y') = pr Y := hword _ _ ey
  have hcentral := t.test _ _ (word_eigen _ ha t.exp x') (word_eigen _ ha t.exp y')
  have htriple : ⁅⁅X, Y⁆, v⁆ ∈ J G := (QuotientGroup.eq_one_iff _).mp (by
    change pr ⁅⁅X, Y⁆, v⁆ = 1
    rw [map_commutatorElement, map_commutatorElement, ← hx', ← hy', ← ev,
      ← map_commutatorElement, ← map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hcentral v').symm, map_one])
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mem_centralizer_iff.mp htriple.2 _ hw).symm

end HeinekenWitness.Orbit
