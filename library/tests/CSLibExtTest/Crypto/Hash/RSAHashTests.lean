/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.RSAHash
public import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for collision-resistant hashing from RSA

All tests use the RSA key with primes `3` and `11`, modulus `N = 33` and exponents `e = 3` and
`d = 7`.

**One hash key.** For `y = 8 = 2 ^ 3`:
* `(2, 0)` and `(1, 1)` collide, as `2 ^ 3 = 8 = 1 ^ 3 * 8`; the root made from the collision is the
  cube root `2` of `8`, in either order of the two inputs, although `b' - b` is `1` in one order
  and `-1` in the other;
* the bound `b < e` matters: as `8 ^ 3 = 1 ^ 3 * 8 ^ 3`, the formula takes the same value on
  `(8, 0)` and on `(1, 3)`, but `(1, 3)` is outside the domain and is returned unchanged; so are
  pairs whose first entry is not coprime to `33`, or is at least `33`.

**A collision finder for every key.** `finder` computes the cube root `r = y ^ 7` of `y` with the
private exponent and outputs `((r, 0), (1, 1))`: its collision advantage is `1`, so the inverter
made from it has advantage `1`.

**A family.** The hypotheses of the asymptotic clause of `collisionResistant_of_rsa` can all hold:
the inverter made from `wrongFinder` outputs `2 r`, whose cube `8 y` is never `y`.
-/

@[expose] public section

namespace Cslib.Crypto.RSAHashTests

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.RSA Cslib.Crypto.PublicKey.Assumptions
  Cslib.Crypto.RSAHash
open Cslib.Probability.PMF (uniformOfFintype)

/-- The key with primes `3` and `11`, modulus `33` and exponents `e = 3`, `d = 7`, as `21 ≡ 1`
modulo `2` and modulo `10`. -/
def key33 : Key where
  p := 3
  q := 11
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 3
  d := 7
  hed_p := by decide
  hed_q := by decide

/-- The public exponent `3` of `key33` is prime. -/
theorem prime_e : key33.e.Prime := Nat.prime_three

/-! ### One hash key -/

/-- The unit `8` modulo `33`, with inverse `29`. -/
def eight : (ZMod key33.n)ˣ := ⟨8, 29, by decide, by decide⟩

/-- `H(2, 0) = 8 = H(1, 1)` for the key `(33, 3, 8)`. -/
example : rsaHash key33.publicKey (eight : ZMod key33.n) (2, 0) = Sum.inl 8 ∧
    rsaHash key33.publicKey (eight : ZMod key33.n) (1, 1) = Sum.inl 8 := by
  decide

/-- The two inputs are a collision. -/
theorem isCollision_eight :
    IsCollision (rsaHash key33.publicKey (eight : ZMod key33.n)) ((2, 0), (1, 1)) := by
  decide

/-- The two inputs in the other order are a collision. -/
theorem isCollision_eight_swap :
    IsCollision (rsaHash key33.publicKey (eight : ZMod key33.n)) ((1, 1), (2, 0)) := by
  decide

/-- `2` is the only cube root of `8` modulo `33`. -/
theorem eq_two_of_pow_three : ∀ r : ZMod key33.n, r ^ 3 = 8 → r = 2 := by decide

/-- The root made from the collision is `2`. -/
example : (show ZMod key33.n from
    collisionRoot key33.publicKey (eight : ZMod key33.n) ((2, 0), (1, 1))) = 2 :=
  eq_two_of_pow_three _ (collisionRoot_pow_eq key33 prime_e eight isCollision_eight).2

/-- The root made from the collision in the other order, with `b' - b = -1`, is `2` too. -/
example : (show ZMod key33.n from
    collisionRoot key33.publicKey (eight : ZMod key33.n) ((1, 1), (2, 0))) = 2 :=
  eq_two_of_pow_three _ (collisionRoot_pow_eq key33 prime_e eight isCollision_eight_swap).2

/-- With `b = e = 3` the formula takes the same value on `(8, 0)` and on `(1, 3)`. -/
example : (8 : ZMod key33.n) ^ 3 * 8 ^ 0 = 1 ^ 3 * 8 ^ 3 := by decide

/-- But `(1, 3)` is outside the domain, where the pair is returned unchanged, so the two inputs are
not a collision. -/
example : rsaHash key33.publicKey (eight : ZMod key33.n) (1, 3) = Sum.inr (1, 3) ∧
    ¬ IsCollision (rsaHash key33.publicKey (eight : ZMod key33.n)) ((8, 0), (1, 3)) := by
  decide

/-- The pairs `(3, 0)`, with `3` not coprime to `33`, and `(35, 0)`, with `35 ≥ 33`, are outside the
domain; so `(2, 0)` and `(35, 0)` are not a collision, although `35 ≡ 2` modulo `33`. -/
example : rsaHash key33.publicKey (eight : ZMod key33.n) (3, 0) = Sum.inr (3, 0) ∧
    rsaHash key33.publicKey (eight : ZMod key33.n) (35, 0) = Sum.inr (35, 0) ∧
    ¬ IsCollision (rsaHash key33.publicKey (eight : ZMod key33.n)) ((2, 0), (35, 0)) := by
  decide

/-! ### A collision finder for every key -/

/-- Every key that the point mass at `key33` outputs with positive probability has a prime public
exponent. -/
theorem prime_e_of_mem_support : ∀ key ∈ (PMF.pure key33).support, key.e.Prime := fun key hkey => by
  rw [PMF.support_pure, Set.mem_singleton_iff] at hkey
  exact hkey ▸ prime_e

/-- The collision finder that outputs `((y ^ 7, 0), (1, 1))`; modulo `33`, `y ^ 7` is the cube root
of `y`. -/
noncomputable def finder : CollisionFinder ((pk : PubKey) × ZMod pk.n) (ℕ × ℕ) Unit where
  coins := uniformOfFintype Unit
  find k _ := (((k.2 ^ 7).val, 0), (1, 1))

/-- For `key33` and every unit `y`, `finder` finds a collision. -/
theorem finder_isCollision : ∀ y : (ZMod key33.n)ˣ,
    IsCollision (rsaHash key33.publicKey (y : ZMod key33.n))
      ((((y : ZMod key33.n) ^ 7).val, 0), (1, 1)) := by
  decide

/-- An experiment on a key of the hash family for the point mass at `key33`, whose outcome is `b`
for every unit `y` and all coins, is the constant experiment `b`. -/
theorem bind_gen_eq_pure {b : Bool} (F : (pk : PubKey) × ZMod pk.n → Unit → Bool)
    (hF : ∀ (y : (ZMod key33.n)ˣ) s, F ⟨key33.publicKey, (y : ZMod key33.n)⟩ s = b) :
    ((hashFamily (PMF.pure key33)).gen.bind fun k => (uniformOfFintype Unit).map (F k)) =
      PMF.pure b := by
  rw [hashFamily, PMF.pure_bind, PMF.bind_map]
  have : ((fun k => (uniformOfFintype Unit).map (F k)) ∘ fun y : (ZMod key33.n)ˣ =>
      (⟨key33.publicKey, (y : ZMod key33.n)⟩ : (pk : PubKey) × ZMod pk.n)) =
        fun _ => PMF.pure b := by
    funext y
    rw [Function.comp_apply, funext (hF y)]
    exact PMF.map_const _ b
  rw [this, PMF.bind_const]

/-- For the point mass at `key33`, the collision advantage of `finder` is `1`. -/
theorem collAdvantage_finder : collAdvantage (hashFamily (PMF.pure key33)) finder = 1 := by
  rw [collAdvantage, collGame]
  have h := bind_gen_eq_pure (b := true)
    (fun k s => decide (IsCollision (rsaHash k.1 k.2) (finder.find k s)))
    fun y _ => decide_eq_true (finder_isCollision y)
  exact (congrArg winProb h).trans (by simp)

/-- For the point mass at `key33`, the inverter made from `finder` has advantage `1`. -/
theorem rsaAdvantage_inverter_finder : rsaAdvantage (PMF.pure key33) (inverter finder) = 1 :=
  le_antisymm (winProb_le_one _) (collAdvantage_finder ▸
    collAdvantage_le_rsaAdvantage prime_e_of_mem_support finder rfl)

/-! ### A family -/

/-- For the constant family at `key33`, a family of collision finders with uniform coins whose
inverters have negligible advantage has negligible collision advantage. -/
theorem negligibleAdv_collAdvantage
    (A : ℕ → CollisionFinder ((pk : PubKey) × ZMod pk.n) (ℕ × ℕ) Unit)
    (hcoins : ∀ k, (A k).coins = uniformOfFintype Unit)
    (hA : NegligibleAdv fun k => rsaAdvantage (PMF.pure key33) (inverter (A k))) :
    NegligibleAdv fun k => collAdvantage (hashFamily (PMF.pure key33)) (A k) :=
  (collisionResistant_of_rsa (fun _ => PMF.pure key33) (fun _ => prime_e_of_mem_support)
    fun _ => Unit).2.2.2
    (fun A => (∀ k, (A k).coins = uniformOfFintype Unit) ∧
      NegligibleAdv fun k => rsaAdvantage (PMF.pure key33) (inverter (A k)))
    (fun B => NegligibleAdv fun k => rsaAdvantage (PMF.pure key33) (B k))
    (fun _ h => h.1) (fun _ h => h.2) (fun _ h => h) A ⟨hcoins, hA⟩

/-- The collision finder that outputs `((2 y ^ 7, 0), (1, 1))`. -/
noncomputable def wrongFinder : CollisionFinder ((pk : PubKey) × ZMod pk.n) (ℕ × ℕ) Unit where
  coins := uniformOfFintype Unit
  find k _ := (((2 * k.2 ^ 7).val, 0), (1, 1))

/-- For `key33` and the inputs `((a, 0), (1, 1))`, with `a` coprime to `33`, `collisionRoot` is `a`
modulo `33`, whatever `y` is. -/
theorem collisionRoot_eq (y : ZMod key33.n) {a : ℕ} (ha : a.Coprime 33) :
    (show ZMod key33.n from collisionRoot key33.publicKey y ((a, 0), (1, 1))) = a := by
  have h1 : unitOfNat 33 1 = 1 := Units.ext (coe_unitOfNat (Nat.coprime_one_left 33))
  have hA : Int.gcdA 3 1 = 0 := by simp [Int.gcdA, Nat.gcdA, Nat.xgcd, Nat.xgcdAux_rec]
  have hB : Int.gcdB 3 1 = 1 := by simp [Int.gcdB, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]
  change ((unitOfNat 33 y.val ^ Int.gcdA 3 1 *
    (unitOfNat 33 a / unitOfNat 33 1) ^ Int.gcdB 3 1 : (ZMod 33)ˣ) : ZMod 33) = a
  rw [hA, hB, h1, zpow_zero, one_mul, div_one, zpow_one, coe_unitOfNat ha]

/-- For `key33`, the inverter made from `wrongFinder` outputs `2 y ^ 7`, whose cube is `8 y ≠ y`, on
every unit `y`: its advantage is `0`. -/
theorem rsaAdvantage_inverter_wrongFinder :
    rsaAdvantage (PMF.pure key33) (inverter wrongFinder) = 0 := by
  have hcop : ∀ y : (ZMod key33.n)ˣ, (2 * (y : ZMod key33.n) ^ 7).val.Coprime 33 := by decide
  have hcube : ∀ y : (ZMod key33.n)ˣ, (2 * (y : ZMod key33.n) ^ 7) ^ 3 ≠ y := by decide
  rw [rsaAdvantage, rsaGame, PMF.pure_bind, winProb_map_uniform, Finset.filter_eq_empty_iff.mpr]
  · simp
  · intro ω _ hω
    have h := of_decide_eq_true hω
    change (show ZMod key33.n from collisionRoot key33.publicKey (ω.1 : ZMod key33.n)
      (((2 * (ω.1 : ZMod key33.n) ^ 7).val, 0), (1, 1))) ^ 3 = ω.1 at h
    rw [collisionRoot_eq _ (hcop ω.1), ZMod.natCast_zmod_val] at h
    exact hcube ω.1 h

/-- The hypotheses of the asymptotic clause can hold together: the constant family of `wrongFinder`
draws uniform coins and its inverters have advantage `0`. -/
example : NegligibleAdv fun _ : ℕ =>
    collAdvantage (hashFamily (PMF.pure key33)) wrongFinder :=
  negligibleAdv_collAdvantage (fun _ => wrongFinder) (fun _ => rfl)
    (by simpa [rsaAdvantage_inverter_wrongFinder] using negligibleAdv_zero)

end Cslib.Crypto.RSAHashTests
