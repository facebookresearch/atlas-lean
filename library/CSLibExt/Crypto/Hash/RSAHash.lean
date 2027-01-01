/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.HashFunction
public import CSLibExt.Crypto.PublicKey.Assumptions

/-!
# Collision-resistant hashing from RSA

An RSA public key `(N, e)` and a unit `y` modulo `N` give the hash function
`H_{N, e, y}(a, b) = a ^ e * y ^ b mod N`, for `a ∈ (ℤ/N)ˣ` and `b ∈ {0, …, e - 1}`. When the public
exponents `e` are prime, it is collision resistant under the RSA assumption. RSA keys are
`Cslib.Crypto.PublicKey.RSA.Key` (distinct primes `p` and `q`, modulus `N = p q`, exponents `e` and
`d` with `e d ≡ 1` modulo `p - 1` and modulo `q - 1`), drawn from an arbitrary distribution `gen`;
the RSA assumption is about the RSA-inversion experiment `Assumptions.rsaGame`, whose challenge is
a uniform unit `y` modulo `N` and whose inverters are functions of the public key, the challenge
and uniform coins in a finite nonempty type `S`. (`RSA.rsa_unit_preimage_variant`, in
`CSLibExt.Crypto.PublicKey.RSA.UnitPreimage`, deduces the hardness of this experiment from that of
the game whose challenge is `x ^ e` for a uniform residue `x`, for classes of admissible inverters
closed under its reduction.)

* `hashFamily gen` is the keyed hash function as a `Framework.HashFamily`: its key `(N, e, y)`
  consists of the public part of an RSA key drawn from `gen` and a uniform unit `y` modulo `N`.
  A `HashFamily` has one type of inputs for all keys, whereas the domain of `H_{N, e, y}` depends
  on `(N, e)`. So an input is a pair `(a, b)` of natural numbers, and `rsaHash` first checks that
  it represents an element of the domain (`InDomain`: `a < N`, `gcd(a, N) = 1` and `b < e`); if it
  does, the digest is the number `a ^ e * y ^ b mod N`; if not, `rsaHash` returns the pair itself,
  in a separate copy of `ℕ × ℕ`. A pair outside the domain is therefore in no collision: for
  `N ≠ 0`, the collisions of `rsaHash` are the pairs of distinct inputs in the domain on which
  `H_{N, e, y}` agrees (`isCollision_rsaHash_iff`).
* `collisionRoot_pow_eq`: for an RSA key with `e` prime and a unit `y`, a collision
  `(a, b) ≠ (a', b')` has `b ≠ b'`, and `collisionRoot` computes from it an `e`-th root of `y`. If
  `b = b'`, then `a ^ e = a' ^ e`, so `a = a'`, since the `e`-th power is injective modulo `N`.
  Otherwise `(a / a') ^ e = y ^ (b' - b)` and `0 < |b' - b| < e`, so `e` and `b' - b` are coprime,
  and `y ^ s * (a / a') ^ t` is an `e`-th root of `y` when `e s + (b' - b) t = 1` (Shamir's trick,
  here with an exponent `b' - b` that can be negative).
* `inverter A`: the RSA inverter made from a collision finder `A`. On `(N, e)`, `y` and coins `s` it
  runs `A` on the key `(N, e, y)` with coins `s` and applies `collisionRoot` to its output. It runs
  `A` once, then the extended Euclidean algorithm, and inverts, multiplies and takes powers modulo
  `N`; the framework has no cost model, so the construction is explicit and no running time is
  stated.
* `collAdvantage_le_rsaAdvantage`: if every key that `gen` outputs with positive probability has a
  prime public exponent and the coins of `A` are uniform on `S`, then
  `collAdvantage (hashFamily gen) A ≤ rsaAdvantage gen (inverter A)`.
* `collisionResistant_of_rsa` states these facts together with the asymptotic theorem, for key
  distributions `gen k` indexed by the security parameter `k`: if every admissible family of
  inverters has negligible advantage in `rsaGame` (the RSA assumption), every admissible family of
  collision finders draws uniform coins in `S k`, and `inverter` maps admissible families of
  collision finders to admissible families of inverters, then the hash family is
  `Framework.CollisionResistant` relative to the admissible class. The admissible classes are
  parameters, as in `Framework.AsymptoticallySecure`, and stand for the efficient algorithms.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
  2023][boneh2023graduate] (not read; unverified).
-/

@[expose] public section

namespace Cslib.Crypto.RSAHash

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.RSA Cslib.Crypto.PublicKey.Assumptions
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_prod)

/-! ### The hash family -/

-- The pair `(a, b)` of natural numbers represents an input of the hash function with public key
-- `(N, e)`: `a` is the representative in `{0, …, N - 1}` of a unit modulo `N`, and `b < e`.
def InDomain (pk : PubKey) (x : ℕ × ℕ) : Prop := x.1 < pk.n ∧ x.1.Coprime pk.n ∧ x.2 < pk.e

instance instDecidableInDomain (pk : PubKey) (x : ℕ × ℕ) : Decidable (InDomain pk x) :=
  inferInstanceAs (Decidable (_ ∧ _))

-- The hash function with key `(N, e, y)`. On an input `(a, b)` in the domain it is
-- `a ^ e * y ^ b mod N`, a number; any other pair is returned unchanged, in the second summand.
def rsaHash (pk : PubKey) (y : ZMod pk.n) (x : ℕ × ℕ) : ℕ ⊕ ℕ × ℕ :=
  if InDomain pk x then Sum.inl ((x.1 : ZMod pk.n) ^ pk.e * y ^ x.2).val else Sum.inr x

/-- **The RSA hash family.** Let $\mu$ be a distribution on RSA keys; a key consists of distinct
primes $p$ and $q$, the modulus $N = pq$, and exponents $e$ and $d$ with $ed \equiv 1$ modulo
$p - 1$ and modulo $q - 1$. This keyed hash function draws an RSA key from $\mu$ and a uniform unit
$y$ modulo $N$; its key is $(N, e, y)$, and it maps an input $(a, b)$, with
$a \in \{0, \dots, N - 1\}$ coprime to $N$ and $b \in \{0, \dots, e - 1\}$, to
$H_{N,e,y}(a, b) = a^e y^b \bmod N$. The inputs are the pairs of natural numbers, for every key: a
pair that is not of this form is returned unchanged, in a copy of $\mathbb{N}^2$ disjoint from the
digests, so that it collides with no other pair.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023][boneh2023graduate], for the hash function (not read; unverified). The convention for the other
pairs of natural numbers is introduced here. -/
noncomputable def hashFamily (gen : PMF Key) :
    HashFamily ((pk : PubKey) × ZMod pk.n) (ℕ × ℕ) (ℕ ⊕ ℕ × ℕ) where
  gen := gen.bind fun key => (uniformOfFintype (ZMod key.n)ˣ).map fun y : (ZMod key.n)ˣ =>
    ⟨key.publicKey, (y : ZMod key.n)⟩
  hash k := rsaHash k.1 k.2

-- For a modulus `N ≠ 0`, the collisions of the hash function are the pairs of distinct inputs in
-- the domain with the same value of `a ^ e * y ^ b` modulo `N`.
theorem isCollision_rsaHash_iff {pk : PubKey} [NeZero pk.n] {y : ZMod pk.n} {x x' : ℕ × ℕ} :
    IsCollision (rsaHash pk y) (x, x') ↔ x ≠ x' ∧ InDomain pk x ∧ InDomain pk x' ∧
      (x.1 : ZMod pk.n) ^ pk.e * y ^ x.2 = (x'.1 : ZMod pk.n) ^ pk.e * y ^ x'.2 := by
  refine and_congr_right fun hne => ?_
  change x ≠ x' at hne
  change rsaHash pk y x = rsaHash pk y x' ↔ _
  by_cases hx : InDomain pk x <;> by_cases hx' : InDomain pk x' <;>
    simp [rsaHash, hx, hx', hne, (ZMod.val_injective pk.n).eq_iff]

/-! ### An `e`-th root from a collision -/

-- The unit modulo `n` represented by a natural number `a` coprime to `n`, and `1` for other `a`.
def unitOfNat (n a : ℕ) : (ZMod n)ˣ := if h : a.Coprime n then ZMod.unitOfCoprime a h else 1

theorem coe_unitOfNat {n a : ℕ} (h : a.Coprime n) : (unitOfNat n a : ZMod n) = a := by
  rw [unitOfNat, dite_eq_left h, ZMod.coe_unitOfCoprime]

-- The unit represented by the residue of a unit is that unit.
theorem unitOfNat_val {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) : unitOfNat n (u : ZMod n).val = u :=
  Units.ext <| by rw [coe_unitOfNat (ZMod.val_coe_unit_coprime u), ZMod.natCast_zmod_val]

-- The candidate root made from two inputs `(a, b)` and `(a', b')`: `y ^ s * (a / a') ^ t` modulo
-- `N`, where `s` and `t` are the coefficients of the extended Euclidean algorithm for `e` and
-- `b' - b`, with `e s + (b' - b) t = gcd(e, b' - b)`. A residue `y`, `a` or `a'` that is not
-- coprime to `N` counts as `1`.
def collisionRoot (pk : PubKey) (y : ZMod pk.n) (p : (ℕ × ℕ) × ℕ × ℕ) : ZMod pk.n :=
  ((unitOfNat pk.n y.val ^ Int.gcdA pk.e (p.2.2 - p.1.2) *
    (unitOfNat pk.n p.1.1 / unitOfNat pk.n p.2.1) ^ Int.gcdB pk.e (p.2.2 - p.1.2) :
      (ZMod pk.n)ˣ) : ZMod pk.n)

-- For an RSA key with public exponent `e` prime and a unit `y`, a collision `(a, b) ≠ (a', b')` of
-- the hash function with key `(N, e, y)` has `b ≠ b'`, and `collisionRoot` makes an `e`-th root of
-- `y` from it.
theorem collisionRoot_pow_eq (key : Key) (he : key.e.Prime) (y : (ZMod key.n)ˣ) {x x' : ℕ × ℕ}
    (hx : IsCollision (rsaHash key.publicKey (y : ZMod key.n)) (x, x')) :
    x.2 ≠ x'.2 ∧
      (show ZMod key.n from collisionRoot key.publicKey (y : ZMod key.n) (x, x')) ^ key.e = y := by
  have : NeZero key.publicKey.n := inferInstanceAs (NeZero key.n)
  obtain ⟨hne, ⟨hlt, hcop, hb⟩, ⟨hlt', hcop', hb'⟩, heq⟩ :
      x ≠ x' ∧ (x.1 < key.n ∧ x.1.Coprime key.n ∧ x.2 < key.e) ∧
        (x'.1 < key.n ∧ x'.1.Coprime key.n ∧ x'.2 < key.e) ∧
          (x.1 : ZMod key.n) ^ key.e * (y : ZMod key.n) ^ x.2 =
            (x'.1 : ZMod key.n) ^ key.e * (y : ZMod key.n) ^ x'.2 := isCollision_rsaHash_iff.mp hx
  have hne2 : x.2 ≠ x'.2 := fun hbb => by
    rw [hbb] at heq
    have ha : (x.1 : ZMod key.n) = x'.1 :=
      key.encrypt_bijective.injective ((y.isUnit.pow x'.2).mul_left_injective heq)
    have hval := congrArg ZMod.val ha
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hlt'] at hval
    exact hne (Prod.ext hval hbb)
  refine ⟨hne2, ?_⟩
  -- the relation `(a / a') ^ e = y ^ (b' - b)` between units
  have hunits : (unitOfNat key.n x.1 / unitOfNat key.n x'.1) ^ key.e =
      y ^ ((x'.2 : ℤ) - x.2) := by
    rw [div_pow, zpow_sub, zpow_natCast, zpow_natCast, div_eq_iff_eq_mul, mul_assoc,
      mul_comm _ (_ ^ key.e), ← mul_assoc, eq_mul_inv_iff_mul_eq]
    refine Units.ext ?_
    push_cast [coe_unitOfNat hcop, coe_unitOfNat hcop']
    rw [heq, mul_comm]
  -- the exponents `e` and `b' - b` are coprime
  have hgcd : (key.e : ℤ) * Int.gcdA key.e (x'.2 - x.2) +
      ((x'.2 : ℤ) - x.2) * Int.gcdB key.e (x'.2 - x.2) = 1 := by
    rw [← Int.gcd_eq_gcd_ab]
    exact_mod_cast (he.coprime_iff_not_dvd).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : ((x'.2 : ℤ) - x.2).natAbs < key.e))
  change ((unitOfNat key.n (y : ZMod key.n).val ^ Int.gcdA key.e (x'.2 - x.2) *
    (unitOfNat key.n x.1 / unitOfNat key.n x'.1) ^ Int.gcdB key.e (x'.2 - x.2) :
      (ZMod key.n)ˣ) : ZMod key.n) ^ key.e = y
  rw [← Units.val_pow_eq_pow_val, unitOfNat_val, mul_pow, ← zpow_natCast, ← zpow_mul,
    ← zpow_natCast, ← zpow_mul, mul_comm (Int.gcdB _ _), zpow_mul _ (key.e : ℤ), zpow_natCast,
    hunits, ← zpow_mul, ← zpow_add, mul_comm (Int.gcdA _ _), hgcd, zpow_one]

/-! ### The reduction -/

-- The RSA inverter made from a collision finder `A`: on the public key `(N, e)`, the challenge `y`
-- and coins `s` it runs `A` on the key `(N, e, y)` with coins `s`, and applies `collisionRoot` to
-- the two inputs that `A` outputs.
def inverter {S : Type*} (A : CollisionFinder ((pk : PubKey) × ZMod pk.n) (ℕ × ℕ) S) :
    (pk : PubKey) → ZMod pk.n → S → ZMod pk.n :=
  fun pk y s => collisionRoot pk y (A.find ⟨pk, y⟩ s)

-- The RSA-inversion experiment draws a key of the hash family, then the coins.
private theorem rsaGame_eq_bind (gen : PMF Key) {S : Type*} [Fintype S] [Nonempty S]
    (B : (pk : PubKey) → ZMod pk.n → S → ZMod pk.n) :
    rsaGame gen B = (hashFamily gen).gen.bind fun k =>
      (uniformOfFintype S).map fun s => decide (B k.1 k.2 s ^ k.1.e = k.2) := by
  rw [rsaGame, hashFamily, PMF.bind_bind]
  refine congrArg _ (funext fun key => ?_)
  rw [← uniformOfFintype_prod, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun y => ?_)
  rw [PMF.map_comp]
  rfl

-- If every RSA key that `gen` outputs with positive probability has a prime public exponent, a
-- collision finder `A` whose coins are uniform on `S` has collision advantage at most the
-- advantage of `inverter A` in the RSA-inversion experiment.
theorem collAdvantage_le_rsaAdvantage {gen : PMF Key} (hgen : ∀ key ∈ gen.support, key.e.Prime)
    {S : Type*} [Fintype S] [Nonempty S]
    (A : CollisionFinder ((pk : PubKey) × ZMod pk.n) (ℕ × ℕ) S)
    (hA : A.coins = uniformOfFintype S) :
    collAdvantage (hashFamily gen) A ≤ rsaAdvantage gen (inverter A) := by
  rw [collAdvantage, collGame, hA, rsaAdvantage, rsaGame_eq_bind]
  refine winProb_bind_map_mono _ _ fun k hk s hs => decide_eq_true ?_
  obtain ⟨key, hkey, hk⟩ := (PMF.mem_support_bind_iff _ _ _).mp hk
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
  exact (collisionRoot_pow_eq key (hgen key hkey) y (of_decide_eq_true hs)).2

/-! ### Collision resistance -/

/-- **Collision-resistant hashing from RSA.** An RSA key consists of distinct primes $p$ and $q$,
the modulus $N = pq$, and exponents $e$ and $d$ with $ed \equiv 1$ modulo $p - 1$ and modulo
$q - 1$. For each $k \in \mathbb{N}$ let $\mu_k$ be a distribution on RSA keys such that every key
that it outputs with positive probability has a prime public exponent $e$, and let $S_k$ be a finite
nonempty set. For an RSA key and a unit $y$ modulo $N$, the hash function $H_{N,e,y}$ maps
$(a, b)$, with $a \in \{0, \dots, N - 1\}$ coprime to $N$ (that is, $a \in \mathbb{Z}_N^*$) and
$b \in \{0, \dots, e - 1\}$, to $a^e y^b \bmod N$; a pair of natural numbers not of this form is
outside its domain, and is returned unchanged, in a copy of $\mathbb{N}^2$ disjoint from the
digests. The hash family $H$ at $k$ draws its key $(N, e, y)$ from an RSA key drawn from $\mu_k$ and
a uniform unit $y$ modulo $N$. A collision is a pair of distinct inputs with the same hash value.

A collision finder $A$ with coins in $S_k$ draws its coins $s$ from a distribution on $S_k$ and maps
a key $(N, e, y)$ and $s$ to two inputs; its collision advantage is the probability that they are a
collision of $H_{N,e,y}$, for a key and coins drawn independently. An inverter $B$ with coins in
$S_k$ maps $(N, e)$, $y \in \mathbb{Z}_N$ and $s \in S_k$ to an element of $\mathbb{Z}_N$; its RSA
advantage is the probability that $B(N, e, y, s)^e = y$ in the RSA-inversion experiment, for an RSA
key drawn from $\mu_k$, a uniform unit $y$ modulo $N$ and uniform $s \in S_k$. The inverter $B_A$
made from $A$ maps $(N, e)$, $y$ and $s$ to $y^u (a/a')^v \in \mathbb{Z}_N$, where
$((a, b), (a', b'))$ is the output of $A$ on the key $(N, e, y)$ and the coins $s$, the integers $u$
and $v$ are the coefficients of the extended Euclidean algorithm with
$eu + (b' - b)v = \gcd(e, b' - b)$, and each of $y$, $a$ and $a'$ that is not coprime to $N$ is
replaced by $1$. A function of $k$ is negligible when for every $c$ it is at most $1/k^c$ for all
large $k$. Then:

1. for every RSA key and every unit $y$ modulo $N$, two pairs $(a, b)$ and $(a', b')$ of natural
   numbers are a collision of $H_{N,e,y}$ exactly when they are distinct, both are in the domain,
   and $a^e y^b \equiv a'^e y^{b'} \pmod N$;
2. for every RSA key with $e$ prime and every unit $y$ modulo $N$, every collision
   $((a, b), (a', b'))$ of $H_{N,e,y}$ has $b \neq b'$, and the element $y^u (a/a')^v$ made from it
   as above is an $e$-th root of $y$ modulo $N$;
3. for all $k$ and every collision finder $A$ with coins uniform on $S_k$, the collision advantage
   of $A$ is at most the RSA advantage of $B_A$;
4. take any class of admissible families $(A_k)_k$ of collision finders with coins in $S_k$, each
   $A_k$ with coins uniform on $S_k$, and any class of admissible families of inverters with coins
   in $S_k$, such that the inverters $(B_{A_k})_k$ made from an admissible family form an admissible
   family. If every admissible family of inverters has negligible RSA advantage (the RSA
   assumption), then every admissible family of collision finders has negligible collision
   advantage: $H$ is collision resistant relative to that class.

The admissible classes stand for the efficient algorithms: efficiency enters only through the
hypothesis that $(B_{A_k})_k$ is admissible when $(A_k)_k$ is, and $B_A$ runs $A$ once, then the
extended Euclidean algorithm, and inverts, multiplies and takes powers modulo $N$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023][boneh2023graduate], for the hash function and its collision resistance under the RSA
assumption (not read; unverified). The four statements in this form are derived here. -/
theorem collisionResistant_of_rsa (gen : ℕ → PMF Key)
    (hgen : ∀ k, ∀ key ∈ (gen k).support, key.e.Prime)
    (S : ℕ → Type*) [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)] :
    (∀ (key : Key) (y : (ZMod key.n)ˣ) (x x' : ℕ × ℕ),
      IsCollision (rsaHash key.publicKey (y : ZMod key.n)) (x, x') ↔
        x ≠ x' ∧ InDomain key.publicKey x ∧ InDomain key.publicKey x' ∧
          (x.1 : ZMod key.n) ^ key.e * (y : ZMod key.n) ^ x.2 =
            (x'.1 : ZMod key.n) ^ key.e * (y : ZMod key.n) ^ x'.2) ∧
    (∀ (key : Key), key.e.Prime → ∀ (y : (ZMod key.n)ˣ) (x x' : ℕ × ℕ),
      IsCollision (rsaHash key.publicKey (y : ZMod key.n)) (x, x') →
        x.2 ≠ x'.2 ∧
          (show ZMod key.n from collisionRoot key.publicKey (y : ZMod key.n) (x, x')) ^ key.e = y) ∧
    (∀ k (A : CollisionFinder ((pk : PubKey) × ZMod pk.n) (ℕ × ℕ) (S k)),
      A.coins = uniformOfFintype (S k) →
        collAdvantage (hashFamily (gen k)) A ≤ rsaAdvantage (gen k) (inverter A)) ∧
    ∀ (AdmA : ((k : ℕ) → CollisionFinder ((pk : PubKey) × ZMod pk.n) (ℕ × ℕ) (S k)) → Prop)
      (AdmB : ((k : ℕ) → (pk : PubKey) → ZMod pk.n → S k → ZMod pk.n) → Prop),
      (∀ A, AdmA A → ∀ k, (A k).coins = uniformOfFintype (S k)) →
      (∀ A, AdmA A → AdmB fun k => inverter (A k)) →
      AsymptoticallySecure (fun k (B : (pk : PubKey) → ZMod pk.n → S k → ZMod pk.n) =>
        rsaAdvantage (gen k) B) AdmB →
      CollisionResistant (fun k => hashFamily (gen k)) S AdmA :=
  ⟨fun key _ _ _ =>
      have : NeZero key.publicKey.n := inferInstanceAs (NeZero key.n)
      isCollision_rsaHash_iff,
    fun key he y _ _ hx => collisionRoot_pow_eq key he y hx,
    fun k A hA => collAdvantage_le_rsaAdvantage (hgen k) A hA,
    fun _ _ hcoins hred hRSA => AsymptoticallySecure.of_reduction (fun A k => inverter (A k)) hred
      negligibleAdv_zero (fun A hA k => by
        rw [add_zero]
        exact collAdvantage_le_rsaAdvantage (hgen k) (A k) (hcoins A hA k)) hRSA⟩

end Cslib.Crypto.RSAHash
