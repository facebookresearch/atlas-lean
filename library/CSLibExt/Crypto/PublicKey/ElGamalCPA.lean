/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games
public import CSLibExt.Crypto.PublicKey.ElGamal

/-!
# ElGamal is CPA-secure under DDH

**Generic step** (Katz and Lindell, Proposition 11.3), in `CSLibExt.Crypto.Framework.Games`:
the public-key CPA experiment with an encryption oracle (`PubOracleCPAAdversary`,
`pubOracleCpaAdvantage`) and the exact equality `pubCpaAdvantage_toEav` between the advantage of
a CPA adversary making at most `n` queries and that of the eavesdropper `A.toEav encR n` that
answers its queries from presampled coins (`OracleComp.runCoins` and `OracleComp.map_runCoins`,
in `CSLibExt.Crypto.Framework.Oracle`). This file only instantiates it for ElGamal.

**ElGamal.**
* `ElGamal.scheme q g`: ElGamal (Katz and Lindell, Construction 11.16) as a framework
  `PKEScheme`; `ElGamal.scheme_correct`.
* `ElGamal.pubCpaGame_eq_eavGame`: for a framework eavesdropper with uniform coins, the framework
  game `pubCpaGame` is the existing `ElGamal.eavGame` (so the Wave-2 migration of
  `ElGamal.eavGame` onto the framework is this equation).
* `ElGamal.cpaAdvantage_eq_ddhAdvantage` (**ElGamal is CPA-secure if DDH is hard**, Katz and
  Lindell, Theorem 11.18, exact form): for every adversary with an encryption oracle, uniform
  coins and at most `n` queries,
  `pubOracleCpaAdvantage (scheme q g) A = ddhAdvantage q g (reduction (toElGamal (A.toEav …)))`.
  It chains the generic step with the existing `ElGamal.eavAdvantage_eq_ddhAdvantage`, closing
  the CPA step that `CSLibExt.Crypto.PublicKey.ElGamal` leaves unformalized.
  `ElGamal.cpaAdvantage_le` is the bound form.
* `ElGamal.cpaOfDdh q g D` and `ElGamal.pubCpaAdvantage_cpaOfDdh` (**the converse reduction**,
  after Boneh and Shoup, Exercise 11.5(b)): from a DDH distinguisher `D`, the framework
  eavesdropper with uniform coins `(γ, s)` that submits `1` and `g ^ γ` and guesses `D u v e s` on
  the public key `u` and the ciphertext `(v, e)`. Its experiment with challenge `1` is the real DDH
  experiment and with challenge `g ^ γ` the random one, so
  `pubCpaAdvantage (scheme q g) (cpaOfDdh q g D) = ddhAdvantage q g D / 2`. Needs only `g ^ q = 1`.

**Simplifications.** Encryption randomness is uniform on a finite type (`ZMod q`); the query
bound is structural (every path).

## References

* J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 2nd ed., CRC Press, 2014,
  Section 11.2.2 (Proposition 11.3), Section 11.4.1 (Construction 11.16, Theorem 11.18).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
  (Exercise 11.5(b), p. 459)][boneh2023graduate]
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_prod uniformOfFintype_map_equiv)

/-! ### ElGamal -/

namespace ElGamal

variable {G : Type*} [CommGroup G] [Fintype G] {q : ℕ} [NeZero q] (g : G)

variable (q) in
/-- **ElGamal** (Katz and Lindell, Construction 11.16) as a framework `PKEScheme`: key generation
samples a uniform secret key `x` and publishes `g ^ x`; encryption samples uniform randomness
`y` and outputs `encrypt g h m y = (g ^ y, h ^ y * m)`. -/
noncomputable def scheme : PKEScheme G G (ZMod q) (G × G) where
  gen := (uniformOfFintype (ZMod q)).map fun x => (publicKey g x, x)
  enc h m := (uniformOfFintype (ZMod q)).map (encrypt g h m)
  dec x c := some (decrypt x c)

omit [Fintype G] in
/-- **Correctness of ElGamal** as a framework scheme (Katz and Lindell, Construction 11.16). -/
theorem scheme_correct : (scheme q g).Correct := by
  intro kp hkp m c hc
  simp only [scheme, PMF.support_map, Set.mem_image] at hkp hc
  obtain ⟨x, -, rfl⟩ := hkp
  obtain ⟨y, -, rfl⟩ := hc
  exact congrArg some (decrypt_encrypt g x y m)

/-- A framework eavesdropper against ElGamal, viewed as an `ElGamal.Adversary`. -/
def toElGamal {R : Type*} (B : PubCPAAdversary G G (G × G) R) : Adversary G R :=
  ⟨B.choose, B.guess⟩

omit [Fintype G] in
/-- For a framework eavesdropper with uniform coins, the framework game `PubK^eav` on
`ElGamal.scheme` is exactly the existing `ElGamal.eavGame`. -/
theorem pubCpaGame_eq_eavGame {R : Type*} [Fintype R] [Nonempty R]
    (B : PubCPAAdversary G G (G × G) R) (hB : B.coins = uniformOfFintype R) :
    pubCpaGame (scheme q g) B = eavGame q g (toElGamal B) := by
  -- both sides as one uniform map, over the samples in the framework's order `(b, x, r, y)`
  let e : Bool × ZMod q × R × ZMod q ≃ ZMod q × ZMod q × R × Bool :=
    { toFun := fun ω => (ω.2.1, ω.2.2.2, ω.2.2.1, ω.1)
      invFun := fun ω => (ω.2.2.2, ω.1, ω.2.2.1, ω.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eavGame, ← uniformOfFintype_map_equiv e, PMF.map_comp, pubCpaGame, bitGame, fairCoin]
  simp only [pubCpaExp, hB, scheme, ← uniformOfFintype_prod, PMF.map_bind, PMF.bind_map,
    PMF.map_comp, Function.comp_def]
  rfl

omit [Fintype G] in
/-- The framework advantage of a uniform-coin eavesdropper against `ElGamal.scheme` is the
existing `ElGamal.eavAdvantage`. -/
theorem pubCpaAdvantage_eq_eavAdvantage {R : Type*} [Fintype R] [Nonempty R]
    (B : PubCPAAdversary G G (G × G) R) (hB : B.coins = uniformOfFintype R) :
    pubCpaAdvantage (scheme q g) B = eavAdvantage q g (toElGamal B) := by
  rw [pubCpaAdvantage, pubCpaGame_eq_eavGame g B hB]
  rfl

/-- **ElGamal is CPA-secure if DDH is hard** (Katz and Lindell, Theorem 11.18), as an exact
equality: an adversary with an encryption oracle, uniform coins and at most `n` queries has
exactly the DDH advantage of the reduction applied to its oracle-simulating eavesdropper. -/
theorem cpaAdvantage_eq_ddhAdvantage (hgen : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hcard : Fintype.card G = q) {R : Type*} [Fintype R] [Nonempty R] {n : ℕ}
    (A : PubOracleCPAAdversary G G (G × G) R) (hA : A.QueryBounded n)
    (hcoins : A.coins = uniformOfFintype R) :
    pubOracleCpaAdvantage (scheme q g) A =
      ddhAdvantage q g (reduction (toElGamal (A.toEav (encrypt (q := q) g) n))) := by
  rw [← pubCpaAdvantage_toEav (scheme q g) (encrypt g) (fun _ _ => rfl) A hA,
    pubCpaAdvantage_eq_eavAdvantage g _ (A.toEav_coins_uniform hcoins _ n)]
  exact eavAdvantage_eq_ddhAdvantage g hgen hcard _

/-- Any bound on the DDH advantage of the reduction bounds the CPA advantage of ElGamal. -/
theorem cpaAdvantage_le (hgen : ∀ x : G, x ∈ Subgroup.zpowers g) (hcard : Fintype.card G = q)
    {R : Type*} [Fintype R] [Nonempty R] {n : ℕ} (A : PubOracleCPAAdversary G G (G × G) R)
    (hA : A.QueryBounded n) (hcoins : A.coins = uniformOfFintype R) {ε : ℝ}
    (hε : ddhAdvantage q g (reduction (toElGamal (A.toEav (encrypt (q := q) g) n))) ≤ ε) :
    pubOracleCpaAdvantage (scheme q g) A ≤ ε :=
  (cpaAdvantage_eq_ddhAdvantage g hgen hcard A hA hcoins).le.trans hε

/-! ### The converse reduction: a CPA adversary from a DDH distinguisher -/

section Converse

variable {S : Type*} [Fintype S] [Nonempty S]

variable (q) in
/-- **CPA adversary against ElGamal from a DDH distinguisher.** Let $G$ be a commutative group,
$g \in G$ and $q \ge 1$ a natural number, and let $D$ be a distinguisher that maps three elements of
$G$ and coins in a finite nonempty set $S$ to a bit. The CPA adversary built from $D$ is the
following adversary in the public-key CPA game with public keys and messages in $G$ and
ciphertexts in $G \times G$. Its coins $(\gamma, s)$, with $\gamma \in \mathbb{Z}/q\mathbb{Z}$ and
$s \in S$, are drawn uniformly. On every public key it chooses the two messages $m_0 = 1$ and
$m_1 = g^{\gamma}$, and on the public key $u$, a ciphertext $(v, e)$ and the coins $(\gamma, s)$ it
guesses the bit $D(u, v, e, s)$. Here $g^{\gamma}$ means $g^{n}$ for the representative
$n \in \{0, \dots, q - 1\}$ of $\gamma$.

Source: derived here, after [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
(Exercise 11.5(b), p. 459)][boneh2023graduate]. -/
noncomputable def cpaOfDdh (D : G → G → G → S → Bool) :
    PubCPAAdversary G G (G × G) (ZMod q × S) where
  coins := uniformOfFintype (ZMod q × S)
  choose _ ω := (1, gpow g ω.1)
  guess u c ω := D u c.1 c.2 ω.2

omit [Fintype G] in
-- With the challenge `1`, the CPA experiment of `cpaOfDdh D` is the real DDH experiment.
private theorem pubCpaExp_cpaOfDdh_false (hg : g ^ q = 1) (D : G → G → G → S → Bool) :
    pubCpaExp (scheme q g) (cpaOfDdh q g D) false = ddhReal q g D := by
  simp only [pubCpaExp, scheme, cpaOfDdh, ddhReal, pick_false, encrypt, publicKey, mul_one,
    ← gpow_mul hg, ← uniformOfFintype_prod, PMF.bind_map, PMF.map_bind, PMF.bind_bind,
    PMF.map_comp, Function.comp_def, PMF.bind_const]
  -- the coin `γ` is unused; draw the encryption randomness before the distinguisher's coins
  refine congrArg (uniformOfFintype (ZMod q)).bind (funext fun x => ?_)
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  exact PMF.bind_comm _ _ _

omit [Fintype G] in
-- With the challenge `g ^ γ` for a uniform `γ`, the CPA experiment of `cpaOfDdh D` is the random
-- DDH experiment.
private theorem pubCpaExp_cpaOfDdh_true (hg : g ^ q = 1) (D : G → G → G → S → Bool) :
    pubCpaExp (scheme q g) (cpaOfDdh q g D) true = ddhRand q g D := by
  -- the mask `g ^ γ` turns the third component `g ^ (x y)` into `g ^ (x y + γ)`, a uniform power
  let e : ZMod q × (ZMod q × S) × ZMod q ≃ ZMod q × ZMod q × ZMod q × S :=
    { toFun := fun ω => (ω.1, ω.2.2, ω.1 * ω.2.2 + ω.2.1.1, ω.2.1.2)
      invFun := fun ω => (ω.1, (ω.2.2.1 - ω.1 * ω.2.1, ω.2.2.2), ω.2.1)
      left_inv := fun ω => by simp
      right_inv := fun ω => by simp }
  rw [ddhRand, ← uniformOfFintype_map_equiv e, PMF.map_comp]
  simp only [pubCpaExp, scheme, cpaOfDdh, pick_true, encrypt, publicKey, ← gpow_mul hg,
    ← gpow_add hg, ← uniformOfFintype_prod, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  rfl

omit [Fintype G] in
/-- **A CPA adversary from a DDH distinguisher has half its DDH advantage.** Let $G$ be a
commutative group, $q \ge 1$ a natural number and $g \in G$ with $g^q = 1$, and let $D$ be a
distinguisher that maps three elements of $G$ and coins in a finite nonempty set $S$ to a bit. A
power $k^a$ with $k \in G$ and $a \in \mathbb{Z}/q\mathbb{Z}$ means $k^{n}$ for the representative
$n \in \{0, \dots, q - 1\}$ of $a$. In the CPA game against ElGamal for $g$ with exponents in
$\mathbb{Z}/q\mathbb{Z}$, the public key is $u = g^{\alpha}$, the challenge bit $b$ is a uniform
bit and the challenge message $m_b$ chosen by the adversary is encrypted as
$(g^{\beta}, u^{\beta} m_b)$, for uniform $\alpha, \beta \in \mathbb{Z}/q\mathbb{Z}$. Let the
adversary draw $\gamma \in \mathbb{Z}/q\mathbb{Z}$ and $s \in S$ uniformly, choose the messages
$m_0 = 1$ and $m_1 = g^{\gamma}$, and on the public key $u$ and the ciphertext $(v, e)$ guess
$\hat b = D(u, v, e, s)$, all draws being independent. Then $|\Pr[\hat b = b] - 1/2|$ is exactly
half of $|P_{\mathrm{real}} - P_{\mathrm{rand}}|$, where $P_{\mathrm{real}}$ and
$P_{\mathrm{rand}}$ are the probabilities that $D(g^x, g^y, g^{xy}, s)$ and $D(g^x, g^y, g^z, s)$
are true for independent uniform $x, y, z \in \mathbb{Z}/q\mathbb{Z}$ and $s \in S$.

Source: derived here, after [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
(Exercise 11.5(b), p. 459)][boneh2023graduate]. -/
theorem pubCpaAdvantage_cpaOfDdh (hg : g ^ q = 1) (D : G → G → G → S → Bool) :
    pubCpaAdvantage (scheme q g) (cpaOfDdh q g D) = ddhAdvantage q g D / 2 := by
  rw [pubCpaAdvantage_eq, pubCpaExp_cpaOfDdh_true g hg, pubCpaExp_cpaOfDdh_false g hg, advantage,
    ddhAdvantage, abs_sub_comm]
  rfl

end Converse

end ElGamal

end Cslib.Crypto.PublicKey
