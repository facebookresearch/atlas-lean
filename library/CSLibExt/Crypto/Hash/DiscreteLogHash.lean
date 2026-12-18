/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.HashFunction
public import CSLibExt.Crypto.Protocols.Commitment.Pedersen
public import CSLibExt.Crypto.PublicKey.Assumptions

/-!
# Collision-resistant hashing from the discrete logarithm

Let `G` be a commutative group, `q ≠ 0` a natural number and `g ∈ G`, with exponents in `ZMod q`
(`gpow g a = g ^ a.val`). The **discrete-logarithm hash family** `hashFamily q g` (Chaum, van Heijst
and Pfitzmann; Boneh and Shoup, Section 10.6.1) draws its key `h = g ^ α` for a uniform `α ∈ ZMod q`
and maps `(a, b) ∈ ZMod q × ZMod q` to `H_h(a, b) = g ^ a * h ^ b`. It is a Framework `HashFamily`,
with the collision game `Framework.collGame`. In the results below `q` is prime, `g ^ q = 1` and
`g ≠ 1` (for instance, `g` generates a group of prime order `q`, the setting of Boneh and Shoup),
and the discrete-logarithm experiment is `Assumptions.dlogGame`, whose algorithms are deterministic
functions of uniform coins in a finite nonempty type `S`.

* `isCollision_spec` (Fact 10.3): every collision `(a, b) ≠ (a', b')` of `H_{g ^ α}` has `b ≠ b'`
  and `α = (a - a') / (b' - b)`.
* `solver A`: the discrete-logarithm algorithm made from a collision finder `A` with coins in `S`.
  On `h` and coins `s` it runs `A` and outputs `(a - a') / (b' - b)` for the output
  `((a, b), (a', b'))` of `A`, with `0⁻¹ = 0` in `ZMod q`: Pedersen's `extract` applied to the two
  inputs. It runs `A` once, then subtracts, inverts and multiplies in `ZMod q`; the framework has no
  cost model, so the construction is explicit and no running time is stated.
* `collAdvantage_le_dlogGame` (Theorem 10.4, concrete form): if the coins of `A` are uniform on
  `S`, then `collAdvantage (hashFamily q g) A ≤ winProb (dlogGame q g (solver A))`. With
  probability `(q - 1)/q` the exponent `α` of the key is nonzero; the key then has the law of
  Pedersen parameter generation, and a collision for it is a Pedersen commitment `g ^ a * h ^ b`
  opened to two different messages `a ≠ a'` (`bindingWin_of_isCollision`), so
  `Pedersen.bindingAdvantage_le` bounds its probability. With probability `1/q` the key is `1`; a
  collision for it has `a = a'`, and `solver A` outputs `0`, the discrete logarithm of `1`. Boneh
  and Shoup state an equality (10.2); `solver A` always outputs an exponent, which may be right by
  chance even when `A` finds no collision, so the bound here is an inequality.
* `collisionResistant_of_dlog` states both, with the asymptotic theorem: for families of
  commutative groups `G n`, primes `q n`, elements `g n` with `g n ^ q n = 1` and `g n ≠ 1`, and
  finite nonempty coin types `S n`, indexed by the security parameter `n`, if every admissible
  family of discrete-logarithm algorithms with coins in `S n` has negligible advantage in
  `dlogGame` (the discrete-logarithm assumption), every admissible family of collision finders
  draws uniform coins in `S n`, and `solver` maps admissible families of collision finders to
  admissible families of algorithms, then the hash family is `Framework.CollisionResistant`
  relative to the admissible class. The admissible classes are parameters, as in
  `Framework.AsymptoticallySecure`: there is no polynomial-time model for probabilistic algorithms,
  and efficiency enters only through the hypothesis that `solver` preserves admissibility.

The hash and its collision resistance are due to Chaum, van Heijst and Pfitzmann. Under the
discrete-logarithm assumption in groups of prime order, their Lemma 2 (Section 3.5) shows that a
probabilistic polynomial-time algorithm finds a collision of `x ↦ g₁ ^ x₁ * ⋯ * gₙ ^ xₙ`, for a
random tuple of generators, only with negligible probability; their Lemma 4 (Section 3.7) takes
`(a, b) ↦ g₁ ^ a * g₂ ^ b`, for generators `g₁ ≠ g₂`, as a perfectly hiding commitment, collision
free by Lemma 2, which, they note, Pedersen proposed independently. There both generators are
random; here, as in Boneh and Shoup, `g` is fixed and `h = g ^ α` is random.

The group, `q` and `g` are fixed for each `n`; the asymptotic setting of Boneh and Shoup
(Section 10.5.2) also lets a parameter-generation algorithm choose them. As for every
`HashFamily`, no compression or efficiency condition is imposed
(`CSLibExt.Crypto.Framework.HashFunction`).

## References

* D. Chaum, E. van Heijst and B. Pfitzmann, *Cryptographically Strong Undeniable Signatures,
  Unconditionally Secure for the Signer*, CRYPTO '91, LNCS 576, Springer, 1992, pp. 470–484,
  Section 3.5 (Lemma 2) and Section 3.7 (Lemma 4).
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 10.5.2 and Section 10.6.1 (Fact 10.3 and Theorem 10.4).
-/

@[expose] public section

namespace Cslib.Crypto.DiscreteLogHash

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey Cslib.Crypto.PublicKey.Assumptions
open Cslib.Crypto.Protocols.Commitment
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply uniformOfFintype_prod)

/-! ### Probability lemmas -/

-- A test that holds whenever another one does succeeds at least as often.
private theorem winProb_map_le_of_imp {α : Type*} (μ : PMF α) {f f' : α → Bool}
    (h : ∀ a, f a = true → f' a = true) : winProb (μ.map f) ≤ winProb (μ.map f') := by
  simpa only [PMF.pure_bind] using Framework.winProb_bind_map_mono (PMF.pure ()) μ
    (f := fun _ => f) (g := fun _ => f') fun _ _ a ha => h a ha

-- Running an experiment on a uniform sample: `Pr[1]` is the average of the `Pr[1]` of its runs.
private theorem winProb_uniform_bind {Ω : Type*} [Fintype Ω] [Nonempty Ω] (F : Ω → PMF Bool) :
    winProb ((uniformOfFintype Ω).bind F) = (∑ ω, winProb (F ω)) / Fintype.card Ω := by
  rw [winProb, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun ω _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)]
  simp only [uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, winProb]
  rw [← Finset.mul_sum, inv_mul_eq_div]

/-! ### The hash family and the collision formula -/

section Concrete

variable {G : Type*} [CommGroup G] {q : ℕ}

variable (q) in
/-- **The discrete-logarithm hash family.** Let $G$ be a commutative group, $q \neq 0$ a natural
number and $g \in G$; for $u \in G$ and $a \in \mathbb{Z}/q$ write $u^a$ for $u^{\bar a}$, where
$\bar a$ is the representative of $a$ in $\{0, \dots, q - 1\}$. This keyed hash function draws its
key $h = g^{\alpha}$ for a uniform $\alpha \in \mathbb{Z}/q$, and maps
$(a, b) \in \mathbb{Z}/q \times \mathbb{Z}/q$ to $g^a h^b \in G$. Boneh and Shoup take $G$ cyclic of
prime order $q$ and generated by $g$; Chaum, van Heijst and Pfitzmann map $(a, b)$ to $g_1^a g_2^b$
for two generators $g_1 \neq g_2$ of a group of prime order.

Source: D. Chaum, E. van Heijst and B. Pfitzmann, *Cryptographically Strong Undeniable Signatures,
Unconditionally Secure for the Signer*, CRYPTO '91, LNCS 576, Springer, 1992, Section 3.7, Lemma 4.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 10.6.1. -/
noncomputable def hashFamily [NeZero q] (g : G) : HashFamily G (ZMod q × ZMod q) G where
  gen := (uniformOfFintype (ZMod q)).map (gpow g)
  hash h x := gpow g x.1 * gpow h x.2

-- The hash of `(a, b)` under the key `g ^ α` is `g ^ (a + α b)`.
theorem hash_gpow [NeZero q] {g : G} (hg : g ^ q = 1) (α : ZMod q) (x : ZMod q × ZMod q) :
    (hashFamily q g).hash (gpow g α) x = gpow g (x.1 + α * x.2) := by
  rw [gpow_add hg, gpow_mul hg]
  rfl

-- For `q` prime and `g ≠ 1` with `g ^ q = 1`, exponentiation from `g` is injective on `ZMod q`.
private theorem gpow_injective [Fact q.Prime] {g : G} (hg : g ^ q = 1) (hg1 : g ≠ 1) :
    Function.Injective (gpow g : ZMod q → G) := fun u v huv => by
  have h : gpow g (u - v) * gpow g v = gpow g v := by rw [← gpow_add hg, sub_add_cancel, huv]
  exact sub_eq_zero.mp (Pedersen.eq_zero_of_gpow_eq_one hg hg1 (mul_eq_right.mp h))

-- Boneh and Shoup, Fact 10.3: for `q` prime and `g ≠ 1` with `g ^ q = 1`, a collision
-- `(a, b) ≠ (a', b')` of the hash with key `g ^ α` has `b ≠ b'` and `α = (a - a') / (b' - b)`.
theorem isCollision_spec [Fact q.Prime] {g : G} (hg : g ^ q = 1) (hg1 : g ≠ 1) {α : ZMod q}
    {x x' : ZMod q × ZMod q} (hx : IsCollision ((hashFamily q g).hash (gpow g α)) (x, x')) :
    x.2 ≠ x'.2 ∧ α = (x.1 - x'.1) / (x'.2 - x.2) := by
  obtain ⟨hne, heq⟩ := hx
  change x ≠ x' at hne
  change (hashFamily q g).hash (gpow g α) x = (hashFamily q g).hash (gpow g α) x' at heq
  rw [hash_gpow hg, hash_gpow hg] at heq
  have h := gpow_injective hg hg1 heq
  have hb : x.2 ≠ x'.2 := fun hb => hne (Prod.ext (by rwa [hb, add_left_inj] at h) hb)
  refine ⟨hb, ?_⟩
  rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hb))]
  linear_combination -h

/-! ### The reduction -/

-- The discrete-logarithm algorithm made from a collision finder `A` (the wrapper in Boneh and
-- Shoup's proof of Theorem 10.4): on `h` and coins `s` it runs `A` and outputs
-- `(a - a') / (b' - b)` for the output `((a, b), (a', b'))` of `A`, with `0⁻¹ = 0` in `ZMod q`.
-- This is Pedersen's `extract` applied to the two inputs.
def solver {S : Type*} (A : CollisionFinder G (ZMod q × ZMod q) S) : G → S → ZMod q :=
  fun h s => Pedersen.extract (A.find h s).1.1 (A.find h s).1.2 (A.find h s).2.1 (A.find h s).2.2

-- For `q` prime and `g ≠ 1` with `g ^ q = 1`, the solver outputs `α` whenever `A` outputs a
-- collision for the key `g ^ α`.
theorem solver_eq_of_isCollision [Fact q.Prime] {g : G} (hg : g ^ q = 1) (hg1 : g ≠ 1)
    {S : Type*} (A : CollisionFinder G (ZMod q × ZMod q) S) {α : ZMod q} {s : S}
    (hA : IsCollision ((hashFamily q g).hash (gpow g α)) (A.find (gpow g α) s)) :
    solver A (gpow g α) s = α := by
  have h := (isCollision_spec (x := (A.find (gpow g α) s).1) (x' := (A.find (gpow g α) s).2) hg
    hg1 hA).2
  rw [div_eq_mul_inv] at h
  exact h.symm

variable (g : G) in
-- The binding adversary against Pedersen commitments made from a collision finder `A`: on `h` and
-- coins `r` it outputs the commitment `g ^ a * h ^ b` of the first input `(a, b)` of `A`, opened
-- as both inputs of `A`.
def bindingAdversary {R : Type*} (A : CollisionFinder G (ZMod q × ZMod q) R) :
    BindingAdversary G (ZMod q) G (ZMod q) R where
  coins := A.coins
  run h r := (Pedersen.commitValue g h (A.find h r).1.1 (A.find h r).1.2, (A.find h r).1,
    (A.find h r).2)

-- For `q` prime and `g ≠ 1` with `g ^ q = 1`, and a key `h` of Pedersen parameter generation
-- (`h = g ^ x` with `x ≠ 0`), a collision of the hash is a Pedersen commitment opened to two
-- different messages.
theorem bindingWin_of_isCollision [Fact q.Prime] [DecidableEq G] {g : G} (hg : g ^ q = 1)
    (hg1 : g ≠ 1) {R : Type*} (A : CollisionFinder G (ZMod q × ZMod q) R) {h : G}
    (hh : h ∈ (Pedersen.paramGen q g).support) {r : R}
    (hA : IsCollision ((hashFamily q g).hash h) (A.find h r)) :
    BindingWin (Pedersen.scheme q g h) ((bindingAdversary g A).run h r) := by
  obtain ⟨hne, heq⟩ := hA
  refine ⟨Pedersen.accepts_iff.mpr rfl, Pedersen.accepts_iff.mpr heq.symm, fun ha => hne ?_⟩
  change (A.find h r).1.1 = (A.find h r).2.1 at ha
  change gpow g (A.find h r).1.1 * gpow h (A.find h r).1.2 =
    gpow g (A.find h r).2.1 * gpow h (A.find h r).2.2 at heq
  rw [ha] at heq
  exact Prod.ext ha (gpow_injective (Pedersen.pow_eq_one_of_mem_support_paramGen hg hh)
    (Pedersen.ne_one_of_mem_support_paramGen hg hg1 hh) (mul_left_cancel heq))

/-! ### The concrete bound -/

-- Averaging over the uniform exponent `α` of the key `g ^ α`: `α = 0`, with the key `1`, has
-- probability `1/q`, and otherwise `α` is a uniform nonzero exponent, as in Pedersen parameter
-- generation.
private theorem winProb_gen_bind [Fact q.Prime] (g : G) (F : G → PMF Bool) :
    winProb (((uniformOfFintype (ZMod q)).map (gpow g)).bind F) =
      (winProb (F 1) + ((q : ℝ) - 1) * winProb ((Pedersen.paramGen q g).bind F)) / q := by
  classical
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hunits : ((Fintype.card (ZMod q)ˣ : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [ZMod.card_units, Nat.cast_sub (Fact.out : q.Prime).one_lt.le, Nat.cast_one]
  have hsum : ∑ a : ZMod q, winProb (F (gpow g a)) =
      winProb (F 1) + ∑ u : (ZMod q)ˣ, winProb (F (gpow g (u : ZMod q))) := by
    rw [Fintype.sum_eq_add_sum_compl 0, gpow_zero, Finset.compl_singleton]
    congr 1
    rw [Finset.sum_subtype (F := inferInstance) (p := fun a : ZMod q => a ≠ 0) _
      (fun a => by simp)]
    exact (Fintype.sum_equiv unitsEquivNeZero _ _ fun u => rfl).symm
  rw [PMF.bind_map, winProb_uniform_bind, Pedersen.paramGen, PMF.bind_map, winProb_uniform_bind,
    ZMod.card, hunits]
  simp only [Function.comp_apply]
  rw [hsum, mul_div_cancel₀ _ (by linarith : (q : ℝ) - 1 ≠ 0)]

-- The discrete-logarithm experiment draws the key `g ^ x`, then the coins.
private theorem dlogGame_eq_bind [NeZero q] [DecidableEq G] (g : G) {S : Type*} [Fintype S]
    [Nonempty S] (B : G → S → ZMod q) :
    dlogGame q g B = ((uniformOfFintype (ZMod q)).map (gpow g)).bind fun h =>
      (uniformOfFintype S).map fun s => decide (gpow g (B h s) = h) := by
  rw [dlogGame, ← uniformOfFintype_prod, PMF.map_bind, PMF.bind_map]
  congr 1
  funext a
  rw [PMF.map_comp]
  rfl

-- Boneh and Shoup, Theorem 10.4, concretely: for `q` prime and `g ≠ 1` with `g ^ q = 1`, a
-- collision finder `A` whose coins are uniform on `S` has collision advantage at most the
-- discrete-logarithm advantage of `solver A`. For a nonzero exponent the key has the law of
-- Pedersen parameter generation, where `Pedersen.bindingAdvantage_le` bounds the probability of a
-- collision; for the key `1` a collision has `a = a'`, and `solver A` outputs `0`.
theorem collAdvantage_le_dlogGame [Fact q.Prime] [DecidableEq G] {g : G} (hg : g ^ q = 1)
    (hg1 : g ≠ 1) {S : Type*} [Fintype S] [Nonempty S] (A : CollisionFinder G (ZMod q × ZMod q) S)
    (hA : A.coins = uniformOfFintype S) :
    collAdvantage (hashFamily q g) A ≤ winProb (dlogGame q g (solver A)) := by
  -- the key `1 = g ^ 0`
  have h1 : winProb (A.coins.map fun r =>
        decide (IsCollision ((hashFamily q g).hash 1) (A.find 1 r))) ≤
      winProb ((uniformOfFintype S).map fun s => decide (gpow g (solver A 1 s) = 1)) := by
    rw [hA]
    refine winProb_map_le_of_imp _ fun s hs => decide_eq_true ?_
    have hs' := of_decide_eq_true hs
    rw [← gpow_zero g (q := q)] at hs' ⊢
    rw [solver_eq_of_isCollision hg hg1 A hs']
  -- the keys of Pedersen parameter generation, through the binding of Pedersen commitments
  have hp : winProb ((Pedersen.paramGen q g).bind fun h => A.coins.map fun r =>
        decide (IsCollision ((hashFamily q g).hash h) (A.find h r))) ≤
      winProb ((Pedersen.paramGen q g).bind fun h => (uniformOfFintype S).map fun s =>
        decide (gpow g (solver A h s) = h)) := by
    calc _ ≤ Pedersen.bindingAdvantage q g (bindingAdversary g A) :=
          Framework.winProb_bind_map_mono _ _ fun h hh r hr =>
            decide_eq_true (bindingWin_of_isCollision hg hg1 A hh (of_decide_eq_true hr))
      _ ≤ Pedersen.dlAdvantage q g (Pedersen.reduction (bindingAdversary g A)) :=
          Pedersen.bindingAdvantage_le hg hg1 _
      _ = _ := by
          rw [Pedersen.dlAdvantage, Pedersen.dlGame]
          change winProb ((Pedersen.paramGen q g).bind fun h => A.coins.map fun r =>
            decide (gpow g (solver A h r) = h)) = _
          rw [hA]
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hgen : (hashFamily q g).gen = (uniformOfFintype (ZMod q)).map (gpow g) := rfl
  rw [collAdvantage, collGame, hgen, dlogGame_eq_bind, winProb_gen_bind, winProb_gen_bind]
  gcongr

end Concrete

/-! ### Collision resistance -/

section Asymptotic

variable {G : ℕ → Type*} [∀ n, CommGroup (G n)] [∀ n, DecidableEq (G n)] {q : ℕ → ℕ}
  [∀ n, Fact (q n).Prime] {g : (n : ℕ) → G n} (hg : ∀ n, g n ^ q n = 1) (hg1 : ∀ n, g n ≠ 1)
  (S : ℕ → Type*) [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]

include hg hg1 in
/-- **Collision-resistant hashing from the discrete logarithm.** For each $n \in \mathbb{N}$ let
$G_n$ be a commutative group, $q_n$ a prime and $g_n \in G_n$ with $g_n^{q_n} = 1$ and $g_n \neq 1$
(for instance a generator of a group $G_n$ of prime order $q_n$), and let $S_n$ be a finite
nonempty set; for $u \in G_n$ and $a \in \mathbb{Z}/q_n$ write $u^a$ for $u^{\bar a}$, where
$\bar a$ is the representative of $a$ in $\{0, \dots, q_n - 1\}$, and for $u \in \mathbb{Z}/q_n$
write $u^{-1}$ for its inverse in $\mathbb{Z}/q_n$, with $0^{-1} = 0$. The hash family $H$ at $n$
draws its key $h = g_n^{\alpha}$ for a uniform $\alpha \in \mathbb{Z}/q_n$, and maps
$(a, b) \in \mathbb{Z}/q_n \times \mathbb{Z}/q_n$ to $H_h(a, b) = g_n^a h^b$; a collision of $H_h$
is a pair of inputs $(a, b) \neq (a', b')$ with $H_h(a, b) = H_h(a', b')$. A collision finder $A$
with coins in $S_n$ draws its coins $s$ from a distribution on $S_n$ and maps a key $h \in G_n$ and
$s$ to a pair of inputs $A(h, s)$; its collision advantage is the probability that $A(h, s)$ is a
collision of $H_h$, for a key and coins drawn independently. The discrete-logarithm algorithm
$B_A$ made from $A$ maps $h \in G_n$ and $s \in S_n$ to $(a - a')(b' - b)^{-1}$, where
$((a, b), (a', b')) = A(h, s)$. The advantage of a discrete-logarithm algorithm $B$, which maps
$G_n \times S_n$ to $\mathbb{Z}/q_n$, is the probability that $g_n^{B(g_n^x, s)} = g_n^x$ for
$x \in \mathbb{Z}/q_n$ and $s \in S_n$ uniform and independent (the discrete-logarithm experiment).
A function of $n$ is negligible when for every $k$ it is at most $1/n^k$ for all large $n$. Then:

1. for all $n$ and $\alpha \in \mathbb{Z}/q_n$, every collision $(a, b) \neq (a', b')$ of
   $H_{g_n^{\alpha}}$ has $b \neq b'$ and $\alpha = (a - a')/(b' - b)$;
2. for all $n$ and every collision finder $A$ with coins uniform on $S_n$, the collision advantage
   of $A$ is at most the discrete-logarithm advantage of $B_A$;
3. take any class of admissible families $(A_n)_n$ of collision finders with coins in $S_n$, each
   $A_n$ with coins uniform on $S_n$, and any class of admissible families of discrete-logarithm
   algorithms with coins in $S_n$, such that the algorithms $(B_{A_n})_n$ made from an admissible
   family form an admissible family. If every admissible family of discrete-logarithm algorithms
   has negligible advantage (the discrete-logarithm assumption), then every admissible family of
   collision finders has negligible collision advantage: $H$ is collision resistant relative to
   that class.

The admissible classes stand for the efficient algorithms of the source: efficiency enters only
through the hypothesis that $(B_{A_n})_n$ is admissible when $(A_n)_n$ is, and $B_A$ runs $A$ once,
then subtracts, inverts and multiplies in $\mathbb{Z}/q_n$.

Source: D. Chaum, E. van Heijst and B. Pfitzmann, *Cryptographically Strong Undeniable Signatures,
Unconditionally Secure for the Signer*, CRYPTO '91, LNCS 576, Springer, 1992, Section 3.5, Lemma 2
(the case $n = 2$), and Section 3.7, Lemma 4.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 10.6.1, Fact 10.3 and Theorem 10.4. -/
theorem collisionResistant_of_dlog :
    (∀ n (α : ZMod (q n)) (x x' : ZMod (q n) × ZMod (q n)),
      IsCollision ((hashFamily (q n) (g n)).hash (gpow (g n) α)) (x, x') →
        x.2 ≠ x'.2 ∧ α = (x.1 - x'.1) / (x'.2 - x.2)) ∧
    (∀ n (A : CollisionFinder (G n) (ZMod (q n) × ZMod (q n)) (S n)),
      A.coins = uniformOfFintype (S n) →
        collAdvantage (hashFamily (q n) (g n)) A ≤ winProb (dlogGame (q n) (g n) (solver A))) ∧
    ∀ (AdmA : ((n : ℕ) → CollisionFinder (G n) (ZMod (q n) × ZMod (q n)) (S n)) → Prop)
      (AdmB : ((n : ℕ) → G n → S n → ZMod (q n)) → Prop),
      (∀ A, AdmA A → ∀ n, (A n).coins = uniformOfFintype (S n)) →
      (∀ A, AdmA A → AdmB fun n => solver (A n)) →
      AsymptoticallySecure
        (fun n (B : G n → S n → ZMod (q n)) => winProb (dlogGame (q n) (g n) B)) AdmB →
      CollisionResistant (fun n => hashFamily (q n) (g n)) S AdmA :=
  ⟨fun n _ _ _ hx => isCollision_spec (hg n) (hg1 n) hx,
    fun n A hA => collAdvantage_le_dlogGame (hg n) (hg1 n) A hA,
    fun _ _ hcoins hred hDL => AsymptoticallySecure.of_reduction (fun A n => solver (A n)) hred
      negligibleAdv_zero (fun A hA n => by
        rw [add_zero]
        exact collAdvantage_le_dlogGame (hg n) (hg1 n) (A n) (hcoins A hA n)) hDL⟩

end Asymptotic

end Cslib.Crypto.DiscreteLogHash
