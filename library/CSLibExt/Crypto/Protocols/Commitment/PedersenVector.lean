/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.HashFunction
public import CSLibExt.Crypto.Framework.Negligible
public import CSLibExt.Crypto.Protocols.Commitment.Pedersen
public import CSLibExt.Crypto.PublicKey.Assumptions

/-!
# Binding of Pedersen vector commitments from the discrete logarithm

Let `G` be a commutative group, `q` a prime and `g ∈ G` with `g ^ q = 1` and `g ≠ 1`, with
exponents in `ZMod q` (`gpow u a = u ^ a.val`). The **Pedersen vector commitment** with
generators `g₁, …, gₙ, h ∈ G` maps an opening `(a, r) ∈ (ZMod q)ⁿ × ZMod q` to
`commitValue gs h a r = h ^ r * ∏ i, gᵢ ^ aᵢ`.

* `commitFamily q n g`: the commitment as a Framework `HashFamily` whose key, the list of
  generators, is drawn by `keyGen q n g`: each generator is `g ^ x` for an independent uniform
  unit `x` of `ZMod q`, a uniform nonzero exponent for `q` prime. Its collision game
  `Framework.collGame` is the binding experiment: the adversary gets the generators and wins when
  it outputs two distinct openings with one commitment.
* `relation_of_isCollision`: two distinct openings `x ≠ x'` of one commitment give the nontrivial
  discrete-logarithm relation `commitValue gs h (a - a') (r - r') = 1` among the generators, for
  any generators with `gᵢ ^ q = h ^ q = 1`.
* `solver g A`: the discrete-logarithm algorithm made from a binding adversary `A`. Its coins are a
  place `j` among the `n + 1` generators, an exponent `xₒ ∈ (ZMod q)ˣ` for each place, and coins
  for `A`. On `y = 1` it outputs `0`. Otherwise it gives `A` the generators with `y` in place `j`
  and `g ^ xₒ` in every other place `o`, and from the two openings that `A` outputs, with
  difference `c`, it solves the relation `∑ₒ cₒ · logₒ = 0` for the logarithm of `y` (with
  `0⁻¹ = 0` in `ZMod q`).
* `collAdvantage_le_dlogAdvantage` (concrete form): if the coins of `A` are uniform on a finite
  nonempty `S`, the binding advantage of `A` is at most `(n + 1)` times the discrete-logarithm
  advantage of `solver g A` in `Assumptions.dlogGame`.
* `binding_of_dlog` states these, with the asymptotic theorem: under the discrete-logarithm
  assumption, the Pedersen vector commitment is binding (`Framework.CollisionResistant`) relative
  to admissible classes of adversary families, as in `DiscreteLogHash.collisionResistant_of_dlog`.

The binding statement is Lemma 2 of Chaum, van Heijst and Pfitzmann (§3.5): on the
discrete-logarithm assumption in groups of prime order, for fixed `n`, a probabilistic
polynomial-time algorithm given a random `n`-tuple of generators finds `X ≠ X'` with
`∏ gᵢ ^ xᵢ = ∏ gᵢ ^ x'ᵢ` only with negligible probability; here it is taken with the `n + 1`
generators `(g₁, …, gₙ, h)`. Their proof is by induction on `n` and states no concrete bound:
the reduction `solver`, its counting proof and the `(n + 1)` bound are derived here. The scalar
commitment `g ^ s * h ^ t` to one message, and its binding (two openings to `s ≠ s'` give
`log_g h = (s - s') / (t' - t)`), are Pedersen's (§3, Theorem 3.1); Chaum, van Heijst and
Pfitzmann (§3.7, Lemma 4) give the same two-generator commitment and note that Pedersen proposed
it independently. Bootle et al. define the discrete-logarithm relation assumption and state,
without proof, that it is equivalent to the discrete-logarithm assumption; they state the binding
of single-value Pedersen commitments from the discrete logarithm, and define the vector form. In
Bootle et al. the commitment key's generators are drawn as its key generation chooses (its
discrete-logarithm relation assumption draws them uniformly in the group), `h` is the fixed
generator `g`, and binding asks for two openings to different messages; here, as in the statement
below, the generators are uniform nonzero powers of `g` and binding asks for two distinct
openings. In the asymptotic statement the group, `q` and `g` are
fixed for each security parameter `k`, with no condition tying `q` to `k`; Bootle et al.
(Definition 1) let a group generator choose them, with `q` of bit length `k`.

## References

* [D. Chaum, E. van Heijst and B. Pfitzmann, *Cryptographically Strong Undeniable Signatures,
  Unconditionally Secure for the Signer* (§3.1, §3.5, Lemma 2, and §3.7,
  Lemma 4)][chaum1992undeniable]
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret Sharing*
  (§3, Theorem 3.1)][pedersen1992noninteractive]
* [J. Bootle, A. Cerulli, P. Chaidos, J. Groth and C. Petit, *Efficient Zero-Knowledge Arguments
  for Arithmetic Circuits in the Discrete Log Setting* (§2.1, Definitions 1 and 2, and §2.2,
  Definition 4)][bootle2016efficient]
* [B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille and G. Maxwell, *Bulletproofs: Short
  Proofs for Confidential Transactions and More* (§2) (not read; unverified)][bunz2018bulletproofs]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Commitment.PedersenVector

open Finset Cslib.Crypto.Framework Cslib.Crypto.PublicKey Cslib.Crypto.PublicKey.Assumptions
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_prod)

/-! ### The commitment -/

section Concrete

variable {G : Type*} [CommGroup G] {q n : ℕ}

/-- **The Pedersen vector commitment.** For a commutative group $G$, generators
$g_1, \dots, g_n, h \in G$, and an opening $(a, r)$ with $a = (a_1, \dots, a_n)$ and all entries in
$\mathbb{Z}/q$, the commitment is $h^r \prod_{i=1}^n g_i^{a_i}$, where $u^b$ means $u^{\bar b}$ for
the representative $\bar b$ of $b$ in $\{0, \dots, q - 1\}$.

Source: [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
Sharing* (§3, p. 131)][pedersen1992noninteractive], for one message: the commitment $g^s h^t$,
which is the case $n = 1$.

Source: [D. Chaum, E. van Heijst and B. Pfitzmann, *Cryptographically Strong Undeniable
Signatures, Unconditionally Secure for the Signer* (§3.1, p. 473, for the product
$g_1^{x_1} \cdots g_n^{x_n}$ of an $n$-tuple of group elements, and §3.7, Lemma 4, p. 479, for
the commitment $g_1^{a_1} g_2^{a_2}$)][chaum1992undeniable].

Source: [J. Bootle, A. Cerulli, P. Chaidos, J. Groth and C. Petit, *Efficient Zero-Knowledge
Arguments for Arithmetic Circuits in the Discrete Log Setting* (§2.2)][bootle2016efficient], with
$h = g$ the fixed generator of the group there.

Source: [B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille and G. Maxwell, *Bulletproofs:
Short Proofs for Confidential Transactions and More* (§2) (not read;
unverified)][bunz2018bulletproofs]. -/
def commitValue (gs : Fin n → G) (h : G) (a : Fin n → ZMod q) (r : ZMod q) : G :=
  gpow h r * ∏ i, gpow (gs i) (a i)

variable (q n) in
/-- **Generator sampling.** For $g$ in a commutative group and $q \neq 0$, draw independent
uniform exponents $x_o$ among the units of $\mathbb{Z}/q$ (for $q$ prime, the nonzero
residues), one for each of the $n + 1$ places
$o$ (written `some i` for $g_i$ and `none` for $h$), and output the generators
$g_i = g^{x_{\mathrm{some}\,i}}$ and $h = g^{x_{\mathrm{none}}}$. -/
noncomputable def keyGen [NeZero q] (g : G) : PMF ((Fin n → G) × G) :=
  (uniformOfFintype (Option (Fin n) → (ZMod q)ˣ)).map fun x =>
    (fun i => gpow g (x (some i) : ZMod q), gpow g (x none : ZMod q))

variable (q n) in
/-- **The Pedersen vector commitment as a keyed function.** Its key, the generators
$(g_1, \dots, g_n, h)$, is drawn by `keyGen q n g`, and it maps an opening $(a, r)$ to
$h^r \prod_{i=1}^n g_i^{a_i}$. A collision is a pair of distinct openings with one commitment, so
the collision experiment of this family is the binding experiment. -/
noncomputable def commitFamily [NeZero q] (g : G) :
    HashFamily ((Fin n → G) × G) ((Fin n → ZMod q) × ZMod q) G where
  gen := keyGen q n g
  hash k x := commitValue k.1 k.2 x.1 x.2

/-! ### Openings and relations -/

-- Exponentiation from a base of order dividing `q` sends sums to products.
private theorem gpow_sum [NeZero q] {u : G} (hu : u ^ q = 1) {ι : Type*} (s : Finset ι)
    (f : ι → ZMod q) : gpow u (∑ i ∈ s, f i) = ∏ i ∈ s, gpow u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, gpow_add hu, ih]

-- The commitment is additive in the opening.
private theorem commitValue_add [NeZero q] {gs : Fin n → G} {h : G} (hgs : ∀ i, gs i ^ q = 1)
    (hh : h ^ q = 1) (a a' : Fin n → ZMod q) (r r' : ZMod q) :
    commitValue gs h (a + a') (r + r') = commitValue gs h a r * commitValue gs h a' r' := by
  simp only [commitValue, Pi.add_apply, gpow_add hh, gpow_add (hgs _), prod_mul_distrib]
  ac_rfl

/-- **An opening collision is a discrete-logarithm relation.** For generators
$g_1, \dots, g_n, h$ of a commutative group with $g_i^q = h^q = 1$ and $q \neq 0$, two distinct
openings $(a, r) \neq (a', r')$ with the same Pedersen vector commitment give the nontrivial
relation $h^{r - r'} \prod_{i=1}^n g_i^{a_i - a'_i} = 1$: the exponent vector
$(a - a', r - r')$ is nonzero.

Source: [D. Chaum, E. van Heijst and B. Pfitzmann, *Cryptographically Strong Undeniable
Signatures, Unconditionally Secure for the Signer* (§3.5, Lemma 2, p. 477, whose collision of an
$n$-tuple of generators is a pair $X \neq X'$ with the same product, here for the $n + 1$
generators)][chaum1992undeniable].

Source: [J. Bootle, A. Cerulli, P. Chaidos, J. Groth and C. Petit, *Efficient Zero-Knowledge
Arguments for Arithmetic Circuits in the Discrete Log Setting* (§2.1, Definition 2, which calls
such a product a non-trivial discrete logarithm relation)][bootle2016efficient]; the implication
is derived here. -/
theorem relation_of_isCollision [NeZero q] {gs : Fin n → G} {h : G} (hgs : ∀ i, gs i ^ q = 1)
    (hh : h ^ q = 1) {x x' : (Fin n → ZMod q) × ZMod q}
    (hx : IsCollision (fun y : (Fin n → ZMod q) × ZMod q => commitValue gs h y.1 y.2) (x, x')) :
    x - x' ≠ 0 ∧ commitValue gs h (x - x').1 (x - x').2 = 1 := by
  obtain ⟨hne, heq⟩ := hx
  refine ⟨sub_ne_zero.mpr hne, ?_⟩
  have hadd := commitValue_add hgs hh (x - x').1 x'.1 (x - x').2 x'.2
  rw [Prod.fst_sub, Prod.snd_sub, sub_add_cancel, sub_add_cancel] at hadd
  change commitValue gs h x.1 x.2 = commitValue gs h x'.1 x'.2 at heq
  rw [Prod.fst_sub, Prod.snd_sub]
  rw [heq] at hadd
  exact (mul_eq_right.mp hadd.symm)

-- The coefficient of each place in the difference of two openings.
private def coeff (x x' : (Fin n → ZMod q) × ZMod q) (o : Option (Fin n)) : ZMod q :=
  o.elim (x.2 - x'.2) fun i => x.1 i - x'.1 i

-- With generators `g ^ eₒ`, a collision gives the linear relation `∑ₒ cₒ eₒ = 0`, and some
-- coefficient is nonzero.
private theorem sum_coeff_eq_zero [Fact q.Prime] {g : G} (hg : g ^ q = 1) (hg1 : g ≠ 1)
    (e : Option (Fin n) → ZMod q) {x x' : (Fin n → ZMod q) × ZMod q}
    (hx : IsCollision ((commitFamily q n g).hash
      (fun i => gpow g (e (some i)), gpow g (e none))) (x, x')) :
    (∃ o, coeff x x' o ≠ 0) ∧ ∑ o, coeff x x' o * e o = 0 := by
  have hgs : ∀ i, gpow g (e (some i)) ^ q = 1 := fun i => gpow_pow_eq_one hg _
  obtain ⟨hne, hrel⟩ := relation_of_isCollision hgs (gpow_pow_eq_one hg _) hx
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    refine hne (Prod.ext (funext fun i => ?_) ?_)
    · exact hc (some i)
    · exact hc none
  · simp only [commitValue, Prod.fst_sub, Prod.snd_sub, ← gpow_mul hg] at hrel
    rw [← gpow_sum hg, ← gpow_add hg] at hrel
    rw [Fintype.sum_option]
    have h0 := Pedersen.eq_zero_of_gpow_eq_one hg hg1 hrel
    simp only [coeff, Option.elim, Pi.sub_apply] at h0 ⊢
    rw [← h0, mul_comm]
    congr 1
    exact sum_congr rfl fun i _ => mul_comm _ _

/-! ### The reduction -/

variable [DecidableEq G] {S : Type*}

/-- **The discrete-logarithm algorithm made from a binding adversary.** Let $G$ be a commutative
group with $g \in G$, let $A$ be a binding adversary against `commitFamily q n g` with coins in
$S$, and number the places of the generators by $o \in \{\mathrm{none}\} \cup \{1, \dots, n\}$
(`none` for $h$). The algorithm's coins are a place $j$, an exponent
$x_o \in (\mathbb{Z}/q)^\times$ for every place, and coins $s \in S$. On input $y \in G$ it
outputs $0$ when $y = 1$. Otherwise it gives $A$ the generators with $y$ in place $j$ and $g^{x_o}$
in every other place $o$, obtains two openings $(a, r)$ and $(a', r')$, sets
$c_{\mathrm{none}} = r - r'$ and $c_i = a_i - a'_i$, and outputs
$-\big(\sum_{o \neq j} c_o x_o\big) c_j^{-1}$, with $0^{-1} = 0$ in $\mathbb{Z}/q$. -/
noncomputable def solver (g : G)
    (A : CollisionFinder ((Fin n → G) × G) ((Fin n → ZMod q) × ZMod q) S) :
    G → Option (Fin n) × (Option (Fin n) → (ZMod q)ˣ) × S → ZMod q := fun y t =>
  if y = 1 then 0 else
    let e : Option (Fin n) → G := fun o => if o = t.1 then y else gpow g (t.2.1 o : ZMod q);
    let p := A.find (fun i => e (some i), e none) t.2.2;
    let c : Option (Fin n) → ZMod q :=
      fun o => o.elim (p.1.2 - p.2.2) (fun i => p.1.1 i - p.2.1 i);
    -(∑ o, if o = t.1 then 0 else c o * (t.2.1 o : ZMod q)) * (c t.1)⁻¹

-- The solver outputs the exponent `x j` when its input is `g ^ x j`, its other exponents agree
-- with `x`, and the openings the adversary finds for the generators `g ^ xₒ` are a collision
-- whose coefficient at `j` is nonzero.
private theorem solver_spec [Fact q.Prime] {g : G} (hg : g ^ q = 1) (hg1 : g ≠ 1)
    (A : CollisionFinder ((Fin n → G) × G) ((Fin n → ZMod q) × ZMod q) S)
    (x : Option (Fin n) → (ZMod q)ˣ) (s : S)
    (hA : IsCollision ((commitFamily q n g).hash
      (fun i => gpow g (x (some i) : ZMod q), gpow g (x none : ZMod q)))
      (A.find (fun i => gpow g (x (some i) : ZMod q), gpow g (x none : ZMod q)) s))
    {j : Option (Fin n)}
    (hj : coeff (A.find (fun i => gpow g (x (some i) : ZMod q), gpow g (x none : ZMod q)) s).1
      (A.find (fun i => gpow g (x (some i) : ZMod q), gpow g (x none : ZMod q)) s).2 j ≠ 0)
    (u : (ZMod q)ˣ) :
    solver g A (gpow g (x j : ZMod q)) (j, Function.update x j u, s) = x j := by
  have hy : gpow g (x j : ZMod q) ≠ 1 := fun h =>
    (x j).ne_zero (Pedersen.eq_zero_of_gpow_eq_one hg hg1 h)
  have he : (fun o => if o = j then gpow g (x j : ZMod q)
      else gpow g ((Function.update x j u o : (ZMod q)ˣ) : ZMod q)) =
      fun o => gpow g (x o : ZMod q) := by
    funext o
    by_cases ho : o = j
    · subst ho; simp
    · simp [ho]
  have hk : ((fun i => if some i = j then gpow g (x j : ZMod q)
        else gpow g ((Function.update x j u (some i) : (ZMod q)ˣ) : ZMod q)),
      (if none = j then gpow g (x j : ZMod q)
        else gpow g ((Function.update x j u none : (ZMod q)ˣ) : ZMod q))) =
      ((fun i => gpow g (x (some i) : ZMod q)), gpow g (x none : ZMod q)) :=
    Prod.ext (funext fun i => congrFun he (some i)) (congrFun he none)
  simp only [solver, hy, ite_false]
  rw [hk]
  set p := A.find (fun i => gpow g (x (some i) : ZMod q), gpow g (x none : ZMod q)) s with hp
  have hrel := (sum_coeff_eq_zero hg hg1 (fun o => (x o : ZMod q)) hA).2
  change (-∑ o, if o = j then 0
      else coeff p.1 p.2 o * ((Function.update x j u o : (ZMod q)ˣ) : ZMod q)) *
      (coeff p.1 p.2 j)⁻¹ = x j
  have hsum : (∑ o, if o = j then 0
      else coeff p.1 p.2 o * ((Function.update x j u o : (ZMod q)ˣ) : ZMod q)) =
      -(coeff p.1 p.2 j * (x j : ZMod q)) := by
    have hpt : ∀ o, (if o = j then 0
        else coeff p.1 p.2 o * ((Function.update x j u o : (ZMod q)ˣ) : ZMod q)) =
        coeff p.1 p.2 o * (x o : ZMod q) -
          if o = j then coeff p.1 p.2 j * (x j : ZMod q) else 0 := by
      intro o
      by_cases ho : o = j
      · subst ho; simp
      · simp [ho]
    rw [sum_congr rfl fun o _ => hpt o, sum_sub_distrib, hrel, Fintype.sum_ite_eq', zero_sub]
  rw [hsum, neg_neg, mul_comm (coeff p.1 p.2 j), mul_assoc, mul_inv_cancel₀ hj, mul_one]

/-- **Binding of Pedersen vector commitments from the discrete logarithm, concretely.** Let $G$ be
a commutative group, $q$ a prime and $g \in G$ with $g^q = 1$ and $g \neq 1$ (for instance a
generator of a group of prime order $q$), let $n \in \mathbb{N}$ ($n = 0$ included) and let $S$ be
a finite nonempty set. Let $A$ be a binding adversary with coins uniform on $S$: from the
generators $(g_1, \dots, g_n, h)$ of `keyGen q n g` (each $g^x$ for an independent uniform
nonzero $x \in \mathbb{Z}/q$) and its coins it outputs two openings, and its binding advantage is
the probability that they are distinct, $(a, r) \neq (a', r')$, with one commitment,
$h^r \prod_i g_i^{a_i} = h^{r'} \prod_i g_i^{a'_i}$. Then this advantage is at most $n + 1$ times
the discrete-logarithm advantage of the algorithm $B$ = `solver g A`: the probability that
$g^{B(g^w, t)} = g^w$ for $w \in \mathbb{Z}/q$ and coins $t$ of $B$ uniform and independent.

The bound and its proof are derived here. -/
theorem collAdvantage_le_dlogAdvantage [Fact q.Prime] {g : G} (hg : g ^ q = 1) (hg1 : g ≠ 1)
    [Fintype S] [Nonempty S]
    (A : CollisionFinder ((Fin n → G) × G) ((Fin n → ZMod q) × ZMod q) S)
    (hA : A.coins = uniformOfFintype S) :
    collAdvantage (commitFamily q n g) A ≤ (n + 1) * dlogAdvantage q g (solver g A) := by
  classical
  set X := Option (Fin n) → (ZMod q)ˣ
  -- the generators of exponent vector `x`
  set K : X → (Fin n → G) × G :=
    fun x => (fun i => gpow g (x (some i) : ZMod q), gpow g (x none : ZMod q)) with hK
  -- the binding experiment as a uniform sample of `(x, s)`
  set P : X × S → Bool := fun ω =>
    decide (IsCollision ((commitFamily q n g).hash (K ω.1)) (A.find (K ω.1) ω.2)) with hP
  have hgame : collGame (commitFamily q n g) A = (uniformOfFintype (X × S)).map P := by
    rw [collGame, ← uniformOfFintype_prod, PMF.map_bind]
    change ((uniformOfFintype X).map K).bind _ = _
    rw [PMF.bind_map, hA]
    congr 1
    funext x
    rw [PMF.map_comp]
    rfl
  set Q : ZMod q × (Option (Fin n) × X × S) → Bool := fun ω =>
    decide (gpow g (solver g A (gpow g ω.1) ω.2) = gpow g ω.1) with hQ
  rw [collAdvantage, hgame, winProb_map_uniform, dlogAdvantage, dlogGame, winProb_map_uniform]
  -- the injection of `(collisions × units) ⊕ (all samples)` into the solver's successes
  have hcoeff : ∀ w : {ω : X × S // P ω = true},
      ∃ j, coeff (A.find (K w.1.1) w.1.2).1 (A.find (K w.1.1) w.1.2).2 j ≠ 0 := fun w =>
    (sum_coeff_eq_zero hg hg1 (fun o => (w.1.1 o : ZMod q)) (of_decide_eq_true w.2)).1
  choose J hJ using hcoeff
  let ψ : {ω : X × S // P ω = true} × (ZMod q)ˣ ⊕ X × S →
      {ω : ZMod q × (Option (Fin n) × X × S) // Q ω = true} :=
    Sum.elim
      (fun p => ⟨((p.1.1.1 (J p.1) : ZMod q), (J p.1, Function.update p.1.1.1 (J p.1) p.2,
        p.1.1.2)), decide_eq_true (by
          rw [solver_spec hg hg1 A p.1.1.1 p.1.1.2 (of_decide_eq_true p.1.2) (hJ p.1)])⟩)
      (fun p => ⟨(0, (none, p.1, p.2)), decide_eq_true (by simp [solver])⟩)
  have hψ : Function.Injective ψ := by
    rintro (⟨w, u⟩ | ⟨x, s⟩) (⟨w', u'⟩ | ⟨x', s'⟩) hab <;>
      simp only [ψ, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at hab
    · have h1 := hab.1
      have h2 := hab.2.1
      have h3 := hab.2.2.1
      have h4 := hab.2.2.2
      have hx : w.1.1 = w'.1.1 := by
        funext o
        by_cases ho : o = J w
        · subst ho
          rw [← h2] at h1
          exact Units.ext h1
        · have := congrFun h3 o
          rw [← h2, Function.update_of_ne ho, Function.update_of_ne ho] at this
          exact this
      have hw : w = w' := Subtype.ext (Prod.ext hx h4)
      subst hw
      have hu := congrFun h3 (J w)
      simp only [Function.update_self] at hu
      rw [hu]
    · exact absurd hab.1 (w.1.1 (J w)).ne_zero
    · exact absurd hab.1.symm (w'.1.1 (J w')).ne_zero
    · rw [hab.2.2.1, hab.2.2.2]
  have hcard := Fintype.card_le_of_injective ψ hψ
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype,
    ZMod.card_units] at hcard
  set M := (univ.filter fun ω : X × S => P ω = true).card
  set W := (univ.filter fun ω : ZMod q × (Option (Fin n) × X × S) => Q ω = true).card
  set N := Fintype.card (X × S)
  have hMN : M ≤ N := card_le_univ _
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
  have hqM : q * M ≤ W := by
    have : q * M = M * (q - 1) + M := by
      conv_lhs => rw [← Nat.sub_add_cancel hq]
      ring
    have hN : Fintype.card X * Fintype.card S = N := (Fintype.card_prod X S).symm
    omega
  have hcardT : Fintype.card (ZMod q × (Option (Fin n) × X × S)) = q * ((n + 1) * N) := by
    simp only [N, Fintype.card_prod, ZMod.card, Fintype.card_option, Fintype.card_fin]
  rw [hcardT]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hqM' : (q : ℝ) * M ≤ W := by exact_mod_cast hqM
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    show ((n : ℝ) + 1) * ((W : ℝ) / (q * ((n + 1) * N))) = W / (q * N) by
      field_simp,
    div_le_div_iff₀ hNpos (mul_pos hqpos hNpos)]
  nlinarith

end Concrete

/-! ### Binding -/

section Asymptotic

variable {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, DecidableEq (G k)] {q : ℕ → ℕ}
  [∀ k, Fact (q k).Prime] {g : (k : ℕ) → G k} (hg : ∀ k, g k ^ q k = 1) (hg1 : ∀ k, g k ≠ 1)
  (n : ℕ) (S : ℕ → Type*) [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]

include hg hg1 in
/-- **Binding of Pedersen vector commitments from the discrete logarithm.** For each security
parameter $k \in \mathbb{N}$ let $G_k$ be a commutative group, $q_k$ a prime and $g_k \in G_k$
with $g_k^{q_k} = 1$ and $g_k \neq 1$ (for instance a generator of a group $G_k$ of prime order
$q_k$), and let $S_k$ be a finite nonempty set; fix $n \in \mathbb{N}$ ($n = 0$ included). For
$u \in G_k$ and $b \in \mathbb{Z}/q_k$ write $u^b$ for $u^{\bar b}$, where $\bar b$ is the
representative of $b$ in $\{0, \dots, q_k - 1\}$. The Pedersen vector commitment with generators
$g_1, \dots, g_n, h \in G_k$ maps an opening $(a, r) \in (\mathbb{Z}/q_k)^n \times \mathbb{Z}/q_k$
to $h^r \prod_{i=1}^n g_i^{a_i}$. In the binding experiment at $k$ the generators are $g_k^{x}$
for independent uniform nonzero exponents $x \in \mathbb{Z}/q_k$, one per generator; a binding
adversary $A$ with coins in $S_k$ draws coins $s$ from a distribution on $S_k$ and maps the
generators and $s$ to two openings, and its binding advantage is the probability that they are
distinct with one commitment. The advantage of a discrete-logarithm algorithm $B$, which maps
$G_k$ and coins in a finite nonempty set to $\mathbb{Z}/q_k$, is the probability that
$g_k^{B(g_k^w, t)} = g_k^w$ for $w \in \mathbb{Z}/q_k$ and coins $t$ uniform and independent; the
algorithm `solver (g k) A` made from $A$ is described there. A function of $k$ is negligible when
for every $c$ it is at most $1/k^c$ for all large $k$. Then:

1. for every $k$ and all generators $g_1, \dots, g_n, h \in G_k$ with $g_i^{q_k} = h^{q_k} = 1$,
   two distinct openings $(a, r) \neq (a', r')$ with one commitment give the nontrivial relation
   $h^{r - r'} \prod_i g_i^{a_i - a'_i} = 1$, with $(a - a', r - r') \neq 0$;
2. for every $k$ and every binding adversary $A$ with coins uniform on $S_k$, its binding
   advantage is at most $n + 1$ times the discrete-logarithm advantage of `solver (g k) A`;
3. take any class of admissible families $(A_k)_k$ of binding adversaries with coins in $S_k$,
   each $A_k$ with coins uniform on $S_k$, and any class of admissible families of
   discrete-logarithm algorithms with the coins of `solver`, such that the algorithms
   $(\mathtt{solver}\,(g_k)\,A_k)_k$ made from an admissible family form an admissible family. If
   every admissible family of discrete-logarithm algorithms has negligible advantage (the
   discrete-logarithm assumption), then every admissible family of binding adversaries has
   negligible binding advantage: the Pedersen vector commitment is binding relative to that
   class (`Framework.CollisionResistant`).

The admissible classes stand for the probabilistic polynomial-time algorithms of Chaum, van
Heijst and Pfitzmann (Lemma 2) and the non-uniform polynomial-time adversaries of Bootle et al.
(Definitions 1, 2 and 4): efficiency enters only through the hypothesis that the solvers of an
admissible family form an admissible family; the solver runs $A$ once, with $n$ exponentiations
and field operations in $\mathbb{Z}/q_k$. The group, $q_k$ and $g_k$ are fixed for each $k$, with
no condition tying $q_k$ to $k$; Bootle et al. (Definition 1) let a group generator choose them,
with $q_k$ of bit length $k$.

Source: [D. Chaum, E. van Heijst and B. Pfitzmann, *Cryptographically Strong Undeniable
Signatures, Unconditionally Secure for the Signer* (§3.5, Lemma 2, p. 477, for item 3 with the
$n + 1$ generators: for fixed $n$, a probabilistic polynomial-time algorithm given a random
$n$-tuple of generators of a group of prime order finds a collision only with negligible
probability, on the discrete-logarithm assumption of §3.1)][chaum1992undeniable]. Their proof is
by induction on $n$ and states no concrete bound.

Source: [J. Bootle, A. Cerulli, P. Chaidos, J. Groth and C. Petit, *Efficient Zero-Knowledge
Arguments for Arithmetic Circuits in the Discrete Log Setting* (§2.1, Definition 1 for the
discrete-logarithm assumption, Definition 2 for the discrete-logarithm relation assumption, which
§2.1 states without proof to be equivalent to it; §2.2 for the vector commitment, with $h = g$
(§2.2 does not say how its generators are drawn; Definition 2 draws them uniformly in the group),
Definition 4 for binding with distinct messages, and the remark that breaking the binding of
Pedersen commitments corresponds to breaking the discrete-logarithm
assumption)][bootle2016efficient]. The reduction, the bound in item 2 and the proofs are derived
here.

Source: [B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille and G. Maxwell, *Bulletproofs:
Short Proofs for Confidential Transactions and More* (§2) (not read;
unverified)][bunz2018bulletproofs]. -/
theorem binding_of_dlog :
    (∀ k (gs : Fin n → G k) (h : G k), (∀ i, gs i ^ q k = 1) → h ^ q k = 1 →
      ∀ x x' : (Fin n → ZMod (q k)) × ZMod (q k),
        IsCollision (fun y : (Fin n → ZMod (q k)) × ZMod (q k) => commitValue gs h y.1 y.2)
          (x, x') →
        x - x' ≠ 0 ∧ commitValue gs h (x - x').1 (x - x').2 = 1) ∧
    (∀ k (A : CollisionFinder ((Fin n → G k) × G k) ((Fin n → ZMod (q k)) × ZMod (q k)) (S k)),
      A.coins = uniformOfFintype (S k) →
        collAdvantage (commitFamily (q k) n (g k)) A ≤
          (n + 1) * dlogAdvantage (q k) (g k) (solver (g k) A)) ∧
    ∀ (AdmA : ((k : ℕ) →
        CollisionFinder ((Fin n → G k) × G k) ((Fin n → ZMod (q k)) × ZMod (q k)) (S k)) → Prop)
      (AdmB : ((k : ℕ) →
        G k → Option (Fin n) × (Option (Fin n) → (ZMod (q k))ˣ) × S k → ZMod (q k)) → Prop),
      (∀ A, AdmA A → ∀ k, (A k).coins = uniformOfFintype (S k)) →
      (∀ A, AdmA A → AdmB fun k => solver (g k) (A k)) →
      AsymptoticallySecure
        (fun k (B : G k → Option (Fin n) × (Option (Fin n) → (ZMod (q k))ˣ) × S k →
          ZMod (q k)) => dlogAdvantage (q k) (g k) B) AdmB →
      CollisionResistant (fun k => commitFamily (q k) n (g k)) S AdmA := by
  refine ⟨fun k _ _ hgs hh _ _ hx => relation_of_isCollision hgs hh hx,
    fun k A hA => collAdvantage_le_dlogAdvantage (hg k) (hg1 k) A hA, ?_⟩
  intro AdmA AdmB hcoins hred hDL A hA
  exact ((hDL _ (hred A hA)).const_mul (a := (n + 1 : ℝ)) (by positivity)).mono fun k =>
    collAdvantage_le_dlogAdvantage (hg k) (hg1 k) (A k) (hcoins A hA k)

end Asymptotic

end Cslib.Crypto.Protocols.Commitment.PedersenVector
