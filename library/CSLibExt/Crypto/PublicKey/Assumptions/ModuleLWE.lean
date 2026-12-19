/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import MathlibExt.RingTheory.Polynomial.Negacyclic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Decision Module-LWE

The decision Module-LWE problem over the negacyclic ring `R_q = ℤ_q[X]/(X^n + 1)`
(`NegacyclicRing (ZMod q) n`) and the decision Module-LWE assumption, as experiments `PMF Bool`
in the style of `CSLibExt.Crypto.PublicKey.Assumptions.LWE`: every distinguisher is a
deterministic function of its uniformly random coins in a finite nonempty type `S`, and the
decision problem is measured by the distinguishing `advantage`.

The parameters are the ring degree `n ≥ 1` (`NeZero n`), the modulus `q ≥ 1` (`NeZero q`), the
number `m` of samples, the module rank `d`, a secret law `χs` on `R_q^d` and an error law `χe` on
`R_q^m`. Both laws are arbitrary distributions on vectors: their entries need not be independent
or identically distributed.

* `mlweReal χs χe D`, `mlweRand D`, `mlweAdvantage χs χe D`: the distinguisher `D` gets
  `(A, A *ᵥ s + e)` in the real experiment, with `A` uniform in `R_q^(m × d)`, `s ∼ χs` and
  `e ∼ χe` independent, and `(A, u)` for a uniform `u ∈ R_q^m` in the random one; its advantage
  is `|Pr[D = 1 | real] - Pr[D = 1 | random]|`.
* `DecisionModuleLWE`: the decision Module-LWE assumption for parameter families indexed by a
  security parameter `κ`, with `m κ ≥ 1` and `d κ ≥ 1`: every admissible distinguisher family has
  negligible advantage, an instance of `Framework.AsymptoticallySecure`. The bounds `m κ ≥ 1` and
  `d κ ≥ 1` are arguments that the definition does not use: they restrict it to the parameters of
  the sources.

The experiments are defined for every `m` and `d`. For `m = 0` both experiments give the
distinguisher the empty matrix and the empty vector, so every distinguisher has advantage `0`; for
`d = 0` the product `A *ᵥ s` is `0`, so the real sample is `(A, e)`; for `q = 1` the ring `R_q` has
one element and every distinguisher has advantage `0` (the tests prove the two zero advantages).

**Efficiency.** As in `CSLibExt.Crypto.PublicKey.Assumptions.LWE`, there is no model of
probabilistic polynomial-time algorithms on these types: the class `Admissible` of distinguisher
families is a parameter of `DecisionModuleLWE`. The intended admissible families are those
computed by one probabilistic algorithm running in time polynomial in the security parameter.
`DecisionModuleLWE` holds vacuously when no family is admissible.

## References

* [A. Langlois and D. Stehlé, *Worst-case to average-case reductions for module lattices*
  (§4.1, Definition 4.6 and the matrix form after it, p. 16 of the authors'
  copy)][langlois2015module].
* [R. Avanzi et al., *CRYSTALS-Kyber: Algorithm Specifications and Supporting Documentation
  (version 3.02)* (§1.1, pp. 4 and 7; §4.3, p. 19)][avanzi2021kyber].
* [V. Lyubashevsky, C. Peikert and O. Regev, *On ideal lattices and learning with errors over
  rings*][lyubashevsky2010ideal] (not read; unverified), and its full version
  [V. Lyubashevsky, C. Peikert and O. Regev, *On ideal lattices and learning with errors over
  rings* (§1.1, pp. 3–4; §3, Definitions 3.1 and 3.3, p. 18)][lyubashevsky2013ideal].
-/

@[expose] public section

open scoped Matrix

namespace Cslib.Crypto.PublicKey.Assumptions

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)

variable {n q m d : ℕ} [NeZero n] [NeZero q] {S : Type*} [Fintype S] [Nonempty S]

/-- **Real Module-LWE experiment.** Let $n \ge 1$, $q \ge 1$, $m$ and $d$ be natural numbers, let
$R_q = \mathbb{Z}_q[X]/(X^n+1)$, and let $\chi_s$ and $\chi_e$ be probability distributions on
$R_q^d$ and on $R_q^m$ (the secret law and the error law, arbitrary distributions on vectors). Let
a distinguisher map a matrix in $R_q^{m \times d}$, a vector in $R_q^m$ and coins in a finite
nonempty set $S$ to a bit. The real Module-LWE experiment draws $\mathbf{A} \in R_q^{m \times d}$
and the coins uniformly, the secret $\mathbf{s} \in R_q^d$ from $\chi_s$ and the error
$\mathbf{e} \in R_q^m$ from $\chi_e$, all independently, and outputs the distinguisher's bit on
$(\mathbf{A}, \mathbf{A}\mathbf{s} + \mathbf{e})$ and the coins.

Source: [R. Avanzi et al., *CRYSTALS-Kyber: Algorithm Specifications and Supporting
Documentation (version 3.02)* (§4.3, p. 19)][avanzi2021kyber], the first experiment of the
advantage $\mathrm{Adv}^{\mathrm{mlwe}}_{m,k,\eta}$, there with $n = 256$, $q = 3329$, $d = k$ and
the secret and error coefficients drawn independently from the centered binomial distribution
$B_\eta$; [A. Langlois and D. Stehlé, *Worst-case to average-case reductions for module lattices*
(§4.1, Definition 4.6 and the matrix form after it, p. 16 of the authors'
copy)][langlois2015module],
for Module-LWE samples with a uniform $\mathbf{a}_i$ and their $m$ samples as the rows of a matrix;
there the ring is the ring of integers $R$ of a number field, the secret is uniform in
$(R^\vee_q)^d$, a sample is
$(\mathbf{a}_i, \frac{1}{q}\langle \mathbf{a}_i, \mathbf{s} \rangle + e_i)$ with its second
component on the torus $K_{\mathbb{R}}/R^\vee$, and in the decision version one error
distribution, drawn from a distribution over error distributions, serves for all samples. The
second component in $R_q$, without the scaling by $1/q$, and arbitrary secret and error laws are
this definition's conventions. -/
noncomputable def mlweReal (χs : PMF (Fin d → NegacyclicRing (ZMod q) n))
    (χe : PMF (Fin m → NegacyclicRing (ZMod q) n))
    (D : Matrix (Fin m) (Fin d) (NegacyclicRing (ZMod q) n) →
      (Fin m → NegacyclicRing (ZMod q) n) → S → Bool) : PMF Bool :=
  (uniformOfFintype (Matrix (Fin m) (Fin d) (NegacyclicRing (ZMod q) n) × S)).bind fun ω =>
    χs.bind fun s => χe.map fun e => D ω.1 (ω.1 *ᵥ s + e) ω.2

/-- **Random Module-LWE experiment.** Let $n \ge 1$, $q \ge 1$, $m$ and $d$ be natural numbers and
let $R_q = \mathbb{Z}_q[X]/(X^n+1)$. Let a distinguisher map a matrix in $R_q^{m \times d}$, a
vector in $R_q^m$ and coins in a finite nonempty set $S$ to a bit. The random Module-LWE
experiment draws $\mathbf{A} \in R_q^{m \times d}$, $\mathbf{u} \in R_q^m$ and the coins uniformly
and independently, and outputs the distinguisher's bit on $(\mathbf{A}, \mathbf{u})$ and the coins.

Source: [R. Avanzi et al., *CRYSTALS-Kyber: Algorithm Specifications and Supporting
Documentation (version 3.02)* (§4.3, p. 19)][avanzi2021kyber], the second experiment of the
advantage $\mathrm{Adv}^{\mathrm{mlwe}}_{m,k,\eta}$, there with $n = 256$, $q = 3329$ and $d = k$;
[A. Langlois and D. Stehlé, *Worst-case to average-case reductions for module lattices* (§4.1,
Definition 4.6, p. 16 of the authors' copy)][langlois2015module], for uniform samples, there over
the ring of integers $R$ of a number field with the second component uniform on the torus
$K_{\mathbb{R}}/R^\vee$. The second component uniform in $R_q$ is this definition's convention. -/
noncomputable def mlweRand
    (D : Matrix (Fin m) (Fin d) (NegacyclicRing (ZMod q) n) →
      (Fin m → NegacyclicRing (ZMod q) n) → S → Bool) : PMF Bool :=
  (uniformOfFintype (Matrix (Fin m) (Fin d) (NegacyclicRing (ZMod q) n) ×
    (Fin m → NegacyclicRing (ZMod q) n) × S)).map fun ω => D ω.1 ω.2.1 ω.2.2

/-- **Decision Module-LWE advantage.** Let $n \ge 1$, $q \ge 1$, $m$ and $d$ be natural numbers,
let $R_q = \mathbb{Z}_q[X]/(X^n+1)$, and let $\chi_s$ and $\chi_e$ be probability distributions on
$R_q^d$ and on $R_q^m$. Let a distinguisher $D$ map a matrix in $R_q^{m \times d}$, a vector in
$R_q^m$ and coins in a finite nonempty set $S$ to a bit. Its decision Module-LWE advantage is the
real number $|p_{\mathrm{real}} - p_{\mathrm{rand}}|$, where $p_{\mathrm{real}}$ is the
probability that $D$ outputs $1$ on $(\mathbf{A}, \mathbf{A}\mathbf{s} + \mathbf{e})$ and
$p_{\mathrm{rand}}$ the probability that it outputs $1$ on $(\mathbf{A}, \mathbf{u})$; here
$\mathbf{A} \in R_q^{m \times d}$, $\mathbf{u} \in R_q^m$ and the coins are uniform,
$\mathbf{s} \sim \chi_s$ and $\mathbf{e} \sim \chi_e$, all independently.

Source: [R. Avanzi et al., *CRYSTALS-Kyber: Algorithm Specifications and Supporting
Documentation (version 3.02)* (§4.3, p. 19)][avanzi2021kyber], the advantage
$\mathrm{Adv}^{\mathrm{mlwe}}_{m,k,\eta}$, written there as the absolute value of the difference of
the two probabilities, there with $n = 256$, $q = 3329$, $d = k$ and the
secret and error coefficients drawn independently from the centered binomial distribution
$B_\eta$. Arbitrary secret and error laws are this definition's generalization. -/
noncomputable def mlweAdvantage (χs : PMF (Fin d → NegacyclicRing (ZMod q) n))
    (χe : PMF (Fin m → NegacyclicRing (ZMod q) n))
    (D : Matrix (Fin m) (Fin d) (NegacyclicRing (ZMod q) n) →
      (Fin m → NegacyclicRing (ZMod q) n) → S → Bool) : ℝ :=
  advantage (mlweReal χs χe D) (mlweRand D)

/-- **Decision Module-LWE assumption.** Let $n$, $q$, $m$ and $d$ be functions of a security
parameter $\kappa$ with $n(\kappa) \ge 1$, $q(\kappa) \ge 1$, $m(\kappa) \ge 1$ and
$d(\kappa) \ge 1$, let $R_{q(\kappa)} = \mathbb{Z}_{q(\kappa)}[X]/(X^{n(\kappa)}+1)$, and let
$\chi_{s,\kappa}$ and $\chi_{e,\kappa}$ be probability distributions on $R_{q(\kappa)}^{d(\kappa)}$
and on $R_{q(\kappa)}^{m(\kappa)}$ (the secret and error laws, arbitrary distributions on vectors).
A distinguisher $D$ for $\kappa$ maps a matrix in $R_{q(\kappa)}^{m(\kappa) \times d(\kappa)}$, a
vector in $R_{q(\kappa)}^{m(\kappa)}$ and coins in a finite nonempty set $S_\kappa$ to a bit. The
real Module-LWE game gives it $(\mathbf{A}, \mathbf{A}\mathbf{s} + \mathbf{e})$ with $\mathbf{A}$
uniform, $\mathbf{s} \sim \chi_{s,\kappa}$ and $\mathbf{e} \sim \chi_{e,\kappa}$; the random game
gives it $(\mathbf{A}, \mathbf{u})$ with $\mathbf{A}$ and $\mathbf{u}$ uniform; in both the coins
are uniform and all draws are independent. Its decision Module-LWE advantage is
$|\Pr[D = 1 \text{ in the real game}] - \Pr[D = 1 \text{ in the random game}]|$. Fix a class of
admissible distinguisher families, each giving one distinguisher $D_\kappa$ for every $\kappa$.
The decision Module-LWE assumption holds for these parameters, laws and class when every admissible
family has negligible advantage $\kappa \mapsto \mathrm{adv}(D_\kappa)$. The class is a parameter,
an arbitrary predicate on families, so this definition does not state the probabilistic
polynomial-time assumption of the sources: that assumption is its instance in which the class
consists exactly of the families computed by one probabilistic algorithm running in time
polynomial in $\kappa$, and that instance is not stated here, since the framework has no model of
such algorithms on these types. The assumption holds vacuously when no family is admissible. The
bounds
$m(\kappa) \ge 1$ and $d(\kappa) \ge 1$ are arguments that the definition does not use: they
restrict it to the parameters of the sources.

Source: [A. Langlois and D. Stehlé, *Worst-case to average-case reductions for module lattices*
(§4.1, Definition 4.6 and the matrix form after it, p. 16 of the authors'
copy)][langlois2015module],
for the decision Module-LWE problem of distinguishing Module-LWE samples from uniform ones, there
over the ring of integers $R$ of a number field, with a uniform secret in $(R^\vee_q)^d$, samples
$(\mathbf{a}_i, \frac{1}{q}\langle \mathbf{a}_i, \mathbf{s} \rangle + e_i)$ with second component on
the torus $K_{\mathbb{R}}/R^\vee$, one error distribution, drawn from a distribution over error
distributions, for all samples, and arbitrarily many samples.
[R. Avanzi et al., *CRYSTALS-Kyber: Algorithm Specifications and Supporting Documentation
(version 3.02)* (§1.1, p. 4; §4.3, p. 19)][avanzi2021kyber], for the ring
$R_q = \mathbb{Z}_q[X]/(X^n+1)$ and the games and advantage
$\mathrm{Adv}^{\mathrm{mlwe}}_{m,k,\eta}$ in matrix form (an absolute difference of
probabilities), there with $n = 256$, $q = 3329$, $d = k$
and the secret and error coefficients drawn independently from the centered binomial distribution
$B_\eta$ (§1.1, p. 7).
[V. Lyubashevsky, C. Peikert and O. Regev, *On ideal lattices and learning with errors over
rings*][lyubashevsky2010ideal] (not read; unverified), and its full version
[V. Lyubashevsky, C. Peikert and O. Regev, *On ideal lattices and learning with errors over
rings* (§1.1, pp. 3–4; §3, Definitions 3.1 and 3.3 and the paragraph after them,
p. 18)][lyubashevsky2013ideal],
for the rank-one analogue: the ring $\mathbb{Z}_q[x]/(x^n+1)$ for $n$ a power of $2$ and ring-LWE
samples $(a, a s + e) \in R_q \times R_q$ with a uniform secret in the informal description of
§1.1, and the average-case decision problem of distinguishing ring-LWE samples from uniform ones
with non-negligible advantage, with the parameters depending on the ring dimension (Definition 3.3
and the paragraph after it). Their formal experiment (Definitions 3.1 and 3.3) takes the secret in
$R^\vee_q$ and samples $(a, (a s)/q + e)$ in $R_q \times K_{\mathbb{R}}/R^\vee$; the case $d = 1$
of this definition has the shape of the samples of §1.1, not that of the formal experiment.
Arbitrary secret and error laws, the security parameter $\kappa$ and the class of admissible
families are this definition's conventions.

Source claims: Langlois and Stehlé present Module-LWE as a generalization of both LWE (ring
dimension $1$) and Ring-LWE (rank $1$) (§4.1, "LWE over modules", p. 16 of the authors' copy), and
say that their hardness theorem for Module-LWE is the one for Ring-LWE when the rank is $1$ and, up
to a detail of the error law, the one for LWE when the ring dimension is $1$ (Theorem 4.7 and the
paragraph after it, p. 16 of the authors' copy). -/
@[nolint unusedArguments]
def DecisionModuleLWE (n q m d : ℕ → ℕ) [∀ κ, NeZero (n κ)] [∀ κ, NeZero (q κ)]
    (_hm : ∀ κ, 1 ≤ m κ) (_hd : ∀ κ, 1 ≤ d κ)
    (χs : (κ : ℕ) → PMF (Fin (d κ) → NegacyclicRing (ZMod (q κ)) (n κ)))
    (χe : (κ : ℕ) → PMF (Fin (m κ) → NegacyclicRing (ZMod (q κ)) (n κ)))
    (S : ℕ → Type*) [∀ κ, Fintype (S κ)] [∀ κ, Nonempty (S κ)]
    (Admissible : ((κ : ℕ) →
      Matrix (Fin (m κ)) (Fin (d κ)) (NegacyclicRing (ZMod (q κ)) (n κ)) →
      (Fin (m κ) → NegacyclicRing (ZMod (q κ)) (n κ)) → S κ → Bool) → Prop) : Prop :=
  AsymptoticallySecure (fun κ D => mlweAdvantage (χs κ) (χe κ) D) Admissible

end Cslib.Crypto.PublicKey.Assumptions
