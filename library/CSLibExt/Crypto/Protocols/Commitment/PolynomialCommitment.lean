/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Protocols.Commitment.Binding
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Polynomial commitment schemes

A **polynomial commitment scheme** lets a committer publish a commitment `C` to a polynomial `φ`
and later prove the value of `φ` at an index `i` with a witness `w`. Kate, Zaverucha and
Goldberg define it by six algorithms `Setup`, `Commit`, `Open`, `VerifyPoly`, `CreateWitness` and
`VerifyEval`, together with correctness, polynomial binding, evaluation binding and hiding. This
file states that definition.

* `PolynomialCommitmentScheme`: the syntax at one value of the security parameter and of the
  degree bound `t`. `Open`, which returns the polynomial with its decommitment information, is
  not a separate field, and `CreateWitness` returns the witness only, the rest of its output
  `(i, φ(i), w)` being fixed.
* `PolynomialCommitmentScheme.Correct`: correctness for polynomials of degree at most `t`.
* `PolyBindingWin`, `polyBindingGame`, `polyBindingAdvantage`: the polynomial-binding
  experiment, with the adversaries of `CSLibExt.Crypto.Protocols.Commitment.Binding`.
* `EvalBindingAdversary`, `EvalBindingWin`, `evalBindingGame`, `evalBindingAdvantage`: the
  evaluation-binding experiment.
* `PolynomialCommitmentScheme.IsSecure`: a family of schemes indexed by the security parameter
  is correct and has negligible binding advantages against every admissible adversary family.
* `uniformPolynomial`, `HidingAdversary`, `hidingGame`, `hidingAdvantage`,
  `PolynomialCommitmentScheme.ComputationallyHiding`,
  `PolynomialCommitmentScheme.UnconditionallyHiding`: hiding.

As in `CSLibExt.Crypto.Protocols.Commitment.Binding`, an adversary carries its coins as an
arbitrary distribution and is otherwise a deterministic function of what it sees. There is no
model of efficient algorithms: "efficient" is the class of admissible adversary families passed
to `Cslib.Crypto.Framework.AsymptoticallySecure`, and the algorithms of the scheme are not
required to be efficient.

## References

* [A. Kate, G. M. Zaverucha and I. Goldberg, *Constant-size commitments to polynomials and their
  applications* (§3.1, Definition 5)][kate2010constant]
* [A. Kate, G. M. Zaverucha and I. Goldberg, *Polynomial commitments* (§3.1, Definition 3.1,
  pp. 5–6)][kate2010polynomial]
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge* (§7.3.1, p. 109; opening of Chapter 14,
  pp. 208–209)][thaler2023proofs]
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][thaler2022proofs] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Commitment

open Cslib.Crypto.Framework Polynomial

universe u

/-- A **polynomial commitment scheme** for polynomials with coefficients in `F`, with public keys
in `PK`, secret keys in `SK`, commitments in `C`, decommitment information in `D` and evaluation
witnesses in `W`, at one value of the security parameter `κ` and of the degree bound `t`:

* `setup` is the distribution of the key pair `(PK, SK)` output by `Setup(1^κ, t)`; no other
  field uses the secret key;
* `commit PK φ` is the distribution of the pair `(C, d)` output by `Commit(PK, φ)`;
* `verifyPoly PK C φ d` is `VerifyPoly(PK, C, φ, d)`, which checks a full opening;
* `createWitness PK φ i d` is the distribution of the witness `w` in the output `(i, φ(i), w)` of
  `CreateWitness(PK, φ, i, d)`;
* `verifyEval PK C i v w` is `VerifyEval(PK, C, i, v, w)`, which checks the claim that the
  polynomial committed in `C` takes the value `v` at `i`.

`Open(PK, C, φ, d)` returns `φ` together with `d`, so it is not a separate field: a full opening
is the pair `(φ, d)`. `κ` and `t` are not arguments: a scheme for each value of them is a family
of these structures. Commitment and witness creation may be randomized, and the two verifiers are
deterministic. `commit`, `verifyPoly` and `createWitness` take every polynomial, whatever its
degree: the degree bound `t` enters only through correctness
(`PolynomialCommitmentScheme.Correct`, which constrains the honest algorithms on polynomials of
degree at most `t`) and through the random polynomial of the hiding experiment (`hidingGame`).
The binding experiments restrict no degree.

Source: [A. Kate, G. M. Zaverucha and I. Goldberg, *Constant-size commitments to polynomials and
their applications* (§3.1)][kate2010constant] and its extended version [A. Kate,
G. M. Zaverucha and I. Goldberg, *Polynomial commitments* (§3.1, p. 5)][kate2010polynomial] give
the six algorithms over the coefficient field `ℤ/pℤ`. The arbitrary semiring `F` (a finite field
for hiding, which contains the source's `ℤ/pℤ`), the omission of `Open` as a field and the output
of `createWitness` are this definition's conventions. The
informal notion of a commitment to a polynomial with a degree bound, opened at points with
evaluation proofs, is also in [J. Thaler, *Proofs, Arguments, and Zero-Knowledge* (§7.3.1,
p. 109; opening of Chapter 14, pp. 208–209)][thaler2023proofs]; the 2022 edition is [J. Thaler,
*Proofs, Arguments, and Zero-Knowledge*][thaler2022proofs] (not read; unverified). -/
structure PolynomialCommitmentScheme (F : Type*) [Semiring F] (PK SK C D W : Type*) where
  /-- The distribution of the key pair output by `Setup(1^κ, t)`. -/
  setup : PMF (PK × SK)
  /-- The distribution of the commitment and decommitment information output by `Commit`. -/
  commit : PK → F[X] → PMF (C × D)
  /-- `VerifyPoly(PK, C, φ, d)`: is `(φ, d)` an opening of `C`? -/
  verifyPoly : PK → C → F[X] → D → Bool
  /-- The distribution of the witness for the value of `φ` at an index, given `d`. -/
  createWitness : PK → F[X] → F → D → PMF W
  /-- `VerifyEval(PK, C, i, v, w)`: does `w` show that the committed polynomial takes the value
  `v` at `i`? -/
  verifyEval : PK → C → F → F → W → Bool

namespace PolynomialCommitmentScheme

variable {F : Type*} [Semiring F] {PK SK C D W : Type*}

/-- **Correctness** of a polynomial commitment scheme for polynomials of degree at most `t`: for
every key pair `(PK, SK)` that `setup` can output, every polynomial `φ` with `deg φ ≤ t` (the zero
polynomial included) and every pair `(C, d)` that `commit PK φ` can output,

* `verifyPoly` accepts the full opening `(φ, d)` of `C`, and
* for every index `i` and every witness `w` that `createWitness PK φ i d` can output,
  `verifyEval` accepts the claim that `C` takes the value `φ(i)` at `i` with witness `w`.

Source: [A. Kate, G. M. Zaverucha and I. Goldberg, *Constant-size commitments to polynomials and
their applications* (§3.1, Definition 5)][kate2010constant] and [A. Kate, G. M. Zaverucha and
I. Goldberg, *Polynomial commitments* (§3.1, Definition 3.1, p. 5)][kate2010polynomial], whose
correctness clause quantifies over all polynomials over `ℤ/pℤ`; the restriction to degree at most
`t` follows the source's description of `Setup` (§3.1), which produces keys to commit to such
polynomials. Quantifying over the supports, so that every possible output verifies, is this
definition's reading of the source's "any output". -/
def Correct (S : PolynomialCommitmentScheme F PK SK C D W) (t : ℕ) : Prop :=
  ∀ pk sk, (pk, sk) ∈ S.setup.support → ∀ φ : F[X], φ.natDegree ≤ t →
    ∀ c d, (c, d) ∈ (S.commit pk φ).support →
      S.verifyPoly pk c φ d = true ∧
        ∀ i w, w ∈ (S.createWitness pk φ i d).support → S.verifyEval pk c i (φ.eval i) w = true

end PolynomialCommitmentScheme

/-! ### Polynomial binding -/

section PolyBinding

variable {F : Type*} [Semiring F] {PK SK C D W R : Type*}

/-- The adversary wins the polynomial-binding experiment against `S` under the public key `pk` on
output `(C, (φ, d), (φ', d'))` when `verifyPoly` accepts both `(φ, d)` and `(φ', d')` as openings
of `C` and `φ ≠ φ'`. -/
def PolyBindingWin (S : PolynomialCommitmentScheme F PK SK C D W) (pk : PK)
    (out : C × (F[X] × D) × (F[X] × D)) : Prop :=
  S.verifyPoly pk out.1 out.2.1.1 out.2.1.2 = true ∧
    S.verifyPoly pk out.1 out.2.2.1 out.2.2.2 = true ∧ out.2.1.1 ≠ out.2.2.1

instance instDecidablePolyBindingWin [DecidableEq F] (S : PolynomialCommitmentScheme F PK SK C D W)
    (pk : PK) (out : C × (F[X] × D) × (F[X] × D)) : Decidable (PolyBindingWin S pk out) := by
  unfold PolyBindingWin; infer_instance

variable [DecidableEq F]

/-- **The polynomial-binding experiment** for the scheme `S`: `(PK, SK) ← setup`, `r ← A.coins`,
and the experiment outputs `1` when `A.run PK r = (C, (φ, d), (φ', d'))` opens `C` to two
different polynomials (`PolyBindingWin`). The adversary sees only the public key. The two
polynomials may have any degree: no degree bound enters the experiment.

Source: [A. Kate, G. M. Zaverucha and I. Goldberg, *Constant-size commitments to polynomials and
their applications* (§3.1, Definition 5, polynomial binding)][kate2010constant] and [A. Kate,
G. M. Zaverucha and I. Goldberg, *Polynomial commitments* (§3.1, Definition 3.1,
p. 6)][kate2010polynomial], whose adversary outputs the two polynomials and leaves the decommitment
information implicit; here it outputs both, as the four arguments of `VerifyPoly` require. -/
noncomputable def polyBindingGame (S : PolynomialCommitmentScheme F PK SK C D W)
    (A : BindingAdversary PK F[X] C D R) : PMF Bool :=
  S.setup.bind fun k => A.coins.map fun r => decide (PolyBindingWin S k.1 (A.run k.1 r))

/-- The polynomial-binding advantage: the success probability in `polyBindingGame`. -/
noncomputable def polyBindingAdvantage (S : PolynomialCommitmentScheme F PK SK C D W)
    (A : BindingAdversary PK F[X] C D R) : ℝ :=
  winProb (polyBindingGame S A)

end PolyBinding

/-! ### Evaluation binding -/

section EvalBinding

/-- An evaluation-binding adversary with public keys in `PK`, indices and values in `F`,
commitments in `C` and witnesses in `W`: with coins `r ← coins`, from the public key it outputs a
commitment, an index and two value-witness pairs. -/
structure EvalBindingAdversary (PK F C W R : Type*) where
  /-- The distribution of the adversary's random coins. -/
  coins : PMF R
  /-- The adversary, as a function of the public key and its coins. -/
  run : PK → R → C × F × (F × W) × (F × W)

variable {F : Type*} [Semiring F] {PK SK C D W R : Type*}

/-- The adversary wins the evaluation-binding experiment against `S` under the public key `pk` on
output `(C, i, (v, w), (v', w'))` when `verifyEval` accepts both the value `v` with witness `w`
and the value `v'` with witness `w'` at the index `i` for `C`, and `v ≠ v'`. -/
def EvalBindingWin (S : PolynomialCommitmentScheme F PK SK C D W) (pk : PK)
    (out : C × F × (F × W) × (F × W)) : Prop :=
  S.verifyEval pk out.1 out.2.1 out.2.2.1.1 out.2.2.1.2 = true ∧
    S.verifyEval pk out.1 out.2.1 out.2.2.2.1 out.2.2.2.2 = true ∧ out.2.2.1.1 ≠ out.2.2.2.1

instance instDecidableEvalBindingWin [DecidableEq F] (S : PolynomialCommitmentScheme F PK SK C D W)
    (pk : PK) (out : C × F × (F × W) × (F × W)) : Decidable (EvalBindingWin S pk out) := by
  unfold EvalBindingWin; infer_instance

variable [DecidableEq F]

/-- **The evaluation-binding experiment** for the scheme `S`: `(PK, SK) ← setup`, `r ← A.coins`,
and the experiment outputs `1` when `A.run PK r = (C, i, (v, w), (v', w'))` proves two different
values at one index of one commitment (`EvalBindingWin`). The adversary sees only the public key.

Source: [A. Kate, G. M. Zaverucha and I. Goldberg, *Constant-size commitments to polynomials and
their applications* (§3.1, Definition 5, evaluation binding)][kate2010constant] and [A. Kate,
G. M. Zaverucha and I. Goldberg, *Polynomial commitments* (§3.1, Definition 3.1,
p. 6)][kate2010polynomial]. -/
noncomputable def evalBindingGame (S : PolynomialCommitmentScheme F PK SK C D W)
    (A : EvalBindingAdversary PK F C W R) : PMF Bool :=
  S.setup.bind fun k => A.coins.map fun r => decide (EvalBindingWin S k.1 (A.run k.1 r))

/-- The evaluation-binding advantage: the success probability in `evalBindingGame`. -/
noncomputable def evalBindingAdvantage (S : PolynomialCommitmentScheme F PK SK C D W)
    (A : EvalBindingAdversary PK F C W R) : ℝ :=
  winProb (evalBindingGame S A)

end EvalBinding

/-! ### Security of a family of schemes -/

/-- A family `S` of polynomial commitment schemes, one for each value `κ` of the security
parameter with degree bound `t κ`, is a **secure polynomial commitment scheme** against the
classes `AdmPoly` and `AdmEval` of admissible adversary families (with coin types `R κ` and
`R' κ`) when

* every `S κ` is correct for polynomials of degree at most `t κ`
  (`PolynomialCommitmentScheme.Correct`);
* **polynomial binding**: every family in `AdmPoly` has a negligible polynomial-binding advantage
  (`polyBindingAdvantage`, `Cslib.Crypto.Framework.NegligibleAdv`) as a function of `κ`;
* **evaluation binding**: every family in `AdmEval` has a negligible evaluation-binding advantage
  (`evalBindingAdvantage`).

The admissible classes stand for the efficient adversaries; the statement is vacuous for a class
with no member. A constant `t` gives a fixed degree bound. The degree bound `t κ` enters only the
correctness clause, which constrains the honest algorithms; the binding experiments restrict no
degree. This predicate does not include hiding: `PolynomialCommitmentScheme.ComputationallyHiding`
and `PolynomialCommitmentScheme.UnconditionallyHiding` are separate predicates about the
experiment `hidingGame`.

Source: [A. Kate, G. M. Zaverucha and I. Goldberg, *Constant-size commitments to polynomials and
their applications* (§3.1, Definition 5)][kate2010constant] and [A. Kate, G. M. Zaverucha and
I. Goldberg, *Polynomial commitments* (§3.1, Definition 3.1, pp. 5–6)][kate2010polynomial], where
the adversaries are probabilistic polynomial-time algorithms (§2); hiding, also part of the
source's definition, is the separate `PolynomialCommitmentScheme.ComputationallyHiding` and
`PolynomialCommitmentScheme.UnconditionallyHiding`. The informal requirement that an efficient
prover cannot convince the verifier of a wrong evaluation is in [J. Thaler, *Proofs, Arguments,
and Zero-Knowledge* (opening of Chapter 14, pp. 208–209)][thaler2023proofs]; the 2022 edition
is [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][thaler2022proofs] (not read; unverified).
The admissible classes as parameters are this definition's convention. -/
def PolynomialCommitmentScheme.IsSecure {F PK SK C D W R R' : ℕ → Type*}
    [∀ κ, Semiring (F κ)] [∀ κ, DecidableEq (F κ)]
    (S : (κ : ℕ) → PolynomialCommitmentScheme (F κ) (PK κ) (SK κ) (C κ) (D κ) (W κ))
    (t : ℕ → ℕ)
    (AdmPoly : ((κ : ℕ) → BindingAdversary (PK κ) (F κ)[X] (C κ) (D κ) (R κ)) → Prop)
    (AdmEval : ((κ : ℕ) → EvalBindingAdversary (PK κ) (F κ) (C κ) (W κ) (R' κ)) → Prop) :
    Prop :=
  (∀ κ, (S κ).Correct (t κ)) ∧
    AsymptoticallySecure (fun κ A => polyBindingAdvantage (S κ) A) AdmPoly ∧
    AsymptoticallySecure (fun κ A => evalBindingAdvantage (S κ) A) AdmEval

/-! ### Hiding -/

section Hiding

variable {F : Type*} [Field F] {PK SK C D W R : Type*}

/-- The uniform distribution on the polynomials of degree at most `t` over a finite field `F`:
the coefficients `a₀, …, a_t` of `X⁰, …, X^t` are independent and uniform on `F`. -/
noncomputable def uniformPolynomial [Fintype F] (t : ℕ) : PMF F[X] :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin (t + 1) → F)).map fun a =>
    ∑ k : Fin (t + 1), monomial (k : ℕ) (a k)

/-- A hiding adversary with public keys in `PK`, commitments in `C`, indices and values in `F` and
witnesses in `W`: with coins `r ← coins`, from the public key and the commitment it chooses a
finite set of indices (`choose`), and from them and the list of revealed evaluations
`(i, φ(i), w)` it outputs an index and a guess of the value there (`guess`). -/
structure HidingAdversary (PK C F W R : Type*) where
  /-- The distribution of the adversary's random coins. -/
  coins : PMF R
  /-- The indices whose evaluations the adversary asks for. -/
  choose : PK → C → R → Finset F
  /-- The index and the guessed value, from the revealed evaluations. -/
  guess : PK → C → R → List (F × F × W) → F × F

variable [Fintype F] [DecidableEq F]

/-- **The hiding experiment** for the scheme `S` with degree bound `t`: `(PK, SK) ← setup`,
`φ ← uniformPolynomial t`, `(C, d) ← commit PK φ`, `r ← A.coins`, and `I = A.choose PK C r`.

* If `I` has more than `deg φ` elements (with `deg 0 = 0`), the experiment outputs `0`.
* Otherwise, for the elements `i` of `I`, listed in the order of `Finset.toList`, independent
  witnesses `wᵢ ← createWitness PK φ i d` are drawn, the adversary receives the list of the
  evaluations `(i, φ(i), wᵢ)` and outputs `(ĵ, y) = A.guess PK C r` of that list, and the
  experiment outputs `1` when `ĵ ∉ I` and `y = φ(ĵ)`.

Source: [A. Kate, G. M. Zaverucha and I. Goldberg, *Constant-size commitments to polynomials and
their applications* (§3.1, Definition 5, hiding)][kate2010constant] and [A. Kate, G. M. Zaverucha
and I. Goldberg, *Polynomial commitments* (§3.1, Definition 3.1, p. 6)][kate2010polynomial], which
state hiding in words for `deg φ` accepted evaluations of a random polynomial. The experiment is
this definition's reading of it: the uniform law on the polynomials of degree at most `t`, the
choice of the indices by the adversary after it sees `PK` and `C`, the loss of the adversary when it
asks for more than `deg φ` evaluations, and evaluations produced by `createWitness`. The
experiment does not run `verifyEval` on these evaluations: that they are accepted follows from
`S.Correct t` (the random polynomial has degree at most `t`), not from a check in the experiment. -/
noncomputable def hidingGame (S : PolynomialCommitmentScheme F PK SK C D W) (t : ℕ)
    (A : HidingAdversary PK C F W R) : PMF Bool :=
  S.setup.bind fun k => (uniformPolynomial t).bind fun φ => (S.commit k.1 φ).bind fun cd =>
    A.coins.bind fun r =>
      if (A.choose k.1 cd.1 r).card ≤ φ.natDegree then
        ((A.choose k.1 cd.1 r).toList.mapM fun i =>
            (S.createWitness k.1 φ i cd.2).map fun w => (i, φ.eval i, w)).map fun evs =>
          decide ((A.guess k.1 cd.1 r evs).1 ∉ A.choose k.1 cd.1 r ∧
            (A.guess k.1 cd.1 r evs).2 = φ.eval (A.guess k.1 cd.1 r evs).1)
      else PMF.pure false

/-- The hiding advantage: the success probability in `hidingGame`, that is, the probability that
the adversary finds the value of the committed random polynomial at an index it did not ask
for. -/
noncomputable def hidingAdvantage (S : PolynomialCommitmentScheme F PK SK C D W) (t : ℕ)
    (A : HidingAdversary PK C F W R) : ℝ :=
  winProb (hidingGame S t A)

/-- A polynomial commitment scheme with degree bound `t` over a finite field `F` is
**unconditionally hiding** when every hiding adversary, with no bound on its computation and coins
in any type of the universe `u`, has hiding advantage at most `1 / |F|`, the probability of
guessing the value at one index of the random polynomial, which is uniform on `F`, without any
information. The bound is on the success probability over the whole experiment `hidingGame`; the
predicate does not state that each answered transcript reveals nothing about the values at the
unqueried indices.

Source: [A. Kate, G. M. Zaverucha and I. Goldberg, *Constant-size commitments to polynomials and
their applications* (§3.1, Definition 5, unconditional hiding)][kate2010constant] and [A. Kate,
G. M. Zaverucha and I. Goldberg, *Polynomial commitments* (§3.1, Definition 3.1,
p. 6)][kate2010polynomial], where no computationally unbounded adversary has any information about
the value at an unqueried index. The bound `1 / |F|` on the success probability is this
definition's reading of "any information". -/
def PolynomialCommitmentScheme.UnconditionallyHiding
    (S : PolynomialCommitmentScheme F PK SK C D W) (t : ℕ) : Prop :=
  ∀ (R : Type u) (A : HidingAdversary PK C F W R),
    hidingAdvantage S t A ≤ 1 / (Fintype.card F : ℝ)

end Hiding

/-- A family `S` of polynomial commitment schemes over finite fields `F κ`, one for each value
`κ` of the security parameter with degree bound `t κ`, is **computationally hiding** against the
class `Admissible` of admissible hiding adversary families (with coin types `R κ`) when every
admissible family has a negligible hiding advantage (`hidingAdvantage`,
`Cslib.Crypto.Framework.NegligibleAdv`) as a function of `κ`. The class stands for the efficient
adversaries; the statement is vacuous for a class with no member.

The predicate bounds the raw success probability in `hidingGame`, not its excess over the success
probability `1 / |F κ|` of a guess that uses no information. It is meant for fields that grow with
the security parameter, so that `1 / |F κ|` is negligible in `κ`, and for a class of efficient
adversaries; in the source's constructions the field is `ℤ/pℤ` for the prime order `p` of groups
providing `κ`-bit security. It does not cover every convention for computational hiding.

Source: [A. Kate, G. M. Zaverucha and I. Goldberg, *Constant-size commitments to polynomials and
their applications* (§3.1, Definition 5, computational hiding)][kate2010constant] and [A. Kate,
G. M. Zaverucha and I. Goldberg, *Polynomial commitments* (§3.1, Definition 3.1,
p. 6)][kate2010polynomial], where no adversary can determine the value at an unqueried index with
non-negligible probability; their constructions take groups of prime order `p` providing `κ`-bit
security (§3.2; p. 6 of the extended version). The experiment (`hidingGame`), the bound on the raw
success probability and the admissible class as a parameter are this definition's conventions. -/
def PolynomialCommitmentScheme.ComputationallyHiding {F PK SK C D W R : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    (S : (κ : ℕ) → PolynomialCommitmentScheme (F κ) (PK κ) (SK κ) (C κ) (D κ) (W κ))
    (t : ℕ → ℕ)
    (Admissible : ((κ : ℕ) → HidingAdversary (PK κ) (C κ) (F κ) (W κ) (R κ)) → Prop) : Prop :=
  AsymptoticallySecure (fun κ A => hidingAdvantage (S κ) (t κ) A) Admissible

end Cslib.Crypto.Protocols.Commitment
