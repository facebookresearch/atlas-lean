/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Partially hiding functional encryption

A secret-key partially hiding functional encryption (PHFE) scheme encrypts a message `(x, y)`
under a master secret key, reveals the public input `x` in the clear, and lets a functional key
for `f` recover `f(x, y)` and nothing more about the private input `y`. Ordinary secret-key
functional encryption is the case of an empty public input.

The scheme at each security parameter `k` and length parameter `n` is a `Scheme`: probabilistic
public-parameter generation, setup, encryption and key generation, deterministic decryption, and
correctness with probability one. `SimSecure` is weakly selective simulation security against
collusions: for polynomially many fixed messages and functions, the joint distribution of the
public parameters, a challenge ciphertext, the other ciphertexts and the functional keys is
indistinguishable from the one a simulator produces from the public input of the challenge and
the values of the functions on the challenge message. `DegreeTwo` is the class of functions each
of whose outputs is a polynomial of degree at most two in the private input over `ZMod p`, with
coefficients computed from the public input by functions of a given class. `LinearlyEfficient`
bounds the size of honestly generated ciphertexts by a polynomial in `k` times `n`, for every
positive `n`; of the source's three levels of efficiency, only this one, linear efficiency, is
defined here.

Nothing here constrains the running time of the scheme's or the simulator's algorithms. The
class of distinguishers, which the source takes to be the efficient ones, and the class of
coefficient functions, which the source takes to be arithmetic `NC¹` over `ZMod p`, are
parameters.

## Main definitions

* `Cslib.Crypto.PartiallyHidingFE.Scheme`: syntax and correctness of a secret-key PHFE scheme.
* `Cslib.Crypto.PartiallyHidingFE.Simulator`: the simulated setup, encryptions and key
  generation.
* `Cslib.Crypto.PartiallyHidingFE.real`, `Cslib.Crypto.PartiallyHidingFE.ideal`: the two
  distributions of the simulation-security definition.
* `Cslib.Crypto.PartiallyHidingFE.SimSecure`: weakly selective simulation security against
  collusions.
* `Cslib.Crypto.PartiallyHidingFE.DegreeTwo`: degree at most two in the private input.
* `Cslib.Crypto.PartiallyHidingFE.LinearlyEfficient`: linear efficiency.

## References

* [A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*
  (arXiv:2008.09317v1, Appendix A, Definitions A.1–A.3, pp. 36–37)][jain2020io]
-/

@[expose] public section

namespace Cslib.Crypto.PartiallyHidingFE

open Cslib.Crypto.Framework (AsymptoticallySecure advantage)

universe u

/-- **Secret-key partially hiding functional encryption scheme.** For a functionality
`eval : F → X → Y → Z`, which gives the value `eval f x y` of the function described by `f` on
public input `x` and private input `y`, a scheme consists of a probabilistic public-parameter
generation `ppgen` with output `crs`, a probabilistic `setup` taking `crs` to a master secret key
`msk`, a probabilistic `enc` taking `msk` and a message `(x, y)` to a ciphertext `ct`, a
probabilistic `keygen` taking `msk` and `f` to a functional key `sk_f`, and a deterministic `dec`
taking `sk_f` and `(x, ct)` to a value or to `none`, the failure symbol `⊥`. The public input
`x` travels in the clear beside `ct`: the source's encryption returns the pair `(x, ct)`.
Correctness: for every outcome `crs` of `ppgen`, `msk` of `setup crs`, `ct` of `enc msk (x, y)`
and `sk_f` of `keygen msk f`, decryption returns `some (eval f x y)`; for these discrete
distributions this is correctness with probability one. The algorithms are not required to run
in polynomial time.

Source: [A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded
Assumptions* (arXiv:2008.09317v1, Appendix A, Definitions A.1 and A.2, pp. 36–37)][jain2020io].
The source's algorithms are polynomial time; that requirement is not part of this
definition. -/
structure Scheme (X Y Z F CRS MSK CT SK : Type u) (eval : F → X → Y → Z) where
  /-- The public-parameter generation algorithm. -/
  ppgen : PMF CRS
  /-- The setup algorithm, returning a master secret key. -/
  setup : CRS → PMF MSK
  /-- The encryption algorithm, on a master secret key and a message `(x, y)`. -/
  enc : MSK → X × Y → PMF CT
  /-- The key generation algorithm, on a master secret key and a function description. -/
  keygen : MSK → F → PMF SK
  /-- The deterministic decryption algorithm, on a functional key and `(x, ct)`. -/
  dec : SK → X × CT → Option Z
  /-- Correctness on every outcome of the honest algorithms. -/
  correct : ∀ crs ∈ ppgen.support, ∀ msk ∈ (setup crs).support, ∀ (x : X) (y : Y),
    ∀ ct ∈ (enc msk (x, y)).support, ∀ (f : F), ∀ sk ∈ (keygen msk f).support,
      dec sk (x, ct) = some (eval f x y)

/-- **Simulator of a partially hiding functional encryption scheme.** A probabilistic simulated
`setup` taking the public parameters `crs` to a simulated master secret key, a simulated
challenge encryption `enc₁` that receives only the public input `x`, a simulated encryption
`enc₂` of any other message `(x, y)`, and a simulated key generation `keygen` that receives a
function description `f` together with a value `z`, in the simulation the value of `f` on the
challenge message.

Source: [A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded
Assumptions* (arXiv:2008.09317v1, Appendix A, Definition A.3, p. 37)][jain2020io].
The source does not name the simulator; its four algorithms are those of its simulated
distribution. -/
structure Simulator (X Y Z F CRS MSK CT SK : Type u) where
  /-- The simulated setup. -/
  setup : CRS → PMF MSK
  /-- The simulated encryption of the challenge, from its public input alone. -/
  enc₁ : MSK → X → PMF CT
  /-- The simulated encryption of a further message. -/
  enc₂ : MSK → X × Y → PMF CT
  /-- The simulated key generation, from a function description and a value. -/
  keygen : MSK → F → Z → PMF SK

variable {X Y Z F CRS MSK MSK' CT SK : Type u} {eval : F → X → Y → Z}

/-- **Real distribution of simulation security.** For a scheme `S`, a challenge message `m`, a
list `ms` of further messages and a list `fs` of function descriptions: draw `crs` from
`S.ppgen` and `msk` from `S.setup crs`, encrypt `m` and, independently, each message of `ms`
under `msk`, and generate a key under `msk` for each element of `fs`, independently. The
distribution is that of `crs`, the challenge ciphertext, the list of the other ciphertexts and
the list of keys.

Source: [A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded
Assumptions* (arXiv:2008.09317v1, Appendix A, Definition A.3, p. 37)][jain2020io]. -/
noncomputable def real (S : Scheme X Y Z F CRS MSK CT SK eval) (m : X × Y) (ms : List (X × Y))
    (fs : List F) : PMF (CRS × CT × List CT × List SK) :=
  S.ppgen.bind fun crs => (S.setup crs).bind fun msk =>
    (S.enc msk m).bind fun ct => (ms.mapM (S.enc msk)).bind fun cts =>
      (fs.mapM (S.keygen msk)).map fun sks => (crs, ct, cts, sks)

/-- **Simulated distribution of simulation security.** For a scheme `S` with functionality
`eval`, a simulator `sim`, a challenge message `m = (x, y)`, a list `ms` of further messages and
a list `fs` of function descriptions: draw `crs` from `S.ppgen` and a simulated master secret key
from `sim.setup crs`, produce the challenge ciphertext by `sim.enc₁` from `x` alone, each further
ciphertext by `sim.enc₂` from its message, and the key for each `f` in `fs` by `sim.keygen` from
`f` and the value `eval f x y`, all independently. The distribution is that of `crs`, the
challenge ciphertext, the list of the other ciphertexts and the list of keys.

Source: [A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded
Assumptions* (arXiv:2008.09317v1, Appendix A, Definition A.3, p. 37)][jain2020io]. -/
noncomputable def ideal (S : Scheme X Y Z F CRS MSK CT SK eval)
    (sim : Simulator X Y Z F CRS MSK' CT SK) (m : X × Y) (ms : List (X × Y)) (fs : List F) :
    PMF (CRS × CT × List CT × List SK) :=
  S.ppgen.bind fun crs => (sim.setup crs).bind fun msk =>
    (sim.enc₁ msk m.1).bind fun ct => (ms.mapM (sim.enc₂ msk)).bind fun cts =>
      (fs.mapM fun f => sim.keygen msk f (eval f m.1 m.2)).map fun sks => (crs, ct, cts, sks)

/-- **Simulation security of partially hiding functional encryption.** Let `S k n` be a scheme for
the functionality `eval k n` at security parameter `k` and length parameter `n`. For a length
function `len`, `Admissible len` is a class of families of Boolean-valued distinguishers of the
joint outputs of `real` and `ideal` at the parameters `(k, len k)`. The family is
(weakly selective, collusion-resistant) simulation secure relative to `Admissible` if there are a
type family and simulators `sim k n` with that type of simulated master secret keys such that,
for all polynomials `len`, `qct` and `qsk` that are positive at every `k`, every challenge message
`m k`, every `qct k` further messages `ms k i` and every `qsk k` function descriptions `fs k j`
at the parameters `(k, len k)`, the distributions `real` and `ideal` of these messages and
functions have negligible distinguishing advantage against every admissible family.

The class of distinguishers is a parameter, and nothing constrains the running time of the
scheme or the simulator: the source asks for indistinguishability against efficient
distinguishers.

Source: [A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded
Assumptions* (arXiv:2008.09317v1, Appendix A, Definition A.3, p. 37)][jain2020io],
with indistinguishability in the plain sense of its Definition 2.1 (negligible advantage), the
instance of its (T, ε)-SIM security the page states; the (T, ε) and subexponential forms are not
expressed here. -/
def SimSecure {X Y Z F CRS MSK CT SK : ℕ → ℕ → Type u}
    (eval : (k n : ℕ) → F k n → X k n → Y k n → Z k n)
    (S : (k n : ℕ) → Scheme (X k n) (Y k n) (Z k n) (F k n) (CRS k n) (MSK k n) (CT k n) (SK k n)
      (eval k n))
    (Admissible : (len : ℕ → ℕ) →
      ((k : ℕ) → CRS k (len k) × CT k (len k) × List (CT k (len k)) × List (SK k (len k)) →
        PMF Bool) → Prop) : Prop :=
  ∃ (MSK' : ℕ → ℕ → Type u) (sim : (k n : ℕ) →
      Simulator (X k n) (Y k n) (Z k n) (F k n) (CRS k n) (MSK' k n) (CT k n) (SK k n)),
    ∀ len qct qsk : Polynomial ℕ, (∀ k, 0 < len.eval k) → (∀ k, 0 < qct.eval k) →
      (∀ k, 0 < qsk.eval k) →
      ∀ (m : (k : ℕ) → X k (len.eval k) × Y k (len.eval k))
        (ms : (k : ℕ) → Fin (qct.eval k) → X k (len.eval k) × Y k (len.eval k))
        (fs : (k : ℕ) → Fin (qsk.eval k) → F k (len.eval k)),
        AsymptoticallySecure (fun k D =>
          advantage
            ((real (S k (len.eval k)) (m k) (List.ofFn (ms k)) (List.ofFn (fs k))).bind D)
            ((ideal (S k (len.eval k)) (sim k (len.eval k)) (m k) (List.ofFn (ms k))
              (List.ofFn (fs k))).bind D))
          (Admissible len.eval)

/-- **Degree at most two in the private input.** Let `C` be a class of functions from
`Fin a → ZMod p` to `ZMod p`. A function `f` of a public input `x ∈ (ZMod p)^a` and a private input
`y ∈ (ZMod p)^b` with values in `(ZMod p)^m` has degree at most two in the private input over
coefficients in `C` if, for each output `o`, there are coefficient functions `c₂ i j`, `c₁ i` and
`c₀` in `C` such that, for all `x` and `y`,
`f x y o = ∑ i, ∑ j, c₂ i j x * y i * y j + ∑ i, c₁ i x * y i + c₀ x`.

The source's class takes `C` to be arithmetic `NC¹` over `ZMod p`, which is not defined here.

Source: [A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded
Assumptions* (arXiv:2008.09317v1, Appendix B, p. 38)][jain2020io], the class
`(arith-NC¹, deg 2)`. The source defines the notation `(C, deg d)` for structured-seed and
perturbation resilient generators (Definitions 3.3 and 5.3, pp. 7 and 23): a preprocessing of
the public seed by an algorithm in `C`, followed by a polynomial of degree one in its output and
degree `d` in the private seed. Here each coefficient function is required to be in `C`. -/
def DegreeTwo {p a b m : ℕ} (C : Set ((Fin a → ZMod p) → ZMod p))
    (f : (Fin a → ZMod p) → (Fin b → ZMod p) → Fin m → ZMod p) : Prop :=
  ∀ o : Fin m, ∃ (c₂ : Fin b → Fin b → (Fin a → ZMod p) → ZMod p)
    (c₁ : Fin b → (Fin a → ZMod p) → ZMod p) (c₀ : (Fin a → ZMod p) → ZMod p),
    (∀ i j, c₂ i j ∈ C) ∧ (∀ i, c₁ i ∈ C) ∧ c₀ ∈ C ∧
      ∀ x y, f x y o = ∑ i, ∑ j, c₂ i j x * y i * y j + ∑ i, c₁ i x * y i + c₀ x

/-- **Linear efficiency.** For schemes `S k n` at security parameter `k` and length parameter
`n`, and a size `size k n ct` of each ciphertext, there is a polynomial `q` such that, for every
positive length parameter `n`, every ciphertext produced by running `ppgen`, `setup` and `enc`
honestly at `(k, n)` has size at most `q(k) · n`.

Source: [A. Jain, H. Lin and A. Sahai, *Indistinguishability Obfuscation from Well-Founded
Assumptions* (arXiv:2008.09317v1, Appendix A, Definition A.1, p. 37)][jain2020io],
linear efficiency. -/
def LinearlyEfficient {X Y Z F CRS MSK CT SK : ℕ → ℕ → Type u}
    {eval : (k n : ℕ) → F k n → X k n → Y k n → Z k n}
    (S : (k n : ℕ) → Scheme (X k n) (Y k n) (Z k n) (F k n) (CRS k n) (MSK k n) (CT k n) (SK k n)
      (eval k n))
    (size : (k n : ℕ) → CT k n → ℕ) : Prop :=
  ∃ q : Polynomial ℕ, ∀ k n, 0 < n → ∀ crs ∈ (S k n).ppgen.support,
    ∀ msk ∈ ((S k n).setup crs).support, ∀ m, ∀ ct ∈ ((S k n).enc msk m).support,
      size k n ct ≤ q.eval k * n

end Cslib.Crypto.PartiallyHidingFE
