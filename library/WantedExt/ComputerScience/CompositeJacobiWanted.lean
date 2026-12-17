/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.GoldwasserMicali
public import CSLibExt.Crypto.PublicKey.RSA
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

@[expose] public section

namespace Cslib.Crypto.PublicKey.CompositeJacobi

open Cslib.Crypto.Framework
open Cslib.Crypto.PublicKey
open Cslib.Probability.PMF (uniformOfFinset uniformOfFintype)
open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

local instance (key : RSA.Key) : NeZero key.n := ⟨Nat.ne_of_gt key.n_pos⟩

/-- Units modulo `N` with Jacobi symbol `+1`. -/
noncomputable def jacobiPositive (N : ℕ) [NeZero N] : Finset (ZMod N)ˣ := by
  classical
  exact Finset.univ.filter fun x => jacobiSym ((x : ZMod N).val : ℤ) N = 1

/-- Quadratic residues among the units modulo `N`. -/
noncomputable def quadraticResidues (N : ℕ) [NeZero N] : Finset (ZMod N)ˣ := by
  classical
  exact Finset.univ.filter IsSquare

/-- Pseudosquares are Jacobi-positive units that are not squares. -/
noncomputable def pseudosquares (N : ℕ) [NeZero N] : Finset (ZMod N)ˣ := by
  classical
  exact jacobiPositive N \ quadraticResidues N

/-- An RSA modulus is a Blum integer when both prime factors are `3` modulo `4`. -/
def IsBlum (key : RSA.Key) : Prop := key.p % 4 = 3 ∧ key.q % 4 = 3

/-- The residuosity experiment with only the modulus and challenge disclosed, together with
unary security parameter and uniformly sampled random bits. -/
noncomputable def modulusExp (gen : PMF RSA.Key) (y : (key : RSA.Key) → (ZMod key.n)ˣ)
    (n m : ℕ) (D : List Bool × ℕ × ℕ × List Bool → Bool) (b : Bool) : PMF Bool :=
  gen.bind fun key =>
    GoldwasserMicali.qrExp (PMF.pure (y key, key.p, key.q))
      (uniformOfFintype (Fin m → Bool))
      (fun _ z r => D (List.replicate n true, key.n, (z : ZMod key.n).val, List.ofFn r)) b

/-- Sample a uniform residue or pseudosquare, disclosing the modulus, challenge, unary
security parameter and independent fair random bits. The empty-set branch is unreachable
for keys supported by a family satisfying `QuadraticResiduosityAssumption`. -/
noncomputable def uniformModulusExp (gen : PMF RSA.Key) (n m : ℕ)
    (D : List Bool × ℕ × ℕ × List Bool → Bool) (b : Bool) : PMF Bool := by
  classical
  exact gen.bind fun key =>
    let s := if b then pseudosquares key.n else quadraticResidues key.n
    if hs : s.Nonempty then
      (uniformOfFintype (Fin m → Bool)).bind fun r =>
        (uniformOfFinset s hs).map fun z =>
          D (List.replicate n true, key.n, (z : ZMod key.n).val, List.ofFn r)
    else PMF.pure false

/-- The quadratic residuosity assumption for a family of modulus distributions. Valid sampled
keys have distinct odd prime factors and a pseudosquare `y`. Modulus bit lengths grow at least
as the security parameter and are polynomially bounded in it. Every uniform polynomial-time
bitstring distinguisher, using any polynomial number of independent fair random bits, has
negligible advantage. Only the modulus, challenge and unary parameter are public; `y` and the
factorization are hidden.

This defines a computational assumption; it does not assert its truth. The family and its
validity and size conditions make explicit the asymptotic convention in Katz and Lindell,
*Introduction to Modern Cryptography*, 3rd edition, 2020. -/
def QuadraticResiduosityAssumption (gen : ℕ → PMF RSA.Key)
    (y : (key : RSA.Key) → (ZMod key.n)ˣ) : Prop :=
  (∀ n key, key ∈ (gen n).support →
    Odd key.p ∧ Odd key.q ∧ y key ∈ pseudosquares key.n) ∧
  (∃ sizeBound : Polynomial ℕ, ∀ n key, key ∈ (gen n).support →
    n ≤ key.n.size ∧ key.n.size ≤ sizeBound.eval n) ∧
  ∀ (D : List Bool × ℕ × ℕ × List Bool → Bool), IsPolyTime D →
    ∀ coins : Polynomial ℕ, ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      advantage (modulusExp (gen n) y n (coins.eval n) D true)
        (modulusExp (gen n) y n (coins.eval n) D false) ≤ 1 / (n : ℝ) ^ c

/-- **Composite Jacobi symbols and the pseudosquare experiment.** For `N = p q` with distinct
odd primes, the Jacobi symbol of a unit is the product of its Legendre symbols at `p` and `q`.
One deterministic polynomial-time machine computes the symbol from the binary encodings of
`N` and a natural-number representative, without receiving either factor. Its two output bits
record whether the symbol is `+1` and whether it is `-1` (both false means zero).

`jacobiPositive` is the set of units with symbol `+1`, `quadraticResidues` the square units,
and `pseudosquares` their set difference. The Blum characterization is
`IsBlum key ↔ p ≡ q ≡ 3 (mod 4)`. For any pseudosquare `y`, the two worlds of the existing
`GoldwasserMicali.qrExp`, with `y` hidden from the
observer, are exactly a uniform residue and a uniform pseudosquare. Under
`QuadraticResiduosityAssumption`, every uniform polynomial-time distinguisher with a polynomial
number of random bits has negligible advantage between the direct uniform experiments
`uniformModulusExp`, which disclose only `N`, the challenge and the unary security parameter.
Nonemptiness of the residue set follows from `1`; that of pseudosquares is witnessed by `y`.
Hardness is an assumption, not a conclusion of this statement.

Sources: S. Goldwasser and S. Micali, “Probabilistic Encryption”, Journal of Computer and
System Sciences 28(2), 1984, 270–299; J. Katz and Y. Lindell, *Introduction to Modern
Cryptography*, 3rd edition, CRC Press, 2020; K. Ireland and M. Rosen, *A Classical Introduction
to Modern Number Theory*, 2nd edition, Graduate Texts in Mathematics 84, Springer, 1990. -/
theorem_wanted compositeJacobi :
  Nonempty (Turing.TM2ComputableInPolyTime
    (fun input : ℕ × ℕ => bitEncode input)
    (fun z : ℤ => [decide (z = 1), decide (z = -1)])
    (fun input => jacobiSym (input.2 : ℤ) input.1)) ∧
  (∀ (gen : ℕ → PMF RSA.Key) (y : (key : RSA.Key) → (ZMod key.n)ˣ),
    QuadraticResiduosityAssumption gen y →
    ∀ (D : List Bool × ℕ × ℕ × List Bool → Bool), IsPolyTime D →
      ∀ coins : Polynomial ℕ, ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        advantage (uniformModulusExp (gen n) n (coins.eval n) D true)
          (uniformModulusExp (gen n) n (coins.eval n) D false) ≤ 1 / (n : ℝ) ^ c) ∧
  ∀ (key : RSA.Key), Odd key.p → Odd key.q →
    (IsBlum key ↔ key.p ≡ 3 [MOD 4] ∧ key.q ≡ 3 [MOD 4]) ∧
    (∀ x : (ZMod key.n)ˣ,
      jacobiSym ((x : ZMod key.n).val : ℤ) key.n =
        @legendreSym key.p ⟨key.hp⟩ ((x : ZMod key.n).val : ℤ) *
        @legendreSym key.q ⟨key.hq⟩ ((x : ZMod key.n).val : ℤ)) ∧
    ∀ (y : (ZMod key.n)ˣ) (hy : y ∈ pseudosquares key.n) (b : Bool),
      ∃ hs : (if b then pseudosquares key.n else quadraticResidues key.n).Nonempty,
        ∀ (R : Type) (coins : PMF R) (D : (ZMod key.n)ˣ → R → Bool),
          GoldwasserMicali.qrExp (PMF.pure (y, key.p, key.q)) coins (fun _ z r => D z r) b =
            coins.bind fun r =>
              (uniformOfFinset
                (if b then pseudosquares key.n else quadraticResidues key.n) hs).map
                (fun z => D z r)

end Cslib.Crypto.PublicKey.CompositeJacobi
