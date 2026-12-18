/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.Assumptions.LWE
public import CSLibExt.Crypto.PublicKey.MLKEM.Compression
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Chosen-plaintext security of dual-Regev encryption

The matrix has one row per LWE sample. Row zero supplies the syndrome, and the remaining
rows form the public matrix. We use the modular error law: the encryption equations of
`DualRegev.exists_scheme` depend only on the residues of the integer errors. That wanted
statement is not a scheme we can apply. Here all error coordinates are independent.

The security parameter `κ` need not be the dimension. We use `AsymptoticallySecure` with
`lweAdvantage`, the body of `DecisionLWE` with this indexing. The two public inputs to a
distinguisher are separate bit streams, as are the key and ciphertext for the CPA adversary.
A computation taking polynomial time in `κ` can read only a polynomial prefix of each
sequential input. We allow any polynomial prefix bound and use `IsPolyTime` on the resulting
polynomial-size inputs, so no bound on the dimensions is needed to restrict the running time.

## References

* [C. Gentry, C. Peikert and V. Vaikuntanathan, *How to Use a Short Basis: Trapdoors for Hard
  Lattices and New Cryptographic Constructions* (§7.1, Theorem 7.1, pp. 26–27)][gpv2008basis].
* [C. Peikert, *A Decade of Lattice Cryptography* (§4.2.1, Definitions 4.2.1 and 4.2.3,
  pp. 22–23; §5.2.2, pp. 38–39)][peikert2016decade].
-/

namespace Cslib.Crypto.PublicKey.DualRegev

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.Assumptions Cslib.Crypto.PublicKey.MLKEM
open Cslib.Probability.PMF (uniformOfFintype)
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open scoped Matrix Cslib.Probability.PMF

/-- **Dual-Regev IND-CPA security from decision LWE.** At each security parameter $κ$, take
positive dimensions $m,n$, positive width $w$, modulus $q=2^w$ and a residue law $χ$.
Assume that $m-nw$ eventually exceeds every constant multiple of $\log κ$. The public key
is $(A,u)$ with $A$ uniform of size $m\times n$ and $u=A^T e$ for an independent uniform
binary secret $e$. Encrypt $μ$ as $(As+x,u^T s+x_0+μ2^{w-1})$ with fresh uniform $s$ and
$m+1$ independent errors of law $χ$, independent of $s$. Decryption uses one-bit compression
of the scalar minus the secret's inner product with the vector.

For every polynomial coin budget and adversary using that many fair bits, the absolute
bias of a correct CPA guess is at most twice the decision-LWE advantage of the following
test plus the statistical distance of the public key from uniform. This distance is at most
$\frac12\sqrt{q^n/2^m}$. Split the sample matrix into first row $u^T$ and remaining rows
$A$. Select one of the adversary's two bits by a fresh fair coin. Shift the first response
by that message times $2^{w-1}$, use the rest unchanged and test for a correct guess.

The reduction takes uniform polynomial-time adversaries to uniform polynomial-time tests.
If decision LWE with $m+1$ samples and law $χ$ has negligible advantage for every such test,
then every such CPA adversary has negligible bias. Algorithms receive unary $κ$ and
polynomially many fair bits (one extra bit for the LWE test). Uniform polynomial-time
functions process polynomial prefixes of the encoded matrix and response tapes, or the
corresponding key and ciphertext tapes. The syndrome row and scalar come first on their
respective tapes, with fixed-width words written most significant bit first. A bit encodes
as itself. Recursively, a list concatenates the framed encodings of its elements: for each
element, replace every bit `b` of its encoding by `1b`, then append `0`. There is no
additional terminator for the list.

Source: [C. Gentry, C. Peikert and V. Vaikuntanathan, *How to Use a Short Basis: Trapdoors
for Hard Lattices and New Cryptographic Constructions* (§7.1, Theorem 7.1 and proof,
pp. 26–27)][gpv2008basis]; [C. Peikert, *A Decade of Lattice Cryptography*
(§4.2.1, Definitions 4.2.1 and 4.2.3, pp. 22–23; §5.2.2, (5.2.4)–(5.2.6) and security
argument, pp. 38–39)][peikert2016decade]. The first source uses a discrete Gaussian secret;
the second gives the binary version. The sources do not prove the stated concrete bounds
or formalize the tape convention used here. -/
public theorem_wanted indCPA_of_decisionLWE (w n m : ℕ → ℕ)
    (hw : ∀ κ, 1 ≤ w κ) (hn : ∀ κ, 1 ≤ n κ) (hm : ∀ κ, 1 ≤ m κ)
    (χ : (κ : ℕ) → PMF (ZMod (2 ^ w κ)))
    (hgap : ∀ C : ℝ, 0 < C → ∀ᶠ κ : ℕ in Filter.atTop,
      (n κ : ℝ) * w κ + C * Real.log κ < m κ) :
    let Z := fun κ => ZMod (2 ^ w κ)
    let PK := fun κ => Matrix (Fin (m κ)) (Fin (n κ)) (Z κ) × (Fin (n κ) → Z κ)
    let CT := fun κ => (Fin (m κ) → Z κ) × Z κ
    let offset := fun κ (μ : Bool) => ((μ.toNat * 2 ^ (w κ - 1) : ℕ) : Z κ)
    let scheme : (κ : ℕ) → PKEScheme Bool (PK κ) (Fin (m κ) → Bool) (CT κ) := fun κ =>
      { gen := (uniformOfFintype (Matrix (Fin (m κ)) (Fin (n κ)) (Z κ))).bind fun A =>
          (uniformOfFintype (Fin (m κ) → Bool)).map fun e =>
            ((A, (fun i => (e i).toNat : Fin (m κ) → Z κ) ᵥ* A), e)
        enc := fun pk μ => (uniformOfFintype (Fin (n κ) → Z κ)).bind fun s =>
          (lweErrors (χ κ) (m κ + 1)).map fun x =>
            (pk.1 *ᵥ s + (fun i => x i.succ), dotProduct pk.2 s + x 0 + offset κ μ)
        dec := fun e ct => some (decide ((coefficientCompression (2 ^ w κ) 1).1
          (ct.2 - dotProduct (fun i => ((e i).toNat : Z κ)) ct.1) = 1)) }
    let Δ := fun κ => dist ((scheme κ).gen.map Prod.fst) (uniformOfFintype (PK κ))
    let Samples := fun κ => Matrix (Fin (m κ + 1)) (Fin (n κ)) (Z κ)
    let Reply := fun κ => Fin (m κ + 1) → Z κ
    let key : (κ : ℕ) → Samples κ → PK κ := fun _ M => (M.submatrix Fin.succ id, M 0)
    let shifted : (κ : ℕ) → Reply κ → Bool → CT κ := fun κ y μ =>
      (fun i => y i.succ, y 0 + offset κ μ)
    let word := fun κ (z : Z κ) => List.ofFn fun i : Fin (w κ) =>
      z.val.testBit (w κ - 1 - i.val)
    let row := fun κ (v : Fin (n κ) → Z κ) => List.ofFn fun i => word κ (v i)
    let keyBits := fun κ (pk : PK κ) =>
      bitEncode (row κ pk.2 :: List.ofFn (fun i => row κ (pk.1 i)))
    let ctBits := fun κ (ct : CT κ) =>
      bitEncode (word κ ct.2 :: List.ofFn (fun i => word κ (ct.1 i)))
    let tape := fun (r : Polynomial ℕ) (κ : ℕ) => Fin (r.eval κ) → Bool
    let test := fun r κ => Samples κ → Reply κ → Bool × tape r κ → Bool
    let efficient := fun r (D : (κ : ℕ) → test r κ) =>
      ∃ (p : Polynomial ℕ) (run : List Bool × Bool × List Bool × List Bool × List Bool → Bool),
        IsPolyTime run ∧ ∀ κ M y b ρ, D κ M y (b, ρ) =
          run (List.replicate κ true, b, List.ofFn ρ, (keyBits κ (key κ M)).take (p.eval κ),
            (ctBits κ (shifted κ y false)).take (p.eval κ))
    let hard := ∀ r : Polynomial ℕ, AsymptoticallySecure (Adv := test r)
      (fun κ D => lweAdvantage (χ κ) D) (efficient r)
    (∀ κ, Δ κ ≤ (1 / 2 : ℝ) * Real.sqrt (((2 : ℝ) ^ w κ) ^ n κ / 2 ^ m κ)) ∧
    ∀ r : Polynomial ℕ,
      let Adv := fun κ => PubCPAAdversary Bool (PK κ) (CT κ) (tape r κ)
      let red := fun κ (A : Adv κ) (M : Samples κ) (y : Reply κ) (coins : Bool × tape r κ) =>
        let pk := key κ M
        let μ := pick (A.choose pk coins.2) coins.1
        A.guess pk (shifted κ y μ) coins.2 == coins.1
      let ppt := fun (A : (κ : ℕ) → Adv κ) =>
        ∃ (p : Polynomial ℕ) (choose : List Bool × List Bool × List Bool → Bool × Bool)
          (guess : List Bool × List Bool × List Bool × List Bool → Bool),
          IsPolyTime choose ∧ IsPolyTime guess ∧ ∀ κ,
            (A κ).coins = uniformOfFintype (tape r κ) ∧
            ∀ pk ρ,
              let unary := List.replicate κ true
              let bits := List.ofFn ρ
              let pkView := (keyBits κ pk).take (p.eval κ)
              (A κ).choose pk ρ = choose (unary, bits, pkView) ∧
              ∀ ct, (A κ).guess pk ct ρ =
                guess (unary, bits, pkView, (ctBits κ ct).take (p.eval κ))
      (∀ κ (A : Adv κ), A.coins = uniformOfFintype (tape r κ) →
        pubCpaAdvantage (scheme κ) A ≤ 2 * lweAdvantage (χ κ) (red κ A) + Δ κ) ∧
      (∀ A, ppt A → efficient r (fun κ => red κ (A κ))) ∧
      (hard → PubCPASecure scheme (tape r) ppt)

end Cslib.Crypto.PublicKey.DualRegev
