/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Migration
public import CSLibExt.Crypto.SymmetricKey.CBCMACReduction
public import CSLibExt.Crypto.SymmetricKey.LengthPrependedCBCMAC
public import CSLibExt.Crypto.SymmetricKey.PrefixFreePRF

@[expose] public section

namespace Cslib.Crypto.Modes

open Cslib.Crypto.Framework

/-- **CBC-MAC is a prefix-free PRF.** At each security parameter `n`, take finite nonempty
key and coin types `K n` and `S n`, sampled independently and uniformly, a keyed function `F n`
on `n`-bit blocks with XOR, and a block limit `ℓ n`. Start raw CBC-MAC at zero, with no length
block. Let `D` be a distinguisher making at most `Q` queries on every path. For every coin
value and every function oracle, require that its queries have lengths from one to `ℓ n` and
that none is a proper prefix of another. Repeated queries are allowed. Its PRF advantage is at
most that of its block-oracle simulation against `F n` plus `Q² (ℓ n)² / 2ⁿ`.
The ideal oracle is uniform on functions on all bounded lists. Its value on the empty list
is never queried; when `ℓ n = 0` there are no queries.

Use any class `Efficient` of block distinguisher families. A family is admissible if it belongs
to this class and has a polynomial bound on block queries on every path. For message algorithms,
admissibility is tested on the simulation, including the final check by `PRF.macReduction`
for a forger. Thus the bound applies to the number of blocks processed, without assuming a
polynomial cap on `ℓ` itself. As in `PRF.PRFSecure`, query counts alone do not model running
time, and no evaluation cost is imposed on `F`.

If `F` is PRF-secure for this class of admissible families and `2⁻ⁿ` is negligible, then
raw CBC-MAC is prefix-free PRF-secure on nonempty messages up to the given limit. For every
fixed positive number `d` of blocks it is an ordinary PRF and a strongly unforgeable MAC:
the probability of producing a valid message-tag pair not previously returned is negligible.

Source: ATLAS, *CBC-MAC is a prefix-free PRF* (statement, displayed bound and fixed-length
corollary). -/
theorem_wanted cbcMac_prefixFreePRF {K S : ℕ → Type*}
    [finK : ∀ n, Fintype (K n)] [neK : ∀ n, Nonempty (K n)]
    [finS : ∀ n, Fintype (S n)] [neS : ∀ n, Nonempty (S n)]
    (F : (n : ℕ) → K n → CBCMACBlock n → CBCMACBlock n) (ℓ : ℕ → ℕ) :
    let Msg := fun n => PRF.BoundedInput (CBCMACBlock n) (ℓ n)
    let raw := fun n k (m : Msg n) => cbcMacList (F n k) m.val
    let legal := fun n (D : S n → OracleComp (Msg n) (CBCMACBlock n) Bool) =>
      ∀ s O m, m ∈ (D s).queries O → m.val ≠ []
    (∀ n Q (D : S n → OracleComp (Msg n) (CBCMACBlock n) Bool),
      legal n D → PRF.PrefixFreeDistinguisher D → (∀ s, FreeM.IsQueryBounded Q (D s)) →
      PRF.prfAdvantage (raw n) D ≤
        PRF.prfAdvantage (F n) (fun s => cbcMacReduction Subtype.val (D s)) +
          (Q : ℝ) ^ 2 * (ℓ n : ℝ) ^ 2 / 2 ^ n) ∧
    ∀ Efficient : ((n : ℕ) → S n → OracleComp (CBCMACBlock n) (CBCMACBlock n) Bool) → Prop,
      let adm := fun B => Efficient B ∧
        PolyQueryBounded (fun _ q A => ∀ s, FreeM.IsQueryBounded q (A s)) B
      PRF.PRFSecure F adm → NegligibleAdv (fun n => 1 / (2 : ℝ) ^ n) →
      PRF.PrefixFreePRFSecure raw (fun D => (∀ n, legal n (D n)) ∧
        adm (fun n s => cbcMacReduction Subtype.val (D n s))) ∧
      ∀ d : ℕ, 0 < d →
        let fixed := fun n k (m : Fin d → CBCMACBlock n) => cbcMac (F n k) m
        let admitted := fun (D : (n : ℕ) → S n →
            OracleComp (Fin d → CBCMACBlock n) (CBCMACBlock n) Bool) =>
          adm (fun n s => cbcMacReduction List.ofFn (D n s))
        PRF.PRFSecure fixed admitted ∧
        AsymptoticallySecure (fun n A =>
          winProb (macStrongGame (Migration.prfMac (fixed n)) (Migration.toMACForger A)))
          (fun A => admitted (fun n s => PRF.macReduction [] (A n s)))

end Cslib.Crypto.Modes
