/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.SymmetricKey.NonceCTR

@[expose] public section

namespace Cslib.Crypto.Modes

open Cslib.Crypto.Framework

/-- **Nonce CPA advantage of nonce-based counter mode.** Let `K`, `N`, `Y` and `R` be finite sets
with `K` and `R` nonempty, `N` with decidable equality and `Y` an additive group, let `ℓ` be a
natural number, and let `F : K → N × Fin ℓ → Y` be a keyed function. Let `A` be a nonce CPA
adversary against nonce-based counter mode `nonceCtrScheme F` (messages of at most `ℓ` blocks,
encrypted as `mⱼ + F k (n, j)` under a uniform key `k`), with uniform coins on `R`, that never
uses a nonce twice in a reachable run of either world. Then its nonce CPA advantage is at most
twice the PRF advantage of `F` against the distinguisher `nonceCtrReduction A`, whose coins are
uniform on `Bool × R`:
`nonceCpaAdvantage (nonceCtrScheme F) A ≤ 2 * prfAdvantage F (nonceCtrReduction A)`.
There is no term for collisions between PRF inputs. The case `ℓ = 0` is included.

The source states the bound for some elementary wrapper of `A`; the wrapper
`nonceCtrReduction A`, the uniform coins of `A`, the PRF input `(n, j)` in place of the
source's `n ℓ + j`, and blocks in an additive group in place of bit strings under XOR are this
statement's choices. The source does not prove the inequality: it leaves the proof as an
exercise, to be adapted from the proof of its Theorem 5.3.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(§5.5.2, Theorem 5.6 and (5.32), pp. 203–204; nonce CPA security, Attack Game 5.3, p. 202; PRF
advantage, Attack Game 4.2, pp. 132–133)][boneh2023cryptography]. -/
theorem_wanted nonceCtr_nonceCpaAdvantage_le {K N Y R : Type*} {ℓ : ℕ} [Fintype K] [Nonempty K]
    [Fintype N] [DecidableEq N] [AddGroup Y] [Fintype Y] [Fintype R] [Nonempty R]
    (F : K → N × Fin ℓ → Y)
    (A : NonceCPAAdversary (fun m : NonceCtrMsg ℓ Y => m.1.length) N (List Y) R)
    (hA : A.coins = Cslib.Probability.PMF.uniformOfFintype R)
    (hN : A.NonceRespecting (nonceCtrScheme F)) :
    nonceCpaAdvantage (nonceCtrScheme F) A ≤ 2 * PRF.prfAdvantage F (nonceCtrReduction A)

/-- **Nonce-based counter mode is nonce CPA secure.** For each security parameter `n`, let
`K n`, `N n`, `Y n` and `R n` be finite sets with `K n` and `R n` nonempty, `N n` with decidable
equality and `Y n` an additive group, let `ℓ n` be a natural number, and let
`F n : K n → N n × Fin (ℓ n) → Y n` be a keyed function. Take a class `AdmA` of admissible
families of nonce CPA adversaries against `nonceCtrScheme (F n)`, each of which draws its coins
uniformly from `R n`, and a class `AdmB` of admissible PRF distinguisher families that contains,
for every family `A` in `AdmA`, the family `nonceCtrReduction (A n)`. If `F` is a secure PRF
relative to `AdmB`, then nonce-based counter mode is nonce CPA secure relative to `AdmA`: every
family in `AdmA` that is nonce-respecting at every security parameter has negligible nonce CPA
advantage.

This is the asymptotic form of the source's theorem; `nonceCtr_nonceCpaAdvantage_le` is its
concrete bound. The efficiency of `F` and of the adversaries is not modelled; any restriction on
them is what the two classes encode. In particular, `hred` assumes that `AdmB` contains the
wrappers, and neither class constrains how `F` is computed. The wrapper's cost is as follows: for
each query with a fresh nonce it makes `ℓ n` PRF queries, whatever the length of the message; at
a repeated nonce it makes no PRF query and stops; and it checks each nonce against the list of
earlier nonces, so that `q` nonce queries take up to `q (q - 1) / 2` nonce comparisons. The
wrapper `nonceCtrReduction`, the uniform coins of the adversaries, the PRF input `(n, j)` in
place of the source's `n ℓ + j`, and blocks in an additive group in place of bit strings under
XOR are this statement's choices. The source does not prove the theorem: it leaves the proof as
an exercise, to be adapted from the proof of its Theorem 5.3.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(§5.5.2, Theorem 5.6, pp. 203–204; nonce CPA security, Definition 5.3, p. 202; secure PRF,
Definition 4.2, p. 133)][boneh2023cryptography]. -/
theorem_wanted nonceCtr_nonceCPASecure {K N Y R : ℕ → Type*} {ℓ : ℕ → ℕ}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (N n)] [∀ n, DecidableEq (N n)]
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (Y n)] [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
    (F : (n : ℕ) → K n → N n × Fin (ℓ n) → Y n)
    (AdmA : ((n : ℕ) → NonceCPAAdversary (fun m : NonceCtrMsg (ℓ n) (Y n) => m.1.length) (N n)
      (List (Y n)) (R n)) → Prop)
    (AdmB : ((n : ℕ) → Bool × R n → OracleComp (N n × Fin (ℓ n)) (Y n) Bool) → Prop)
    (hcoins : ∀ A, AdmA A → ∀ n, (A n).coins = Cslib.Probability.PMF.uniformOfFintype (R n))
    (hred : ∀ A, AdmA A → AdmB fun n => nonceCtrReduction (A n))
    (hF : PRF.PRFSecure F AdmB) :
    NonceCPASecure (fun n => nonceCtrScheme (F n)) AdmA

end Cslib.Crypto.Modes
