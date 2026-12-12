/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.LWEWithSecretDistribution

@[expose] public noncomputable section

namespace Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

open Cslib.Probability.PMF (uniformOfFintype)
open scoped BigOperators

def distinguisherScore {n q T : ℕ} (M : (Fin n → ZMod q) → Fin q)
    (a : Fin T → Fin n → ZMod q) (K : Fin T → ZMod q) (i : Fin n) : ℤ :=
  ∑ t, |((M (a t)).val : ℤ) -
    ((M (Function.update (a t) i (a t i + K t))).val : ℤ)|

def verdeInterval (q : ℕ) : Finset (Fin q) :=
  Finset.univ.filter fun k => 3 * q < 10 * k.val ∧ 10 * k.val < 7 * q

def verdeOffsets (q : ℕ) (hI : (verdeInterval q).Nonempty) :
    PMF (Fin 128 → ZMod q) := by
  letI : Nonempty {k : Fin q // k ∈ verdeInterval q} :=
    ⟨⟨hI.choose, hI.choose_spec⟩⟩
  exact (uniformOfFintype (Fin 128 → {k : Fin q // k ∈ verdeInterval q})).map
    fun K t => ((K t).val.val : ZMod q)

abbrev RecoveryOutput (n q : ℕ) := Finset (Fin n) × (Fin n → ZMod q)

abbrev RecoveryFamily (n q : ℕ) (H : Finset (Fin (n + 1))) :=
  {h : Fin (n + 1) // h ∈ H} → RecoveryOutput n q

structure DistinguisherRecoveryData (n q : ℕ) where
  choose : (T : ℕ) → (Fin T → Fin n → ZMod q) → (Fin T → ZMod q) →
    Fin (n + 1) → RecoveryOutput n q
  sample : (T : ℕ) → PMF (Fin T → Fin n → ZMod q) → PMF (Fin T → ZMod q) →
    (H : Finset (Fin (n + 1))) → PMF (RecoveryFamily n q H)
  verde : (μTrain : PMF (Fin n → ZMod q)) →
    (μReduced : PMF (Fin 128 → Fin n → ZMod q)) →
    (∀ t : Fin 128, μReduced.map (fun a => a t) = μTrain) →
    (verdeInterval q).Nonempty →
    (H : Finset (Fin (n + 1))) → PMF (RecoveryFamily n q H)
  picante : (T : ℕ) → PMF (Fin T → ZMod q) →
    (H : Finset (Fin (n + 1))) → PMF (RecoveryFamily n q H)

/-- **Distinguisher-based secret recovery for sparse LWE secrets.**

For positive dimension `n`, modulus `q ≥ 2`, a supplied model
`M : (Fin n → ZMod q) → Fin q`, and a fixed priority permutation `priority`, provide
a candidate-support procedure. Model outputs are read as integers in `[0,q)`.
On `T` supplied test vectors and modular offsets `K`, coordinate `i` has score
`∑ t, |M(a t) - M(a t + K t eᵢ)|`, with subtraction and absolute value in `ℤ`.
For each weight `h ≤ n`, select exactly `h` coordinates in decreasing score order;
equal scores favor smaller `priority i`. The binary candidate is `1` on that support
and `0` elsewhere, reduced by the existing `reduceSecret`.

For a supplied finite range `H ⊆ {0, …, n}`, return the family of candidates for
every weight in `H`, using the same draws. The generic sampling law draws the test
batch and offset batch independently from supplied laws, then applies the procedure.
SALSA VERDE uses `128` held-out reduced vectors, each with the training-vector law,
and independent offsets uniform on the integer representatives in `(0.3q,0.7q)`;
this finite interval is required to be nonempty. The held-out batch law is supplied
and need not be uniform. SALSA PICANTE uses independent uniform coordinates in
`[0,q)` for its test vectors and a supplied offset law. Both compare the two model
predictions. The trained model and its data law are inputs; no accuracy hypothesis
or successful-recovery conclusion is imposed. Residual checking is external.

Sources: C. Y. Li, E. Wenger, Z. Allen-Zhu, F. Charton, and K. Lauter,
“SALSA VERDE: a machine learning attack on Learning With Errors with sparse small
secrets”, NeurIPS 36 (2023), arXiv:2306.11641v2, §§2–3;
C. Y. Li, J. Sotáková, E. Wenger, M. Malhou, E. Garcelon, F. Charton, and K. Lauter,
“SALSA PICANTE: a machine learning attack on LWE with binary secrets”, CCS (2023),
arXiv:2303.04178v3, §4.3, https://doi.org/10.1145/3576915.3623076;
E. Wenger, M. Chen, F. Charton, and K. Lauter, “SALSA: Attacking Lattice Cryptography
with Transformers”, NeurIPS 35 (2022), arXiv:2207.04785v2, §4.3 and Appendix C.2. -/
def_wanted distinguisherBasedSecretRecovery {n q : ℕ} [NeZero q]
    (hn : 1 ≤ n) (hq : 2 ≤ q) (M : (Fin n → ZMod q) → Fin q)
    (priority : Equiv.Perm (Fin n)) :
    {d : DistinguisherRecoveryData n q //
      (∀ (T : ℕ) (a : Fin T → Fin n → ZMod q) (K : Fin T → ZMod q)
          (h : Fin (n + 1)),
        let S := (d.choose T a K h).1
        S.card = h.val ∧
        (∀ i ∈ S, ∀ j ∉ S,
          distinguisherScore M a K j < distinguisherScore M a K i ∨
            (distinguisherScore M a K i = distinguisherScore M a K j ∧
              priority i < priority j)) ∧
        (d.choose T a K h).2 =
          reduceSecret q (fun i => if i ∈ S then (1 : ℤ) else 0)) ∧
      (∀ (T : ℕ) (μA : PMF (Fin T → Fin n → ZMod q))
          (μK : PMF (Fin T → ZMod q)) (H : Finset (Fin (n + 1))),
        d.sample T μA μK H = μA.bind fun a =>
          μK.map fun K => fun h => d.choose T a K h.val) ∧
      (∀ (μTrain : PMF (Fin n → ZMod q))
          (μReduced : PMF (Fin 128 → Fin n → ZMod q))
          (hReduced : ∀ t : Fin 128, μReduced.map (fun a => a t) = μTrain)
          (hI : (verdeInterval q).Nonempty) (H : Finset (Fin (n + 1))),
        d.verde μTrain μReduced hReduced hI H =
          d.sample 128 μReduced (verdeOffsets q hI) H) ∧
      (∀ (T : ℕ) (μK : PMF (Fin T → ZMod q)) (H : Finset (Fin (n + 1))),
        d.picante T μK H =
          d.sample T (uniformOfFintype (Fin T → Fin n → ZMod q)) μK H)}

end Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret
