/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.Commitment.SomewhereStatisticallyBindingHash
import CSLibExt.Privacy.HypothesisTesting

/-!
# Somewhere extractable hashes

A somewhere statistically binding (SSB) hash whose key generation at a hidden index also outputs a
trapdoor, from which an extraction algorithm recovers, from any digest, the value that can be opened
at the bound position. The conditions on the keys are those of
`CSLibExt.Crypto.Protocols.Commitment.SomewhereStatisticallyBindingHash`; extraction correctness
implies the statistical binding at the bound position. The notion is
`IsSomewhereExtractableHash`.

## References

* P. Hubáček and D. Wichs, *On the Communication Complexity of Secure Function Evaluation with
  Long Output*, ITCS (2015) (not read; unverified)
* A. R. Choudhuri, A. Jain and Z. Jin, *SNARGs for P from LWE*, FOCS (2021), IACR ePrint
  2021/808, Section 3.5 and Theorem 4 (not read; unverified)
* Y. T. Kalai, V. Vaikuntanathan and R. Y. Zhang, *Somewhere Statistical Soundness, Post-Quantum
  Security, and SNARGs*, TCC (2021), Definition 3.1 and Theorem 3.3 (not read; unverified)
-/

public section

namespace Cslib.Crypto.Protocols.Commitment.SomewhereExtractableHash

open Cslib.Crypto.Framework Cslib.Crypto.Protocols.Commitment.SomewhereStatisticallyBindingHash

variable {Γ : Type*} {K T C P : ℕ → ℕ → Type*}

/-- **Key generation without the trapdoor.** The keys of key generation with trapdoors, which gives
for a security parameter $n$, an input length $N$ and an index $i$ a distribution on pairs of a key
and a trapdoor: its first marginal.

Generating the key and the trapdoor as one distribution, whose first marginal is the key generation
of the somewhere statistically binding hash, is introduced here.

Source: the trapdoor output with the key in the definition on the repository page
`somewhere-extractable-hash.md` in the folder `batch-arguments-and-snargs-for-p/` of
`graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/`, which credits Y. T. Kalai,
V. Vaikuntanathan and R. Y. Zhang, *Somewhere Statistical Soundness, Post-Quantum Security, and
SNARGs*, TCC (2021), Definition 3.1 and Theorem 3.3 (not read; unverified). -/
noncomputable def keyGen (genT : (n N : ℕ) → Fin N → PMF (K n N × T n N)) :
    (n N : ℕ) → Fin N → PMF (K n N) :=
  fun n N i => (genT n N i).map Prod.fst

/-- **Extraction that succeeds at a position.** Extraction $e$ from the digests of one keyed hash
with local openings succeeds at position $i$ when, for every digest $c$, every value with a valid
local opening at position $i$ against $c$ is the value $e(c)$ extracted from it.

Reading the extraction of the value that can be opened at the bound position as extraction from the
trapdoor and the digest that returns every value with a valid local opening there, by a
deterministic function, is introduced here.

Source: the extraction of the value that can be opened at the bound position in the definition on
the repository page `somewhere-extractable-hash.md` in the folder
`batch-arguments-and-snargs-for-p/` of
`graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/`, which credits Y. T. Kalai,
V. Vaikuntanathan and R. Y. Zhang, *Somewhere Statistical Soundness, Post-Quantum Security, and
SNARGs*, TCC (2021), Definition 3.1 and Theorem 3.3 (not read; unverified). -/
def ExtractsAt {N : ℕ} {C' P' : Type*} (V : VectorCommitmentScheme N Γ C' P') (e : C' → Γ)
    (i : Fin N) : Prop :=
  ∀ (c : C') (u : Γ) (π : P'), V.verify i u c π = true → e c = u

/-- **The extraction-correctness requirement.** For input lengths $N_n \le 2^n$ and indices $i_n$
chosen for each security parameter $n$, the probability that a key–trapdoor pair drawn at index
$i_n$ has an extraction that fails at position $i_n$ is negligible.

Requiring extraction to succeed except with negligible probability over the key and the trapdoor, at
the input lengths $N \le 2^n$, as for statistical binding, is introduced here.

Source: the extraction-correctness requirement in the definition on the repository page
`somewhere-extractable-hash.md` in the folder `batch-arguments-and-snargs-for-p/` of
`graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/`, which credits Y. T. Kalai,
V. Vaikuntanathan and R. Y. Zhang, *Somewhere Statistical Soundness, Post-Quantum Security, and
SNARGs*, TCC (2021), Definition 3.1 and Theorem 3.3 (not read; unverified). -/
def ExtractionCorrect (genT : (n N : ℕ) → Fin N → PMF (K n N × T n N))
    (ext : (n N : ℕ) → T n N → C n N → Γ)
    (H : (n N : ℕ) → K n N → VectorCommitmentScheme N Γ (C n N) (P n N)) : Prop :=
  ∀ (N : ℕ → ℕ) (i : (n : ℕ) → Fin (N n)), (∀ n, N n ≤ 2 ^ n) → NegligibleAdv fun n =>
    ((genT n (N n) (i n)).toOuterMeasure
      {kt | ¬ ExtractsAt (H n (N n) kt.1) (ext n (N n) kt.2) (i n)}).toReal

/-- **Somewhere extractable hash at one hidden position.** Key generation gives, for a security
parameter $n$, an input length $N$ and a hidden index $i \in \{0, \dots, N - 1\}$, a distribution
$\mathrm{Gen}_{n,N}(i)$ on pairs of a key $k$ and a trapdoor $t$; each key gives a keyed hash with
local openings over the alphabet $\Gamma$, whose digests are bit strings of length $\ell(n, N)$ and
whose local openings are bit strings of length $p(n, N)$, and an extraction algorithm maps a
trapdoor and a digest to a value in $\Gamma$. They form a somewhere extractable hash, for a class
of admissible adversary families with coins in nonempty sets $R_n$, when

* the keys of $\mathrm{Gen}$ form a somewhere statistically binding hash with local openings for
  that class: the digest and opening lengths are $\mathrm{poly}(n, \log N)$, honest local openings
  verify, keys generated at two indices are indistinguishable (index hiding), and a key generated at
  an index $i$ admits two valid local openings at position $i$ to different values only with
  negligible probability;
* extraction is correct: for input lengths $N \le 2^n$ and indices chosen arbitrarily at each
  security parameter, the probability that a pair $(k, t)$ generated at an index $i$ admits a digest
  $c$ and a value $u$ with a valid local opening at position $i$ against $c$ under the key $k$ such
  that extraction from $t$ and $c$ does not return $u$ is negligible.

Generating the key and the trapdoor as one distribution, whose first marginal is the key generation
of the somewhere statistically binding hash, is introduced here. Reading the extraction of the value
that can be opened at the bound position as extraction from the trapdoor and the digest that
returns every value with a valid local opening there, by a deterministic function, is introduced
here. Requiring extraction to succeed except with negligible probability over the key and the
trapdoor, at the input lengths $N \le 2^n$, as for statistical binding, is introduced here.

Source: as defined on the repository page `somewhere-extractable-hash.md` in the folder
`batch-arguments-and-snargs-for-p/` of
`graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/`, which credits P. Hubáček and
D. Wichs, *On the Communication Complexity of Secure Function Evaluation with Long Output*,
ITCS (2015) (not read; unverified), A. R. Choudhuri, A. Jain and Z. Jin, *SNARGs for P from LWE*,
FOCS (2021), IACR ePrint 2021/808, Section 3.5 and Theorem 4 (not read; unverified), and
Y. T. Kalai, V. Vaikuntanathan and R. Y. Zhang, *Somewhere Statistical Soundness, Post-Quantum
Security, and SNARGs*, TCC (2021), Definition 3.1 and Theorem 3.3 (not read; unverified). -/
def IsSomewhereExtractableHash {ℓ p : ℕ → ℕ → ℕ}
    (genT : (n N : ℕ) → Fin N → PMF (K n N × T n N))
    (ext : (n N : ℕ) → T n N → (Fin (ℓ n N) → Bool) → Γ)
    (H : (n N : ℕ) → K n N →
      VectorCommitmentScheme N Γ (Fin (ℓ n N) → Bool) (Fin (p n N) → Bool))
    (R : ℕ → Type*) [∀ n, Nonempty (R n)]
    (Admissible : ((n : ℕ) → IndexHidingAdversary (K n) (R n)) → Prop) : Prop :=
  IsSSBHash (keyGen genT) H R Admissible ∧ ExtractionCorrect genT ext H

/-! ### Characterisation lemmas and the binding implication -/

/-- **Key generation as a marginal.** The key generation at an index is the first marginal of the
distribution on key–trapdoor pairs.

Source: derived here. -/
theorem keyGen_apply (genT : (n N : ℕ) → Fin N → PMF (K n N × T n N)) (n N : ℕ) (i : Fin N) :
    keyGen genT n N i = (genT n N i).map Prod.fst := by
  unfold keyGen; rfl

/-- **Characterisation of extraction at a position.** Extraction $e$ succeeds at position $i$ for a
keyed hash with local openings exactly when, for every digest $c$, every value $u$ with a valid
local opening at position $i$ against $c$ is $e(c)$.

Source: derived here. -/
theorem extractsAt_iff {N : ℕ} {C' P' : Type*} (V : VectorCommitmentScheme N Γ C' P')
    (e : C' → Γ) (i : Fin N) :
    ExtractsAt V e i ↔ ∀ (c : C') (u : Γ) (π : P'), V.verify i u c π = true → e c = u := by
  unfold ExtractsAt; exact Iff.rfl

/-- **Characterisation of extraction correctness.** Extraction is correct exactly when, for input
lengths $N_n \le 2^n$ and indices $i_n$ chosen at each security parameter $n$, the probability that
a key–trapdoor pair drawn at index $i_n$ has an extraction failing at position $i_n$ is negligible.

Source: derived here. -/
theorem extractionCorrect_iff (genT : (n N : ℕ) → Fin N → PMF (K n N × T n N))
    (ext : (n N : ℕ) → T n N → C n N → Γ)
    (H : (n N : ℕ) → K n N → VectorCommitmentScheme N Γ (C n N) (P n N)) :
    ExtractionCorrect genT ext H ↔
      ∀ (N : ℕ → ℕ) (i : (n : ℕ) → Fin (N n)), (∀ n, N n ≤ 2 ^ n) → NegligibleAdv fun n =>
        ((genT n (N n) (i n)).toOuterMeasure
          {kt | ¬ ExtractsAt (H n (N n) kt.1) (ext n (N n) kt.2) (i n)}).toReal := by
  unfold ExtractionCorrect; exact Iff.rfl

/-- **Extraction binds its position.** If extraction succeeds at position $i$ for a keyed hash with
local openings, then the hash is binding at position $i$: two values with valid local openings at
position $i$ against the same digest are both the extracted value.

Source: derived here. -/
theorem ExtractsAt.bindingAt {N : ℕ} {C' P' : Type*} {V : VectorCommitmentScheme N Γ C' P'}
    {e : C' → Γ} {i : Fin N} (h : ExtractsAt V e i) : BindingAt V i :=
  fun c u u' π π' hu hu' => (h c u π hu).symm.trans (h c u' π' hu')

/-- **Extraction correctness implies somewhere statistical binding.** If extraction is correct
for key generation with trapdoors, then its key generation and the keyed hashes with local openings
of its keys are somewhere statistically binding.

Source: derived here. -/
theorem ExtractionCorrect.somewhereStatisticallyBinding
    {genT : (n N : ℕ) → Fin N → PMF (K n N × T n N)} {ext : (n N : ℕ) → T n N → C n N → Γ}
    {H : (n N : ℕ) → K n N → VectorCommitmentScheme N Γ (C n N) (P n N)}
    (he : ExtractionCorrect genT ext H) : SomewhereStatisticallyBinding (keyGen genT) H := by
  intro N i hN
  refine (he N i hN).mono fun n => ?_
  rw [keyGen_apply, PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (CSLibExt.Privacy.HypothesisTesting.toOuterMeasure_ne_top _ _ _)
    (PMF.toOuterMeasure_mono _ ?_)
  rintro kt ⟨hk, -⟩ hext
  exact hk hext.bindingAt

/-- **Perfect extraction implies extraction correctness.** If for every security parameter $n$,
input length $N \le 2^n$, index $i$ and key–trapdoor pair that key generation outputs at $i$ with
positive probability, extraction from the trapdoor succeeds at position $i$, then extraction is
correct.

Source: derived here. -/
theorem ExtractionCorrect.of_forall_mem_support
    {genT : (n N : ℕ) → Fin N → PMF (K n N × T n N)} {ext : (n N : ℕ) → T n N → C n N → Γ}
    {H : (n N : ℕ) → K n N → VectorCommitmentScheme N Γ (C n N) (P n N)}
    (h : ∀ n N, N ≤ 2 ^ n → ∀ (i : Fin N), ∀ kt ∈ (genT n N i).support,
      ExtractsAt (H n N kt.1) (ext n N kt.2) i) :
    ExtractionCorrect genT ext H := fun N i hN =>
  negligibleAdv_zero.mono fun n => by
    have h0 : (genT n (N n) (i n)).toOuterMeasure
        {kt | ¬ ExtractsAt (H n (N n) kt.1) (ext n (N n) kt.2) (i n)} = 0 :=
      (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr
        (Set.disjoint_left.mpr fun kt hk hk' => hk' (h n (N n) (hN n) (i n) kt hk))
    simp [h0]

/-- **Characterisation of somewhere extractable hashes.** Key generation with trapdoors, an
extraction algorithm and keyed hashes with local openings form a somewhere extractable hash exactly
when the digest and opening lengths are $\mathrm{poly}(n, \log N)$, the keys have correct openings
and are index hiding, and extraction is correct; the statistical binding of the keys follows from
extraction correctness.

Source: derived here. -/
theorem isSomewhereExtractableHash_iff {ℓ p : ℕ → ℕ → ℕ}
    (genT : (n N : ℕ) → Fin N → PMF (K n N × T n N))
    (ext : (n N : ℕ) → T n N → (Fin (ℓ n N) → Bool) → Γ)
    (H : (n N : ℕ) → K n N →
      VectorCommitmentScheme N Γ (Fin (ℓ n N) → Bool) (Fin (p n N) → Bool))
    (R : ℕ → Type*) [∀ n, Nonempty (R n)]
    (Admissible : ((n : ℕ) → IndexHidingAdversary (K n) (R n)) → Prop) :
    IsSomewhereExtractableHash genT ext H R Admissible ↔
      PolyBoundedInLog ℓ ∧ PolyBoundedInLog p ∧ OpeningCorrect (keyGen genT) H ∧
        IndexHiding (keyGen genT) R Admissible ∧ ExtractionCorrect genT ext H := by
  unfold IsSomewhereExtractableHash
  constructor
  · rintro ⟨⟨hℓ, hp, hc, hih, -⟩, he⟩
    exact ⟨hℓ, hp, hc, hih, he⟩
  · rintro ⟨hℓ, hp, hc, hih, he⟩
    exact ⟨⟨hℓ, hp, hc, hih, he.somewhereStatisticallyBinding⟩, he⟩

/-- **A somewhere extractable hash is an SSB hash.** The keys of a somewhere extractable hash
form a somewhere statistically binding hash with local openings for the same class.

Source: derived here. -/
theorem IsSomewhereExtractableHash.isSSBHash {ℓ p : ℕ → ℕ → ℕ}
    {genT : (n N : ℕ) → Fin N → PMF (K n N × T n N)}
    {ext : (n N : ℕ) → T n N → (Fin (ℓ n N) → Bool) → Γ}
    {H : (n N : ℕ) → K n N →
      VectorCommitmentScheme N Γ (Fin (ℓ n N) → Bool) (Fin (p n N) → Bool)}
    {R : ℕ → Type*} [∀ n, Nonempty (R n)]
    {Admissible : ((n : ℕ) → IndexHidingAdversary (K n) (R n)) → Prop}
    (h : IsSomewhereExtractableHash genT ext H R Admissible) :
    IsSSBHash (keyGen genT) H R Admissible := by
  unfold IsSomewhereExtractableHash at h
  exact h.1

end Cslib.Crypto.Protocols.Commitment.SomewhereExtractableHash
