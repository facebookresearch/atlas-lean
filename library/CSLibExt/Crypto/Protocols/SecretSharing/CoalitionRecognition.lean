/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Advantage
public import Cslib.Crypto.Protocols.SecretSharing.Defs

/-!
# Recognizing authorized coalitions with a secret-sharing scheme

For a perfectly correct and perfectly private scheme on finitely many parties and a finite
nonempty secret space, a coalition's reconstruction can be tested by sharing a uniform secret
and checking the reconstruction against it. Authorized coalitions pass with probability `1`.
Unauthorized coalitions pass with probability `1 / |Secret|` for *every* deterministic guess
from the view. Thus certain acceptance recognizes authorization when there are at least two
secrets. We formalize the acceptance probabilities, not a running-time or repetition bound.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6,
  January 2023, §22.5, Definitions 22.17–22.20 and the recognition argument immediately after
  Definition 22.20 (pp. 975–976), https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Scheme

open Cslib.Crypto.Framework (winProb winProb_pure)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped ENNReal

open scoped Classical in
/-- **Recognizing authorized coalitions with a secret-sharing scheme.** Let `scheme` have a
monotone authorization predicate on finite coalitions of an arbitrary party type `Party`,
correctness for every secret and randomness seed on authorized coalitions, and identical view laws
for all secrets on unauthorized coalitions. Given a deterministic guess function from a coalition's
view to `Secret`, the test samples a secret uniformly from the finite nonempty type `Secret`,
samples its restricted shares using the scheme's fixed randomness law, and accepts exactly when
the guess equals the sampled secret. For any finite coalition `s`, including the empty one:

* If `s` is authorized, running the test with the scheme's reconstruction `scheme.reconstruct s`
  accepts with probability `1`.
* If `s` is unauthorized, running the test with any deterministic guess `guess` accepts with
  probability exactly `1 / |Secret|`.
* If `|Secret| ≥ 2`, running the test with `scheme.reconstruct s` accepts with probability `1` if
  and only if `s` is authorized. A singleton secret space is allowed in the first two clauses.

Source: Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6,
§22.5, recognition argument immediately after Definition 22.20 (p. 976).
The source defines the ambient party set as finite (Definition 22.18) and tests the scheme's
combiner; the extension to finite coalitions of an arbitrary party type and the exact `1/|Secret|`
equality for every deterministic unauthorized-view guess are derived here. -/
theorem coalition_recognition {Secret Randomness Party Share : Type*}
    [Fintype Secret] [Nonempty Secret]
    (scheme : Scheme Secret Randomness Party Share) (s : Finset Party) :
    let test (guess : (s → Share) → Secret) :=
      (uniformOfFintype Secret).bind fun z =>
        (scheme.viewDist s z).map fun v => decide (guess v = z)
    (scheme.authorized s → winProb (test (scheme.reconstruct s)) = 1) ∧
    (¬ scheme.authorized s → ∀ guess, winProb (test guess) = 1 / Fintype.card Secret) ∧
    (2 ≤ Fintype.card Secret →
      (winProb (test (scheme.reconstruct s)) = 1 ↔ scheme.authorized s)) := by
  intro test
  have hcorrect (hs : scheme.authorized s) : winProb (test (scheme.reconstruct s)) = 1 := by
    have hdraw (z : Secret) :
        (scheme.viewDist s z).map (fun v => decide (scheme.reconstruct s v = z)) =
          PMF.pure true := by
      change (scheme.gen.map (fun r => scheme.view s r z)).map _ = _
      rw [PMF.map_comp]
      have h : (fun v => decide (scheme.reconstruct s v = z)) ∘ (fun r => scheme.view s r z) =
          Function.const Randomness true := by
        funext r
        simp [scheme.reconstruct_view_eq_secret r z hs]
      rw [h, PMF.map_const]
    dsimp only [test]
    simp only [hdraw, PMF.bind_const, winProb_pure, ite_true]
  have hprivate (hs : ¬ scheme.authorized s) (guess : (s → Share) → Secret) :
      winProb (test guess) = 1 / Fintype.card Secret := by
    let prior := uniformOfFintype Secret
    let view := scheme.viewDist s (Classical.choice ‹Nonempty Secret›)
    have hview (z : Secret) : scheme.viewDist s z = view :=
      scheme.viewDist_eq_of_not_authorized hs z _
    change winProb (prior.bind fun z => (scheme.viewDist s z).map fun v => decide (guess v = z)) = _
    simp only [hview]
    change winProb (prior.bind fun z => view.bind fun v => PMF.pure (decide (guess v = z))) = _
    rw [PMF.bind_comm]
    have hone (v : s → Share) :
        (prior.bind fun z => PMF.pure (decide (guess v = z))) true =
          (Fintype.card Secret : ℝ≥0∞)⁻¹ := by
      change (prior.map fun z => decide (guess v = z)) true = _
      rw [PMF.map_apply, tsum_eq_single (guess v)]
      · simp [prior]
      · intro z hz
        simp [Ne.symm hz]
    rw [winProb, PMF.bind_apply]
    simp_rw [hone]
    rw [ENNReal.tsum_mul_right, view.tsum_coe, one_mul]
    simp [one_div]
  refine ⟨hcorrect, hprivate, fun hcard => ⟨?_, hcorrect⟩⟩
  intro h
  by_contra hs
  rw [hprivate hs] at h
  have hcard' : (1 : ℝ) < Fintype.card Secret := by
    exact_mod_cast (show 1 < Fintype.card Secret from hcard)
  exact (div_lt_one (zero_lt_one.trans hcard')).mpr hcard' |>.ne h

end Cslib.Crypto.Protocols.SecretSharing.Scheme
