/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.CarterWegman
import CSLibExt.Crypto.Framework.Averaging

/-!
# Pairwise prediction against a padded hash

Fixing the adversary's private coins gives a first message and a function of the answer.
The deterministic bound for `padHash` therefore applies before averaging over those coins.
-/

public section

namespace Cslib.Crypto.CarterWegman

open Cslib.Crypto.Framework (winProb winProb_bind_le winProb_map_uniform winProb_pure)
open Cslib.Probability.PMF (uniformOfFintype)

open Classical in
/-- **Pairwise unpredictability with a uniform offset.** Let $H_k : M \to T$ map messages
into a finite abelian group $T$, with $k$ uniform in a finite nonempty key space. Suppose
$\varepsilon \ge 0$ and $\Pr[H_k(y)-H_k(x)=d]\le\varepsilon$ for all distinct messages $x,y$ and all
$d\in T$. Set $H'(m)=H_k(m)+u$ for an independent uniform $u\in T$.

Let the adversary's private coins $r$ have any discrete law independent of $(k,u)$. The
adversary chooses a message $m$ as a function of $r$, then a pair $(m',t')$ as a function of
$r$ and $H'(m)$. The probability that $m'\ne m$ and $H'(m')=t'$ is at most
$\varepsilon$. With only one message no guess wins; with no messages there is no first query.

Sources:
- [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (v0.6, Definition 7.5
  and Remark 7.3, pp. 268–269; Attack Game 7.5, Definition 7.7, (7.32) and Lemma 7.11,
  pp. 275–276)][boneh2023graduate]. The lemma uses a cyclic group; the finite abelian group
  form is proved here.
- Background: [M. N. Wegman and J. L. Carter, *New Hash Functions and Their Use in
  Authentication and Set Equality* (JCSS 22(3), 1981, pp. 265–279)
  (not read; unverified)][wegman1981new]. -/
theorem IsDifferenceUnpredictable.winProb_padHash_le {K M T R : Type*} [Fintype K]
    [Fintype T] [AddCommGroup T] {H : K → M → T} {ε : ℝ} (h : IsDifferenceUnpredictable H ε)
    (coins : PMF R) (query : R → M) (guess : R → T → M × T) :
    letI : Nonempty K := h.1
    winProb (coins.bind fun r => (uniformOfFintype (K × T)).map fun key =>
      let p := guess r (padHash H key (query r))
      decide (p.1 ≠ query r ∧ padHash H key p.1 = p.2)) ≤ ε := by
  refine le_trans (winProb_bind_le coins _ (fun _ => PMF.pure false) h.2.1 ?_) ?_
  · intro r _
    simpa only [winProb_map_uniform, decide_eq_true_eq, winProb_pure, Bool.false_eq_true,
      ite_false, zero_add, pairwisePredictionProbability] using
      h.isPairwiseUnpredictable_padHash.2.2 (query r) (guess r)
  · simp

end Cslib.Crypto.CarterWegman
