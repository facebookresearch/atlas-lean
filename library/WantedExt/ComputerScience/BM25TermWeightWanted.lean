/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.InformationRetrieval.Scoring
public import Mathlib.Topology.Algebra.Ring.Real

set_option autoImplicit false

open scoped Topology

namespace Cslib.InformationRetrieval

/-- With positive saturation parameter `k1`, `0 ≤ b ≤ 1`, nonnegative document
length, positive average length, positive length normalization, and positive
term weight `w`, the BM25 term score is nonnegative and strictly below
`(k1 + 1) * w` at every nonnegative real term frequency, and tends to that
value as term frequency tends to infinity.

Writing `B = bm25LengthNorm b docLen avgLen` and `tf' = tf / B`, the reused
`bm25TermScore w tf k1 b docLen avgLen` equals both
`((k1 + 1) * tf' / (k1 + tf')) * w` and
`((k1 + 1) * tf / (k1 * B + tf)) * w` on this domain.

Sources: Robertson and Zaragoza, *The Probabilistic Relevance Framework:
BM25 and Beyond* (2009), §§3.4.2, 3.4.4–3.4.5, equations (3.10), (3.12)–(3.15),
and §3.5.1; Manning, Raghavan and Schütze, *Introduction to Information
Retrieval* (2008), §11.4.3, including the remark after equation (85) in the
online edition on potentially negative IDF. The weight here is strictly positive. -/
public theorem_wanted bm25TermScore_strict_saturation_and_tendsto
    {w k1 b docLen avgLen : ℝ} (hk1 : 0 < k1)
    (hb_nonneg : 0 ≤ b) (hb_le_one : b ≤ 1) (hdocLen : 0 ≤ docLen)
    (havgLen : 0 < avgLen) (hnorm : 0 < bm25LengthNorm b docLen avgLen)
    (hw : 0 < w) :
    (∀ tf : ℝ, 0 ≤ tf →
      0 ≤ bm25TermScore w tf k1 b docLen avgLen ∧
        bm25TermScore w tf k1 b docLen avgLen < (k1 + 1) * w) ∧
      Filter.Tendsto (fun tf : ℝ => bm25TermScore w tf k1 b docLen avgLen)
        Filter.atTop (𝓝 ((k1 + 1) * w))

end Cslib.InformationRetrieval
