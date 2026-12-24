/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PeristimulusTimeHistogram

/-!
# Tests for the peristimulus time histogram
-/

@[expose] public section

open WantedExt.Biology.PeristimulusTimeHistogramWanted

namespace DomainsTest.Biology.PeristimulusTimeHistogram

/-- A single bin covering the whole window recovers the mean spike count per trial. -/
example (K : ℕ) (hK : 0 < K) (spikes : Fin K → List ℝ) (a w : ℝ) (hw : 0 < w) :
    (peristimulusTimeHistogram K hK spikes).1 a w * w =
      (∑ k : Fin K, (spikeCount (spikes k) a (a + w) : ℝ)) / (K : ℝ) := by
  have h := (peristimulusTimeHistogram K hK spikes).2.2 a (a + w) 1 (fun _ => a) (fun _ => w)
    (fun _ => hw) (Set.iUnion_const _) (fun i j hij => absurd (Subsingleton.elim i j) hij)
  simpa using h

/-- An empty spike list has no spikes in any bin. -/
example (a b : ℝ) : spikeCount [] a b = 0 := rfl

end DomainsTest.Biology.PeristimulusTimeHistogram
