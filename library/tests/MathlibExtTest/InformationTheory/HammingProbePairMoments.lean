/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HammingProbePairMoments
import Mathlib.Tactic

/-! # Pair moments from low-weight Hamming probes

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version,
§5.1, Definition 5.2, p. 133, defines relative Hamming distance as a fraction of coordinates.
In §3.5.4, the proof of Proposition 3.28, p. 69, expands a variance into pair terms.
The unnormalized probe distances and their low-weight reconstruction are local to `MathlibExt.InformationTheory.HammingProbePairMoments`, which this file imports.
<https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf> -/

open MathlibExt.InformationTheory.HammingProbePairMoments
namespace HammingProbePairMomentsTest
-- The one-bit probe at true matches the identity word on a Boolean alphabet.
example : dist id ({true} : Finset Bool)=0 := by
  norm_num [MathlibExt.InformationTheory.HammingProbePairMoments.dist,Fintype.sum_bool]
end HammingProbePairMomentsTest
