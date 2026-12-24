/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WatsonSignedDivisorsThroughTwoHundredForty
meta import MathlibExt.NumberTheory.WatsonSignedDivisorsThroughTwoHundredForty

#print axioms MetaMathlibExt.signed_divisor_frequencies_in_watsons_third_order_mock_theta_identity

open MetaMathlibExt.OnoWatson in
-- The extreme signed sums at the first minimum and the first maximum.
#guard signedSum 70 = -3 ∧ signedSum 155 = 4
