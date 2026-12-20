/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianBinomialDivisibilityAtSixtyAndEightyFour
meta import MathlibExt.NumberTheory.GaussianBinomialDivisibilityAtSixtyAndEightyFour

#print axioms MetaMathlibExt.divisibility_chains_among_gaussian_coefficients_at_sixty_and_eighty_four

namespace MetaMathlibExt.MurtyGaussian

example : N true = 84 := by decide

-- For n = 60 and k = 1 the factors are the Φ_d with d > 1 dividing 60.
#guard orders false ⟨0, by decide⟩ = {2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60}

-- G(84, 16) divides G(84, 17), but G(84, 17) does not divide G(84, 16).
#guard divides true ⟨15, by decide⟩ ⟨16, by decide⟩ = true
#guard divides true ⟨16, by decide⟩ ⟨15, by decide⟩ = false

#guard (pairs false).card = 37

end MetaMathlibExt.MurtyGaussian
