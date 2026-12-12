/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.ModularSchurNumberTwo

namespace MetaMathlibExt

-- Both parities at the minimum positive number of colors.
example : modularSchurNumber 2 1 1 = 0 :=
  (modularSchurNumber_two 1 1 (by decide) (by decide)).1 (by decide)

example : modularSchurNumber 2 1 2 = 1 :=
  (modularSchurNumber_two 1 2 (by decide) (by decide)).2 (by decide)

-- Allowing more colors does not increase the even-case value.
example : modularSchurNumber 2 3 4 = 1 :=
  (modularSchurNumber_two 3 4 (by decide) (by decide)).2 (by decide)

end MetaMathlibExt
