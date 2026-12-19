/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.FibonacciWord

/-!
# An initial Fibonacci word

The fourth substitution iterate gives the eight-letter prefix `01001010` of the infinite
Fibonacci word, with `false` encoding `0` and `true` encoding `1`.
-/

namespace MetaMathlibExt

/-- **Fourth finite Fibonacci word.** Starting from $0$ and substituting $0 \mapsto 01$ and
$1 \mapsto 0$ four times gives $01001010$. -/
public theorem fibWord_four : fibWord 4 = [false, true, false, false, true, false, true, false] :=
  rfl

end MetaMathlibExt
