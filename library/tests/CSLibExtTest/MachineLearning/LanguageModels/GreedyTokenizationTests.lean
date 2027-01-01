/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.GreedyTokenization

/-!
# Tests for greedy longest-match tokenization

* With the symbols $a$, $b$, $c_1$, $c_2$, $c_3$, the single symbols and the tokens $ab$ and
  $b c_1 c_2 c_3$, the string of ten blocks $a b c_1 c_2 c_3$ takes $40$ tokens greedily and $20$
  at the fewest.
* With the symbols $a$, $b$, $c_1$, the single symbols and the tokens $ab$ and $b c_1$, the string
  of three blocks $a b c_1$ takes $6$ tokens greedily and $6$ at the fewest.

The examples have no hypothesis.
-/

namespace CSLibExtTest.MachineLearning.LanguageModels.GreedyTokenization

open Cslib.MachineLearning.LanguageModels.GreedyTokenization

/-- With the symbols $a$, $b$, $c_1$, $c_2$, $c_3$, the single symbols and the tokens $ab$ and
$b c_1 c_2 c_3$, the string of ten blocks $a b c_1 c_2 c_3$ takes $40$ tokens greedily and $20$ at
the fewest. -/
example :
    greedyCount (exampleVocab 4) (List.flatten (List.replicate 10 (List.finRange 5))) = 40 ∧
    minTokens (exampleVocab 4) (List.flatten (List.replicate 10 (List.finRange 5))) = 20 := by
  obtain ⟨-, -, h1, h2⟩ := example_ratio (L := 4) (by decide) 10
  exact ⟨h1, h2⟩

/-- With the symbols $a$, $b$, $c_1$, the single symbols and the tokens $ab$ and $b c_1$, the
string of three blocks $a b c_1$ takes $6$ tokens greedily and $6$ at the fewest. -/
example :
    greedyCount (exampleVocab 2) (List.flatten (List.replicate 3 (List.finRange 3))) = 6 ∧
    minTokens (exampleVocab 2) (List.flatten (List.replicate 3 (List.finRange 3))) = 6 := by
  obtain ⟨-, -, h1, h2⟩ := example_ratio (L := 2) le_rfl 3
  exact ⟨h1, h2⟩

end CSLibExtTest.MachineLearning.LanguageModels.GreedyTokenization
