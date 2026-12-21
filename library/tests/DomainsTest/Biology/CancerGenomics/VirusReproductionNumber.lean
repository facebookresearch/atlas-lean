/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.CancerGenomics.VirusReproductionNumber
import Mathlib.Tactic.NormNum

/-!
# Tests for the virus reproduction-number split

Concrete instances exercise both reproduction pathways, tumour immunity, the
positive-normal-population ratio, and vanishing normal cells, tumour cells, or immunity.

Source: K. J. Mahasa, A. Eladdadi, L. de Pillis and R. Ouifki,
"Oncolytic potency and reduced virus tumor-specificity in oncolytic virotherapy.
A mathematical modelling approach", PLoS ONE 12 (2017), e0184347,
Equations (3)–(5) and (11) and S1 Text, Proposition 1,
https://doi.org/10.1371/journal.pone.0184347.
-/

namespace DomainsTest.Biology.VirusReproductionNumber

open MathlibExt.Biology.Epidemiology
open Domains.Biology.VirusReproductionNumber

example :
    NextGenerationMatrix.R0
      !![0, 0, 3; 0, 0, 4; 0, 0, 0]
      !![4, 0, 0; 0, 4, 0; -8, -15, 2] = 21 / 2 ∧
      (0 < (3 : ℝ) ∧ (15 / 2 : ℝ) / 3 = 5 / 2) := by
  have h := reproductionNumber_split 2 3 4 5 2 3 2 1 2 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert And.intro h.1 (h.2 (by norm_num)) using 1 <;> norm_num

example :
    NextGenerationMatrix.R0
      !![0, 0, 0; 0, 0, 4; 0, 0, 0]
      !![4, 0, 0; 0, 4, 0; -8, -15, 2] = 15 / 2 := by
  have h := reproductionNumber_split 2 3 4 5 2 3 2 1 2 0 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h.1 using 1 <;> norm_num

example :
    NextGenerationMatrix.R0
      !![0, 0, 3; 0, 0, 0; 0, 0, 0]
      !![4, 0, 0; 0, 4, 0; -8, -15, 2] = 3 := by
  have h := reproductionNumber_split 2 3 4 5 2 3 2 1 2 1 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h.1 using 1 <;> norm_num

example :
    NextGenerationMatrix.R0
      !![0, 0, 3; 0, 0, 4; 0, 0, 0]
      !![4, 0, 0; 0, 3, 0; -8, -15, 2] = 13 := by
  have h := reproductionNumber_split 2 3 4 5 2 3 2 1 2 1 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h.1 using 1 <;> norm_num

end DomainsTest.Biology.VirusReproductionNumber
