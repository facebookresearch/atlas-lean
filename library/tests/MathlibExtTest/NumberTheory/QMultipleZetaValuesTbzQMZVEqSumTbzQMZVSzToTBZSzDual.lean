/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesTbzQMZVEqSumTbzQMZVSzToTBZSzDual

/-!
# Tests for TBZ duality

Concrete signed identities exercise a numbered first letter and a barred first
letter followed by the permitted numbered letter one. A higher numbered letter
produces a dual index with repeated zeros; the empty-word case is also checked.

Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24
(2024), Article A6 (arXiv:2111.00051).
-/

namespace MathlibExtTest.NumberTheory.QMultipleZetaValuesTbzQMZVEqSumTbzQMZVSzToTBZSzDual

open MetaMathlibExt

example : tbzQMZV [some 2] =
    tbzQMZV [none, some 1] - tbzQMZV [none, none] + tbzQMZV [none] := by
  have h := tbzQMZV_eq_sum_tbzQMZV_szToTBZ_szDual [some 2] (by simp) (by simp)
  change _ = Finsupp.linearCombination ℚ
    (fun v => Finsupp.linearCombination ℚ tbzQMZV (szToTBZ v))
    ((tbzToSZ _).mapDomain szDualIndex) at h
  simpa [Finsupp.linearCombination_mapDomain, Function.comp_def, tbzToSZ,
    szDualIndex, szWord, szIndexOfWordAux, szToTBZ,
    show Finset.Icc 1 2 = {1, 2} from by decide, sub_eq_add_neg,
    add_comm, add_left_comm, add_assoc] using h

example : tbzQMZV [none, some 1] =
    tbzQMZV [none, none] + tbzQMZV [some 2] - tbzQMZV [none] := by
  have h := tbzQMZV_eq_sum_tbzQMZV_szToTBZ_szDual [none, some 1] (by simp) (by simp)
  change _ = Finsupp.linearCombination ℚ
    (fun v => Finsupp.linearCombination ℚ tbzQMZV (szToTBZ v))
    ((tbzToSZ _).mapDomain szDualIndex) at h
  simpa [Finsupp.linearCombination_mapDomain, Function.comp_def, tbzToSZ,
    szDualIndex, szWord, szIndexOfWordAux, szToTBZ,
    show Finset.Icc 1 2 = {1, 2} from by decide, sub_eq_add_neg,
    add_comm, add_left_comm, add_assoc] using h

example : tbzQMZV [some 3] =
    tbzQMZV [none, some 1, some 1] - tbzQMZV [none, some 1, none] -
      tbzQMZV [none, none, some 1] + tbzQMZV [none, none, none] +
      tbzQMZV [none, some 1] - tbzQMZV [none, none] := by
  have h := tbzQMZV_eq_sum_tbzQMZV_szToTBZ_szDual [some 3] (by simp) (by simp)
  change _ = Finsupp.linearCombination ℚ
    (fun v => Finsupp.linearCombination ℚ tbzQMZV (szToTBZ v))
    ((tbzToSZ _).mapDomain szDualIndex) at h
  simpa [Finsupp.linearCombination_mapDomain, Function.comp_def, tbzToSZ,
    szDualIndex, szWord, szIndexOfWordAux, szToTBZ, sub_eq_add_neg,
    add_comm, add_left_comm, add_assoc] using h

example : ((tbzToSZ []).mapDomain szDualIndex).sum
    (fun v c => c • (szToTBZ v).sum fun u d => d • tbzQMZV u) = 1 :=
  (tbzQMZV_eq_sum_tbzQMZV_szToTBZ_szDual [] (by simp) (by simp)).symm.trans tbzQMZV_nil

end MathlibExtTest.NumberTheory.QMultipleZetaValuesTbzQMZVEqSumTbzQMZVSzToTBZSzDual
