/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DeterminantalRecurrentSequencesOresmeToeplitzHessenbergDetFormulas
import MathlibExt.NumberTheory.HoradamCompositionSumRecurrence

namespace MathlibExtTest.NumberTheory.DeterminantalRecurrentSequencesOresmeToeplitzHessenbergDetFormulas

open MetaMathlibExt

-- (19) for odd `n = 3`: `det(-2; O_2, O_3, O_4) = 5 F_4 / 2^3 = 15/8`.
example : toeplitzHessenbergDet
    (fun k => if k = 0 then (-2 : ℚ) else ((k + 1 : ℕ) : ℚ) / 2 ^ (k + 1)) 3 = 15 / 8 :=
  (oresme_toeplitzHessenberg_det_formulas 3 (by norm_num)).1.trans
    (by norm_num [Nat.odd_iff, Nat.fib_add_two])

-- (19) for even `n = 4`: `det(-2; O_2, …, O_5) = 5 L_5 / 2^4 = 55/16`.
example : toeplitzHessenbergDet
    (fun k => if k = 0 then (-2 : ℚ) else ((k + 1 : ℕ) : ℚ) / 2 ^ (k + 1)) 4 = 55 / 16 :=
  (oresme_toeplitzHessenberg_det_formulas 4 (by norm_num)).1.trans
    (by norm_num [Nat.odd_iff, lucasNumber])

-- (19) for `n = 2`, compared with the direct `2 × 2` expansion, recovers `L_3 = 4`.
example : lucasNumber 3 = 4 := by
  have h := (toeplitzHessenbergDet_two
    (fun k => if k = 0 then (-2 : ℚ) else ((k + 1 : ℕ) : ℚ) / 2 ^ (k + 1))).symm.trans
    (oresme_toeplitzHessenberg_det_formulas 2 (by norm_num)).1
  norm_num [Nat.odd_iff] at h
  exact_mod_cast (by linarith : (lucasNumber 3 : ℚ) = 4)

-- (20) for odd `n = 3`, the source's example: `det(-4; O_0, O_1, O_2) = 2^2 P_2 = 8`.
example : toeplitzHessenbergDet
    (fun k => if k = 0 then (-4 : ℚ) else ((k - 1 : ℕ) : ℚ) / 2 ^ (k - 1)) 3 = 8 :=
  (oresme_toeplitzHessenberg_det_formulas 3 (by norm_num)).2.1.trans
    (by norm_num [Nat.odd_iff, pellNumber])

-- (20) for even `n = 4`: `det(-4; O_0, …, O_3) = 2 Q_3 = 28`.
example : toeplitzHessenbergDet
    (fun k => if k = 0 then (-4 : ℚ) else ((k - 1 : ℕ) : ℚ) / 2 ^ (k - 1)) 4 = 28 :=
  (oresme_toeplitzHessenberg_det_formulas 4 (by norm_num)).2.1.trans
    (by norm_num [Nat.odd_iff, pellLucas])

-- (21) for odd `n = 3`: `det(-1/2; O_2, O_3, O_4) = P_4 / 2^5 = 3/8`.
example : toeplitzHessenbergDet
    (fun k => if k = 0 then (-1 / 2 : ℚ) else ((k + 1 : ℕ) : ℚ) / 2 ^ (k + 1)) 3 = 3 / 8 :=
  (oresme_toeplitzHessenberg_det_formulas 3 (by norm_num)).2.2.1.trans
    (by norm_num [Nat.odd_iff, pellNumber])

-- (21) for even `n = 4`: `det(-1/2; O_2, …, O_5) = Q_5 / 2^8 = 41/128`.
example : toeplitzHessenbergDet
    (fun k => if k = 0 then (-1 / 2 : ℚ) else ((k + 1 : ℕ) : ℚ) / 2 ^ (k + 1)) 4 = 41 / 128 :=
  (oresme_toeplitzHessenberg_det_formulas 4 (by norm_num)).2.2.1.trans
    (by norm_num [Nat.odd_iff, pellLucas])

-- (22) for `n = 3`: `det(1/4; O_3, O_4, O_5) = F_6 / 2^9 = 1/64`.
example : toeplitzHessenbergDet
    (fun k => if k = 0 then (1 / 4 : ℚ) else ((k + 2 : ℕ) : ℚ) / 2 ^ (k + 2)) 3 = 1 / 64 :=
  (oresme_toeplitzHessenberg_det_formulas 3 (by norm_num)).2.2.2.1.trans
    (by norm_num [Nat.fib_add_two])

-- (23) for `n = 3`: `det(-1/8; O_4, O_5, O_6) = F_10 / 2^11 = 55/2048`.
example : toeplitzHessenbergDet
    (fun k => if k = 0 then (-1 / 8 : ℚ) else ((k + 3 : ℕ) : ℚ) / 2 ^ (k + 3)) 3 = 55 / 2048 :=
  (oresme_toeplitzHessenberg_det_formulas 3 (by norm_num)).2.2.2.2.1.trans
    (by norm_num [Nat.fib_add_two])

-- (24) for `n = 3`: `det(1/4; O_3, O_5, O_7) = F_10 / 2^11 = 55/2048`.
example : toeplitzHessenbergDet
    (fun k => if k = 0 then (1 / 4 : ℚ) else ((2 * k + 1 : ℕ) : ℚ) / 2 ^ (2 * k + 1)) 3 =
      55 / 2048 :=
  (oresme_toeplitzHessenberg_det_formulas 3 (by norm_num)).2.2.2.2.2.1.trans
    (by norm_num [Nat.fib_add_two])

-- (25) for `n = 3`: `det(1/4; O_5, O_7, O_9) = J_6 / 2^15 = 21/32768`.
example : toeplitzHessenbergDet
    (fun k => if k = 0 then (1 / 4 : ℚ) else ((2 * k + 3 : ℕ) : ℚ) / 2 ^ (2 * k + 3)) 3 =
      21 / 32768 :=
  (oresme_toeplitzHessenberg_det_formulas 3 (by norm_num)).2.2.2.2.2.2.1.trans
    (by norm_num [lucasU])

-- (26) for `n = 3`: `det(-2; O_1, O_2, O_3) = J_6 / 2^3 = 21/8`.
example : toeplitzHessenbergDet
    (fun k => if k = 0 then (-2 : ℚ) else (k : ℚ) / 2 ^ k) 3 = 21 / 8 :=
  (oresme_toeplitzHessenberg_det_formulas 3 (by norm_num)).2.2.2.2.2.2.2.1.trans
    (by norm_num [lucasU])

-- (27) for `n = 3`: `det(-1/4; O_1, O_2, O_3) = P_6 / 2^8 = 35/128`.
example : toeplitzHessenbergDet
    (fun k => if k = 0 then (-1 / 4 : ℚ) else (k : ℚ) / 2 ^ k) 3 = 35 / 128 :=
  (oresme_toeplitzHessenberg_det_formulas 3 (by norm_num)).2.2.2.2.2.2.2.2.trans
    (by norm_num [pellNumber])

end MathlibExtTest.NumberTheory.DeterminantalRecurrentSequencesOresmeToeplitzHessenbergDetFormulas
