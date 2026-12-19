/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.NormNum

/-!
# The two five-adic square roots of six

## References
* Robert B. Ash, [*A Course in Algebraic Number Theory*, Chapter 9](https://web.archive.org/web/20210715201424id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter9.pdf),
  §9.5, problem 3, p. 11, and the [worked solution](https://web.archive.org/web/20210715201405id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntSolutions.pdf), p. 11.
-/

namespace MetaMathlibExt
open Polynomial

/-- **The five-adic square roots of six are determined by opposite four-digit prefixes.**
There are two square roots of $6$ in $\mathbb Z_5$. One has base-five digits $1,3,0,4$,
listed from lowest to highest place; the other is its negative. Their residues modulo
$5^4$ are therefore $516$ and $109$, respectively.

Source: R. B. Ash, [*A Course in Algebraic Number Theory*, Chapter 9](https://web.archive.org/web/20210715201424id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter9.pdf),
§9.5, problem 3 and [worked solution](https://web.archive.org/web/20210715201405id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntSolutions.pdf),
p. 11: the solution gives the four digits of one root and identifies the other as its negative.
The decimal residues are the evaluations of these digits. -/
public theorem five_adic_square_roots_of_six_digits :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ u : ℤ_[5], u ^ 2 = 6 ∧ PadicInt.toZModPow 4 u = 516 ∧
      PadicInt.toZModPow 4 (-u) = 109 ∧ u ≠ -u ∧
      ∀ x : ℤ_[5], x ^ 2 = 6 ↔ x = u ∨ x = -u := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F : ℤ[X] := X ^ 2 - 6
  have hf : (aeval (1 : ℤ_[5])) F = -5 := by norm_num [F, map_ofNat]
  have hd : aeval (1 : ℤ_[5]) F.derivative = 2 := by
    norm_num [F,derivative_sub,derivative_X_pow,map_ofNat]
  have h5 : ‖(5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := PadicInt.norm_p (p := 5)
  have h2 : ‖(2 : ℤ_[5])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 2)
  obtain ⟨v,hv,_⟩ := hensels_lemma (F := F) (a := (1 : ℤ_[5])) (by
    rw [hf,hd,norm_neg,h5,h2]; norm_num)
  have H : v ^ 2 = 6 := sub_eq_zero.mp (by simpa [F,map_ofNat] using hv)
  let d := PadicInt.toZModPow (p := 5) 4
  have table : ∀ x : ZMod (5^4), x ^ 2 = 6 → x = 516 ∨ x = 109 := by decide +kernel
  have hm : (d v)^2 = 6 := by simpa only [map_pow,map_ofNat] using congrArg d H
  obtain ⟨u,hu,hu'⟩ : ∃ u : ℤ_[5], u^2=6 ∧ d u=516 := by
    rcases table _ hm with h|h
    · exact ⟨v,H,h⟩
    · refine ⟨-v, by simpa using H, ?_⟩; rw [map_neg,h]; decide +kernel
  have hn : d (-u)=109 := by rw [map_neg,hu']; decide +kernel
  refine ⟨u,hu,hu',hn,?_,?_⟩
  · intro e; have h := congrArg d e; rw [hu',hn] at h
    exact (by decide : (516:ZMod (5^4)) ≠ 109) h
  · intro x; rw [← hu,sq_eq_sq_iff_eq_or_eq_neg]

end MetaMathlibExt
