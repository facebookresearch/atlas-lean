/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.ModularSchurNumbers
import Mathlib.Algebra.BigOperators.ModEq
import MathlibExt.Combinatorics.Additive.ModularSchurNumberOneClass
import MathlibExt.Combinatorics.Additive.ModularSchurNumberVanishing

/-!
# Modular Schur numbers modulo 4

For positive numbers of colors `k` and summands `l`, the modular Schur number modulo 4
is zero when `l ≡ 1 [MOD 4]`. Otherwise it is one for a single color, or for at least two
colors when `l ≡ 3 [MOD 4]`. For even `l` and at least two colors it is three: use the
classes `{2}` and `{1, 3}`, and rule out larger intervals using the element `4`.

## References

* Jourdan D’orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho,
  *Modular Generalizations of Schur Numbers*, INTEGERS 25 (2025), Article A62, pp. 1–19,
  §3, Theorem 6 (pp. 6–7). The proof uses equation (1), Corollaries 2 and 4, and Theorem 5.
  https://math.colgate.edu/~integers/z62/z62.pdf
* Jonathan Chappelon, María Pastora Revuelta Marchena, and María Isabel Sanz Domínguez,
  *Modular Schur numbers*, Electronic Journal of Combinatorics 20(2) (2013), #P61,
  pp. 1–26, §1.1, equation (2) (the upper bound by the modulus minus one).
  https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i2p61
-/

namespace MetaMathlibExt

-- Use two colors regardless of how many extra colors are available.
private theorem hasSumFreePartitionMod_four_three {k l : ℕ} (hk : 2 ≤ k) (hl : 0 < l)
    (he : l % 2 = 0) : HasSumFreePartitionMod 4 k l 3 := by
  let evenColor : Fin k := ⟨0, by omega⟩
  let oddColor : Fin k := ⟨1, by omega⟩
  have hcolors : oddColor ≠ evenColor := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  let c (a : ℕ) : Fin k := if a = 2 then evenColor else oddColor
  refine ⟨c, fun j x hx y hy hsum => ?_⟩
  have hclass (z : ℤ) (hz : ∃ a : ℕ, 1 ≤ a ∧ a ≤ 3 ∧ c a = j ∧ z = a) :
      if j = evenColor then z = 2 else z ≡ 1 [ZMOD 2] := by
    obtain ⟨a, ha, ha', rfl, rfl⟩ := hz
    by_cases h : a = 2
    · simp [c, h]
    · have haOdd : (a : ℤ) % 2 = 1 := by omega
      simp [c, h, hcolors, Int.ModEq, haOdd]
  by_cases hj : j = evenColor
  · have hsingle : IsSumFreeMod 4 l ({2} : Set ℤ) := by
      by_contra h
      have hodd : l ≡ 1 [MOD 2] :=
        ((not_isSumFreeMod_singleton_iff 2 l 4 hl (by decide) (by decide)).2 (by decide)).mp h
      change l % 2 = 1 at hodd
      omega
    simp only [ite_eq_left hj] at hclass
    exact hsingle x (fun i => Set.mem_singleton_iff.mpr (hclass _ (hx i))) y
      (Set.mem_singleton_iff.mpr (hclass _ hy)) hsum
  · simp only [ite_eq_right hj] at hclass
    have hparity : ∑ i, x i ≡ (l : ℤ) [ZMOD 2] := by
      simpa using Int.ModEq.sum (s := Finset.univ) (g := fun _ : Fin l => (1 : ℤ))
        (fun i _ => hclass _ (hx i))
    have hodd := (hparity.symm.trans (hsum.of_dvd (by decide : (2 : ℤ) ∣ 4))).trans (hclass _ hy)
    change (l : ℤ) % 2 = 1 at hodd
    omega

/-- **Modular Schur numbers modulo 4.** Let $k$ and $l$ be positive integers and let $S_4(k, l)$
be the generalized Schur number modulo $4$. If $l \equiv 1 \pmod 4$, then $S_4(k, l) = 0$.
Otherwise, if $k = 1$, or if $k \ge 2$ and $l \equiv 3 \pmod 4$, then $S_4(k, l) = 1$; and if
$k \ge 2$ and $l \equiv 0$ or $2 \pmod 4$, then $S_4(k, l) = 3$.

Source: Jourdan D'orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho, *Modular
Generalizations of Schur Numbers*, INTEGERS 25 (2025), Article A62, Theorem 6
(`integers-2025-A62-thm-6`). -/
public theorem modularSchurNumber_four (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (l ≡ 1 [MOD 4] → modularSchurNumber 4 k l = 0) ∧
      (¬ l ≡ 1 [MOD 4] →
        ((k = 1 ∨ (2 ≤ k ∧ l ≡ 3 [MOD 4])) → modularSchurNumber 4 k l = 1) ∧
        ((2 ≤ k ∧ (l ≡ 0 [MOD 4] ∨ l ≡ 2 [MOD 4])) → modularSchurNumber 4 k l = 3)) := by
  refine ⟨(modularSchurNumber_eq_zero_iff 4 k l (by decide) hk hl).mpr, fun h₁ => ⟨?_, ?_⟩⟩
  · rintro (rfl | ⟨hk₂, h₃⟩)
    · have hne : l ≠ 1 := by
        rintro rfl
        exact h₁ (by decide)
      exact (modularSchurNumber_one_eq_one_iff l 4 (by omega) (by decide) h₁).mpr (by omega)
    · exact (modularSchurNumber_two_mul k l 2 hk₂ (by decide) hl h₁).1 h₃
  · rintro ⟨hk₂, heven⟩
    change l % 4 = 0 ∨ l % 4 = 2 at heven
    apply IsGreatest.csSup_eq
    refine ⟨hasSumFreePartitionMod_four_three hk₂ hl (by omega), ?_⟩
    intro n hn
    by_contra! h₄
    obtain ⟨c, hc⟩ := hn
    -- Any interval reaching 4 contains a multiple of the modulus.
    have hmem : (4 : ℤ) ∈ {x : ℤ | ∃ a : ℕ, 1 ≤ a ∧ a ≤ n ∧ c a = c 4 ∧ x = a} :=
      ⟨4, by decide, by omega, rfl, rfl⟩
    exact not_isSumFreeMod_of_dvd_mem 4 l hmem (by decide) (hc (c 4))

end MetaMathlibExt
