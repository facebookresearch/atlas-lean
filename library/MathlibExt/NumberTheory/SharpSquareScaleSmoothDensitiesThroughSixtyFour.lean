/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
public import MathlibExt.Analysis.SpecialFunctions.DickmanDeBruijn
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Sharp square-scale smooth densities through sixty-four -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def psi (y : ℕ) : ℕ :=
  (Nat.smoothNumbersUpTo (y * y) (y + 1)).card

private def sample : Fin 57 → ℕ :=
  ![36, 41, 46, 61, 68, 88, 96, 104, 113, 138, 147, 177, 190, 200, 212, 248, 262, 276, 290,
    305, 319, 361, 378, 423, 442, 461, 479, 497, 514, 569, 588, 611, 630, 690, 713, 777, 803,
    827, 853, 924, 951, 977, 1003, 1030, 1057, 1137, 1168, 1195, 1224, 1253, 1282, 1370, 1401,
    1495, 1527, 1561, 1595]

private theorem firstStrip {ρ : ℝ → ℝ} (h : Real.IsDickmanDeBruijn ρ) {u : ℝ} (hu : 1 ≤ u)
    (hv : u ≤ 2) : ρ u = 1 - Real.log u := by
  have one : ρ 1 = 1 := h.eq_one_of_nonneg_of_le_one (by norm_num) le_rfl
  rcases eq_or_lt_of_le hu with e | e
  · rw [← e, one, Real.log_one, sub_zero]
  · let g := fun x ↦ ρ x + Real.log x
    have co : ContinuousOn g (Set.Icc 1 u) :=
      (h.continuousOn_Ici.mono
            (fun x hx ↦ by exact le_trans (by norm_num : (0 : ℝ) ≤ 1) hx.1)).add
        (Real.continuousOn_log.mono (fun x hx ↦ by change x ≠ 0; linarith [hx.1]))
    have der (x : ℝ) (hx : x ∈ Set.Ioo 1 u) : HasDerivAt g 0 x := by
      have ne : x ≠ 0 := by linarith [hx.1]
      have z := h.delay_eq hx.1;
      rw [h.eq_one_of_nonneg_of_le_one (by linarith [hx.1]) (by linarith [hx.2])] at z
      apply
        ((h.differentiableAt_of_one_lt hx.1).hasDerivAt.add
            (Real.hasDerivAt_log ne)).congr_deriv;
      field_simp; linear_combination z
    obtain ⟨c, hc, hz⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) e co der
    have t := (eq_div_iff (sub_ne_zero.mpr e.ne')).mp hz; unfold g at t;
    rw [one, Real.log_one] at t; linarith

private theorem n0 : psi 8 = 36 := by decide +kernel

private theorem n1 : psi 9 = 41 := by decide +kernel

private theorem n2 : psi 10 = 46 := by decide +kernel

private theorem n3 : psi 11 = 61 := by decide +kernel

private theorem n4 : psi 12 = 68 := by decide +kernel

private theorem n5 : psi 13 = 88 := by decide +kernel

private theorem n6 : psi 14 = 96 := by decide +kernel

private theorem n7 : psi 15 = 104 := by decide +kernel

private theorem n8 : psi 16 = 113 := by decide +kernel

private theorem n9 : psi 17 = 138 := by decide +kernel

private theorem n10 : psi 18 = 147 := by decide +kernel

private theorem n11 : psi 19 = 177 := by decide +kernel

private theorem n12 : psi 20 = 190 := by decide +kernel

private theorem n13 : psi 21 = 200 := by decide +kernel

private theorem n14 : psi 22 = 212 := by decide +kernel

private theorem n15 : psi 23 = 248 := by decide +kernel

private theorem n16 : psi 24 = 262 := by decide +kernel

private theorem n17 : psi 25 = 276 := by decide +kernel

private theorem n18 : psi 26 = 290 := by decide +kernel

private theorem n19 : psi 27 = 305 := by decide +kernel

private theorem n20 : psi 28 = 319 := by decide +kernel

private theorem n21 : psi 29 = 361 := by decide +kernel

private theorem n22 : psi 30 = 378 := by decide +kernel

private theorem n23 : psi 31 = 423 := by decide +kernel

private theorem n24 : psi 32 = 442 := by decide +kernel

private theorem n25 : psi 33 = 461 := by decide +kernel

private theorem n26 : psi 34 = 479 := by decide +kernel

private theorem n27 : psi 35 = 497 := by decide +kernel

private theorem n28 : psi 36 = 514 := by decide +kernel

private theorem n29 : psi 37 = 569 := by decide +kernel

private theorem n30 : psi 38 = 588 := by decide +kernel

private theorem n31 : psi 39 = 611 := by decide +kernel

private theorem n32 : psi 40 = 630 := by decide +kernel

private theorem n33 : psi 41 = 690 := by decide +kernel

private theorem n34 : psi 42 = 713 := by decide +kernel

private theorem n35 : psi 43 = 777 := by decide +kernel

private theorem n36 : psi 44 = 803 := by decide +kernel

private theorem n37 : psi 45 = 827 := by decide +kernel

private theorem n38 : psi 46 = 853 := by decide +kernel

private theorem n39 : psi 47 = 924 := by decide +kernel

private theorem n40 : psi 48 = 951 := by decide +kernel

private theorem n41 : psi 49 = 977 := by decide +kernel

private theorem n42 : psi 50 = 1003 := by decide +kernel

private theorem n43 : psi 51 = 1030 := by decide +kernel

private theorem n44 : psi 52 = 1057 := by decide +kernel

private theorem n45 : psi 53 = 1137 := by decide +kernel

private theorem n46 : psi 54 = 1168 := by decide +kernel

private theorem n47 : psi 55 = 1195 := by decide +kernel

private theorem n48 : psi 56 = 1224 := by decide +kernel

private theorem n49 : psi 57 = 1253 := by decide +kernel

private theorem n50 : psi 58 = 1282 := by decide +kernel

private theorem n51 : psi 59 = 1370 := by decide +kernel

private theorem n52 : psi 60 = 1401 := by decide +kernel

private theorem n53 : psi 61 = 1495 := by decide +kernel

private theorem n54 : psi 62 = 1527 := by decide +kernel

private theorem n55 : psi 63 = 1561 := by decide +kernel

private theorem n56 : psi 64 = 1595 := by decide +kernel

private theorem sampleOK : (∀ i : Fin 57, psi (i.val + 8) = sample i) := by
  intro i; fin_cases i
  · exact n0
  · exact n1
  · exact n2
  · exact n3
  · exact n4
  · exact n5
  · exact n6
  · exact n7
  · exact n8
  · exact n9
  · exact n10
  · exact n11
  · exact n12
  · exact n13
  · exact n14
  · exact n15
  · exact n16
  · exact n17
  · exact n18
  · exact n19
  · exact n20
  · exact n21
  · exact n22
  · exact n23
  · exact n24
  · exact n25
  · exact n26
  · exact n27
  · exact n28
  · exact n29
  · exact n30
  · exact n31
  · exact n32
  · exact n33
  · exact n34
  · exact n35
  · exact n36
  · exact n37
  · exact n38
  · exact n39
  · exact n40
  · exact n41
  · exact n42
  · exact n43
  · exact n44
  · exact n45
  · exact n46
  · exact n47
  · exact n48
  · exact n49
  · exact n50
  · exact n51
  · exact n52
  · exact n53
  · exact n54
  · exact n55
  · exact n56

private theorem certified :
    ∀ i : Fin 57,
      let y := i.val + 8;
      let h := sample i;
      641 * y ^ 2 ≤ 1682 * h ∧
        16 * h ≤ 9 * y ^ 2 ∧
          (641 * y ^ 2 = 1682 * h ↔ y = 58) ∧ (16 * h = 9 * y ^ 2 ↔ y = 8) :=
  by decide +kernel

private theorem dens {ρ : ℝ → ℝ} (h : Real.IsDickmanDeBruijn ρ) :
    ∀ y : ℕ,
      8 ≤ y →
        y ≤ 64 →
          let d : ℝ := (psi y : ℝ) / (y : ℝ) ^ 2;
          641 / 1682 ≤ d ∧
            d ≤ 9 / 16 ∧
              (d = 641 / 1682 ↔ y = 58) ∧ (d = 9 / 16 ↔ y = 8) ∧ 7 / 100 < d - ρ 2 := by
  intro y yl yh d; let i : Fin 57 := ⟨y - 8, by omega⟩;
  have eq : i.val + 8 = y := by change y - 8 + 8 = y; omega
  have t := sampleOK i; rw [eq] at t; obtain ⟨l, u, el, eu⟩ := certified i;
  rw [eq, ← t] at l u el eu
  have pos : 0 < (y : ℝ) ^ 2 := by positivity
  have lo : 641 / 1682 ≤ d := by
    apply (le_div_iff₀ pos).mpr;
    have z : 641 * (y : ℝ) ^ 2 ≤ 1682 * (psi y : ℝ) := by exact_mod_cast l
    linarith
  have hi : d ≤ 9 / 16 := by
    apply (div_le_iff₀ pos).mpr;
    have z : 16 * (psi y : ℝ) ≤ 9 * (y : ℝ) ^ 2 := by exact_mod_cast u
    linarith
  refine ⟨lo, hi, ?_, ?_, ?_⟩
  · rw [← el]; change (psi y : ℝ) / (y : ℝ) ^ 2 = 641 / 1682 ↔ _;
    rw [div_eq_div_iff (ne_of_gt pos) (by norm_num)]; constructor <;> intro e
    · exact_mod_cast (by linarith : (641 : ℝ) * (y : ℝ) ^ 2 = 1682 * (psi y : ℝ))
    · have z : (641 : ℝ) * (y : ℝ) ^ 2 = 1682 * (psi y : ℝ) := by exact_mod_cast e
      linarith
  · rw [← eu]; change (psi y : ℝ) / (y : ℝ) ^ 2 = 9 / 16 ↔ _;
    rw [div_eq_div_iff (ne_of_gt pos) (by norm_num)]; constructor <;> intro e
    · exact_mod_cast (by linarith : (16 : ℝ) * (psi y : ℝ) = 9 * (y : ℝ) ^ 2)
    · have z : (16 : ℝ) * (psi y : ℝ) = 9 * (y : ℝ) ^ 2 := by exact_mod_cast e
      linarith
  · rw [firstStrip h (by norm_num : (1 : ℝ) ≤ 2) le_rfl]; linarith [Real.log_two_gt_d9]

/-- **Sharp square-scale smooth densities through sixty-four**

Let $\Psi(X,y)$ count positive integers at most $X$ whose prime factors are at most $y$.
For every integer $8\le y\le64$, its square-scale density $D=\Psi(y^2,y)/y^2$ satisfies
$641/1682\le D\le9/16$. The minimum occurs only at $58$, with count $1282$; the maximum
occurs only at $8$, with count $36$. At $10,16,25,32,64$
the counts are $46,113,276,442,1595$.
Take the defining Dickman equation as input: $\rho=1$ on $[0,1]$, with continuity on
$[0,\infty)$ and $u\rho'(u)=-\rho(u-1)$ for $u>1$. It gives $\rho(2)=1-\log 2$;
throughout the stated finite range $D-\rho(2)>7/100$.

Source: Andrew Granville, [Smooth numbers: computational number theory and beyond](https://dms.umontreal.ca/~andrew/PDF/msrire.pdf#page=2),
MSRI Publications 44 (2008), §1, equations (1.1)–(1.5), pp. 268–269. The extrema
are derived here. -/
public theorem sharp_square_scale_smooth_densities_through_sixty_four :
    let psi (y : ℕ) : ℕ := (Nat.smoothNumbersUpTo (y * y) (y + 1)).card
    let sample : Fin 57 → ℕ :=
      ![36, 41, 46, 61, 68, 88, 96, 104, 113, 138, 147, 177, 190, 200, 212, 248, 262, 276,
        290, 305, 319, 361, 378, 423, 442, 461, 479, 497, 514, 569, 588, 611, 630, 690, 713,
        777, 803, 827, 853, 924, 951, 977, 1003, 1030, 1057, 1137, 1168, 1195, 1224, 1253,
        1282, 1370, 1401, 1495, 1527, 1561, 1595]
    (∀ i : Fin 57, psi (i.val + 8) = sample i) ∧
      ∀ ρ : ℝ → ℝ,
        Real.IsDickmanDeBruijn ρ →
          ρ 2 = 1 - Real.log 2 ∧
            (∀ y : ℕ,
              8 ≤ y →
                y ≤ 64 →
                  let d : ℝ := (psi y : ℝ) / (y : ℝ) ^ 2;
                  641 / 1682 ≤ d ∧
                    d ≤ 9 / 16 ∧
                      (d = 641 / 1682 ↔ y = 58) ∧ (d = 9 / 16 ↔ y = 8) ∧ 7 / 100 < d - ρ 2) := by
  intro psi sample
  exact ⟨sampleOK, fun _ h ↦ ⟨firstStrip h (by norm_num) le_rfl, dens h⟩⟩

end MetaMathlibExt
