/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Tactic.Ring

/-!
# Differential leveling run between benchmarks

Instrument heights, observed elevations, misclosure and sight lengths of a leveling run. The
observed elevation of each point is the starting elevation plus the accumulated
backsight-minus-foresight differences of the setups before it.
-/

namespace WantedExt.EarthScience

open Finset

/-- A differential leveling run with `n ≥ 1` setups visits the points `P 0, …, P n`.
The starting and closing benchmarks have known elevations `H₀` and `Hstar` on the same
vertical datum; `hloop` requires `Hstar = H₀` when the closing mark is the starting mark.
Intermediate points are turning points or intermediate benchmarks. Setup `i : Fin n`
represents setup `i.val + 1`: its backsight is on `P i.castSucc`, its foresight is on
`P i.succ`, and consecutive setups share this point.

The real rod readings `b`, `f` and all elevations use one length unit. The nonnegative
sight distances `sB`, `sF` may use another length unit. The returned tuple is
`(HI, H, E, ℓ, L)`: instrument heights, observed point elevations, signed raw misclosure,
setup sight lengths and total run length. Starting at `H 0 = H₀`, each setup satisfies
`HI i = H i.castSucc + b i` and `H i.succ = HI i - f i`. The raw misclosure is observed
minus known, `E = H (Fin.last n) - Hstar`, and `ℓ i = sB i + sF i`, `L = ∑ i, ℓ i`.
One setup is allowed; zero setups are excluded, and zero sight distances are allowed.

Sources: M. C. Schomaker and R. M. Berry, *Geodetic Leveling*, NOAA Manual NOS NGS 3
(August 1981; reprint June 2001), §3.1.1, p. 3-1 and Fig. 3-1, and §2.5, p. 2-45,
steps 2–7, https://repository.library.noaa.gov/view/noaa/52332; U.S. Navy, *Engineering
Aid 2*, NAVEDTRA 14071 (January 1994), chapter 7, Fig. 7-4, p. 7-5 and pp. 7-5–7-6,
https://www.tpub.com/inteng/7b.htm; J. Mahun, *Open Access Surveying Library*, Chapter E,
“Level Network Adjustment” (9 January 2017), pages 3–4,
https://jerrymahun.com/index.php/home/open-access/9-elevations/172-elevations-chap-e-new?start=2
and the same chapter with `start=3`, for observed-minus-known misclosure in the worked
examples. -/
@[expose] public noncomputable def differential_leveling_run
    {Point : Type*} (n : ℕ) (hn : 1 ≤ n) (P : Fin (n + 1) → Point)
    (H₀ Hstar : ℝ) (hloop : P (Fin.last n) = P 0 → Hstar = H₀)
    (b f sB sF : Fin n → ℝ)
    (hsB : ∀ i, 0 ≤ sB i) (hsF : ∀ i, 0 ≤ sF i) :
    {result : (Fin n → ℝ) × (Fin (n + 1) → ℝ) × ℝ × (Fin n → ℝ) × ℝ //
      let HI := result.1
      let H := result.2.1
      let E := result.2.2.1
      let ℓ := result.2.2.2.1
      let L := result.2.2.2.2
      H 0 = H₀ ∧
        (∀ i : Fin n, HI i = H i.castSucc + b i ∧ H i.succ = HI i - f i) ∧
        E = H (Fin.last n) - Hstar ∧
        (∀ i : Fin n, ℓ i = sB i + sF i) ∧
        L = ∑ i : Fin n, ℓ i ∧
        ∀ i j : Fin n, i.val + 1 = j.val → P i.succ = P j.castSucc} :=
  let H : Fin (n + 1) → ℝ := fun k => H₀ + ∑ i : Fin n with i.val < k.val, (b i - f i)
  ⟨(fun i => H i.castSucc + b i, H, H (Fin.last n) - Hstar, fun i => sB i + sF i,
      ∑ i : Fin n, (sB i + sF i)),
    by simp [H], fun i => ⟨rfl, by
      simp only [H, Fin.val_succ, Fin.val_castSucc]
      have : (univ.filter fun j : Fin n => j.val < i.val + 1) =
          insert i (univ.filter fun j : Fin n => j.val < i.val) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · intro h
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
          · exact Or.inr h
          · exact Or.inl (Fin.ext h)
        · rintro (rfl | h) <;> omega
      rw [this, sum_insert (by simp)]
      ring⟩, rfl, fun _ => rfl, rfl, fun i j hij => by
      congr 1
      ext
      simp [hij]⟩

end WantedExt.EarthScience
