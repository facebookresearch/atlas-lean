/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Pell
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Fundamental units in two explicit real quadratic orders

## References

* K. Conrad, *Dirichlet's unit theorem*, Examples 2.1 and 4.2 and Table 1.
-/

namespace Zsqrtd
open Pell

private def liftPell {d : ℤ} : Solution₁ d →* (Zsqrtd d)ˣ := Unitary.toUnits

private lemma unit_powers {d : ℤ} (hd : 3 ∣ d) {s : Solution₁ d} (hs : IsFundamental s)
    (u : (Zsqrtd d)ˣ) : ∃ n : ℤ, u = (liftPell s)^n ∨ u = -(liftPell s)^n := by
  have hn := Int.isUnit_iff.mp ((isUnit_iff_norm_isUnit _).mp u.isUnit)
  have hnorm : (u.val).norm = 1 := by
    rcases hn with h | h
    · exact h
    · exfalso
      have aux (x y D : ℤ) (hD : 3 ∣ D) : x*x-D*y*y ≠ -1 := by
        intro he
        have hz : ((x : ZMod 3) * x - (D : ZMod 3) * y * y) = -1 := by
          simpa only [Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_one] using
            congrArg (fun z : ℤ => (z : ZMod 3)) he
        rw [(ZMod.intCast_zmod_eq_zero_iff_dvd D 3).mpr hD, zero_mul, zero_mul, sub_zero] at hz
        exact (by decide : ∀ t : ZMod 3, t*t ≠ -1) _ hz
      exact aux _ _ d hd h
  let t : Solution₁ d := ⟨u.val, norm_eq_one_iff_mem_unitary.mp hnorm⟩
  obtain ⟨n, h | h⟩ := hs.eq_zpow_or_neg_zpow t
  · have ht : liftPell t = u := Units.ext rfl
    exact ⟨n, Or.inl (ht.symm.trans ((congrArg liftPell h).trans (map_zpow _ _ _)))⟩
  · refine ⟨n, Or.inr ?_⟩
    have h' : u = -(liftPell (s^n)) :=
      Units.ext (congrArg (fun v : Solution₁ d => (v : Zsqrtd d)) h)
    rwa [map_zpow] at h'

/-- **Fundamental unit of the radicand-three order.** Every unit of $\mathbb Z[\sqrt3]$ is
an integral power of $2+\sqrt3$ or the negative of such a power.

Source: K. Conrad, [*Dirichlet's unit theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/unittheorem.pdf), Table 1, p. 2. -/
public theorem three_order_unit_powers (u : (Zsqrtd 3)ˣ) :
    let e : (Zsqrtd 3)ˣ := ⟨⟨2,1⟩, ⟨2,-1⟩, by decide, by decide⟩
    ∃ n : ℤ, u = e ^ n ∨ u = -e ^ n := by
  let s : Solution₁ 3 := Solution₁.mk 2 1 (by decide)
  have hs : IsFundamental s := ⟨by decide, by decide, fun h => by change 2 ≤ _; omega⟩
  exact unit_powers (by decide) hs u

/-- **Fundamental unit of the conductor-three order in the square-root-of-two field.** In
$\mathbb Z[3\sqrt2]=\mathbb Z[\sqrt{18}]$, every unit is, up to sign, an integral power of
$17+4\sqrt{18}=17+12\sqrt2$.

Source: K. Conrad, [*Dirichlet's unit theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/unittheorem.pdf), Examples 2.1 and 4.2, pp. 1 and 8. -/
public theorem eighteen_order_unit_powers (u : (Zsqrtd 18)ˣ) :
    let e : (Zsqrtd 18)ˣ := ⟨⟨17,4⟩, ⟨17,-4⟩, by decide, by decide⟩
    ∃ n : ℤ, u = e ^ n ∨ u = -e ^ n := by
  let s : Solution₁ 18 := Solution₁.mk 17 4 (by decide)
  have hs : IsFundamental s := by
    refine ⟨by decide, by decide, ?_⟩; intro t ht
    change 17 ≤ t.x
    by_contra! hx
    have h := t.prop
    have hy : -4 < t.y ∧ t.y < 4 := by
      have hxx := mul_nonneg (show 0 ≤ 16 - t.x by omega) (show 0 ≤ 16 + t.x by omega)
      constructor <;> by_contra! H
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show t.y+4 ≤ 0 by omega)
          (show t.y-4 ≤ 0 by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ t.y-4 by omega) (show 0 ≤ t.y+4 by omega)]
    obtain ⟨hyl, hyu⟩ := hy
    interval_cases hy' : t.y <;> interval_cases hx' : t.x <;> norm_num at h
  exact unit_powers (by decide) hs u

end Zsqrtd
