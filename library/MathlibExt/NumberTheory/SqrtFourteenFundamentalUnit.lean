/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Pell
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The fundamental unit for the real quadratic field of radicand fourteen

## References

* R. B. Ash, [*A Course in Algebraic Number Theory*, Chapter 6](https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter6.pdf),
  §6.3, Problem 1, p. 7 and [solutions](https://faculty.math.illinois.edu/~r-ash/Ant/AntSolutions.pdf), p. 8.
-/

namespace MetaMathlibExt

/-- **The fundamental Pell unit for fourteen.** Among solutions of $x^2-14y^2=1$ with $x>1$,
$x=15$ is least, and $y=4$ gives the positive fundamental unit $15+4\sqrt{14}$.

Source: R. B. Ash, [*A Course in Algebraic Number Theory*, Chapter 6](https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter6.pdf),
§6.3, Problem 1, p. 7 and [solution](https://faculty.math.illinois.edu/~r-ash/Ant/AntSolutions.pdf), p. 8. -/
public theorem pell_fourteen_fundamental :
    Pell.IsFundamental (Pell.Solution₁.mk (d := 14) 15 4 (by decide)) := by
  refine ⟨by decide,by decide,?_⟩
  intro b hx; change 15 ≤ b.x; by_contra! h
  have hs := b.prop
  have hxs : b.x^2 ≤ 14^2 := by
    nlinarith [sq_le_sq' (by omega : -(14:ℤ) ≤ b.x) (by omega : b.x ≤ 14)]
  have hys : b.y.natAbs < 4 := by
    by_contra! H
    have h₂ : (4:ℤ) ≤ |b.y| := by rw [← Int.natCast_natAbs]; exact_mod_cast H
    nlinarith [sq_le_sq' (by linarith : -|b.y| ≤ (4:ℤ)) h₂, sq_abs b.y]
  have tx : b.x.toNat < 15 := by omega
  have T : ∀ x : Fin 15, ∀ y : Fin 4, 1 < (x.val:ℤ) → (x.val:ℤ)^2-14*(y.val:ℤ)^2 ≠ 1 := by decide
  apply T ⟨b.x.toNat,tx⟩ ⟨b.y.natAbs,hys⟩ (by dsimp; omega)
  simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ b.x),Int.natCast_natAbs,sq_abs] using hs

/-- **All units of the square-root fourteen order.** Every unit in $\mathbb Z[\sqrt{14}]$ is
up to sign an integral power of $15+4\sqrt{14}$, with powers taken in the norm-one Pell group.

Source: R. B. Ash, [*A Course in Algebraic Number Theory*, Chapter 6](https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter6.pdf),
§6.3.3 and Problem 1. The exclusion of norm minus one modulo seven is derived here. -/
public theorem sqrt_fourteen_units {z : Zsqrtd 14} (hz : IsUnit z) :
    let ε := Pell.Solution₁.mk (d := 14) 15 4 (by decide)
    ∃ n : ℤ, z = (ε^n : Pell.Solution₁ 14) ∨ z = -(ε^n : Pell.Solution₁ 14) := by
  have hu := (Zsqrtd.norm_eq_one_iff).mpr hz
  have hp : z.norm = 1 := by
    rcases Int.natAbs_eq_natAbs_iff.mp (show z.norm.natAbs = (1:ℤ).natAbs from hu) with h|h
    · exact h
    · change z.norm = -1 at h; rw [Zsqrtd.norm_def] at h
      have H := congrArg (fun i : ℤ ↦ (i:ZMod 7)) h
      push_cast at H
      have hr : (z.re:ZMod 7)*(z.re:ZMod 7) = -1 := by simpa [show (14:ZMod 7)=0 by decide] using H
      exact False.elim ((show ∀ t : ZMod 7, t*t ≠ -1 by decide) _ hr)
  let u : Pell.Solution₁ 14 := ⟨z,Zsqrtd.norm_eq_one_iff_mem_unitary.mp hp⟩
  obtain ⟨n,h|h⟩ := pell_fourteen_fundamental.eq_zpow_or_neg_zpow u
  · exact ⟨n,Or.inl (congrArg Subtype.val h)⟩
  · exact ⟨n,Or.inr (congrArg Subtype.val h)⟩

end MetaMathlibExt
