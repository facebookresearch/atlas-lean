/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SchurNumbers
import MathlibExt.Combinatorics.SchurRamsey
import Mathlib.Algebra.Ring.Parity

/-!
# Schur's exponential lower construction

Extend a colouring of $[1,n]$ to $[1,3n+1]$ by reserving $[n+1,2n+1]$ for one new colour
and copying the old colours on the rightmost block. No sum of two middle-block elements stays
in the middle block. A triple using only the outer blocks would give a triple in the old
colouring after translating its high entries back to the left.

## References

* L. Moser, *An Introduction to the Theory of Numbers*, §1.7, *Combinatorial Number Theory*,
  opening construction before the upper bound for Schur's theorem, LibreTexts page 24700.
  <https://math.libretexts.org/@go/page/24700>
-/

namespace MathlibExt.NumberTheory

open Finset MathlibExt.Combinatorics.SchurNumbersWanted

private def avoids {k : ℕ} (c : ℕ → Fin k) (N : ℕ) : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → x + y ≤ N → c x = c y → c y ≠ c (x + y)

private def extended {k : ℕ} (c : ℕ → Fin k) (n t : ℕ) : Fin (k + 1) :=
  if t ≤ n then (c t).succ else if t ≤ 2 * n + 1 then 0 else (c (t - (2 * n + 1))).succ

private lemma ordered_extension {k n : ℕ} {c : ℕ → Fin k} (h : avoids c n) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) (hz : x + y ≤ 3 * n + 1)
    (hs : extended c n x = extended c n y) : extended c n y ≠ extended c n (x + y) := by
  by_cases hyl : y ≤ n
  · have hxl := hxy.trans hyl
    by_cases hzl : x + y ≤ n
    · simpa [extended, hyl, hzl] using h x y hx hy hzl (by simpa [extended, hxl, hyl] using hs)
    · simp [extended, hyl, hzl, show x + y ≤ 2 * n + 1 by omega]
  · by_cases hym : y ≤ 2 * n + 1
    · have hxl : ¬ x ≤ n := by
        intro hxl
        simp [extended, hxl, hyl, hym] at hs
      have hz' : ¬ x + y ≤ 2 * n + 1 := by omega
      simp [extended, hyl, hym, hz', show ¬ x + y ≤ n by omega, eq_comm]
    · have hxl : x ≤ n := by omega
      have hshift : x + y - (2 * n + 1) = x + (y - (2 * n + 1)) := by omega
      have hold : c x = c (y - (2 * n + 1)) := by
        simpa [extended, hxl, hyl, hym] using hs
      simpa [extended, hyl, hym, show ¬ x + y ≤ n by omega, show ¬ x + y ≤ 2 * n + 1 by omega,
        hshift] using h x (y - (2 * n + 1)) hx (by omega) (by omega) hold

private lemma extension_avoids {k n : ℕ} {c : ℕ → Fin k} (h : avoids c n) :
    avoids (extended c n) (3 * n + 1) := by
  intro x y hx hy hz hs he
  rcases le_total x y with hxy | hyx
  · exact ordered_extension h hx hy hxy hz hs he
  · exact ordered_extension h hy hx hyx (by omega) hs.symm (by
      rw [Nat.add_comm y x]; exact hs.trans he)

private lemma colouring (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℕ → Fin k, avoids c ((3 ^ k - 1) / 2) := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨fun _ ↦ 0, by intro x y hx hy hz; change x + y ≤ 1 at hz; omega⟩
  | succ k _ ih =>
    obtain ⟨c, hc⟩ := ih
    have hrec : (3 ^ (k + 1) - 1) / 2 = 3 * ((3 ^ k - 1) / 2) + 1 := by
      obtain ⟨t, ht⟩ := (show Odd (3 ^ k : ℕ) from (by decide : Odd (3 : ℕ)).pow)
      rw [pow_succ, ht]; omega
    exact ⟨extended c _, hrec ▸ extension_avoids hc⟩

/-- **Schur's exponential lower bound.** For every positive number $k$ of colours, the Schur
number satisfies $S(k)\ge (3^k-1)/2$, with triples $x+y=z$ allowed to have $x=y$.

Source: L. Moser, *An Introduction to the Theory of Numbers*, §1.7, opening construction
of a sum-free colouring of the first $(3^k-1)/2$ integers,
<https://math.libretexts.org/@go/page/24700>. -/
public theorem schurNumber_exponential_lower (k : ℕ) (hk : 1 ≤ k) :
    (3 ^ k - 1) / 2 ≤ schurNumber k := by
  obtain ⟨c, hc⟩ := colouring k hk
  obtain ⟨M, hM⟩ := MetaMathlibExt.schur_ramsey k hk
  have hne : {n | schurForces k n}.Nonempty := by
    refine ⟨M, fun d ↦ ?_⟩
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, he⟩ := hM d
    exact ⟨x, hx, y, hy, z, hz, he, hxy, hxy.symm.trans hxz⟩
  let m := sInf {n | schurForces k n}
  have hf : schurForces k m := Nat.sInf_mem hne
  obtain ⟨x, hx, y, hy, _, hz, rfl, hxy, hyz⟩ := hf c
  have hm : (3 ^ k - 1) / 2 < m := by
    by_contra! h
    exact hc x y (mem_Icc.mp hx).1 (mem_Icc.mp hy).1 ((mem_Icc.mp hz).2.trans h) hxy hyz
  rw [schurNumber, ite_eq_right (by omega)]
  change (3 ^ k - 1) / 2 ≤ m - 1
  omega

end MathlibExt.NumberTheory
