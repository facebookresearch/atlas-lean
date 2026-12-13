/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AdmissibleFinsetSmallPrimes
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Saturation of a specified admissible set inside its diameter -/

namespace MetaMathlibExt
open Finset
private def H : Finset ℤ :=
  {0, 4, 6, 16, 30, 34, 36, 46, 48, 58, 60, 64, 70, 78, 84, 88, 90, 94, 100, 106, 108, 114,
    118, 126, 130, 136, 144, 148, 150, 156, 160, 168, 174, 178, 184, 190, 196, 198, 204, 210,
    214, 216, 220, 226, 228, 234, 238, 240, 244, 246}

private def ps : Fin 15 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def size : Fin 15 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 3, 5, 4, 8]

private def least : Fin 15 → ℕ :=
  ![1, 2, 2, 5, 10, 11, 1, 9, 5, 9, 14, 1, 1, 9, 18]

private def holes (p : ℕ) :=
  (range p).filter (fun r : ℕ ↦ ∀ h ∈ H, (h : ZMod p) ≠ (r : ZMod p))

private def candidates :=
  (Icc (0 : ℤ) 246) \ H

private def blockers (t : ℤ) :=
  ((51 : ℕ).primesLE).filter (fun p ↦ ∀ r ∈ holes p, (r : ZMod p) = (t : ZMod p))

private theorem bridge (t : ℤ) (p : ℕ) :
    p ∈ blockers t ↔
      p ∈ (51 : ℕ).primesLE ∧
        ∀ r : ℕ, r ∈ range p → ∃ h ∈ insert t H, (h : ZMod p) = (r : ZMod p) := by
  rw [blockers, mem_filter]; refine and_congr_right' ⟨?_, ?_⟩
  · intro hit r hr; by_cases e : ∃ h ∈ H, (h : ZMod p) = (r : ZMod p)
    · obtain ⟨h, hh, eq⟩ := e; exact ⟨h, mem_insert_of_mem hh, eq⟩
    · exact
        ⟨t, mem_insert_self _ _,
          (hit r (mem_filter.mpr ⟨hr, fun h hh eq ↦ e ⟨h, hh, eq⟩⟩)).symm⟩
  · intro hit r hh; obtain ⟨rr, none⟩ := mem_filter.mp hh; obtain ⟨h, hm, e⟩ := hit r rr;
    rcases mem_insert.mp hm with rfl | m; · exact e.symm
    exact False.elim (none h m e)

private theorem noAdd (t : ℤ) (h : (blockers t).Nonempty) :
    ¬IsAdmissibleFinset (insert t H) := by
  obtain ⟨p, hp⟩ := h; obtain ⟨m, all⟩ := (bridge t p).mp hp;
  have pp := (Nat.mem_primesLE.mp m).2
  intro ok; obtain ⟨r, none⟩ := ok p pp; let primeHere : Fact p.Prime := ⟨pp⟩
  obtain ⟨v, hv, eq⟩ := all r.val (mem_range.mpr r.val_lt);
  exact none v hv (eq.trans (ZMod.natCast_zmod_val r))

private theorem tab :
    ∀ i : Fin 15, (holes (ps i)).card = size i ∧ (holes (ps i)).min = least i := by
  decide +kernel

private def ob (t : ℤ) :=
  blockers t |>.min

private theorem actual : ∀ t ∈ candidates, (blockers t).Nonempty := by decide +kernel

private def stops : Fin 8 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19]

private def amounts : Fin 8 → ℕ :=
  ![123, 41, 16, 8, 4, 2, 1, 2]

private def ways : Fin 5 → ℕ :=
  ![62, 99, 28, 7, 1]

private theorem obstruction :
    ∀ i : Fin 8, (candidates.filter fun t ↦ ob t = stops i).card = amounts i := by
  decide +kernel

private theorem number :
    ∀ i : Fin 5, (candidates.filter fun t ↦ (blockers t).card = i.val + 1).card = ways i := by
  decide +kernel

/-- **Obstructions to enlarging the fifty-element admissible set**

Consider the following offsets in $[0,246]$:
$0,4,6,16,30,34,36,46,48,58,60,64,70,78,84,88,90,94,100,106,108,114,118,126,130,$
$136,144,148,150,156,160,168,174,178,184,190,196,198,204,210,214,216,220,226,228,$
$234,238,240,244,246$. This is an admissible set. At the primes in increasing order
from 2 to 47 its least omitted residues are $1,2,2,5,10,11,1,9,5,9,14,1,1,9,18$;
their respective counts are $1,1,1,1,1,1,1,1,1,2,1,3,5,4,8$. Adding any of the 197
other integers in the interval fills all classes at some prime. The least such prime
is $2,3,5,7,11,13,17,19$ on $123,41,16,8,4,2,1,2$ choices. Exactly $1,2,3,4,5$ primes
block $62,99,28,7,1$ choices, respectively. This proves saturation of this particular
set, not a lower bound for the diameter of all sets with 51 elements.

Source: Andrew Granville, [Primes in intervals of bounded length](https://arxiv.org/pdf/1410.8400#page=5),
§1.3, p. 5, the example after Corollary 1.1. The extension counts are finite deductions. -/
public theorem obstructions_to_enlarging_the_fifty_element_admissible_set :
    let H : Finset ℤ :=
      {0, 4, 6, 16, 30, 34, 36, 46, 48, 58, 60, 64, 70, 78, 84, 88, 90, 94, 100, 106, 108,
        114, 118, 126, 130, 136, 144, 148, 150, 156, 160, 168, 174, 178, 184, 190, 196, 198,
        204, 210, 214, 216, 220, 226, 228, 234, 238, 240, 244, 246}
    let sc : Finset ℤ := Icc 0 246 \ H
    let ps : Fin 15 → ℕ := ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    let miss (p : ℕ) := (range p).filter (fun r : ℕ ↦ ∀ h ∈ H, (h : ZMod p) ≠ (r : ZMod p))
    let B (t : ℤ) :=
      (51 : ℕ).primesLE.filter (fun p ↦ ∀ r ∈ miss p, (r : ZMod p) = (t : ZMod p))
    H.card = 50 ∧
      H.min = 0 ∧
        H.max = 246 ∧
          IsAdmissibleFinset H ∧
            sc.card = 197 ∧
              (∀ i : Fin 15,
                  (miss (ps i)).card = ![1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 3, 5, 4, 8] i ∧
                    (miss (ps i)).min =
                      (![1, 2, 2, 5, 10, 11, 1, 9, 5, 9, 14, 1, 1, 9, 18] i : ℕ)) ∧
                (∀ t p,
                    p ∈ B t ↔
                      p ∈ (51 : ℕ).primesLE ∧
                        ∀ r : ℕ,
                          r ∈ range p → ∃ h ∈ insert t H, (h : ZMod p) = (r : ZMod p)) ∧
                  (∀ t ∈ sc, ¬IsAdmissibleFinset (insert t H)) ∧
                    (∀ i : Fin 8,
                        (sc.filter fun t ↦
                              (B t).min = (![2, 3, 5, 7, 11, 13, 17, 19] i : ℕ)).card =
                          ![123, 41, 16, 8, 4, 2, 1, 2] i) ∧
                      ∀ i : Fin 5,
                        (sc.filter fun t ↦ (B t).card = i.val + 1).card =
                          ![62, 99, 28, 7, 1] i := by
  intro h sc ps miss b
  refine
      ⟨?_, ?_, ?_, ?_, ?_, tab, bridge, fun t ht ↦ noAdd t (actual t ht), obstruction,
        number⟩ <;>
    decide +kernel

end MetaMathlibExt
