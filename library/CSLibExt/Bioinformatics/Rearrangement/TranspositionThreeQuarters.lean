/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.Transposition.Families
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Odd-cycle upper bound on sorting by transpositions

For a framed permutation `p` of length `n + 2` satisfying `WellFormed (p, 0)`, there is a budget
`m` with `4 m + 3 c_odd(p) ≤ 3 (n + 1)` that suffices to sort `p` by transpositions. Here
`c_odd(p)` counts the odd alternating cycles.

## References

* [V. Bafna and P. A. Pevzner, *Sorting by Transpositions* (Corollary 6.10)][bafnaPevzner1998].
* [T. Hartman and R. Shamir, *A simpler and faster 1.5-approximation algorithm for sorting
  by transpositions*
(§§2.3–3, Lemmas 5–12)][hartmanShamir2006transpositions].
* [A. Labarre, *Combinatorial aspects of genome rearrangements and haplotype networks*
(Theorem 3.4)][labarre2008rearrangements].
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted

open Equiv Equiv.Perm MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

namespace CycleGraph

private theorem Framed.has_moved {n : ℕ} {p : List ℕ} (h : Framed n p)
    (hn : p ≠ List.range (n + 2)) :
    ∃ u, h.cyc u ≠ u := by
  by_contra! hn'
  have eq : h.cyc = 1 := Equiv.ext hn'
  have hc := h.oddCycles_add_one
  rw [eq, oddMass_one, Fintype.card_fin] at hc
  have he : oddCycles n p = n + 1 := by
    exact_mod_cast (show (oddCycles n p : ℚ) = n+1 by push_cast at hc; linarith)
  exact hn (eq_range_of_full_oddCycles h.length_eq h.toWF he)

private theorem distinct_crossers {n : ℕ} {p : List ℕ} (h : Framed n p) (C : BackTriple h.cyc) :
    ∃ t z, ¬ h.cyc.SameCycle C.a t ∧ ¬ h.cyc.SameCycle C.a z ∧ h.cyc t ≠ t ∧ h.cyc z ≠ z ∧
      ∀ r : Fin 3, ∃ x y, (h.cyc.SameCycle t x ∨ h.cyc.SameCycle z x) ∧ h.cyc.SameCycle x y ∧
        sector C.a C.b C.c x = r ∧ sector C.a C.b C.c y ≠ r := by
  let color := sector C.a C.b C.c
  obtain ⟨t, ta, tb, tc, T, U⟩ := h.sector_escapes C.ab C.bc C.fb C.fc C.fa 0
  let u := h.cyc t
  change color t = 0 at T
  change color u ≠ 0 at U
  have other : ∃ l : Fin 3, l ≠ 0 ∧ l ≠ color u := by
    by_cases hu : color u = 1
    · exact ⟨2, by decide, by rw [hu]; decide⟩
    · exact ⟨1, by decide, Ne.symm hu⟩
  obtain ⟨l, hl0, hlu⟩ := other
  obtain ⟨z, za, zb, zc, Z, V⟩ := h.sector_escapes C.ab C.bc C.fb C.fc C.fa l
  have tn : ¬ h.cyc.SameCycle C.a t :=
    fun hc => ((BackTriple.contains_iff (T := C)).1 hc).elim ta
      (fun he => he.elim tb tc)
  have zn : ¬ h.cyc.SameCycle C.a z :=
    fun hc => ((BackTriple.contains_iff (T := C)).1 hc).elim za
      (fun he => he.elim zb zc)
  refine ⟨t, z, tn, zn, (fun e => U ((congrArg color e).trans T)),
      (fun e => V ((congrArg color e).trans Z)), ?_⟩
  intro r
  have tu : h.cyc.SameCycle t u := ⟨1, by simp [u]⟩
  have zv : h.cyc.SameCycle z (h.cyc z) := ⟨1, by simp⟩
  by_cases er : r = 0
  · exact er ▸ ⟨t, u, .inl (SameCycle.refl _ _), tu, T, U⟩
  by_cases eu : r = color u
  · exact eu ▸ ⟨u, t, .inl tu, tu.symm, rfl, fun e => U (e ▸ T)⟩
  have eq : r = l := by omega
  exact eq ▸ ⟨z, h.cyc z, .inr (SameCycle.refl _ _), zv, Z, V⟩

private theorem Framed.simple_progress {n : ℕ} {p : List ℕ} (h : Framed n p)
    (hneq : p ≠ List.range (n + 2))
    (short : OneOrThree n p) (no : NoSingle n p) : HasImprovement n p := by
  classical
  obtain ⟨u, hu⟩ := h.has_moved hneq
  obtain ⟨C, _⟩ := h.backTriple_of_moved short no hu
  obtain ⟨t, z, ct, cz, mt, mz, cover⟩ := distinct_crossers h C
  obtain ⟨D, td⟩ := h.backTriple_of_moved short no mt
  obtain ⟨E, ze⟩ := h.backTriple_of_moved short no mz
  have cd : ¬ h.cyc.SameCycle C.a D.a := fun H => ct (H.trans td.symm)
  have ce : ¬ h.cyc.SameCycle C.a E.a := fun H => cz (H.trans ze.symm)
  by_cases same : h.cyc.SameCycle t z
  · let G (j : Fin 2) := if j = 0 then C else D
    let F : Family h 1 := ⟨G, by
      intro i j hij
      have symm : ¬ h.cyc.SameCycle D.a C.a := fun H => cd H.symm
      fin_cases i <;> fin_cases j <;> simp_all only [Fin.isValue, G, ne_eq,
          not_true_eq_false] <;> assumption⟩
    apply F.improve (Or.inl rfl)
    intro r
    obtain ⟨x, y, hrs, sxy, ins, out⟩ := cover r
    have dx : h.cyc.SameCycle D.a x := td.symm.trans (hrs.elim id (fun he => same.trans he))
    exact ⟨1, by decide, x, y, dx, dx.trans sxy, ins, out⟩
  · have de : ¬ h.cyc.SameCycle D.a E.a := fun H => same (td.trans (H.trans ze.symm))
    let G (j : Fin 3) := if j = 0 then C else if j = 1 then D else E
    let F : Family h 2 := ⟨G, by
      intro i j hij
      have dc : ¬ h.cyc.SameCycle D.a C.a := fun H => cd H.symm
      have ec : ¬ h.cyc.SameCycle E.a C.a := fun H => ce H.symm
      have ed : ¬ h.cyc.SameCycle E.a D.a := fun H => de H.symm
      fin_cases i <;> fin_cases j <;> simp_all only [Fin.isValue, G, ne_eq,
          not_true_eq_false] <;> assumption⟩
    apply F.improve (Or.inr rfl)
    intro r
    obtain ⟨x, y, hrs, sxy, ins, out⟩ := cover r
    rcases hrs with ht | hz
    · have dx := td.symm.trans ht
      exact ⟨1, by decide, x, y, dx, dx.trans sxy, ins, out⟩
    · have ex := ze.symm.trans hz
      exact ⟨2, by decide, x, y, ex, ex.trans sxy, ins, out⟩

end CycleGraph

/-- **Odd-cycle upper bound on the transposition distance** (implied by Bafna–Pevzner 1998,
Corollary 6.10). Let `p` be a framed permutation of `1, …, n`: a list of length `n + 2` with
`WellFormed (p, 0)` (the bound `0` is not read). Then some number `m` of transpositions sorts `p`
(`SortingByTranspositionsFeasible (p, m)`) with `4m + 3 c_odd(p) ≤ 3(n + 1)`, that is
`m ≤ (3/4)(n + 1 - c_odd(p))`; with Theorem 2.4 this is within a factor `3/2` of `d(p)`.

Source: V. Bafna and P. A. Pevzner, SIAM J. Discrete Math. 11 (1998) 224-240,
Corollary 6.10.

Source: A. Labarre, *Combinatorial aspects of genome rearrangements and haplotype networks*,
PhD thesis, Université libre de Bruxelles, 2008, Theorem 3.4,
<https://theses.hal.science/tel-00482196v1>. -/
theorem exists_sortsWithin_three_quarters (n : ℕ) {p : List ℕ}
    (hlen : p.length = n + 2) (hp : WellFormed (p, 0)) :
    ∃ m, SortingByTranspositionsFeasible (p, m) ∧ 4 * m + 3 * oddCycles n p ≤ 3 * (n + 1) := by
  apply CycleGraph.bound_of_simple_steps _ n hlen hp
  intro N q len wf hne short
  by_cases single : ∃ o : CycleGraph.Cut, CycleGraph.Legal N o ∧
      oddCycles N q + 2 ≤ oddCycles N (transposition q o.1 o.2.1 o.2.2)
  · obtain ⟨o, ho, hg⟩ := single
    exact CycleGraph.improve_of_one len wf ho hg
  have sizes : CycleGraph.OneOrThree N q := by
    intro i hi
    have odd : Odd (cycleOf N q i).card := by
      apply Nat.not_even_iff_odd.1
      intro he
      obtain ⟨a, b, c, h1, h2, h3, h4, gain⟩ :=
        CycleGraph.exists_gain_two_of_even_cycle len wf hi he
      exact single ⟨(a, b, c), ⟨h1, h2, h3, h4⟩, gain.ge⟩
    obtain ⟨k, hk⟩ := odd
    have bound := short i hi
    omega
  exact (CycleGraph.Framed.of_wellFormed len wf).simple_progress hne sizes
    (fun o ho => lt_of_not_ge fun hg => single ⟨o, ho, hg⟩)

end WantedExt.Biology.ComputationalBiology.TranspositionWanted
