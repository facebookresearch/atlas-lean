/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Stability risk under a joint application to two hospitals -/

@[expose] public section
namespace MathlibExt.GameTheory.CoupleBlockingLottery

/-- **Blocking requests in a two-hospital placement market.** The couple finds only the
ordered pair of positions acceptable. The single ranks hospital zero above one above
unemployment. At zero the couple member outranks the single; at one the single outranks
the couple member. Both hospitals prefer either resident to vacancy. States $0,1,2,3$
place the couple, the single at zero, the single at one, or nobody. Requests $0,1,2$
are respectively the single to one, the couple to both, and the single to zero. A
request blocks only when the applicants and all requested hospitals prefer the change.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.10, p. 190, considers resident
placement with capacities. The joint application and strict rankings are defined here. -/
def blocks (s : Fin 4) (j : Fin 3) : Bool :=
  let single := (![2, 0, 1, 2] : Fin 4 → ℕ) s
  let h0 := (![0, 1, 2, 2] : Fin 4 → ℕ) s; let h1 := (![1, 2, 0, 2] : Fin 4 → ℕ) s
  if j=0 then decide (1<single ∧ 0<h1) else if j=1 then decide (s≠0 ∧ 0<h0 ∧ 1<h1)
  else decide (0<single ∧ 1<h0)

/-- **Randomization cannot eliminate blocking, and the optimal lottery is unique.**
Every feasible deterministic placement in this market admits a blocking request. For
positive severities $a,b,c$ of the three requests, multiply each severity by its
probability of blocking after the public placement draw. A simultaneous upper bound $z$
on these three risks is feasible exactly for $z≥M=1/(1/a+1/b+1/c)$. At the minimum,
the only law places masses $M/a,M/b,M/c$ on states zero, one and two and never leaves
all posts empty. Thus random placement can balance the three risks, not restore stability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.10, p. 190, asks about hospital
assignments. The instability and optimal distribution of blocking risk are proved here. -/
theorem minimax (a b c : ℝ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) :
    let M := 1 / (1 / a + 1 / b + 1 / c)
    let prob := fun P : Fin 4 → ℝ => (∀ i, 0 ≤ P i) ∧ P 0 + P 1 + P 2 + P 3=1
    let risk := fun (P : Fin 4 → ℝ) (j : Fin 3) => (![a, b, c] : Fin 3 → ℝ) j*
      ((if blocks 0 j then P 0 else 0) + (if blocks 1 j then P 1 else 0)+
        (if blocks 2 j then P 2 else 0) + (if blocks 3 j then P 3 else 0))
    let ok := fun z P => prob P ∧ ∀ j, risk P j ≤ z
    (∀ s,∃ j, blocks s j=true) ∧ (∀ z, (∃ P, ok z P) ↔ M ≤ z) ∧
      ∀ P, ok M P ↔ P= ![M / a, M / b, M / c, 0] := by
  intro M prob risk ok
  have pos : 0 < 1 / a + 1 / b + 1 / c := by positivity
  have mp : 0<M := one_div_pos.mpr pos
  have total : M / a + M / b + M / c=1 := by
    have eq := div_mul_cancel₀ 1 pos.ne'; change M * (1 / a + 1 / b + 1 / c)=1 at eq
    convert eq using 1; ring
  let Pstar : Fin 4 → ℝ := ![M / a, M / b, M / c, 0]
  have split j (P : Fin 4 → ℝ) : risk P j=
      (![a * (P 0 + P 3), b * (P 1 + P 3), c * (P 2 + P 3)] : Fin 3 → ℝ) j := by
    fin_cases j <;> simp [risk, blocks]
  have att : ok M Pstar := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> dsimp [Pstar] <;> positivity
    · simpa [Pstar] using total
    · intro j; rw [split]; fin_cases j <;> dsimp [Pstar] <;> field_simp <;> linarith
  have bounds z P (f : ok z P) :
      P 0 + P 3 ≤ z / a ∧ P 1 + P 3 ≤ z / b ∧ P 2 + P 3 ≤ z / c := by
    obtain ⟨p, h⟩ := f
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    rw [split] at h0 h1 h2; dsimp at h0 h1 h2
    exact ⟨(le_div_iff₀ ap).2 (by linarith only [h0]), (le_div_iff₀ bp).2 (by linarith only [h1]),
      (le_div_iff₀ cp).2 (by linarith only [h2])⟩
  refine ⟨by decide, ?_, ?_⟩
  · intro z; constructor
    · rintro ⟨P, f⟩; obtain ⟨x, y, v⟩ := bounds _ _ f
      apply (div_le_iff₀ pos).2
      have sum : 1 ≤ z / a + z / b + z / c := by linarith only [x, y, v, f.1.1 3, f.1.2]
      convert sum using 1; ring
    · intro h; exact ⟨Pstar, att.1, fun j => (att.2 j).trans h⟩
  · intro P; constructor
    · intro f; obtain ⟨x, y, z⟩ := bounds _ _ f; have eq := f.1.2; have empty := f.1.1 3
      funext i; fin_cases i <;> dsimp <;> linarith only [x, y, z, eq, total, empty]
    · rintro rfl; exact att

end MathlibExt.GameTheory.CoupleBlockingLottery
