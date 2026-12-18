/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Bounds.Defs
public import MathlibExt.GameTheory.ImpartialPebblingGame
import Mathlib.Tactic.FinCases

/-!
# All-N threshold of `(2:1)`-pebbling on `K_3`

A finite computation shows that every position with seven pebbles on the complete graph `K_3`
is an N-position, while each smaller total has a P-position. The Boolean computation uses
fuel equal to the total number of pebbles, which decreases by one at each legal move.

## References

* Kayla Barker, Mia DeStefano, Eugene Fiorini, Michael Gohn, Joe Miller, Jacob Roeder, and
  Tony W. H. Wong, *Generalized Impartial Two-player Pebbling Games on `K_3` and `C_4`*,
  Journal of Integer Sequences 27 (2024), Article 24.5.8, pp. 1–15, Theorem 1(b).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Wong/wong43.html
* Eugene Fiorini, Max Lind, Andrew Woldar, and Tony W. H. Wong, *Characterizing Winning
  Positions in the Impartial Two-Player Pebbling Game on Complete Graphs*,
  Journal of Integer Sequences 24 (2021), Article 21.6.4, pp. 1–10, Section 2.
  https://cs.uwaterloo.ca/journals/JIS/VOL24/Wong/wong31.html
-/

namespace MetaMathlibExt

open SpragueGrundy

-- A legal move witnesses an N-position exactly when its successor passes the P-check.
private def pebblingPCheck : ℕ → (Fin 3 → ℕ) → Bool
  | 0, _ => true
  | fuel + 1, a => (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
      if i ≠ j ∧ 2 ≤ a i then !(pebblingPCheck fuel (pebblingStep 1 a i j)) else true

private theorem pebblingPCheck_eq_true_iff (fuel : ℕ) (a : Fin 3 → ℕ)
    (hsum : ∑ i, a i = fuel) :
    pebblingPCheck fuel a = true ↔ IsP (pebblingGame (⊤ : SimpleGraph (Fin 3)) 1) a := by
  induction fuel generalizing a with
  | zero =>
    refine ⟨fun _ => (isP_iff _ _).2 fun b hb => ?_, fun _ => rfl⟩
    obtain ⟨i, j, hij, hi, rfl⟩ := (mem_pebblingMoves _ 1 a b).1 hb
    have hstep := sum_pebblingStep_add_one 1 a hij.ne hi
    omega
  | succ fuel ih =>
    have hchild (i j : Fin 3) (hij : i ≠ j) (hi : 2 ≤ a i) :=
      ih (pebblingStep 1 a i j) (by
        have hstep := sum_pebblingStep_add_one 1 a hij hi
        omega)
    refine Iff.trans ?_ (isP_iff (pebblingGame (⊤ : SimpleGraph (Fin 3)) 1) a).symm
    simp only [pebblingPCheck, List.all_eq_true, List.mem_finRange, true_implies]
    constructor
    · intro h b hb hp
      obtain ⟨i, j, hij, hi, rfl⟩ := (mem_pebblingMoves _ 1 a b).1 hb
      simpa [hij.ne, hi, (hchild i j hij.ne hi).2 hp] using h i j
    · intro h i j
      by_cases hlegal : i ≠ j ∧ 2 ≤ a i
      · have hb := (mem_pebblingMoves (⊤ : SimpleGraph (Fin 3)) 1 a _).2
          ⟨i, j, hlegal.1, hlegal.2, rfl⟩
        have hn := mt (hchild i j hlegal.1 hlegal.2).1 (h _ hb)
        simpa [hlegal] using hn
      · simp [hlegal]

private theorem pebblingPCheck_seven : ∀ x y z : Fin 8,
    x.val + y.val + z.val = 7 → pebblingPCheck 7 ![x.val, y.val, z.val] = false := by
  decide +kernel

-- One P-position at each total from zero to six, in order.
private def smallerWitness (m : Fin 7) : Fin 3 → ℕ :=
  ![![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1], ![2, 2, 0], ![5, 0, 0], ![2, 2, 2]] m

private theorem pebblingPCheck_smaller : ∀ m : Fin 7,
    (∑ i, smallerWitness m i) = m.val ∧ pebblingPCheck m.val (smallerWitness m) = true := by
  decide +kernel

/-- **All-N threshold of $(2:1)$-pebbling on $K_3$.** The least number $m$ such that every
$(2:1)$-pebbling game on the complete graph $K_3$ with $m$ pebbles in total is an N-game, written
$m^{(2:1)}(K_3)$, exists and equals $7$.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Theorem 1(b), quoting Fiorini, Lind, Woldar, and Wong (2021). -/
public theorem isLeast_pebblingAllNTotals_completeThree_one :
    IsLeast (pebblingAllNTotals (⊤ : SimpleGraph (Fin 3)) 1) 7 := by
  constructor
  · intro a ha hp
    have hsum : a 0 + a 1 + a 2 = 7 := by simpa only [Fin.sum_univ_three] using ha
    let x : Fin 8 := ⟨a 0, by omega⟩
    let y : Fin 8 := ⟨a 1, by omega⟩
    let z : Fin 8 := ⟨a 2, by omega⟩
    have hvec : ![x.val, y.val, z.val] = a := by
      ext i
      fin_cases i <;> rfl
    have hn := pebblingPCheck_seven x y z hsum
    rw [hvec, (pebblingPCheck_eq_true_iff 7 a ha).2 hp] at hn
    contradiction
  · intro m hm
    by_contra! hlt
    let t : Fin 7 := ⟨m, hlt⟩
    obtain ⟨hsum, hp⟩ := pebblingPCheck_smaller t
    exact hm (smallerWitness t) hsum ((pebblingPCheck_eq_true_iff m _ hsum).1 hp)

end MetaMathlibExt
