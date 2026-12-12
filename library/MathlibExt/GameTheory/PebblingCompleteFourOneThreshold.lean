/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Bounds.Defs
public import MathlibExt.GameTheory.ImpartialPebblingGame
import Mathlib.Data.Fin.Tuple.Sort
import all Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases

/-!
# All-N threshold of `(2:1)`-pebbling on `K_4`

We check a finite certificate: each layer (pebble total) records the proposed outcomes of
sorted positions. For each such position the checker tests that its mark is P exactly when
none of its legal moves leads to a position marked P. Relabeling gives the same check on
ordered positions. Since each move lowers the total by one, this local check determines
the true outcome throughout the range. The certificate also supplies a P-position at
each total below 23.

## References

* Kayla Barker, Mia DeStefano, Eugene Fiorini, Michael Gohn, Joe Miller, Jacob Roeder, and
  Tony W. H. Wong, *Generalized Impartial Two-player Pebbling Games on `K_3` and `C_4`*,
  Journal of Integer Sequences 27 (2024), Article 24.5.8, Theorem 1(c).
* Eugene Fiorini, Max Lind, Andrew Woldar, and Tony W. H. Wong, *Characterizing Winning
  Positions in the Impartial Two-Player Pebbling Game on Complete Graphs*,
  Journal of Integer Sequences 24 (2021), Article 21.6.4, Theorem 1(c), Section 2 and Appendix A.

The Boolean-to-`IsP` argument follows the companion module
`MathlibExt.GameTheory.PebblingCompleteThreeOneThreshold`, replacing its recursive Boolean
computation with the certificate.
-/

namespace MetaMathlibExt

open SpragueGrundy

local notation "K₄" => (⊤ : SimpleGraph (Fin 4))

private def total (a : Fin 4 → ℕ) : ℕ := a 0 + a 1 + a 2 + a 3

private theorem sum_eq_total (a : Fin 4 → ℕ) : (∑ i, a i) = total a := Fin.sum_univ_four a

private def sortedPiles (a : Fin 4 → ℕ) : List ℕ := (List.ofFn a).insertionSort (· ≤ ·)

private theorem sortedPiles_relabel (a : Fin 4 → ℕ) (e : Equiv.Perm (Fin 4)) :
    sortedPiles (a ∘ e) = sortedPiles a := by
  have hperm : (List.ofFn (a ∘ e)).Perm (List.ofFn a) := by
    simp only [List.ofFn_eq_map, ← List.map_map]
    exact (e.map_finRange_perm).map a
  unfold sortedPiles
  exact List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
    (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
    ((List.perm_insertionSort _ _).trans (hperm.trans (List.perm_insertionSort _ _).symm))

-- Each row gives the default P mark and one exception mask per smallest pile size.
-- In a sorted position [x, y, z, w] of total at most 23, z < 12 and w is determined
-- by the total and the first three piles. In the mask for x, bit 12 * y + z flips the mark.
private def certificate : Array (Bool × Array ℕ) := #[
  (true, #[]),
  (true, #[]),
  (false, #[2]),
  (false, #[8192]),
  (true, #[8194]),
  (false, #[1, 8192]),
  (true, #[24580, 8192]),
  (false, #[40962]),
  (false, #[67117072, 40960, 67108864]),
  (false, #[67108885, 8192]),
  (false, #[549755813921, 549890121728, 134217728]),
  (false, #[67239979, 16384]),
  (false, #[4504149383356482, 1649267589120, 550158467072, 549755813888]),
  (false, #[335814672, 131072]),
  (false, #[9007749614543029, 4504149517705216, 4505249431683072, 1649267441664]),
  (false, #[36893488147419103265, 1074077696]),
  (true, #[27027097202303124, 9015446129246208, 9009398277996544]),
  (false, #[73786976844595068994, 36893488147419103232]),
  (true, #[110698489841923408173, 36920509747330809856,
    36911503095818616832, 36902495346673844224]),
  (false, #[0, 302231454903657293676544, 0, 0, 36893488147419103232]),
  (true, #[302231454903657293676544, 73786976294838206464,
    0, 110680464442257309696, 36902495346673844224]),
  (false, #[0, 0, 0, 0, 0, 36893488147419103232]),
  (true, #[0, 0, 0, 0, 110680464442257309696, 36893488147419103232]),
  (false, #[])
]

private def exception (masks : Array ℕ) (piles : List ℕ) : Bool :=
  if masks.isEmpty then false else
    match piles with
    | x :: y :: z :: _ => (masks.getD x 0).testBit (12 * y + z)
    | _ => false

private def markedP (a : Fin 4 → ℕ) : Bool :=
  let (defaultP, exceptions) := certificate.getD (total a) (false, #[])
  defaultP ^^ exception exceptions (sortedPiles a)

private theorem markedP_relabel (a : Fin 4 → ℕ) (e : Equiv.Perm (Fin 4)) :
    markedP (a ∘ e) = markedP a := by
  have htotal : total (a ∘ e) = total a := by
    simp only [← sum_eq_total]
    exact Equiv.sum_comp e a
  simp only [markedP, sortedPiles_relabel, htotal]

-- With x ≤ y ≤ z ≤ w and given total n, the first three piles determine the fourth.
private def layer (n : ℕ) : List (Fin 4 → ℕ) :=
  (List.range (n / 4 + 1)).flatMap fun x =>
    (List.range' x ((n - x) / 3 + 1 - x)).flatMap fun y =>
      (List.range' y ((n - x - y) / 2 + 1 - y)).map fun z => ![x, y, z, n - x - y - z]

private theorem mem_layer (a : Fin 4 → ℕ) (ha : Monotone a) : a ∈ layer (total a) := by
  have h01 := ha (by decide : (0 : Fin 4) ≤ 1)
  have h12 := ha (by decide : (1 : Fin 4) ≤ 2)
  have h23 := ha (by decide : (2 : Fin 4) ≤ 3)
  simp only [layer, List.mem_flatMap, List.mem_range, List.mem_range'_1, List.mem_map]
  refine ⟨a 0, ?_, a 1, ⟨h01, ?_⟩, a 2, ⟨h12, ?_⟩, ?_⟩
  · unfold total; omega
  · unfold total; omega
  · unfold total; omega
  · have hlast : total a - a 0 - a 1 - a 2 = a 3 := by unfold total; omega
    rw [hlast]
    ext i
    fin_cases i <;> rfl

private def checkMoves (a : Fin 4 → ℕ) : Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
    if i ≠ j ∧ 2 ≤ a i then !(markedP (pebblingStep 1 a i j)) else true

private theorem checkMoves_eq_true_iff (a : Fin 4 → ℕ) :
    checkMoves a = true ↔ ∀ i j : Fin 4, i ≠ j → 2 ≤ a i →
      markedP (pebblingStep 1 a i j) = false := by
  simp only [checkMoves, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h i j hij hi
    simpa only [ite_eq_left (show i ≠ j ∧ 2 ≤ a i from ⟨hij, hi⟩), Bool.not_eq_true']
      using h i j
  · intro h i j
    by_cases hlegal : i ≠ j ∧ 2 ≤ a i
    · simpa only [ite_eq_left hlegal, Bool.not_eq_true'] using h i j hlegal.1 hlegal.2
    · simp only [ite_eq_right hlegal]

private theorem step_relabel (a : Fin 4 → ℕ) (e : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pebblingStep 1 (a ∘ e) i j = pebblingStep 1 a (e i) (e j) ∘ e := by
  funext k
  simp only [pebblingStep, Function.update_apply, Function.comp_apply, e.injective.eq_iff]

private theorem checkMoves_relabel (a : Fin 4 → ℕ) (e : Equiv.Perm (Fin 4)) :
    checkMoves (a ∘ e) = checkMoves a := by
  suffices h : checkMoves (a ∘ e) = true ↔ checkMoves a = true by
    exact Bool.eq_iff_iff.mpr h
  simp only [checkMoves_eq_true_iff, Function.comp_apply, step_relabel, markedP_relabel]
  constructor
  · intro h i j hij hi
    simpa using h (e.symm i) (e.symm j) (e.symm.injective.ne hij) (by simpa using hi)
  · intro h i j hij hi
    exact h (e i) (e j) (e.injective.ne hij) hi

private def checkLayer (n : ℕ) : Bool :=
  (layer n).all fun a => markedP a == checkMoves a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks the finite move recurrence through total 23.
private theorem layers_checked : ∀ n : Fin 24, checkLayer n.val = true := by
  decide +kernel

private theorem markedP_eq_checkMoves (a : Fin 4 → ℕ) (ha : total a ≤ 23) :
    markedP a = checkMoves a := by
  let e := Tuple.sort a
  let b := a ∘ e
  have hb : Monotone b := Tuple.monotone_sort a
  have hs : total b = total a := by
    simp only [b, ← sum_eq_total]
    exact Equiv.sum_comp e a
  have h := List.all_eq_true.mp (layers_checked ⟨total b, by omega⟩) b (mem_layer b hb)
  have h' : markedP b = checkMoves b := beq_iff_eq.mp h
  simpa only [b, markedP_relabel, checkMoves_relabel] using h'

private theorem markedP_iff_isP (a : Fin 4 → ℕ) (ha : total a ≤ 23) :
    markedP a = true ↔ IsP (pebblingGame K₄ 1) a := by
  generalize hn : total a = n at ha
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    rw [markedP_eq_checkMoves a (hn ▸ ha), checkMoves_eq_true_iff]
    refine Iff.trans ?_ (isP_iff (pebblingGame K₄ 1) a).symm
    have child (i j : Fin 4) (hij : i ≠ j) (hi : 2 ≤ a i) :
        markedP (pebblingStep 1 a i j) = true ↔ IsP (pebblingGame K₄ 1) (pebblingStep 1 a i j) := by
      have hstep := sum_pebblingStep_add_one 1 a hij hi
      simp only [sum_eq_total, hn] at hstep
      exact ih _ (by omega) _ rfl (by omega)
    constructor
    · intro h b hb hp
      obtain ⟨i, j, hij, hi, rfl⟩ := (mem_pebblingMoves K₄ 1 a b).mp hb
      exact (Bool.eq_false_iff.mp (h i j hij.ne hi)) ((child i j hij.ne hi).mpr hp)
    · intro h i j hij hi
      have hb := (mem_pebblingMoves K₄ 1 a _).mpr ⟨i, j, hij, hi, rfl⟩
      exact Bool.eq_false_iff.mpr fun hp => h _ hb ((child i j hij hi).mp hp)

-- One P-position at each total from zero to twenty-two, in order.
private def smallerWitness (m : Fin 23) : Fin 4 → ℕ :=
  ![![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 2],
    ![0, 2, 2, 2], ![0, 1, 3, 3], ![2, 2, 2, 2], ![0, 0, 4, 5], ![1, 3, 3, 3], ![0, 1, 5, 5],
    ![3, 3, 3, 3], ![0, 1, 6, 6], ![2, 4, 4, 4], ![0, 5, 5, 5], ![4, 4, 4, 4], ![0, 5, 6, 6],
    ![4, 4, 5, 5], ![4, 5, 5, 5], ![5, 5, 5, 5], ![5, 5, 5, 6], ![4, 6, 6, 6]] m

private theorem smallerWitness_checked : ∀ m : Fin 23,
    total (smallerWitness m) = m.val ∧ markedP (smallerWitness m) = true := by
  decide +kernel

/-- **All-N threshold of $(2:1)$-pebbling on $K_4$.** The least number $m$ such that every
$(2:1)$-pebbling game on the complete graph $K_4$ with $m$ pebbles in total is an N-game, written
$m^{(2:1)}(K_4)$, exists and equals $23$.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Theorem 1(c), quoting Fiorini, Lind, Woldar, and Wong (2021). -/
public theorem isLeast_pebblingAllNTotals_completeFour_one :
    IsLeast (pebblingAllNTotals (⊤ : SimpleGraph (Fin 4)) 1) 23 := by
  constructor
  · intro a ha hp
    have htotal : total a = 23 := (sum_eq_total a).symm.trans ha
    have hmark : markedP a = false := by
      simp only [markedP, htotal]
      rfl
    have := (markedP_iff_isP a htotal.le).mpr hp
    simp [hmark] at this
  · intro m hm
    by_contra! hlt
    let t : Fin 23 := ⟨m, hlt⟩
    obtain ⟨hsum, hp⟩ := smallerWitness_checked t
    have hbound : total (smallerWitness t) ≤ 23 := by omega
    exact hm (smallerWitness t) ((sum_eq_total _).trans hsum)
      ((markedP_iff_isP _ hbound).mp hp)

end MetaMathlibExt
