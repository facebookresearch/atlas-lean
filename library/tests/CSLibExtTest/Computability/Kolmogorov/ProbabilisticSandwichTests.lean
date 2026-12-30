/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Kolmogorov.ProbabilisticSandwich

/-!
# Tests for the sandwich bounds of probabilistic time-bounded complexity

A machine that halts at once shows that the complexities take finite values, and one that copies a
random bit shows that a success probability of one half is not enough. The simulation behind the
deterministic upper bound is available for every machine that ignores its random tape.
-/

open Cslib.Turing (RandomTapeTM)
open Cslib.Kolmogorov
open Cslib.ProbabilisticTimeBoundedKolmogorovComplexityWanted (publicRandomSuccessCount)

namespace CSLibExtTest.Computability.Kolmogorov.ProbabilisticSandwich

-- One transition: emit a bit that may depend on the random bit under the head, and halt.
private def single (emit : Option Bool → Option Bool) : RandomTapeTM 0 1 where
  start := 0
  transition _ _ v := ⟨0, fun _ ↦ (none, 0), emit (v 0), none⟩
  readOnly _ _ _ := rfl

private theorem single_interface (emit : Option Bool → Option Bool) (p y w : List Bool) :
    timedInterface (single emit) p y w 1 = some (emit w.head?).toList := by
  rw [timedInterface, RandomTapeTM.outputWithin_eq_some_iff, RandomTapeTM.runWord,
    Cslib.Turing.MultiTapeTM.runFrom_ofTr]
  refine ⟨rfl, ?_⟩
  cases w <;> rfl

-- A machine that prints `b` at once: the empty program serves every random string.
example (b : Bool) (y : List Bool) :
    rKGiven (single fun _ ↦ some b) 1 [b] y = 0 ∧ pKGiven (single fun _ ↦ some b) 1 [b] y = 0 := by
  have h : rKGiven (single fun _ ↦ some b) 1 [b] y ≤ 0 :=
    iInf₂_le_of_le [] (by simp [single_interface]) (by simp)
  exact ⟨nonpos_iff_eq_zero.1 h, nonpos_iff_eq_zero.1 ((pKGiven_le_rKGiven _ _ _ _).trans h)⟩

-- A machine that copies a random bit prints `[true]` for half of the random strings only.
example (y : List Bool) : pKGiven (single id) 1 [true] y = ⊤ := by
  rw [pKGiven_eq, sInf_eq_top]
  rintro _ ⟨n, rfl, hn⟩
  have hcount : publicRandomSuccessCount (timedInterface (single id)) 1 n [true] y = 1 := by
    have h : ∀ w : Fin 1 → Bool, (∃ p : List Bool, p.length ≤ n ∧
        timedInterface (single id) p y (List.ofFn w) 1 = some [true]) ↔ w = fun _ ↦ true := by
      intro w
      simp only [single_interface, id_eq, List.ofFn_succ, List.head?_cons, Option.toList_some,
        Option.some.injEq, List.cons.injEq, and_true]
      constructor
      · rintro ⟨-, -, h⟩
        funext i
        rwa [Subsingleton.elim i 0]
      · rintro rfl
        exact ⟨[], Nat.zero_le _, rfl⟩
    rw [publicRandomSuccessCount, Nat.card_congr (Equiv.subtypeEquivRight h)]
    simp
  rw [hcount] at hn
  omega

-- Every machine time-efficiently simulates itself, with the same programs.
example {k s : ℕ} (U : RandomTapeTM k s) : TimeEfficientlySimulates U U :=
  ⟨id, 0, Polynomial.X, fun _ ↦ le_rfl, fun _ _ _ _ _ h ↦
    U.outputWithin_mono (by simp) h⟩

-- A machine that already ignores its random tape meets the hypothesis of the deterministic bound.
example {k s : ℕ} (M : RandomTapeTM k s) :
    TimeEfficientlySimulates M.ignoreRandom M.ignoreRandom.ignoreRandom :=
  ⟨id, 0, Polynomial.X, fun _ ↦ le_rfl, fun p y w x t h ↦
    M.ignoreRandom.outputWithin_mono (t := t) (by simp) (by
      rw [← h]
      simp only [timedInterface, RandomTapeTM.outputWithin_ignoreRandom, id_eq])⟩

-- The lower bound needs no universality: relative to a decompressor made for the machine that
-- prints `b` at once, `[b]` has complexity at most `5` under every condition.
example (b : Bool) : ∃ D : List Bool → List Bool →. List Bool, Partrec₂ D ∧
    ∀ y : List Bool, KGiven D [b] y ≤ 5 := by
  obtain ⟨D, hD, h⟩ := exists_partrec_KGiven_le_pKGiven (single fun _ ↦ some b)
  refine ⟨D, hD, fun y ↦ ?_⟩
  have h0 : rKGiven (single fun _ ↦ some b) 1 [b] y ≤ 0 :=
    iInf₂_le_of_le [] (by simp [single_interface]) (by simp)
  have := (h [b] y 1 le_rfl).trans (add_le_add ((pKGiven_le_rKGiven _ _ _ _).trans h0) le_rfl)
  simpa using this

#print axioms exists_pKGiven_sandwich
#print axioms exists_partrec_KGiven_le_pKGiven
#print axioms exists_K_le_pKGiven_nil

end CSLibExtTest.Computability.Kolmogorov.ProbabilisticSandwich
