/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Partrec
import CSLibExt.Computability.Decidability.Enumerators
import CSLibExt.Computability.Decidability.SimpleExistence
import Mathlib.Order.Interval.Finset.Nat

/-!
# Rabin's three-move game

The first player chooses `x`, the second chooses `y`, and the first chooses `z`, all natural
numbers. Using Post's simple-set theorem, we construct a computable payoff for which the
second player has a winning strategy but no computable winning strategy.

## References

* M. O. Rabin, “Effective computability of winning strategies”, in M. Dresher, A. W. Tucker
  and P. Wolfe (eds.), *Contributions to the Theory of Games, Volume III*, Annals of Mathematics
  Studies 39, Princeton University Press, 1957, pp. 147–157.
* B. Poonen, “Undecidable problems: a sampler”, in J. Kennedy (ed.), *Interpreting Gödel:
  Critical Essays*, Cambridge University Press, 2014, pp. 211–241. See §14.1
  (Theorem 14.2 in arXiv:1204.0299v2, p. 21).
-/

public section

namespace Cslib.Decidability

/-- **A three-move game with no computable winning strategy.** There is a computable payoff
`W` for a game in which A chooses a natural number `x`, B sees `x` and chooses `y`, then A sees
both moves and chooses `z`. The payoff `W (x, y, z)` is `true` for a B win and `false` for an A
win. Some strategy `w` for B makes `W (x, w x, z)` true for every `x` and `z`, but no computable
strategy does so.

See Poonen, *Undecidable problems: a sampler*, §14.1 (Theorem 14.2 in arXiv:1204.0299v2),
attributed there to Rabin. -/
theorem exists_three_move_winning_not_computable :
    ∃ W : ℕ × ℕ × ℕ → Bool, Computable W ∧
      (∃ w : ℕ → ℕ, ∀ x z, W (x, w x, z) = true) ∧
      ¬ ∃ w : ℕ → ℕ, Computable w ∧ ∀ x z, W (x, w x, z) = true := by
  classical
  obtain ⟨S, hS⟩ := Cslib.SimpleSetExistenceWanted.simple_exists
  obtain ⟨hinf, hfinite⟩ := simple_complement_immune hS
  obtain ⟨e, he, heS⟩ :=
    (tm2Recognizable_iff_rePred.mpr (simple_re hS)).exists_enumerator
  obtain ⟨a, ha⟩ : ∃ a, S a := by
    by_contra! h
    have htrue : ComputablePred (fun _ : ℕ ↦ True) :=
      Computable.computablePred (Computable.const true)
    have hfin := hfinite _ htrue.to_re (fun n _ ↦ h n)
    exact Set.infinite_univ (by simpa using hfin)
  let g (n : ℕ) : ℕ := (e n).getD a
  have hg : Computable g := he.option_getD (Computable.const a)
  have hmem (t : ℕ) : S t ↔ ∃ n, g n = t := by
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := (heS t).mp ht
      exact ⟨n, by simp [g, hn]⟩
    · rintro ⟨n, rfl⟩
      cases hn : e n with
      | none => simpa [g, hn] using ha
      | some t => simpa [g, hn] using (heS t).mpr ⟨n, hn⟩
  let W (p : ℕ × ℕ × ℕ) : Bool := !decide (p.1 + p.2.1 = g p.2.2)
  have hW : Computable W := Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp
    (Primrec.nat_add.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd))
    (hg.comp (Computable.snd.comp Computable.snd)))
  refine ⟨W, hW, ?_, ?_⟩
  · have hx (x : ℕ) : ∃ t, ¬ S t ∧ x < t := hinf.exists_gt x
    refine ⟨fun x ↦ (hx x).choose - x, fun x z ↦ ?_⟩
    have ht := (hx x).choose_spec
    have hsum : x + ((hx x).choose - x) = (hx x).choose := Nat.add_sub_of_le ht.2.le
    simpa [W, hsum, ne_comm] using fun h : g z = (hx x).choose ↦
      ht.1 ((hmem _).mpr ⟨z, h⟩)
  · rintro ⟨w, hw, hwin⟩
    let f (x : ℕ) := x + w x
    have hf : Computable f := Primrec.nat_add.to_comp.comp Computable.id hw
    have he' : Enumerates (fun x ↦ some (f x)) (fun t ↦ t ∈ Set.range f) := by
      intro t
      simp only [Set.mem_range, Option.some.injEq]
    have hre : REPred (fun t ↦ t ∈ Set.range f) := tm2Recognizable_iff_rePred.mp
      (tm2Recognizable_of_enumerates (Computable.option_some.comp hf) he')
    have hsub : ∀ t ∈ Set.range f, ¬ S t := by
      rintro _ ⟨x, rfl⟩ hs
      obtain ⟨z, hz⟩ := (hmem _).mp hs
      simpa [W, ← show g z = x + w x from hz] using hwin x z
    have hfin : (Set.range f).Finite := hfinite _ hre hsub
    obtain ⟨b, hb⟩ := hfin.bddAbove
    have hle : f (b + 1) ≤ b := hb ⟨b + 1, rfl⟩
    dsimp [f] at hle
    omega

end Cslib.Decidability
