/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Unique Games Conjecture (Khot, 2002)

Source:
S. Khot, "On the Unique Games Conjecture", _Proceedings of the 25th IEEE
Conference on Computational Complexity_, 2010,
`https://cs.nyu.edu/~khot/papers/UGCSurvey.pdf`
(Section 2.4: Definition 2.4, the conjecture and the remarks following it).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.KeyTheorems.UniqueGames
public import CSLibExt.Complexity.PCP.UniqueGamePropagation
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.KeyTheorems.UniqueGamesConjecture

open MetaMathlibExt.ComplexityTheory

/-!
# The Unique Games Conjecture (Khot, 2002)

For every `ε, δ > 0` there is a label-set size `n = n(ε, δ)` such that it is
`NP`-hard to tell unique games whose optimum is at least `1 - ε` apart from
those whose optimum is at most `δ`. The game is `IsUniqueGame`, from
`CSLibExt.Complexity.KeyTheorems.UniqueGames`; its satisfaction predicate and
its optimum are `ugEdgeSat` / `ugSatCount` and `ugOpt` below;
the conjecture itself is the proposition `uniqueGamesConjecture`, which is open,
so it is stated as a definition rather than as a theorem.

The page's remarks (failure at `ε = 0` by label propagation, the `1 / n`
random-labelling bound, the necessary `n ≥ 1 / δ`, and the regular undirected
form) are context for the statement, not part of it: the formal conjecture
uses the general directed form of Definition 2.4.
-/

/-- **Satisfaction of one unique-game edge.** For a labelling `L : Fin V → Fin n`,
an edge `(u, v, p)` with in-range endpoints and an `n`-element permutation
list is satisfied exactly when `π_e (L u) = L v`, read off the list as
`p[(L u).val] = (L v).val`; edges with an out-of-range endpoint or a
permutation list of the wrong length are unsatisfied.

Source: S. Khot, "On the Unique Games Conjecture", _Proceedings of the 25th
IEEE Conference on Computational Complexity_, 2010, Section 2.4. -/
def ugEdgeSat (n V : ℕ) (L : Fin V → Fin n) (e : ℕ × ℕ × List ℕ) : Bool :=
  if h : e.1 < V ∧ e.2.1 < V ∧ e.2.2.length = n then
    decide (e.2.2.getD (L ⟨e.1, h.1⟩).val 0 = (L ⟨e.2.1, h.2.1⟩).val)
  else false

/-- **Satisfied-edge count of a labelling.** The number of edges of `E`
satisfied by the labelling `L`, counted with multiplicity.

Source: S. Khot, "On the Unique Games Conjecture", _Proceedings of the 25th
IEEE Conference on Computational Complexity_, 2010, Section 2.4. -/
def ugSatCount (n V : ℕ) (E : List (ℕ × ℕ × List ℕ)) (L : Fin V → Fin n) : ℕ :=
  (E.filter (ugEdgeSat n V L)).length

/-- **Optimum of a unique game.** The largest fraction of edges satisfied by a
labelling: the maximum, over all labellings `L : Fin V → Fin n`, of the
satisfied-edge count divided by the number of edges. The image is empty
exactly when there is no labelling, that is, when `n = 0 < V`, and then the
optimum is `0`.

Source: S. Khot, "On the Unique Games Conjecture", _Proceedings of the 25th
IEEE Conference on Computational Complexity_, 2010, Section 2.4
(`OPT(U)`). -/
noncomputable def ugOpt (n V : ℕ) (E : List (ℕ × ℕ × List ℕ)) : ℚ :=
  ((Finset.univ : Finset (Fin V → Fin n)).image
    (fun L => (ugSatCount n V E L : ℚ) / (E.length : ℚ))).max.getD 0

/-- **The Unique Games Conjecture (Khot, 2002).** The proposition that for every
`ε, δ > 0` there is `n = n(ε, δ)` such that, on unique games with label set
`[n]`, it is `NP`-hard to distinguish optimum at least `1 - ε` from optimum at most `δ`: every
canonical-`NP` decision problem reduces in polynomial time to bitstrings that
decode (under the canonical bitstring decoding) to a valid nonempty unique
game with `n` labels whose optimum is at least `1 - ε` on yes-instances and at
most `δ` on no-instances.

Thresholds are rational: with monotone thresholds the rational and real forms
coincide, since every positive real bounds a positive rational from the same
side. Nonemptiness of the edge list is the source's implicit condition, since
the optimum is a fraction of the edges.

Source: S. Khot, "On the Unique Games Conjecture", _Proceedings of the 25th
IEEE Conference on Computational Complexity_, 2010,
`https://cs.nyu.edu/~khot/papers/UGCSurvey.pdf`, Section 2.4 (the
conjecture). -/
def uniqueGamesConjecture : Prop :=
  ∀ ε δ : ℚ, 0 < ε → 0 < δ → ∃ n : ℕ,
    ∀ A : DecisionProblem, A ∈ NP →
      ∃ reduce : List Bool → List Bool, IsPolyTime reduce ∧
        ∀ x : List Bool,
          (A x = true →
            ∃ V : ℕ, ∃ E : List (ℕ × ℕ × List ℕ),
              MetaMathlibExt.BitstringEncoding.bitDecode
                (α := ℕ × List (ℕ × ℕ × List ℕ)) (reduce x) = some (V, E) ∧
              IsUniqueGame n V E ∧ E ≠ [] ∧ 1 - ε ≤ ugOpt n V E) ∧
          (A x = false →
            ∃ V : ℕ, ∃ E : List (ℕ × ℕ × List ℕ),
              MetaMathlibExt.BitstringEncoding.bitDecode
                (α := ℕ × List (ℕ × ℕ × List ℕ)) (reduce x) = some (V, E) ∧
              IsUniqueGame n V E ∧ E ≠ [] ∧ ugOpt n V E ≤ δ)

open Cslib.Complexity.PCP.UniqueGamePropagation
open Cslib.Computability.Machines.WordRAM (Instruction)
open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode)

/-- **Satisfiable unique games in polynomial time.** For each fixed label count `L` there
are a language `D` in multi-tape P and a polynomial-time multi-tape search algorithm. On
every bitstring decoding to a valid directed unique game `(V, E)` with `L` labels, `D`
accepts exactly when some labelling satisfies every edge. If none exists the search returns
a single false bit. Otherwise it returns a true bit followed by the encoded nonzero entries
of a satisfying labelling, with omitted vertices labelled zero. Empty edge lists are allowed:
a labelling must still exist for acceptance, which for `L = 0` requires `V = 0`. There is
no correctness condition on inputs that do not decode to valid games.

A single word-RAM program with constant width offset `k` and time constant `C` works across
all label counts. On the explicit word input it returns the same decision and, on success,
the full labelling in at most `C * (1 + L * (V + E.length))` instructions. The output rule
uses the least successful seed at the least vertex of each component; the bound includes
constant overhead even for zero labels or an empty graph.

For every real `s < 1`, on valid games with nonempty edge list, `D` accepts optimum at least
one and rejects optimum at most `s`, giving a PromiseP separator. If every canonical NP
problem has a polynomial-time many-one reduction respecting those two promises, then
canonical P equals NP. This is the imperfect-completeness implication, not a separation
of P and NP.

Source: ATLAS, *Satisfiable unique games are decidable in polynomial time* (statement and
proof sketch). The page credits S. Khot, *On the Unique Games Conjecture*, IEEE Conference
on Computational Complexity, 2010 (not read; unverified), and S. Khot, *On the Power of
Unique 2-Prover 1-Round Games*, STOC 2002 (not read; unverified). -/
public theorem_wanted satisfiable_unique_games_in_polynomial_time :
    ∃ (p : List Instruction) (k C : ℕ), ∀ L : ℕ,
      ∃ (D : Set (List Bool)) (search : List Bool → List Bool),
        D ∈ Cslib.Turing.MultiTapeTM.Classes.P ∧
        (∃ (c₁ c₂ d : ℕ) (space : ℕ → ℕ),
          Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength search
            (Function.Embedding.refl _) (Function.Embedding.refl _) (fun n => c₁ * n ^ d + c₂)
            space) ∧
        (∀ (x : List Bool) (V : ℕ) (E : List (ℕ × ℕ × List ℕ)),
          bitDecode x = some (V, E) → IsUniqueGame L V E →
          ∃ out : Option (Fin V → Fin L), Result E out ∧ Runs E p k C out ∧
            (x ∈ D ↔ out.isSome = true) ∧
            match out with
            | none => search x = [false] ∧ ¬∃ f, ∀ e ∈ E, ugEdgeSat L V f e = true
            | some f => search x = true :: bitEncode (sparseLabels f) ∧
                ∀ e ∈ E, ugEdgeSat L V f e = true) ∧
        ∀ s : ℝ, s < 1 →
          let gap := fun (test : ℝ → Prop) (x : List Bool) =>
            ∃ (V : ℕ) (E : List (ℕ × ℕ × List ℕ)), bitDecode x = some (V, E) ∧
              IsUniqueGame L V E ∧ E ≠ [] ∧ test (ugOpt L V E : ℝ)
          let yes := gap (1 ≤ ·)
          let no := gap (· ≤ s)
          (∀ x, yes x → x ∈ D) ∧ (∀ x, no x → x ∉ D) ∧
          ((∀ A : DecisionProblem, A ∈ NP →
            ∃ reduce : List Bool → List Bool, IsPolyTime reduce ∧
              ∀ x, (A x = true → yes (reduce x)) ∧ (A x = false → no (reduce x))) → P = NP)

end MetaMathlibExt.Complexity.KeyTheorems.UniqueGamesConjecture
