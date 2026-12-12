/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.TwoWayNA.ParikhProblems
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs

/-!
# Emptiness of two-way nondeterministic Parikh automata

Filiot, Guha and Mazzocchi, *Two-Way Parikh Automata*, FSTTCS 2019,
<https://arxiv.org/abs/1907.09362v1>. Theorem 4.1 reduces Diophantine solvability over the
naturals to nonemptiness: nondeterministically repeating passes over the input lets a final
linear test check a product. This uses unbounded visits. The following are statements of
results, not implementations of their decision procedures or transformations.
-/

public section

namespace Cslib.Automata.TwoWayParikh

open MetaMathlibExt.ComplexityTheory

/-- The existential Presburger acceptance constraint defines a semilinear subset of the
integer vectors (Ginsburg and Spanier, recalled in §2). The input is the formula, not an
arbitrary predicate asserted to be semilinear. -/
public theorem_wanted terminal_set_semilinear (m : Machine)
    (h : m.test.Scoped (m.dimension + m.witnesses)) : IsSemilinearSet {v | m.Passes v}

/-- Theorem 4.1: even restricted to valid descriptions, there is no machine deciding emptiness
of arbitrary two-way nondeterministic Parikh automata. -/
public theorem_wanted emptiness_undecidable :
    ¬ DecidableOn Machine.encode Machine.Valid (fun m => ¬ ∃ w, m.Accepts w)

/-- Theorem 4.3: nonemptiness of bounded-visit 2PA is PSPACE-complete. A uniform visit bound
must exist, but is not fixed across the input family and is not supplied as an oracle. -/
public theorem_wanted boundedVisit_nonempty_pspaceComplete :
    CompleteOn Complexity.Classes.PSPACE Machine.encode (fun m => m.Valid ∧ m.BoundedVisit)
      (fun m => ∃ w, m.Accepts w)

/-- Emptiness for bounded-visit 2PA is PSPACE-complete, since PSPACE is closed under complement. -/
public theorem_wanted boundedVisit_empty_pspaceComplete :
    CompleteOn Complexity.Classes.PSPACE Machine.encode (fun m => m.Valid ∧ m.BoundedVisit)
      (fun m => ¬ ∃ w, m.Accepts w)

/-- In the deterministic case emptiness is also PSPACE-complete (introduction and the lower
bound in the proof of Theorem 4.3). -/
public theorem_wanted deterministic_empty_pspaceComplete :
    CompleteOn Complexity.Classes.PSPACE Machine.encode (fun m => m.Valid ∧ m.Deterministic)
      (fun m => ¬ ∃ w, m.Accepts w)

/-- For each fixed positive `k`, nonemptiness is NP-complete and emptiness is coNP-complete
on the same `k`-visit promise (Theorem 4.3). -/
public theorem_wanted fixedVisit_complexity (k : ℕ) (hk : 0 < k) :
    CompleteOn NP Machine.encode (fun m => m.Valid ∧ m.KVisit k) (fun m => ∃ w, m.Accepts w) ∧
    CompleteOn coNP Machine.encode (fun m => m.Valid ∧ m.KVisit k) (fun m => ¬ ∃ w, m.Accepts w)

/-- Theorem 3.7: effective language-preserving translations in both directions between
2DPA and unambiguous one-way PA. -/
public theorem_wanted deterministic_iff_unambiguous_translations :
    Translates Machine.Deterministic (fun m => m.OneWay ∧ m.Unambiguous) ∧
    Translates (fun m => m.OneWay ∧ m.Unambiguous) Machine.Deterministic

/-- Theorem 5.2: universality, inclusion and equivalence of 2DPA are coNEXPTIME-complete. -/
public theorem_wanted deterministic_comparisons_coNEXPComplete :
    CompleteOn coNEXP Machine.encode (fun m => m.Valid ∧ m.Deterministic) Universal ∧
    CompleteOn coNEXP Machine.encodePair (Comparable Machine.Deterministic) Included ∧
    CompleteOn coNEXP Machine.encodePair (Comparable Machine.Deterministic) Equivalent

/-- For one-way nondeterministic PA these three comparison problems are undecidable
(Klaedtke and Rueß, as recalled in the introduction). -/
public theorem_wanted oneWay_comparisons_undecidable :
    ¬ DecidableOn Machine.encode (fun m => m.Valid ∧ m.OneWay) Universal ∧
    ¬ DecidableOn Machine.encodePair (Comparable Machine.OneWay) Included ∧
    ¬ DecidableOn Machine.encodePair (Comparable Machine.OneWay) Equivalent

end Cslib.Automata.TwoWayParikh
