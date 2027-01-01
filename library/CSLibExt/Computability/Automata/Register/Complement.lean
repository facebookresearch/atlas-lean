/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.Basic

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lattice

/-!
# Closure of deterministic register automata under complement

Over any relational structure `M` and finite label alphabet `S`, every deterministic register
automaton (which may be partial) can be completed by tracking the set of currently defined
registers in its finite control state and adding a totalizing sink state. Flipping acceptance on
the completed automaton yields a deterministic register automaton recognizing the complement
language.

## Main results

* `Cslib.Automata.Register.IsDRARecognizable.compl`: DRA-recognizable data languages are closed
  under complement over every relational structure.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 2 and 4.
-/

@[expose] public section

namespace Cslib.Automata.Register

/-- The set of currently defined registers of a register valuation. -/
def definedRegs {Atom : Type*} {r : ℕ} (a : Fin r → Option Atom) : Finset (Fin r) :=
  Finset.univ.filter fun i => (a i).isSome

private def updateDefined {r : ℕ} (D : Finset (Fin r)) (st : Option (Fin r)) : Finset (Fin r) :=
  match st with
  | none => D
  | some i => insert i D

private theorem definedRegs_update {Atom : Type*} {r : ℕ} (a : Fin r → Option Atom)
    (st : Option (Fin r)) (x : Atom) :
    definedRegs (Config.update a st x) = updateDefined (definedRegs a) st := by
  cases st with
  | none => rfl
  | some i =>
    ext j
    simp only [definedRegs, updateDefined, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases hji : j = i
    · subst hji; simp [Config.update]
    · simp [Config.update, hji]

/-- **DRA closure under complement:** over any relational structure `M` and finite label alphabet
`S`, if `L` is DRA-recognizable, then `Lᶜ` is also DRA-recognizable. -/
theorem IsDRARecognizable.compl {Sig : ℕ → Type*} {Atom S : Type*} [Finite S]
    {M : RelStructure Sig Atom} {L : Language (S × Atom)} (h : IsDRARecognizable M L) :
    IsDRARecognizable M Lᶜ := by
  classical
  obtain ⟨r, hr, Q, hQ, A, hdet, rfl⟩ := h
  obtain ⟨q₀, hq₀, huniq⟩ := hdet.1
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite S
  let Q' := Option (Q × Finset (Fin r))
  let activeRules (q : Q) (D : Finset (Fin r)) (s : S) : List (TransitionRule Q S Sig r) :=
    (A.rules_finite.toFinset.filter fun t =>
      t.src = q ∧ t.label = s ∧ t.guard.usedRegs ⊆ D).toList
  have mem_activeRules {q D s t} : t ∈ activeRules q D s ↔
      t ∈ A.rules ∧ t.src = q ∧ t.label = s ∧ t.guard.usedRegs ⊆ D := by
    simp only [activeRules, Finset.mem_toList, Finset.mem_filter, Set.Finite.mem_toFinset]
  let goodRule (t : TransitionRule Q S Sig r) (D : Finset (Fin r)) : TransitionRule Q' S Sig r :=
    ⟨some (t.src, D), t.label, t.guard, t.store, some (t.dst, updateDefined D t.store)⟩
  let missRule (q : Q) (D : Finset (Fin r)) (s : S) : TransitionRule Q' S Sig r :=
    ⟨some (q, D), s, QFFormula.neg (QFFormula.bigOr ((activeRules q D s).map (·.guard))),
      none, none⟩
  let sinkRule (s : S) : TransitionRule Q' S Sig r :=
    ⟨none, s, .top, none, none⟩
  let rulesSet : Set (TransitionRule Q' S Sig r) :=
    (⋃ t ∈ A.rules, goodRule t '' {D | t.guard.usedRegs ⊆ D}) ∪
    (Set.range fun p : Q × Finset (Fin r) × S => missRule p.1 p.2.1 p.2.2) ∪
    (Set.range sinkRule)
  have hrules_fin : rulesSet.Finite :=
    ((A.rules_finite.biUnion fun t _ => (Set.toFinite _).image (goodRule t)).union
      (Set.finite_range _)).union (Set.finite_range _)
  let B : RegisterAutomaton M S Q' r :=
    { init := {some (q₀, ∅)}
      accept := {st | match st with | none => True | some (q, _) => q ∉ A.accept}
      rules := rulesSet
      rules_finite := hrules_fin }
  have hBdet : B.IsDeterministic := by
    -- A lifted rule's guard occurs in the disjunction negated by the matching miss rule.
    have noMiss {t : TransitionRule Q S Sig r} {D D' : Finset (Fin r)} {q : Q} {s : S}
        {reg : Fin r → Atom} {x : Atom} (ht : t ∈ A.rules) (hsub : t.guard.usedRegs ⊆ D)
        (hsrc : (t.src, D) = (q, D')) (hlab : t.label = s)
        (hg : QFFormula.evalTotal M reg x t.guard) :
        ¬ QFFormula.evalTotal M reg x (missRule q D' s).guard := by
      obtain ⟨hq, rfl⟩ := Prod.mk.inj hsrc
      have hmem : t ∈ activeRules q D s := mem_activeRules.mpr ⟨ht, hq, hlab, hsub⟩
      intro hm
      exact hm ((QFFormula.evalTotal_bigOr M reg x _).mpr ⟨t.guard, List.mem_map_of_mem hmem, hg⟩)
    refine ⟨⟨some (q₀, ∅), rfl, fun _ h => h⟩, ?_⟩
    rintro u₁ hu₁ u₂ hu₂ hsrc hlab ⟨reg, x, hg₁, hg₂⟩
    simp only [B, rulesSet, Set.mem_union, Set.mem_iUnion₂] at hu₁ hu₂
    rcases hu₁ with (⟨t₁, ht₁, D₁, hsub₁, rfl⟩ | ⟨⟨q₁, D₁, s₁⟩, rfl⟩) | ⟨s₁, rfl⟩ <;>
      rcases hu₂ with (⟨t₂, ht₂, D₂, hsub₂, rfl⟩ | ⟨⟨q₂, D₂, s₂⟩, rfl⟩) | ⟨s₂, rfl⟩
    · obtain ⟨hq, hD⟩ := Prod.mk.inj (Option.some.inj hsrc)
      obtain ⟨hst, hdst⟩ := hdet.2 t₁ ht₁ t₂ ht₂ hq hlab ⟨reg, x, hg₁, hg₂⟩
      exact ⟨hst, by simp [goodRule, hdst, hst, hD]⟩
    · exact (noMiss ht₁ hsub₁ (Option.some.inj hsrc) hlab hg₁ hg₂).elim
    · cases hsrc
    · exact (noMiss ht₂ hsub₂ (Option.some.inj hsrc.symm) hlab.symm hg₂ hg₁).elim
    · exact ⟨rfl, rfl⟩
    · cases hsrc
    · cases hsrc
    · cases hsrc
    · exact ⟨rfl, rfl⟩
  have hsim : ∀ w : List (S × Atom),
      (∃ c : Config Q Atom r, c ∈ A.reachable w ∧
          (⟨some (c.state, definedRegs c.regs), c.regs⟩ : Config Q' Atom r) ∈ B.reachable w) ∨
      (A.reachable w = ∅ ∧ ∃ regs, (⟨none, regs⟩ : Config Q' Atom r) ∈ B.reachable w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      left
      refine ⟨Config.init q₀, ⟨q₀, hq₀, .nil _⟩, ?_⟩
      have hdef : definedRegs (Config.init (Q := Q) (Atom := Atom) (r := r) q₀).regs = ∅ := by
        ext i; simp [definedRegs, Config.init]
      rw [hdef]
      exact ⟨some (q₀, ∅), rfl, .nil _⟩
    | append_singleton w p ih =>
      rcases ih with ⟨c, hcA, hcB⟩ | ⟨hAempty, regs, hB⟩
      · by_cases hstep : ∃ c', A.Step c p c'
        · obtain ⟨c', t, ht, hsrc, hlab, hdst, hguard, hregs⟩ := hstep
          have hsubD : t.guard.usedRegs ⊆ definedRegs c.regs := fun i hi =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hguard.1 i hi⟩
          left
          refine ⟨c', ?_, ?_⟩
          · obtain ⟨q₁, hq₁, hr₁⟩ := hcA
            exact ⟨q₁, hq₁, hr₁.append (.cons ⟨t, ht, hsrc, hlab, hdst, hguard, hregs⟩ (.nil _))⟩
          · obtain ⟨q₁, hq₁, hr₁⟩ := hcB
            refine ⟨q₁, hq₁, hr₁.append (.cons ?_ (.nil _))⟩
            refine ⟨goodRule t (definedRegs c.regs),
              Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨t, ht, _, hsubD, rfl⟩)),
              by simp [goodRule, hsrc], hlab, ?_, hguard, hregs⟩
            simp only [goodRule, hdst, hregs, definedRegs_update]
        · right
          refine ⟨?_, c.regs, ?_⟩
          · ext c'
            simp only [Set.mem_empty_iff_false, iff_false]
            rintro ⟨q₁, hq₁, hr⟩
            obtain ⟨m, hm, hlast⟩ := RegisterAutomaton.run_append_iff.mp hr
            cases hlast with
            | cons hs hnil =>
              cases hnil
              have hmeq : m = c :=
                RegisterAutomaton.reachable_subsingleton_of_isDeterministic hdet w ⟨q₁, hq₁, hm⟩ hcA
              exact hstep ⟨c', hmeq ▸ hs⟩
          · obtain ⟨q₁, hq₁, hr₁⟩ := hcB
            refine ⟨q₁, hq₁, hr₁.append (.cons ?_ (.nil _))⟩
            refine ⟨missRule c.state (definedRegs c.regs) p.1,
              Or.inl (Or.inr ⟨(c.state, definedRegs c.regs, p.1), rfl⟩), rfl, rfl, rfl, ?_, rfl⟩
            refine ⟨?_, ?_⟩
            · intro i hi
              have hsub : (QFFormula.bigOr ((activeRules c.state (definedRegs c.regs) p.1).map
                  (·.guard))).usedRegs ⊆ definedRegs c.regs := by
                apply QFFormula.usedRegs_bigOr_subset
                intro φ hφ
                obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hφ
                exact (mem_activeRules.mp ht).2.2.2
              exact (Finset.mem_filter.mp (hsub hi)).2
            · simp only [missRule, QFFormula.evalTotal, QFFormula.evalTotal_bigOr, List.mem_map,
                not_exists, not_and]
              rintro φ ⟨t, ht, rfl⟩ heval
              obtain ⟨htA, hsrc, hlab, hsub⟩ := mem_activeRules.mp ht
              have hdef : ∀ i ∈ t.guard.usedRegs, (c.regs i).isSome := fun i hi =>
                (Finset.mem_filter.mp (hsub hi)).2
              exact hstep ⟨⟨t.dst, Config.update c.regs t.store p.2⟩,
                t, htA, hsrc, hlab, rfl, ⟨hdef, heval⟩, rfl⟩
      · right
        refine ⟨?_, regs, ?_⟩
        · ext c'
          simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨q₁, hq₁, hr⟩
          obtain ⟨m, hm, -⟩ := RegisterAutomaton.run_append_iff.mp hr
          have hmA : m ∈ A.reachable w := ⟨q₁, hq₁, hm⟩
          rw [hAempty] at hmA
          exact hmA
        · obtain ⟨q₁, hq₁, hr₁⟩ := hB
          refine ⟨q₁, hq₁, hr₁.append (.cons ?_ (.nil _))⟩
          exact ⟨sinkRule p.1, Or.inr ⟨p.1, rfl⟩, rfl, rfl, rfl,
            ⟨fun _ h => absurd h (Finset.notMem_empty _), trivial⟩, rfl⟩
  have hBlang : B.language = A.languageᶜ := by
    ext w
    rcases hsim w with ⟨c, hcA, hcB⟩ | ⟨hAempty, regs, hB⟩
    · constructor
      · rintro ⟨cB, hcB', haccB⟩ ⟨cA, hcA', haccA⟩
        have hEqA : cA = c :=
          RegisterAutomaton.reachable_subsingleton_of_isDeterministic hdet w hcA' hcA
        have hEqB : cB = ⟨some (c.state, definedRegs c.regs), c.regs⟩ :=
          RegisterAutomaton.reachable_subsingleton_of_isDeterministic hBdet w hcB' hcB
        rw [hEqB] at haccB
        rw [hEqA] at haccA
        exact haccB haccA
      · intro hnot
        refine ⟨⟨some (c.state, definedRegs c.regs), c.regs⟩, hcB, ?_⟩
        intro hacc
        exact hnot ⟨c, hcA, hacc⟩
    · constructor
      · rintro _ ⟨cA, hcA, -⟩
        rw [hAempty] at hcA
        exact hcA
      · intro _
        exact ⟨⟨none, regs⟩, hB, trivial⟩
  rw [← hBlang]
  exact isDRARecognizable_of_finite hr B hBdet

end Cslib.Automata.Register
