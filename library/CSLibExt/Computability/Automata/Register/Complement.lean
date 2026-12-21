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
  let Rfin : Finset (TransitionRule Q S Sig r) := A.rules_finite.toFinset
  let Q' := Option (Q × Finset (Fin r))
  let activeRules (q : Q) (D : Finset (Fin r)) (s : S) : List (TransitionRule Q S Sig r) :=
    (Rfin.filter fun t => t.src = q ∧ t.label = s ∧ t.guard.usedRegs ⊆ D).toList
  let goodRule (q : Q) (D : Finset (Fin r)) (t : TransitionRule Q S Sig r) :
      TransitionRule Q' S Sig r :=
    ⟨some (q, D), t.label, t.guard, t.store, some (t.dst, updateDefined D t.store)⟩
  let missRule (q : Q) (D : Finset (Fin r)) (s : S) : TransitionRule Q' S Sig r :=
    ⟨some (q, D), s, QFFormula.neg (QFFormula.bigOr ((activeRules q D s).map (·.guard))),
      none, none⟩
  let sinkRule (s : S) : TransitionRule Q' S Sig r :=
    ⟨none, s, .top, none, none⟩
  let rulesSet : Set (TransitionRule Q' S Sig r) :=
    (⋃ q : Q, ⋃ D : Finset (Fin r), ⋃ t ∈ Rfin,
        if t.src = q ∧ t.guard.usedRegs ⊆ D then {goodRule q D t} else ∅) ∪
    (Set.range fun p : Q × Finset (Fin r) × S => missRule p.1 p.2.1 p.2.2) ∪
    (Set.range sinkRule)
  have hrules_fin : rulesSet.Finite := by
    refine ((Set.finite_iUnion fun q => Set.finite_iUnion fun D =>
      Rfin.finite_toSet.biUnion fun t _ => ?_).union (Set.finite_range _)).union
      (Set.finite_range _)
    split_ifs
    · exact Set.finite_singleton _
    · exact Set.finite_empty
  let B : RegisterAutomaton M S Q' r :=
    { init := {some (q₀, ∅)}
      accept := {st | match st with | none => True | some (q, _) => q ∉ A.accept}
      rules := rulesSet
      rules_finite := hrules_fin }
  have hmem_good : ∀ {q D t}, t ∈ A.rules → t.src = q → t.guard.usedRegs ⊆ D →
      goodRule q D t ∈ B.rules := by
    intro q D t ht hsrc hsub
    refine Or.inl (Or.inl ?_)
    refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨D, Set.mem_iUnion₂.mpr
      ⟨t, A.rules_finite.mem_toFinset.mpr ht, ?_⟩⟩⟩
    have hc : t.src = q ∧ t.guard.usedRegs ⊆ D := ⟨hsrc, hsub⟩
    simp [hc]
  have hBdet : B.IsDeterministic := by
    refine ⟨⟨some (q₀, ∅), rfl, fun _ h => h⟩, ?_⟩
    intro t₁ ht₁ t₂ ht₂ hsrc hlab hsat
    rcases ht₁ with (ht₁ | ⟨⟨q₁, D₁, s₁⟩, rfl⟩) | ⟨s₁, rfl⟩
    · obtain ⟨q₁, D₁, t₁', ht₁'R, hc₁, hEq₁⟩ :
          ∃ q₁ D₁, ∃ t₁' ∈ Rfin, (t₁'.src = q₁ ∧ t₁'.guard.usedRegs ⊆ D₁) ∧
            t₁ = goodRule q₁ D₁ t₁' := by
        simp only [Set.mem_iUnion, exists_prop] at ht₁
        obtain ⟨q₁, D₁, t₁', ht₁', hmem⟩ := ht₁
        split_ifs at hmem with hc
        · exact ⟨q₁, D₁, t₁', ht₁', hc, hmem⟩
        · exact False.elim hmem
      subst hEq₁
      rcases ht₂ with (ht₂ | ⟨⟨q₂, D₂, s₂⟩, rfl⟩) | ⟨s₂, rfl⟩
      · obtain ⟨q₂, D₂, t₂', ht₂'R, hc₂, hEq₂⟩ :
            ∃ q₂ D₂, ∃ t₂' ∈ Rfin, (t₂'.src = q₂ ∧ t₂'.guard.usedRegs ⊆ D₂) ∧
              t₂ = goodRule q₂ D₂ t₂' := by
          simp only [Set.mem_iUnion, exists_prop] at ht₂
          obtain ⟨q₂, D₂, t₂', ht₂', hmem⟩ := ht₂
          split_ifs at hmem with hc
          · exact ⟨q₂, D₂, t₂', ht₂', hc, hmem⟩
          · exact False.elim hmem
        subst hEq₂
        have hqD : (q₁, D₁) = (q₂, D₂) := Option.some.inj hsrc
        have hq : q₁ = q₂ := congrArg Prod.fst hqD
        have hD : D₁ = D₂ := congrArg Prod.snd hqD
        obtain ⟨hst, hdst⟩ := hdet.2 t₁' (A.rules_finite.mem_toFinset.mp ht₁'R)
          t₂' (A.rules_finite.mem_toFinset.mp ht₂'R)
          (hc₂.1.symm ▸ hq ▸ hc₁.1) hlab hsat
        exact ⟨hst, by simp [goodRule, hdst, hst, hD]⟩
      · exfalso
        have hqD : (q₁, D₁) = (q₂, D₂) := Option.some.inj hsrc
        have hq : q₁ = q₂ := congrArg Prod.fst hqD
        have hD : D₁ = D₂ := congrArg Prod.snd hqD
        have hs : t₁'.label = s₂ := hlab
        subst hq; subst hD; subst hs
        obtain ⟨reg, x, h1, h2⟩ := hsat
        simp only [missRule, QFFormula.evalTotal, QFFormula.evalTotal_bigOr,
          List.mem_map, not_exists, not_and] at h2
        have ht₁'mem : t₁' ∈ activeRules q₁ D₁ t₁'.label := by
          simp only [activeRules, Finset.mem_toList, Finset.mem_filter]
          exact ⟨ht₁'R, hc₁.1, trivial, hc₁.2⟩
        exact h2 t₁'.guard ⟨t₁', ht₁'mem, rfl⟩ h1
      · cases hsrc
    · rcases ht₂ with (ht₂ | ⟨⟨q₂, D₂, s₂⟩, rfl⟩) | ⟨s₂, rfl⟩
      · exfalso
        obtain ⟨q₂, D₂, t₂', ht₂'R, hc₂, hEq₂⟩ :
            ∃ q₂ D₂, ∃ t₂' ∈ Rfin, (t₂'.src = q₂ ∧ t₂'.guard.usedRegs ⊆ D₂) ∧
              t₂ = goodRule q₂ D₂ t₂' := by
          simp only [Set.mem_iUnion, exists_prop] at ht₂
          obtain ⟨q₂, D₂, t₂', ht₂', hmem⟩ := ht₂
          split_ifs at hmem with hc
          · exact ⟨q₂, D₂, t₂', ht₂', hc, hmem⟩
          · exact False.elim hmem
        subst hEq₂
        have hqD : (q₁, D₁) = (q₂, D₂) := Option.some.inj hsrc
        have hq : q₁ = q₂ := congrArg Prod.fst hqD
        have hD : D₁ = D₂ := congrArg Prod.snd hqD
        have hs : s₁ = t₂'.label := hlab
        subst hq; subst hD; subst hs
        obtain ⟨reg, x, h1, h2⟩ := hsat
        simp only [missRule, QFFormula.evalTotal, QFFormula.evalTotal_bigOr,
          List.mem_map, not_exists, not_and] at h1
        have ht₂'mem : t₂' ∈ activeRules q₁ D₁ t₂'.label := by
          simp only [activeRules, Finset.mem_toList, Finset.mem_filter]
          exact ⟨ht₂'R, hc₂.1, trivial, hc₂.2⟩
        exact h1 t₂'.guard ⟨t₂', ht₂'mem, rfl⟩ h2
      · exact ⟨rfl, rfl⟩
      · cases hsrc
    · rcases ht₂ with (ht₂ | ⟨⟨q₂, D₂, s₂⟩, rfl⟩) | ⟨s₂, rfl⟩
      · simp only [Set.mem_iUnion, exists_prop] at ht₂
        obtain ⟨q₂, D₂, t₂', -, hmem⟩ := ht₂
        split_ifs at hmem with hc
        · rw [Set.mem_singleton_iff] at hmem
          rw [hmem] at hsrc
          cases hsrc
        · exact False.elim hmem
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
            refine ⟨goodRule c.state (definedRegs c.regs) t,
              hmem_good ht hsrc hsubD, rfl, hlab, ?_, hguard, hregs⟩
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
                simp only [activeRules, Finset.mem_toList, Finset.mem_filter] at ht
                exact ht.2.2.2
              exact (Finset.mem_filter.mp (hsub hi)).2
            · simp only [missRule, QFFormula.evalTotal, QFFormula.evalTotal_bigOr, List.mem_map,
                not_exists, not_and]
              rintro φ ⟨t, ht, rfl⟩ heval
              simp only [activeRules, Finset.mem_toList, Finset.mem_filter] at ht
              have htA : t ∈ A.rules := A.rules_finite.mem_toFinset.mp ht.1
              have hdef : ∀ i ∈ t.guard.usedRegs, (c.regs i).isSome := fun i hi =>
                (Finset.mem_filter.mp (ht.2.2.2 hi)).2
              exact hstep ⟨⟨t.dst, Config.update c.regs t.store p.2⟩,
                t, htA, ht.2.1, ht.2.2.1, rfl, ⟨hdef, heval⟩, rfl⟩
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
