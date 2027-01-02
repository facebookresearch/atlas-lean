/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.CounterMachineTerminal
public import CSLibExt.Foundations.Semantics.LTS.OmegaRun
public import CSLibExt.Foundations.Semantics.LTS.WSTS

/-!
# Lossy counter machines

For a finite set of locations, finitely many natural-number counters and a finite rule set,
`reliable` and `lossy` label each step by its counter operation. The latter allows counters to
decrease independently before and after the operation. Its unlabelled steps form a
well-structured transition system (`toWSTS`). Runs use `LTS.FiniteRun` and `LTS.OmegaRun`
without a prescribed initial configuration.

Source: ATLAS roadmap, *Lossy counter machines*, “Counter machines” and “Lossy semantics”,
citing P. Schnoebelen, *Lossy Counter Machines Decidability Cheat Sheet*, RP 2010,
§§2.1–2.3 (not read; unverified).
-/

@[expose] public section

namespace Cslib

/-- For a finite set `Q` of locations and `n` counters indexed by `Fin n`, a machine specifies
a finite set of rules. Each rule consists of a source location, an increment, decrement or
zero test on one counter, and a target location. There are no designated initial or terminal
locations. With no counters, there are no operations and hence no rules.

Source: ATLAS roadmap, *Lossy counter machines*, “Counter machines”. -/
structure LossyCounterMachine (Q : Type*) [finiteQ : Finite Q] (n : ℕ) where
  /-- The finite rule set on the finite locations `Q` and the `n` counters. -/
  rules : Finset (Q × CounterMachine.Op n × Q)

namespace LossyCounterMachine

/-- A location in `Q` and `n` natural-number counter values. This type synonym separates the
loss order from any product order inherited from `Q`.

Source: ATLAS roadmap, *Lossy counter machines*, “Counter machines” and “Lossy semantics”. -/
def Config (Q : Type*) (n : ℕ) := CounterMachine.Configuration Q n

variable {Q : Type*} {n : ℕ}

/-- Configurations compare by equality of locations and pointwise inequality of all `n`
counter values, regardless of any order on the location type `Q`.

Source: ATLAS roadmap, *Lossy counter machines*, “Lossy semantics”. -/
instance instPartialOrderConfig : PartialOrder (Config Q n) where
  le s t := s.1 = t.1 ∧ s.2 ≤ t.2
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Prod.ext h.1 (le_antisymm h.2 k.2)

variable [finiteQ : Finite Q]

/-- With finitely many locations and `n` natural-number counters, the loss order on
configurations is a well-quasi-order: every infinite sequence has an earlier configuration
below a later one. This uses finiteness for equality of locations and Dickson's lemma for
the counter vectors.

Source: ATLAS roadmap, *Lossy counter machines*, “Lossy semantics”. -/
instance instWellQuasiOrderedLEConfig : WellQuasiOrderedLE (Config Q n) where
  wqo := (Finite.wellQuasiOrdered (@Eq Q)).prod (wellQuasiOrdered_le (α := Fin n → ℕ))

variable (M : LossyCounterMachine Q n)

/-- A reliable step of a machine with finite control and `n` counters follows a rule from the
old to the new location. An increment adds one; a decrement requires a positive value and
subtracts one. Both leave other counters alone. A zero test requires the tested counter to be
zero and preserves all counters.

Source: ATLAS roadmap, *Lossy counter machines*, “Counter machines”. -/
def reliable : LTS (Config Q n) (CounterMachine.Op n) where
  Tr s op t := (s.1, op, t.1) ∈ M.rules ∧ match op with
    | .inc i => t.2 = Function.update s.2 i (s.2 i + 1)
    | .dec i => 0 < s.2 i ∧ t.2 = Function.update s.2 i (s.2 i - 1)
    | .test i => s.2 i = 0 ∧ t.2 = s.2

/-- A lossy step of a machine with finite control and `n` counters performs one reliable step
with the given operation, allowing arbitrary counter decreases before and after it. Neither
loss changes the location.

Source: ATLAS roadmap, *Lossy counter machines*, “Lossy semantics”. -/
def lossy : LTS (Config Q n) (CounterMachine.Op n) where
  Tr s op t := ∃ a b, a ≤ s ∧ M.reliable.Tr a op b ∧ t ≤ b

variable {s t s' t' : Config Q n}

/-- For a machine with finite control and `n` counters, an unlabelled lossy step from `s` to
`t` exists exactly when a reliable step goes from some `a ≤ s` to some `b ≥ t`.

Source: ATLAS roadmap, *Lossy counter machines*, “Lossy semantics”. -/
theorem lossy_iff : M.lossy.UnlabelledTr s t ↔
    ∃ a b, a ≤ s ∧ M.reliable.UnlabelledTr a b ∧ t ≤ b := by
  constructor
  · rintro ⟨op, a, b, ha, h, hb⟩
    exact ⟨a, b, ha, ⟨op, h⟩, hb⟩
  · rintro ⟨a, b, ha, ⟨op, h⟩, hb⟩
    exact ⟨op, a, b, ha, h, hb⟩

/-- For a machine with finite control and `n` counters, a reliable step from `s` to `t` is
also a lossy step between those configurations.

Source: ATLAS roadmap, *Lossy counter machines*, “Lossy semantics”. -/
theorem lossy_of_reliable (h : M.reliable.UnlabelledTr s t) : M.lossy.UnlabelledTr s t :=
  M.lossy_iff.mpr ⟨s, t, le_rfl, h, le_rfl⟩

/-- For a machine with finite control and `n` counters, if `s` steps to `t` with losses,
`s ≤ s'` and `t' ≤ t`, then `s'` steps to `t'` with losses.

Source: ATLAS roadmap, *Lossy counter machines*, “Lossy semantics”. -/
theorem lossy_mono (h : M.lossy.UnlabelledTr s t) (hs : s ≤ s') (ht : t' ≤ t) :
    M.lossy.UnlabelledTr s' t' := by
  obtain ⟨a, b, ha, hab, hb⟩ := M.lossy_iff.mp h
  exact M.lossy_iff.mpr ⟨a, b, ha.trans hs, hab, ht.trans hb⟩

/-- For a machine with finite control and `n` counters, every finite reliable run of length
`k` is a lossy run of the same length with the same configurations.

Source: derived here. -/
theorem lossy_finiteRun_of_reliable {σ : ℕ → Config Q n} {k : ℕ} (h : M.reliable.FiniteRun σ k) :
    M.lossy.FiniteRun σ k :=
  fun i hi => M.lossy_of_reliable (h i hi)

/-- For a machine with finite control and `n` counters, every infinite reliable run is a lossy
run with the same configurations.

Source: derived here. -/
theorem lossy_omegaRun_of_reliable {σ : ℕ → Config Q n} (h : M.reliable.OmegaRun σ) :
    M.lossy.OmegaRun σ :=
  fun i => M.lossy_of_reliable (h i)

/-- For a machine with finite control and `n` counters, the lossy steps are strongly
compatible: if `s ≤ s'` and `s` steps to `t`, then `s'` can step to a configuration above or
equal to `t`.

Source: derived here from monotonicity. -/
theorem stronglyCompatible : WSTS.StronglyCompatible M.lossy.UnlabelledTr :=
  fun {_ _ t} hs h => ⟨t, M.lossy_mono h hs le_rfl, le_rfl⟩

/-- **Lossy counter machines.** For a finite set `Q` of locations, `n` natural-number counters
and a finite set of rules of `M`, the lossy semantics gives a well-structured transition
system. The order requires equal locations and compares counters pointwise. Each step allows
losses before and after a rule of `M`: increment one counter, decrement a positive counter,
or test a counter for zero. The rule moves between its specified locations and leaves all
other counters unchanged. The order is a well-quasi-order and the steps are upward compatible.

Source: ATLAS roadmap, *Lossy counter machines*, “Counter machines” and “Lossy semantics”,
citing P. Schnoebelen, *Lossy Counter Machines Decidability Cheat Sheet*, RP 2010,
§§2.1–2.3 (not read; unverified). -/
def toWSTS : WSTS (Config Q n) where
  step := M.lossy.UnlabelledTr
  wqo := wellQuasiOrdered_le
  compat := WSTS.StronglyCompatible.compat M.stronglyCompatible

end LossyCounterMachine

end Cslib
