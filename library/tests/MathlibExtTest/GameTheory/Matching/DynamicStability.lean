/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.DynamicStability

/-!
# Tests for dynamic stability

* One period and one agent on each side, with utilities `1` and discount factors `2`, outside the
  source's `[0, 1]`: by the general construction, the matching that pairs the two agents is
  dynamically stable and the one that leaves them single is not.
* With discount factors `1 / 2`, the wanted definition's family excludes the single matching too,
  and it is the general construction's family.
* Two periods with no arrivals: by the characterization for lengths at least `2`, the matching that
  leaves everyone single is dynamically stable.
* Two periods, one agent on each side arriving in period `1`. In period `1`, each agent's
  conjecture is the matching `late` that pairs them in period `2`, as the dynamically stable
  matching of the one-period continuation economy, formed with the family at length `1`, does.
  With utilities `1` and discount factors `1 / 2`, pairing them at once is dynamically stable and
  `late` is not, as the pair blocks it in period `1`. With utilities `1` and discount factors `2`,
  outside `[0, 1]`, waiting is worth more than matching at once, and `late` is dynamically stable.
-/

open MathlibExt.GameTheory.DynamicStabilityWanted

namespace MathlibExtTest.GameTheory.Matching.DynamicStability

/-- The general construction, with discount factors `δ` and utilities `1` on both sides. -/
abbrev general (δ : ℝ) :=
  MathlibExt.GameTheory.Matching.DynamicStability.dynamicStability (A := Unit) (B := Unit)
    (fun _ => δ) (fun _ => δ) (fun _ _ => 1) (fun _ _ => 1)

/-- The matching that leaves every agent single. -/
def single {A B : Type*} [DecidableEq A] [DecidableEq B] {T : ℕ} (E : DynEcon A B T) :
    DynMatching E where
  toFun _ := id
  period_ok _ := ⟨fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  irreversible _ _ _ _ h := (h rfl).elim

/-- One period, one agent on each side. -/
def oneOne : DynEcon Unit Unit 1 where
  Aarr _ := {()}
  Barr _ := {()}

/-- The swap of the two agents. -/
def swap : Unit ⊕ Unit → Unit ⊕ Unit
  | Sum.inl () => Sum.inr ()
  | Sum.inr () => Sum.inl ()

/-- The matching that pairs the two agents in period `1`. -/
def together : DynMatching oneOne where
  toFun _ := swap
  period_ok i := by
    fin_cases i
    unfold IsPeriodMatching
    decide
  irreversible _ _ _ _ _ := rfl

theorem isPairwiseDisjoint_oneOne : IsPairwiseDisjoint oneOne :=
  ⟨fun i j h => (h (Subsingleton.elim i j)).elim, fun i j h => (h (Subsingleton.elim i j)).elim⟩

/-- In a one-period economy, an agent's first matching date is `1`. -/
theorem matchTimeA_one {A B : Type*} [DecidableEq A] [DecidableEq B] (E : DynEcon A B 1)
    (m : DynMatching E) (a : A) : matchTimeA E m 1 a = 1 := by
  unfold matchTimeA
  dsimp only
  split_ifs with h
  · have := Finset.min'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_Icc] at this
    omega
  · rfl

/-- In a one-period economy, a side-`B` agent's first matching date is `1`. -/
theorem matchTimeB_one {A B : Type*} [DecidableEq A] [DecidableEq B] (E : DynEcon A B 1)
    (m : DynMatching E) (b : B) : matchTimeB E m 1 b = 1 := by
  unfold matchTimeB
  dsimp only
  split_ifs with h
  · have := Finset.min'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_Icc] at this
    omega
  · rfl

/-- With discount factors `2`, outside `[0, 1]`, the pair is dynamically stable. -/
theorem together_mem : together ∈ (general 2).1 1 oneOne := by
  rw [(general 2).2.1]
  have hU : payoffU oneOne together (fun _ => (2 : ℝ)) (fun _ _ => 1) 1 le_rfl le_rfl () = 1 := by
    simp [payoffU, matchTimeA_one, together, swap]
  have hV : payoffV oneOne together (fun _ => (2 : ℝ)) (fun _ _ => 1) 1 le_rfl le_rfl () = 1 := by
    simp [payoffV, matchTimeB_one, together, swap]
  refine ⟨fun a _ => ?_, fun b _ => ?_, ?_⟩
  · rw [hU]
    norm_num
  · rw [hV]
    norm_num
  · rintro ⟨⟨⟩, -, ⟨⟩, -, h, -⟩
    rw [hU] at h
    exact lt_irrefl _ h

/-- With discount factors `2`, leaving both agents single is not dynamically stable: they block. -/
theorem single_not_mem : single oneOne ∉ (general 2).1 1 oneOne := by
  rw [(general 2).2.1]
  rintro ⟨-, -, h⟩
  exact h ⟨(), by simp [oneOne], (), by simp [oneOne], by simp [payoffU, single],
    by simp [payoffV, single]⟩

/-- Discount factors `1 / 2` lie in `[0, 1]`. -/
theorem half_mem : ∀ _ : Unit, 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 :=
  fun _ => ⟨by norm_num, by norm_num⟩

/-- Through the wanted definition, leaving both agents single is not dynamically stable. -/
example : single oneOne ∉ (MathlibExt.GameTheory.DynamicStabilityWanted.dynamicStability
    (A := Unit) (B := Unit) (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ _ => 1) (fun _ _ => 1)
    half_mem half_mem).1 1 oneOne := by
  rw [(MathlibExt.GameTheory.DynamicStabilityWanted.dynamicStability _ _ _ _ half_mem
    half_mem).2.1 oneOne isPairwiseDisjoint_oneOne]
  rintro ⟨-, -, h⟩
  exact h ⟨(), by simp [oneOne], (), by simp [oneOne], by simp [payoffU, single],
    by simp [payoffV, single]⟩

/-- The wanted definition's family is the general construction's. -/
example {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (δA : A → ℝ) (δB : B → ℝ) (u v : A → B → ℝ) (hδA : ∀ a, 0 ≤ δA a ∧ δA a ≤ 1)
    (hδB : ∀ b, 0 ≤ δB b ∧ δB b ≤ 1) :
    (MathlibExt.GameTheory.DynamicStabilityWanted.dynamicStability δA δB u v hδA hδB).1 =
      (MathlibExt.GameTheory.Matching.DynamicStability.dynamicStability δA δB u v).1 :=
  rfl

/-- Two periods with no arrivals. -/
def emptyTwo : DynEcon Unit Unit 2 where
  Aarr _ := ∅
  Barr _ := ∅

theorem availA_emptyTwo (m : DynMatching emptyTwo) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ 2) :
    availA emptyTwo m t ht1 htT = ∅ := by
  unfold availA
  split_ifs <;> simp [emptyTwo, DynEcon.cumA]

theorem availB_emptyTwo (m : DynMatching emptyTwo) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ 2) :
    availB emptyTwo m t ht1 htT = ∅ := by
  unfold availB
  split_ifs <;> simp [emptyTwo, DynEcon.cumB]

/-- With no arrivals, the matching that leaves everyone single is dynamically stable, by the
characterization for lengths at least `2`, for every common discount factor `δ`. -/
theorem single_mem_emptyTwo (δ : ℝ) : single emptyTwo ∈ (general δ).1 2 emptyTwo := by
  rw [(general δ).2.2 2 le_rfl]
  intro t ht1 htT
  refine ⟨fun a ha => ?_, fun b hb => ?_, ?_⟩
  · simp [availA_emptyTwo] at ha
  · simp [availB_emptyTwo] at hb
  · rintro ⟨a, ha, -⟩
    simp [availA_emptyTwo] at ha

/-- Two periods, one agent on each side arriving in period `1`. -/
def oneOneTwo : DynEcon Unit Unit 2 where
  Aarr i := if i.val = 0 then {()} else ∅
  Barr i := if i.val = 0 then {()} else ∅

/-- The matching that leaves the two agents single in period `1` and pairs them in period `2`. -/
def late : DynMatching oneOneTwo where
  toFun i := if i.val = 0 then id else swap
  period_ok i := by
    fin_cases i <;> (unfold IsPeriodMatching; decide)
  irreversible := by decide

/-- Under `late`, each agent's first matching date from period `1` on is `2`. -/
theorem matchTimeA_late : matchTimeA oneOneTwo late 1 () = 2 := by decide

theorem matchTimeB_late : matchTimeB oneOneTwo late 1 () = 2 := by decide

/-- Under `late`, each agent's payoff in period `1` is its discount factor. -/
theorem payoffU_late (δ : ℝ) :
    payoffU oneOneTwo late (fun _ => δ) (fun _ _ => 1) 1 le_rfl (by norm_num) () = δ := by
  unfold payoffU
  dsimp only
  rw [matchTimeA_late]
  simp [late, swap]

theorem payoffV_late (δ : ℝ) :
    payoffV oneOneTwo late (fun _ => δ) (fun _ _ => 1) 1 le_rfl (by norm_num) () = δ := by
  unfold payoffV
  dsimp only
  rw [matchTimeB_late]
  simp [late, swap]

/-- With discount factors `2`, outside `[0, 1]`, the pair does not block `late` in period `1`. -/
theorem dynCondD3_late_two :
    DynCondD3 oneOneTwo late (fun _ => 2) (fun _ => 2) (fun _ _ => 1) (fun _ _ => 1) 1 le_rfl
      (by norm_num) := by
  rintro ⟨⟨⟩, -, ⟨⟩, -, h, -⟩
  rw [payoffU_late] at h
  norm_num at h

/-- With discount factors `1 / 2`, the pair blocks `late` in period `1`, so it is not dynamically
stable. -/
theorem late_not_mem_half : late ∉ (general (1 / 2)).1 2 oneOneTwo := by
  rw [(general (1 / 2)).2.2 2 le_rfl]
  intro h
  obtain ⟨-, -, h3⟩ := h 1 le_rfl (by norm_num)
  apply h3
  refine ⟨(), by simp [availA, oneOneTwo], (), by simp [availB, oneOneTwo], ?_, ?_⟩
  · change (1 : ℝ) > payoffU oneOneTwo late (fun _ => 1 / 2) (fun _ _ => 1) 1 le_rfl
      (by norm_num) ()
    rw [payoffU_late]
    norm_num
  · change (1 : ℝ) > payoffV oneOneTwo late (fun _ => 1 / 2) (fun _ _ => 1) 1 le_rfl
      (by norm_num) ()
    rw [payoffV_late]
    norm_num

/-- The matching that pairs the two agents in both periods. -/
def early : DynMatching oneOneTwo where
  toFun _ := swap
  period_ok i := by
    fin_cases i <;> (unfold IsPeriodMatching; decide)
  irreversible _ _ _ _ _ := rfl

/-- The economy that continues `late` after period `1`: the two agents, still single. -/
abbrev lateCont : DynEcon Unit Unit 1 := contEcon oneOneTwo late 1 le_rfl (by norm_num)

/-- In the continuation economy, the matching that pairs the two agents. -/
def pairCont : DynMatching lateCont where
  toFun _ := swap
  period_ok i := by
    fin_cases i
    unfold IsPeriodMatching
    decide
  irreversible _ _ _ _ _ := rfl

/-- Pairing the two agents is dynamically stable in the one-period continuation economy. -/
theorem pairCont_mem (δ : ℝ) : pairCont ∈ (general δ).1 1 lateCont := by
  rw [(general δ).2.1]
  have hU : payoffU lateCont pairCont (fun _ => δ) (fun _ _ => 1) 1 le_rfl le_rfl () = 1 := by
    unfold payoffU
    dsimp only
    rw [matchTimeA_one]
    simp [pairCont, swap]
  have hV : payoffV lateCont pairCont (fun _ => δ) (fun _ _ => 1) 1 le_rfl le_rfl () = 1 := by
    unfold payoffV
    dsimp only
    rw [matchTimeB_one]
    simp [pairCont, swap]
  refine ⟨fun a _ => ?_, fun b _ => ?_, ?_⟩
  · obtain ⟨⟩ := a
    rw [hU]
    norm_num
  · obtain ⟨⟩ := b
    rw [hV]
    norm_num
  · rintro ⟨⟨⟩, -, ⟨⟩, -, h, -⟩
    rw [hU] at h
    exact lt_irrefl _ h

/-- In period `1`, `late` is a conjecture for either agent at any matching: it leaves both single in
period `1`, and its period `2` pairs them, as the dynamically stable matching of the continuation
economy, formed with the family at length `1`, does. -/
theorem late_mem_conjectures (δ : ℝ) (m : DynMatching oneOneTwo) (k : Unit ⊕ Unit) :
    late ∈ Conjectures (general δ).1 oneOneTwo m (fun _ => δ) (fun _ => δ) (fun _ _ => 1)
      (fun _ _ => 1) 1 le_rfl (by norm_num) k := by
  refine ⟨fun i hi => absurd hi (by omega), by simp [late], Or.inr ⟨pairCont, pairCont_mem δ, ?_⟩,
    ⟨fun a ha => ?_, fun b hb => ?_, ?_⟩⟩
  · intro j k2 _
    simp [late, pairCont]
  · simp [matchedA, late] at ha
  · simp [matchedB, late] at hb
  · rintro ⟨a, ha, -⟩
    simp [matchedA, late] at ha

theorem matchTimeA_early : matchTimeA oneOneTwo early 1 () = 1 := by decide

theorem matchTimeB_early : matchTimeB oneOneTwo early 1 () = 1 := by decide

/-- Under `early`, each agent's payoff in period `1` is `1`. -/
theorem payoffU_early (δ : ℝ) :
    payoffU oneOneTwo early (fun _ => δ) (fun _ _ => 1) 1 le_rfl (by norm_num) () = 1 := by
  unfold payoffU
  dsimp only
  rw [matchTimeA_early]
  simp [early, swap]

theorem payoffV_early (δ : ℝ) :
    payoffV oneOneTwo early (fun _ => δ) (fun _ _ => 1) 1 le_rfl (by norm_num) () = 1 := by
  unfold payoffV
  dsimp only
  rw [matchTimeB_early]
  simp [early, swap]

theorem availA_early_two : availA oneOneTwo early 2 (by norm_num) le_rfl = ∅ := by decide

theorem availB_early_two : availB oneOneTwo early 2 (by norm_num) le_rfl = ∅ := by decide

/-- With discount factors `1 / 2`, pairing the two agents at once is dynamically stable: in period
`1`, each agent's conjecture `late` is worth only `1 / 2` to it. -/
theorem early_mem_half : early ∈ (general (1 / 2)).1 2 oneOneTwo := by
  rw [(general (1 / 2)).2.2 2 le_rfl]
  intro t ht1 htT
  obtain rfl | rfl : t = 1 ∨ t = 2 := by omega
  · refine ⟨fun a _ => ⟨late, late_mem_conjectures _ _ _, ?_⟩,
      fun b _ => ⟨late, late_mem_conjectures _ _ _, ?_⟩, ?_⟩
    · obtain ⟨⟩ := a
      rw [payoffU_early, payoffU_late]
      norm_num
    · obtain ⟨⟩ := b
      rw [payoffV_early, payoffV_late]
      norm_num
    · rintro ⟨⟨⟩, -, ⟨⟩, -, h, -⟩
      rw [payoffU_early] at h
      exact lt_irrefl _ h
  · refine ⟨fun a ha => ?_, fun b hb => ?_, ?_⟩
    · simp [availA_early_two] at ha
    · simp [availB_early_two] at hb
    · rintro ⟨a, ha, -⟩
      simp [availA_early_two] at ha

theorem matchTimeA_late_two : matchTimeA oneOneTwo late 2 () = 2 := by decide

theorem matchTimeB_late_two : matchTimeB oneOneTwo late 2 () = 2 := by decide

/-- Under `late`, each agent's payoff in period `2` is `1`. -/
theorem payoffU_late_two (δ : ℝ) :
    payoffU oneOneTwo late (fun _ => δ) (fun _ _ => 1) 2 (by norm_num) le_rfl () = 1 := by
  unfold payoffU
  dsimp only
  rw [matchTimeA_late_two]
  simp [late, swap]

theorem payoffV_late_two (δ : ℝ) :
    payoffV oneOneTwo late (fun _ => δ) (fun _ _ => 1) 2 (by norm_num) le_rfl () = 1 := by
  unfold payoffV
  dsimp only
  rw [matchTimeB_late_two]
  simp [late, swap]

/-- Leaving everyone single, in period `2`, is a conjecture for either agent at `late`. -/
theorem single_mem_conjectures_two (δ : ℝ) (k : Unit ⊕ Unit) :
    single oneOneTwo ∈ Conjectures (general δ).1 oneOneTwo late (fun _ => δ) (fun _ => δ)
      (fun _ _ => 1) (fun _ _ => 1) 2 (by norm_num) le_rfl k := by
  refine ⟨fun i hi => ?_, rfl, Or.inl rfl, ⟨fun a ha => ?_, fun b hb => ?_, ?_⟩⟩
  · obtain rfl : i = 0 := Fin.ext (by omega)
    simp [single, late]
  · simp [matchedA, single] at ha
  · simp [matchedB, single] at hb
  · rintro ⟨a, ha, -⟩
    simp [matchedA, single] at ha

/-- With discount factors `2`, outside `[0, 1]`, pairing the two agents in period `2` is
dynamically stable: in period `1` waiting is worth more than matching at once, and the conjecture
`late` is formed with the family at length `1`. -/
theorem late_mem_two : late ∈ (general 2).1 2 oneOneTwo := by
  rw [(general 2).2.2 2 le_rfl]
  intro t ht1 htT
  obtain rfl | rfl : t = 1 ∨ t = 2 := by omega
  · exact ⟨fun _ _ => ⟨late, late_mem_conjectures _ _ _, le_rfl⟩,
      fun _ _ => ⟨late, late_mem_conjectures _ _ _, le_rfl⟩, dynCondD3_late_two⟩
  · refine ⟨fun a _ => ⟨single oneOneTwo, single_mem_conjectures_two _ _, ?_⟩,
      fun b _ => ⟨single oneOneTwo, single_mem_conjectures_two _ _, ?_⟩, ?_⟩
    · obtain ⟨⟩ := a
      rw [payoffU_late_two]
      simp [payoffU, single]
    · obtain ⟨⟩ := b
      rw [payoffV_late_two]
      simp [payoffV, single]
    · rintro ⟨⟨⟩, -, ⟨⟩, -, h, -⟩
      rw [payoffU_late_two] at h
      exact lt_irrefl _ h

end MathlibExtTest.GameTheory.Matching.DynamicStability
