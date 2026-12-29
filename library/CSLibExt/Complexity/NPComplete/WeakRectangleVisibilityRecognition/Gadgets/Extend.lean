/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Gadgets
import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Guarded.Certificate
import Mathlib.Tactic.FinCases

/-!
# Admissible colourings from satisfying assignments

A satisfying assignment of a 3-CNF formula gives an admissible colouring of its gadget graph
(`admissible_of_cnfSat`).

Every unguarded vertex has a main pair of guarded neighbours, which get its main colour; its other
edges get the other colour. The assignment decides which of its two neighbours on the variable
cycle a switch pairs with its port, and a true literal in every clause leaves room for the colours
around the ring of that clause. A guarded vertex outside the pins is an end of at most one main
pair of each colour (`centre_unique`). So the vertices of one colour lie on paths that run through
one pin, or through two pins and the main pair between them, and their places on these paths give
the spine ranks of a caterpillar forest.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

open Cslib.Logic.LegacyPL Internal.Gadget
open MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo

section Colouring

variable {m : ℕ} (lit : Occ m → ℕ × Bool) (σ : ℕ → Bool) (p₀ : Fin m → Fin 3)

/-- A switch and its predecessor on a variable cycle belong to the same variable. -/
private theorem prevSwitch_var (j : Switch m) :
    (lit (prevSwitch lit j).1).1 = (lit j.1).1 := by
  unfold prevSwitch
  split
  · change (lit ((occurrences lit (lit j.1).1).formPerm.symm j.1)).1 = (lit j.1).1
    by_cases h : (occurrences lit (lit j.1).1).formPerm.symm j.1 ∈ occurrences lit (lit j.1).1
    · exact eq_of_beq (List.mem_filter.mp h).2
    · have h₁ := List.formPerm_apply_of_notMem h
      rw [Equiv.apply_symm_apply] at h₁
      rw [← h₁]
  · rfl

/-- The predecessor on a variable cycle determines the switch. -/
private theorem prevSwitch_injective : Function.Injective (prevSwitch lit) := by
  intro j j' h
  have hv : (lit j.1).1 = (lit j'.1).1 := by
    rw [← prevSwitch_var lit j, h, prevSwitch_var]
  have hi : j.2 = j'.2 := by
    apply (by decide : ∀ i i' : Fin 3, i - 1 = i' - 1 → i = i')
    simpa only [prevSwitch_snd] using congrArg Prod.snd h
  apply Prod.ext _ hi
  unfold prevSwitch at h
  rw [hv, hi] at h
  split at h
  · exact (Equiv.injective _) (congrArg Prod.fst h)
  · exact (Prod.mk.inj h).1

/-- The guarded switch in the main pair of a switch: the preceding one if the variable is true,
and the one of the same index if it is false. -/
private def mate (j : Switch m) : Switch m :=
  if σ (lit j.1).1 then prevSwitch lit j else j

/-- A switch and its mate belong to the same variable. -/
private theorem mate_var (j : Switch m) : (lit (mate lit σ j).1).1 = (lit j.1).1 := by
  unfold mate
  split
  · exact prevSwitch_var lit j
  · rfl

/-- Distinct switches have distinct mates. -/
private theorem mate_injective : Function.Injective (mate lit σ) := by
  intro j j' h
  have hv : (lit j.1).1 = (lit j'.1).1 := by
    rw [← mate_var lit σ j, h, mate_var]
  unfold mate at h
  rw [hv] at h
  by_cases hs : σ (lit j'.1).1 = true
  · rw [ite_eq_left hs, ite_eq_left hs] at h
    exact prevSwitch_injective lit h
  · rwa [ite_eq_right hs, ite_eq_right hs] at h

/-- The position of the switch whose port starts the clause link of an occurrence. -/
private def start (o : Occ m) : Fin 3 := if (lit o).2 then 0 else 1

/-- The main colour of the switch that starts the clause link of an occurrence. Around the ring of
a clause it alternates, except at the position `p₀` of a true literal. -/
private def turn (o : Occ m) : Bool := decide (o.2 ≠ p₀ o.1 + 1)

/-- The main colour of a switch. -/
private def switchColour (j : Switch m) : Bool :=
  if (mate lit σ j).2 = 0 then
    !turn p₀ ((mate lit σ j).1.1, (mate lit σ j).1.2 - 1)
  else if j.2 = start lit j.1 then turn p₀ j.1 else true

/-- The unguarded vertices outside the pins. -/
private abbrev Centre (m : ℕ) := Switch m ⊕ Connector m

open Classical in
/-- The main colour of an unguarded vertex outside the pins. -/
private noncomputable def centreColour : Centre m → Bool
  | .inl j => switchColour lit σ p₀ j
  | .inr (.inl (o, i)) => if i = 0 then !turn p₀ o else turn p₀ o
  | .inr (.inr (o, i)) =>
    !decide (∃ j, mate lit σ j = (o, i.succ) ∧ switchColour lit σ p₀ j = true)

/-- The two ends of the main pair of an unguarded vertex outside the pins. -/
private def centreEnd : Centre m → Bool → A m
  | .inl j, false => .inl (.inl (mate lit σ j))
  | .inl j, true => switchPort lit j
  | .inr (.inl (o, i)), false => .inl (.inr (o, i))
  | .inr (.inl (o, i)), true =>
    if i = 0 then .inl (.inr (o, 1)) else .inl (.inl ((o.1, o.2 + 1), 0))
  | .inr (.inr (o, i)), false => .inl (.inl (o, i.succ))
  | .inr (.inr (o, i)), true => .inr (.inr (.inl (o, i)))

variable {lit σ p₀}

/-- The colour of a false literal is opposite to that of the literal before it in the ring. -/
private theorem turn_of_false (hsat : ∀ c, σ (lit (c, p₀ c)).1 = (lit (c, p₀ c)).2) {o : Occ m}
    (ho : σ (lit o).1 ≠ (lit o).2) : turn p₀ o = !turn p₀ (o.1, o.2 - 1) := by
  have key : ∀ p q : Fin 3, p ≠ q → decide (p ≠ q + 1) = !decide (p - 1 ≠ q + 1) := by decide
  exact key o.2 (p₀ o.1) fun h => ho (by
    have h₁ := hsat o.1
    rwa [← h] at h₁)

/-- The switch that starts a clause link has the colour prescribed for the ring. -/
private theorem switchColour_start (hsat : ∀ c, σ (lit (c, p₀ c)).1 = (lit (c, p₀ c)).2)
    (o : Occ m) : switchColour lit σ p₀ (o, start lit o) = turn p₀ o := by
  unfold switchColour
  by_cases h : (mate lit σ (o, start lit o)).2 = 0
  · -- The mate is the first switch of the occurrence, and the literal is false.
    have h₁ : mate lit σ (o, start lit o) = (o, 0) ∧ σ (lit o).1 ≠ (lit o).2 := by
      unfold mate start prevSwitch at h ⊢
      cases hb : (lit o).2 <;> cases hs : σ (lit o).1 <;> simp_all
    rw [ite_eq_left h, h₁.1]
    exact (turn_of_false hsat h₁.2).symm
  · rw [ite_eq_right h, ite_eq_left rfl]

/-- A port at a clause link belongs to the switch that starts the link. -/
private theorem eq_start_of_port {j : Switch m} {x : PairIdx m}
    (h : switchPort lit j = .inl (.inr x)) : x = (j.1, 0) ∧ j = (j.1, start lit j.1) := by
  unfold switchPort at h
  by_cases hj : j.2 = if (lit j.1).2 then 0 else 1
  · rw [ite_eq_left hj] at h
    exact ⟨(Sum.inr.inj (Sum.inl.inj h)).symm, Prod.ext rfl hj⟩
  · rw [ite_eq_right hj] at h
    cases h

/-- A port is not the sink of a guarded switch. -/
private theorem switchPort_ne_sink (j : Switch m) (x : PairIdx m) :
    switchPort lit j ≠ .inr (.inr (.inl x)) := by
  unfold switchPort
  split_ifs <;> simp

/-- A switch and a connector of a clause link with a common end have opposite colours. -/
private theorem switch_link (hsat : ∀ c, σ (lit (c, p₀ c)).1 = (lit (c, p₀ c)).2)
    {j : Switch m} {o : Occ m} {i : Fin 2} {s s' : Bool}
    (h : centreEnd lit σ (.inl j) s = centreEnd lit σ (.inr (.inl (o, i))) s') :
    centreColour lit σ p₀ (.inl j) ≠ centreColour lit σ p₀ (.inr (.inl (o, i))) := by
  have key : ∀ p : Fin 3, p + 1 - 1 = p := by decide
  cases s <;> cases s' <;> fin_cases i
  · simp [centreEnd] at h
  · simp [centreEnd] at h
  · simp [centreEnd] at h
  · have h₁ : mate lit σ j = ((o.1, o.2 + 1), 0) := by simpa [centreEnd] using h
    simp [centreColour, switchColour, h₁, key]
  · obtain ⟨h₁, h₂⟩ := eq_start_of_port (h : switchPort lit j = .inl (.inr (o, 0)))
    have h₃ : j.1 = o := (congrArg Prod.fst h₁).symm
    have h₄ : switchColour lit σ p₀ j = turn p₀ o := by
      rw [h₂, h₃]
      exact switchColour_start hsat o
    simp [centreColour, h₄]
  · obtain ⟨h₁, -⟩ := eq_start_of_port (h : switchPort lit j = .inl (.inr (o, 1)))
    simp at h₁
  · obtain ⟨h₁, -⟩ := eq_start_of_port (h : switchPort lit j = .inl (.inr (o, 1)))
    simp at h₁
  · exact absurd h (switchPort_ne_switch j ((o.1, o.2 + 1), 0))

/-- A switch and a connector to a sink with a common end have opposite colours. -/
private theorem switch_sink {j : Switch m} {o : Occ m} {i : Fin 2} {s s' : Bool}
    (h : centreEnd lit σ (.inl j) s = centreEnd lit σ (.inr (.inr (o, i))) s') :
    centreColour lit σ p₀ (.inl j) ≠ centreColour lit σ p₀ (.inr (.inr (o, i))) := by
  cases s <;> cases s'
  · have h₁ : mate lit σ j = (o, i.succ) := by simpa [centreEnd] using h
    have h₂ : (∃ j', mate lit σ j' = (o, i.succ) ∧ switchColour lit σ p₀ j' = true) ↔
        switchColour lit σ p₀ j = true :=
      ⟨fun ⟨j', h₃, h₄⟩ => mate_injective lit σ (h₃.trans h₁.symm) ▸ h₄, fun h₃ => ⟨j, h₁, h₃⟩⟩
    simp only [centreColour, h₂]
    cases switchColour lit σ p₀ j <;> simp
  · simp [centreEnd] at h
  · exact absurd h (switchPort_ne_switch j (o, i.succ))
  · exact absurd h (switchPort_ne_sink j (o, i))

/-- The two kinds of connectors have no common end. -/
private theorem link_sink {o o' : Occ m} {i i' : Fin 2} {s s' : Bool} :
    centreEnd lit σ (.inr (.inl (o, i))) s ≠ centreEnd lit σ (.inr (.inr (o', i'))) s' := by
  cases s <;> cases s' <;> fin_cases i <;> simp [centreEnd, Fin.succ_ne_zero, eq_comm]

/-- The two connectors of a clause link have opposite colours if the first end of one is the second
end of the other. -/
private theorem link_link {o o' : Occ m} {i i' : Fin 2}
    (h : centreEnd lit σ (.inr (.inl (o, i))) false = centreEnd lit σ (.inr (.inl (o', i'))) true) :
    centreColour lit σ p₀ (.inr (.inl (o, i))) ≠ centreColour lit σ p₀ (.inr (.inl (o', i'))) := by
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases two i' with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj
      (Sum.inr.inj (Sum.inl.inj h) : ((o, i) : PairIdx m) = (o', 1))
    simp [centreColour]
  · exact absurd h (by simp [centreEnd])

/-- **A guarded vertex is an end of at most one main pair of each colour.** -/
private theorem centre_unique (hsat : ∀ c, σ (lit (c, p₀ c)).1 = (lit (c, p₀ c)).2)
    {e e' : Centre m} {s s' : Bool} (h : centreEnd lit σ e s = centreEnd lit σ e' s')
    (hc : centreColour lit σ p₀ e = centreColour lit σ p₀ e') : e = e' ∧ s = s' := by
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have key : ∀ p q : Fin 3, p + 1 = q + 1 → p = q := by decide
  rcases e with j | ⟨o, i⟩ | ⟨o, i⟩ <;> rcases e' with j' | ⟨o', i'⟩ | ⟨o', i'⟩
  · cases s <;> cases s'
    · have h₁ : mate lit σ j = mate lit σ j' := by simpa [centreEnd] using h
      exact ⟨congrArg _ (mate_injective lit σ h₁), rfl⟩
    · exact absurd h.symm (switchPort_ne_switch j' _)
    · exact absurd h (switchPort_ne_switch j _)
    · exact ⟨congrArg _ (switchPort_injective h), rfl⟩
  · exact absurd hc (switch_link hsat h)
  · exact absurd hc (switch_sink h)
  · exact absurd hc.symm (switch_link hsat h.symm)
  · cases s <;> cases s'
    · have h₁ : (o, i) = (o', i') := Sum.inr.inj (Sum.inl.inj h)
      exact ⟨congrArg (fun x => Sum.inr (Sum.inl x)) h₁, rfl⟩
    · exact absurd hc (link_link h)
    · exact absurd hc.symm (link_link h.symm)
    · have h₁ : (o, i) = (o', i') := by
        rcases two i with rfl | rfl <;> rcases two i' with rfl | rfl
        · have h₂ : (o, (1 : Fin 2)) = (o', 1) := Sum.inr.inj (Sum.inl.inj h)
          rw [(Prod.mk.inj h₂).1]
        · exact absurd h (by simp [centreEnd])
        · exact absurd h (by simp [centreEnd])
        · have h₂ : ((o.1, o.2 + 1), (0 : Fin 3)) = ((o'.1, o'.2 + 1), 0) :=
            Sum.inl.inj (Sum.inl.inj h)
          obtain ⟨h₃, h₄⟩ := Prod.mk.inj (Prod.mk.inj h₂).1
          rw [Prod.ext h₃ (key _ _ h₄)]
      exact ⟨congrArg (fun x => Sum.inr (Sum.inl x)) h₁, rfl⟩
  · exact absurd h link_sink
  · exact absurd hc.symm (switch_sink h.symm)
  · exact absurd h.symm link_sink
  · cases s <;> cases s'
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))
      exact ⟨congrArg (fun x => Sum.inr (Sum.inr x)) (Prod.ext h₁ (Fin.succ_injective _ h₂)), rfl⟩
    · exact absurd h (by simp [centreEnd])
    · exact absurd h (by simp [centreEnd])
    · exact ⟨congrArg (fun x => Sum.inr (Sum.inr x)) (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))),
        rfl⟩

end Colouring

section Places

variable {m : ℕ}

/-- The terminal of the pin that contains a guarded vertex, or the vertex itself outside the
pins. -/
private def root : A m → A m
  | .inl a => .inl a
  | .inr (.inl x) => .inr (.inl x)
  | .inr (.inr (.inl x)) => .inr (.inr (.inl x))
  | .inr (.inr (.inr (.inl (a, _)))) => .inl a
  | .inr (.inr (.inr (.inr (z, _)))) => .inr (.inr (.inr (.inr (z, 0))))

/-- The index of a guarded vertex in its pin. -/
private def slot : A m → Fin 24
  | .inr (.inr (.inr (.inl (_, i)))) => i.succ
  | .inr (.inr (.inr (.inr (_, i)))) => i
  | _ => 0

/-- The terminal and the index in the pin determine a guarded vertex. -/
private theorem eq_of_root_slot {a a' : A m} (h : root a = root a') (h' : slot a = slot a') :
    a = a' := by
  rcases a with a | a | a | ⟨a, i⟩ | ⟨a, i⟩ <;> rcases a' with b | b | b | ⟨b, j⟩ | ⟨b, j⟩ <;>
    simp only [root, slot, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq, and_true,
      Fin.succ_inj] at h h' ⊢
  · exact h
  · exact absurd h'.symm (Fin.succ_ne_zero j)
  · exact h
  · exact h
  · exact absurd h' (Fin.succ_ne_zero i)
  · exact ⟨h, h'⟩
  · exact ⟨h, h'⟩

/-- All vertices of a pin have the same root. -/
private theorem root_pin (p : Pin m) (i : Fin 24) :
    root (pinVertex p i) = root (pinVertex p 0) := by
  cases p with
  | inl a => cases i using Fin.cases <;> rfl
  | inr z => rfl

/-- The index of a vertex of a pin. -/
private theorem slot_pin (p : Pin m) (i : Fin 24) : slot (pinVertex p i) = i := by
  cases p with
  | inl a => cases i using Fin.cases <;> rfl
  | inr z => rfl

/-- The place of a guarded vertex on the path of a colour through its pin. -/
private def along (c : Bool) (i : Fin 24) : ℕ :=
  if c then i.val else if i = 23 then 23 else 4 * i.val % 23

private theorem along_le : ∀ c i, along c i ≤ 23 := by decide

private theorem along_zero : ∀ c, along c 0 = 0 := by decide

private theorem along_injective : ∀ c i j, along c i = along c j → i = j := by decide

private theorem along_main :
    ∀ i : Fin 23, along true (pinEnd (i + 1)) = along true i.castSucc + 1 := by decide

private theorem along_other :
    ∀ i : Fin 23, along false (pinEnd (i + 10)) = along false (i + 4).castSucc + 1 := by decide

variable (lit : Occ m → ℕ × Bool) (σ : ℕ → Bool) (p₀ : Fin m → Fin 3)

open Classical in
/-- The main pair of colour `c` with the end `x`, if there is one, and the end that `x` is. -/
private noncomputable def owner (c : Bool) (x : A m) : Option (Centre m × Bool) :=
  if h : ∃ e : Centre m × Bool, centreEnd lit σ e.1 e.2 = x ∧ centreColour lit σ p₀ e.1 = c then
    some h.choose
  else none

/-- The path of colour `c` through a guarded vertex, named by the main pair that joins two pins, or
else by the root. -/
private noncomputable def block (c : Bool) (a : A m) : Centre m ⊕ A m :=
  match owner lit σ p₀ c (root a) with
  | some e => .inl e.1
  | none => .inr (root a)

/-- The place of a guarded vertex on its path of colour `c`. The pin at the first end of a main
pair is passed backwards, and then the one at the second end forwards. -/
private noncomputable def place (c : Bool) (a : A m) : ℕ :=
  match owner lit σ p₀ c (root a) with
  | some (_, false) => 23 - along c (slot a)
  | some (_, true) => 24 + along c (slot a)
  | none => along c (slot a)

variable {lit σ p₀}

private theorem owner_spec {c : Bool} {x : A m} {e : Centre m × Bool}
    (h : owner lit σ p₀ c x = some e) : centreEnd lit σ e.1 e.2 = x := by
  unfold owner at h
  split at h
  · rename_i h'
    rw [← Option.some.inj h]
    exact h'.choose_spec.1
  · cases h

private theorem owner_end (hsat : ∀ c, σ (lit (c, p₀ c)).1 = (lit (c, p₀ c)).2) (e : Centre m)
    (s : Bool) : owner lit σ p₀ (centreColour lit σ p₀ e) (centreEnd lit σ e s) = some (e, s) := by
  have h : ∃ e' : Centre m × Bool, centreEnd lit σ e'.1 e'.2 = centreEnd lit σ e s ∧
      centreColour lit σ p₀ e'.1 = centreColour lit σ p₀ e := ⟨(e, s), rfl, rfl⟩
  unfold owner
  rw [dite_eq_left h]
  obtain ⟨h₁, h₂⟩ := h.choose_spec
  obtain ⟨h₃, h₄⟩ := centre_unique hsat h₁ h₂
  exact congrArg some (Prod.ext h₃ h₄)

/-- Distinct guarded vertices on one path have distinct places. -/
private theorem eq_of_place {c : Bool} {a a' : A m}
    (h : block lit σ p₀ c a = block lit σ p₀ c a') (h' : place lit σ p₀ c a = place lit σ p₀ c a') :
    a = a' := by
  have l := along_le c (slot a)
  have l' := along_le c (slot a')
  unfold block at h
  unfold place at h'
  rcases ho : owner lit σ p₀ c (root a) with _ | ⟨e, s⟩ <;>
    rcases ho' : owner lit σ p₀ c (root a') with _ | ⟨e', s'⟩ <;>
    simp only [ho, ho', Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h h'
  · exact eq_of_root_slot h (along_injective c _ _ h')
  · subst h
    have hr := owner_spec ho
    have hr' := owner_spec ho'
    cases s <;> cases s' <;> simp only at h'
    · exact eq_of_root_slot (hr.symm.trans hr') (along_injective c _ _ (by omega))
    · omega
    · omega
    · exact eq_of_root_slot (hr.symm.trans hr') (along_injective c _ _ (by omega))

/-- The vertices of a pin lie on one path of each colour. -/
private theorem block_pin (c : Bool) (p : Pin m) (i j : Fin 24) :
    block lit σ p₀ c (pinVertex p i) = block lit σ p₀ c (pinVertex p j) := by
  unfold block
  rw [root_pin p i, root_pin p j]

/-- Consecutive vertices of a pin have consecutive places. -/
private theorem place_pin (c : Bool) (p : Pin m) {i j : Fin 24} (h : along c j = along c i + 1) :
    place lit σ p₀ c (pinVertex p i) ≤ place lit σ p₀ c (pinVertex p j) + 1 ∧
      place lit σ p₀ c (pinVertex p j) ≤ place lit σ p₀ c (pinVertex p i) + 1 := by
  have l := along_le c j
  unfold place
  rw [root_pin p i, root_pin p j, slot_pin, slot_pin]
  rcases owner lit σ p₀ c (root (pinVertex p 0)) with _ | ⟨e, _ | _⟩ <;> simp only <;> omega

/-- The ends of main pairs outside the pins are their own roots. -/
private theorem root_end (e : Centre m) (s : Bool) :
    root (centreEnd lit σ e s) = centreEnd lit σ e s ∧ slot (centreEnd lit σ e s) = 0 := by
  rcases e with j | ⟨o, i⟩ | ⟨o, i⟩ <;> cases s <;> simp only [centreEnd, switchPort] <;>
    (try split_ifs) <;> exact ⟨rfl, rfl⟩

/-- The two ends of a main pair have consecutive places on one path of its colour. -/
private theorem place_end (hsat : ∀ c, σ (lit (c, p₀ c)).1 = (lit (c, p₀ c)).2) (e : Centre m) :
    block lit σ p₀ (centreColour lit σ p₀ e) (centreEnd lit σ e false) =
        block lit σ p₀ (centreColour lit σ p₀ e) (centreEnd lit σ e true) ∧
      place lit σ p₀ (centreColour lit σ p₀ e) (centreEnd lit σ e false) = 23 ∧
      place lit σ p₀ (centreColour lit σ p₀ e) (centreEnd lit σ e true) = 24 := by
  unfold block place
  rw [(root_end e false).1, (root_end e true).1, (root_end e false).2, (root_end e true).2,
    owner_end hsat, owner_end hsat, along_zero]
  exact ⟨rfl, rfl, rfl⟩

end Places

section Assembly

variable {m : ℕ} (lit : Occ m → ℕ × Bool) (σ : ℕ → Bool) (p₀ : Fin m → Fin 3)

/-- The unguarded vertex of the gadget graph that a centre stands for. -/
private def centreVertex : Centre m → U m
  | .inl j => .inl j
  | .inr z => .inr (.inl z)

/-- The main colour of an unguarded vertex. -/
private noncomputable def mainColour : U m → Bool
  | .inl j => centreColour lit σ p₀ (.inl j)
  | .inr (.inl z) => centreColour lit σ p₀ (.inr z)
  | .inr (.inr _) => true

/-- The guarded vertex `a` is an end of the main pair of `u`. -/
private def IsMain : U m → A m → Prop
  | .inl j, a => a = centreEnd lit σ (.inl j) false ∨ a = centreEnd lit σ (.inl j) true
  | .inr (.inl z), a => a = centreEnd lit σ (.inr z) false ∨ a = centreEnd lit σ (.inr z) true
  | .inr (.inr (p, i)), a => a = pinVertex p i.castSucc ∨ a = pinVertex p (pinEnd (i + 1))

/-- The edge from `a` to `u` has the colour `c`: the main pair of `u` has its main colour and the
other edges at `u` have the other colour. -/
private def Coloured (c : Bool) (a : A m) (u : U m) : Prop :=
  a ∈ neighbors lit u ∧ (IsMain lit σ u a ↔ mainColour lit σ p₀ u = c)

variable {lit σ p₀}

/-- Outside the pins, an unguarded vertex has at most one neighbour outside its main pair. -/
private theorem other_unique {e : Centre m} {a b : A m} (ha : a ∈ neighbors lit (centreVertex e))
    (hb : b ∈ neighbors lit (centreVertex e)) (ha' : ¬ IsMain lit σ (centreVertex e) a)
    (hb' : ¬ IsMain lit σ (centreVertex e) b) : a = b := by
  rcases e with j | ⟨o, i⟩ | ⟨o, i⟩
  · by_cases hs : σ (lit j.1).1 = true <;>
      simp [centreVertex, neighbors, IsMain, centreEnd, mate, hs] at ha hb ha' hb' <;> grind
  · fin_cases i <;>
      simp [centreVertex, neighbors, connectorNeighbors, IsMain, centreEnd] at ha hb ha' hb' <;>
      grind
  · simp [centreVertex, neighbors, connectorNeighbors, IsMain, centreEnd] at ha hb ha' hb'
    grind

/-- **The neighbours of an unguarded vertex in one colour.** There are at most two, and they have
places on one path of that colour that differ by at most one. -/
private theorem exists_pair (hsat : ∀ c, σ (lit (c, p₀ c)).1 = (lit (c, p₀ c)).2) (c : Bool)
    (u : U m) : ∃ x y : A m, (∀ a, Coloured lit σ p₀ c a u → a = x ∨ a = y) ∧
      block lit σ p₀ c x = block lit σ p₀ c y ∧
      place lit σ p₀ c x ≤ place lit σ p₀ c y + 1 ∧
      place lit σ p₀ c y ≤ place lit σ p₀ c x + 1 := by
  have centre (e : Centre m) : ∃ x y : A m,
      (∀ a, Coloured lit σ p₀ c a (centreVertex e) → a = x ∨ a = y) ∧
      block lit σ p₀ c x = block lit σ p₀ c y ∧
      place lit σ p₀ c x ≤ place lit σ p₀ c y + 1 ∧
      place lit σ p₀ c y ≤ place lit σ p₀ c x + 1 := by
    have hcol : mainColour lit σ p₀ (centreVertex e) = centreColour lit σ p₀ e := by
      cases e <;> rfl
    by_cases hc : centreColour lit σ p₀ e = c
    · obtain ⟨h₁, h₂, h₃⟩ := place_end hsat e
      rw [hc] at h₁ h₂ h₃
      refine ⟨centreEnd lit σ e false, centreEnd lit σ e true, fun a ha => ?_, h₁, by omega,
        by omega⟩
      have h := ha.2.mpr (hcol.trans hc)
      cases e <;> exact h
    · have hne (a : A m) (ha : Coloured lit σ p₀ c a (centreVertex e)) :
          ¬ IsMain lit σ (centreVertex e) a := fun h => hc (hcol.symm.trans (ha.2.mp h))
      by_cases hex : ∃ a, Coloured lit σ p₀ c a (centreVertex e)
      · obtain ⟨a₀, ha₀⟩ := hex
        exact ⟨a₀, a₀, fun a ha => .inl (other_unique ha.1 ha₀.1 (hne a ha) (hne a₀ ha₀)), rfl,
          by omega, by omega⟩
      · exact ⟨centreEnd lit σ e false, centreEnd lit σ e false,
          fun a ha => absurd ⟨a, ha⟩ hex, rfl, by omega, by omega⟩
  rcases u with j | z | ⟨p, i⟩
  · exact centre (.inl j)
  · exact centre (.inr z)
  · cases c
    · refine ⟨pinVertex p (i + 4).castSucc, pinVertex p (pinEnd (i + 10)), fun a ha => ?_,
        block_pin _ _ _ _, place_pin _ _ (along_other i)⟩
      have h₁ : ¬ IsMain lit σ (.inr (.inr (p, i))) a := fun h => by
        simpa [mainColour] using ha.2.mp h
      have h₂ := ha.1
      simp only [neighbors, pinNeighbors, Finset.mem_insert, Finset.mem_singleton] at h₂
      simp only [IsMain, not_or] at h₁
      exact (h₂.resolve_left h₁.1).resolve_left h₁.2
    · exact ⟨pinVertex p i.castSucc, pinVertex p (pinEnd (i + 1)), fun a ha => ha.2.mpr rfl,
        block_pin _ _ _ _, place_pin _ _ (along_main i)⟩

end Assembly

/-- The edges of colour `c` in the gadget graph of `φ`. -/
private def colourGraph (φ : CNF) (σ : ℕ → Bool) (p₀ : Fin (clauses φ).length → Fin 3) (c : Bool) :
    SimpleGraph (PhiVertex φ) where
  Adj x y :=
    match x, y with
    | .inl a, .inr u | .inr u, .inl a => Coloured (literal φ) σ p₀ c a u
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

/-- Each colour class is a caterpillar forest in which every unguarded vertex has at most two
neighbours. -/
private theorem colourGraph_caterpillar (φ : CNF) {σ : ℕ → Bool}
    {p₀ : Fin (clauses φ).length → Fin 3}
    (hsat : ∀ c, σ (literal φ (c, p₀ c)).1 = (literal φ (c, p₀ c)).2) (c : Bool) :
    IsCaterpillarForest (colourGraph φ σ p₀ c) ∧ ∀ u, ¬ guardedPhi φ u →
      ∀ s : Finset (PhiVertex φ), (∀ w ∈ s, (colourGraph φ σ p₀ c).Adj u w) → s.card ≤ 2 := by
  have le : colourGraph φ σ p₀ c ≤ Bphi φ := by
    rintro (a | u) (b | v) h
    · exact h
    · exact h.1
    · exact h.1
    · exact h
  -- The path and the place of a vertex; only those of guarded vertices matter.
  let blk (v : PhiVertex φ) : Option (Centre (clauses φ).length ⊕ A (clauses φ).length) :=
    v.elim (fun a => some (block (literal φ) σ p₀ c a)) fun _ => none
  let pos (v : PhiVertex φ) : ℕ := v.elim (place (literal φ) σ p₀ c) fun _ => 0
  have pair (u : PhiVertex φ) (hu : ¬ guardedPhi φ u) : ∃ x y : PhiVertex φ,
      (∀ w, (colourGraph φ σ p₀ c).Adj u w → w = x ∨ w = y) ∧ blk x = blk y ∧
      pos x ≤ pos y + 1 ∧ pos y ≤ pos x + 1 := by
    rcases u with a | u
    · exact absurd trivial hu
    obtain ⟨x, y, h, h₁, h₂, h₃⟩ := exists_pair hsat c u
    refine ⟨.inl x, .inl y, fun w hw => ?_, congrArg some h₁, h₂, h₃⟩
    rcases w with a | v
    · exact (h a hw).imp (congrArg Sum.inl) (congrArg Sum.inl)
    · exact hw.elim
  have hP (v w : PhiVertex φ) (h : (colourGraph φ σ p₀ c).Adj v w) :
      guardedPhi φ v ↔ ¬ guardedPhi φ w :=
    ⟨fun hv hw => Bphi_guarded φ v w hv hw (le h),
      fun hw => not_not.mp fun hv => Bphi_unguarded φ v w hv hw (le h)⟩
  have hpos (a b : PhiVertex φ) (ha : guardedPhi φ a) (hb : guardedPhi φ b) (hab : blk a = blk b)
      (h : pos a = pos b) : a = b := by
    rcases a with a | u
    · rcases b with b | v
      · exact congrArg Sum.inl (eq_of_place (Option.some.inj hab) h)
      · exact hb.elim
    · exact ha.elim
  have htwo (u a b d : PhiVertex φ) (hu : ¬ guardedPhi φ u)
      (ha : (colourGraph φ σ p₀ c).Adj u a) (hb : (colourGraph φ σ p₀ c).Adj u b)
      (hd : (colourGraph φ σ p₀ c).Adj u d) : a = b ∨ a = d ∨ b = d := by
    obtain ⟨x, y, h, -⟩ := pair u hu
    rcases h a ha with h₁ | h₁ <;> rcases h b hb with h₂ | h₂ <;>
      rcases h d hd with h₃ | h₃ <;> first
        | exact .inl (h₁.trans h₂.symm)
        | exact .inr (.inl (h₁.trans h₃.symm))
        | exact .inr (.inr (h₂.trans h₃.symm))
  have hblk (u a b : PhiVertex φ) (hu : ¬ guardedPhi φ u)
      (ha : (colourGraph φ σ p₀ c).Adj u a) (hb : (colourGraph φ σ p₀ c).Adj u b) :
      blk a = blk b := by
    obtain ⟨x, y, h, h₁, -⟩ := pair u hu
    rcases h a ha with h₂ | h₂ <;> rcases h b hb with h₃ | h₃ <;> rw [h₂, h₃]
    exacts [h₁, h₁.symm]
  have hnext (u a b z : PhiVertex φ) (hu : ¬ guardedPhi φ u)
      (ha : (colourGraph φ σ p₀ c).Adj u a) (hb : (colourGraph φ σ p₀ c).Adj u b)
      (_ : guardedPhi φ z) (_ : blk z = blk a) (hlt : pos a < pos z) : pos b ≤ pos z := by
    obtain ⟨x, y, h, -, h₂, h₃⟩ := pair u hu
    rcases h a ha with h₄ | h₄ <;> rcases h b hb with h₅ | h₅ <;> rw [h₄] at hlt <;> rw [h₅]
    exacts [hlt.le, h₃.trans (Nat.succ_le_of_lt hlt), h₂.trans (Nat.succ_le_of_lt hlt), hlt.le]
  refine ⟨?_, fun u hu s hs => ?_⟩
  · obtain ⟨r, hr⟩ := Internal.exists_spineRanks_of_positions hP hpos htwo hblk
      hnext fun u u' a b hu hab h₁ h₂ h₃ h₄ =>
        Bphi_no_four_cycle φ u u' a b hu hab (le h₁) (le h₂) (le h₃) (le h₄)
    exact hr.isCaterpillarForest
  · classical
    obtain ⟨x, y, h, -⟩ := pair u hu
    refine (Finset.card_le_card fun w hw => ?_).trans (Finset.card_le_two (a := x) (b := y))
    simpa using h w (hs w hw)

/-- **Satisfying assignments give admissible colourings.** If a formula with clauses of length at
most three is satisfiable, then its gadget graph is admissible. -/
theorem admissible_of_cnfSat (φ : CNF) (hφ : Cslib.Complexity.Karp.is3 φ = true)
    (h : CNFSat φ) : Admissible (Bphi φ) (guardedPhi φ) := by
  obtain ⟨σ, hσ⟩ := h
  have hcl : clauses φ = φ := ite_eq_right fun h => by
    obtain ⟨x, b, hx, -⟩ := hσ [] h
    cases hx
  -- A position with a true literal in every clause.
  have hpos (c : Fin (clauses φ).length) : ∃ p : Fin 3,
      σ (literal φ (c, p)).1 = (literal φ (c, p)).2 := by
    have hC : (clauses φ).get c ∈ φ := by
      have h₁ : ∀ C ∈ clauses φ, C ∈ φ := fun C hC => hcl ▸ hC
      exact h₁ _ (List.get_mem _ _)
    obtain ⟨x, b, hx, hxb⟩ := hσ _ hC
    have hlen : ((clauses φ).get c).length ≤ 3 := by
      have h₁ := List.all_eq_true.mp hφ _ hC
      exact of_decide_eq_true h₁
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
    refine ⟨⟨i, by omega⟩, ?_⟩
    have h₁ : literal φ (c, ⟨i, by omega⟩) = (x, b) := by
      unfold literal
      simp only [List.getD_eq_getElem _ _ hi, hget]
    rw [h₁]
    exact hxb
  choose p₀ hp₀ using hpos
  obtain ⟨h₁, d₁⟩ := colourGraph_caterpillar φ hp₀ true
  obtain ⟨h₂, d₂⟩ := colourGraph_caterpillar φ hp₀ false
  refine ⟨colourGraph φ σ p₀ true, colourGraph φ σ p₀ false, ?_, ?_, h₁, h₂,
    fun u hu s => ⟨d₁ u hu s, d₂ u hu s⟩⟩
  · -- Every edge has one of the two colours.
    have key (a : A (clauses φ).length) (u : U (clauses φ).length) :
        Coloured (literal φ) σ p₀ true a u ∨ Coloured (literal φ) σ p₀ false a u ↔
          a ∈ neighbors (literal φ) u := by
      refine ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
      by_cases hm : IsMain (literal φ) σ u a <;> cases hc : mainColour (literal φ) σ p₀ u
      · exact .inr ⟨h, iff_of_true hm hc⟩
      · exact .inl ⟨h, iff_of_true hm hc⟩
      · exact .inl ⟨h, iff_of_false hm (by simp [hc])⟩
      · exact .inr ⟨h, iff_of_false hm (by simp [hc])⟩
    ext v w
    rcases v with a | u <;> rcases w with b | v
    · exact or_self_iff
    · exact key a v
    · exact key b u
    · exact or_self_iff
  · refine SimpleGraph.disjoint_left.mpr ?_
    have key (a : A (clauses φ).length) (u : U (clauses φ).length)
        (h : Coloured (literal φ) σ p₀ true a u) : ¬ Coloured (literal φ) σ p₀ false a u :=
      fun h' => by
        have h₃ := h.2.symm.trans h'.2
        cases hc : mainColour (literal φ) σ p₀ u <;> simp [hc] at h₃
    rintro (a | u) (b | v) h h'
    · exact h
    · exact key a v h h'
    · exact key b u h h'
    · exact h

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
