/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Guarded
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.GroupTheory.Perm.List
import Mathlib.Tactic.FinCases

/-!
# A guarded bipartite graph for a 3-CNF formula

Each literal occurrence has three pairs of switches on the cycle of its variable. One switch
on each side of the bipartition participates in a clause ring; the others lead to sinks.
Each limited vertex shares a terminal with a separate pin. Each connector has a third
neighbour inside a pin of its own, distinct from all the terminal attachments.

The input convention of `Cslib.Complexity.Karp.sat3Dec` allows shorter clauses. We repeat
a literal to fill each nonempty short clause and treat an empty clause as a contradiction.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

open Cslib.Logic.LegacyPL

namespace Internal.Gadget

/-- Replace a formula containing an empty clause by two incompatible units. -/
def clauses (φ : CNF) : CNF :=
  if [] ∈ φ then [[(0, true)], [(0, false)]] else φ

/-- Clause number and position within the padded clause. -/
abbrev Occ (m : ℕ) := Fin m × Fin 3

/-- The literal at a position, repeating the first literal when the clause is short. -/
def literal (φ : CNF) (o : Occ (clauses φ).length) : ℕ × Bool :=
  let c := (clauses φ).get o.1
  c.getD o.2.val (c.headD (0, true))

/-- Each occurrence contributes three consecutive switch pairs to its variable cycle. -/
abbrev Switch (m : ℕ) := Occ m × Fin 3

/-- Two positions per occurrence, used for clause links or unused switch ports. -/
abbrev PairIdx (m : ℕ) := Occ m × Fin 2

/-- Guarded switches and the two intermediate guarded vertices of each clause link. -/
abbrev Limited (m : ℕ) := Switch m ⊕ PairIdx m

/-- Two clause connectors and two connectors to guarded-switch sinks per occurrence. -/
abbrev Connector (m : ℕ) := PairIdx m ⊕ PairIdx m

/-- A pin belongs to one limited vertex or one connector. -/
abbrev Pin (m : ℕ) := Limited m ⊕ Connector m

/-- Limited vertices, two families of sinks, and the remaining guarded vertices of the pins. -/
abbrev A (m : ℕ) := Limited m ⊕ PairIdx m ⊕ PairIdx m ⊕
  (Limited m × Fin 23) ⊕ (Connector m × Fin 24)

/-- Unguarded switches, connectors, and the 23 unguarded vertices in each pin. -/
abbrev U (m : ℕ) := Switch m ⊕ Connector m ⊕ (Pin m × Fin 23)

variable {m : ℕ}

/-- Decidable equality for the guarded side, built one summand at a time. -/
instance instDecidableEqA (m : ℕ) : DecidableEq (A m) := by
  let combine {X Y : Type} (dx : DecidableEq X) (dy : DecidableEq Y) :
      DecidableEq (X ⊕ Y) := by
    letI := dx
    letI := dy
    infer_instance
  exact combine inferInstance (combine inferInstance
    (combine inferInstance (combine inferInstance inferInstance)))

/-- The occurrences of variable `x`, in clause order and then position order. -/
def occurrences (lit : Occ m → ℕ × Bool) (x : ℕ) : List (Occ m) :=
  let os : List (Occ m) := (List.finRange m).flatMap fun i => [(i, 0), (i, 1), (i, 2)]
  os.filter fun o => (lit o).1 == x

/-- Predecessor on a variable cycle, wrapping to the preceding occurrence at position zero. -/
def prevSwitch (lit : Occ m → ℕ × Bool) (j : Switch m) : Switch m :=
  if j.2 = 0 then ((occurrences lit (lit j.1).1).formPerm.symm j.1, 2)
  else (j.1, j.2 - 1)

/-- Guarded vertex `i` of a pin, sharing terminal zero only in the limited-vertex case. -/
def pinVertex (p : Pin m) (i : Fin 24) : A m :=
  match p with
  | .inl a => Fin.cases (.inl a) (fun j => .inr (.inr (.inr (.inl (a, j))))) i
  | .inr z => .inr (.inr (.inr (.inr (z, i))))

/-- The end of a directed step in the pin uses terminal 23 instead of residue zero. -/
def pinEnd (i : Fin 23) : Fin 24 := if i = 0 then 23 else i.castSucc

/-- Offsets 0, 1, 4, 10 modulo 23, with the two occurrences of each step type split at zero. -/
def pinNeighbors (p : Pin m) (i : Fin 23) : Finset (A m) :=
  {pinVertex p i.castSucc, pinVertex p (pinEnd (i + 1)),
    pinVertex p (i + 4).castSucc, pinVertex p (pinEnd (i + 10))}

/-- Switch 0 for a positive literal or 1 for a negative one starts the link; the rest use sinks. -/
def switchPort (lit : Occ m → ℕ × Bool) (j : Switch m) : A m :=
  if j.2 = (if (lit j.1).2 then 0 else 1) then .inl (.inr (j.1, 0))
  else .inr (.inl (j.1, if j.2 = 2 then 1 else 0))

/-- A connector joins two guarded vertices and attaches to vertex 1 of its own pin. -/
def connectorNeighbors (z : Connector m) : Finset (A m) :=
  let link (a b : A m) : Finset (A m) := {a, b, pinVertex (.inr z) 1}
  match z with
  | .inl (o, i) =>
    let next : Occ m := (o.1, o.2 + 1)
    if i = 0 then link (.inl (.inr (o, 0))) (.inl (.inr (o, 1)))
    else link (.inl (.inr (o, 1))) (.inl (.inl (next, 0)))
  | .inr (o, i) =>
    let j : Switch m := (o, i.succ)
    link (.inl (.inl j)) (.inr (.inr (.inl (o, i))))

/-- The full guarded neighbourhood of an unguarded vertex. -/
def neighbors (lit : Occ m → ℕ × Bool) : U m → Finset (A m)
  | .inl j =>
    let a (i : Switch m) : A m := .inl (.inl i)
    {a j, a (prevSwitch lit j), switchPort lit j}
  | .inr (.inl z) => connectorNeighbors z
  | .inr (.inr (p, i)) => pinNeighbors p i

end Internal.Gadget

open Internal.Gadget

section

variable {m : ℕ}

-- All incidence arguments below concern the common guarded neighbours of two rows.
private def Thin (s t : Finset (A m)) : Prop :=
  ∀ ⦃a b⦄, a ∈ s → a ∈ t → b ∈ s → b ∈ t → a = b

private theorem Thin.symm {s t : Finset (A m)} (h : Thin s t) : Thin t s :=
  fun _ _ ha ha' hb hb' => h ha' ha hb' hb

private theorem thin_triple {x y z : A m} {t : Finset (A m)}
    (h : (x ∉ t ∧ y ∉ t) ∨ (x ∉ t ∧ z ∉ t) ∨ (y ∉ t ∧ z ∉ t)) :
    Thin {x, y, z} t := by
  intro a b ha ha' hb hb'
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  grind

-- The four positions in a row of a single split pin.
private def slots (i : Fin 23) : Finset (Fin 24) :=
  {i.castSucc, pinEnd (i + 1), (i + 4).castSucc, pinEnd (i + 10)}

private theorem slots_card : ∀ i j : Fin 23, i ≠ j → (slots i ∩ slots j).card ≤ 1 := by
  decide +kernel

private def address : A m → Option (Pin m × Fin 24)
  | .inl a => some (.inl a, 0)
  | .inr (.inr (.inr (.inl (a, i)))) => some (.inl a, i.succ)
  | .inr (.inr (.inr (.inr (z, i)))) => some (.inr z, i)
  | _ => none

private theorem address_pin (p : Pin m) (i : Fin 24) :
    address (pinVertex p i) = some (p, i) := by
  cases p with
  | inl a => cases i using Fin.cases <;> rfl
  | inr z => rfl

/-- A pin retains distinct vertices at all 24 positions, including its shared terminal. -/
theorem Internal.Gadget.pin_inj (p : Pin m) : Function.Injective (pinVertex p) := by
  intro a b h
  simpa [address_pin] using congrArg address h

private theorem mem_pin {a : A m} {p : Pin m} {i : Fin 23} (h : a ∈ pinNeighbors p i) :
    ∃ k ∈ slots i, a = pinVertex p k := by
  simp only [pinNeighbors, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> refine ⟨_, ?_, rfl⟩ <;> simp [slots]

private theorem thin_pins {p q : Pin m} {i j : Fin 23} (hne : (p, i) ≠ (q, j)) :
    Thin (pinNeighbors p i) (pinNeighbors q j) := by
  intro a b ha ha' hb hb'
  obtain ⟨r, hr, rfl⟩ := mem_pin ha
  obtain ⟨s, hs, has⟩ := mem_pin ha'
  obtain ⟨t, ht, rfl⟩ := mem_pin hb
  obtain ⟨v, hv, hbv⟩ := mem_pin hb'
  have hrs := congrArg address has
  have htv := congrArg address hbv
  simp only [address_pin, Option.some.injEq, Prod.mk.injEq] at hrs htv
  obtain ⟨rfl, rfl⟩ := hrs
  obtain ⟨_, rfl⟩ := htv
  have hij : i ≠ j := fun h => hne (by rw [h])
  exact congrArg (pinVertex p) (Finset.card_le_one.mp (slots_card i j hij)
    r (Finset.mem_inter.mpr ⟨hr, hs⟩) t (Finset.mem_inter.mpr ⟨ht, hv⟩))

-- Outside a pin only its shared terminal or its connector's dummy can occur.
private def externalSlot : Pin m → Fin 24
  | .inl _ => 0
  | .inr _ => 1

private def External (a : A m) : Prop :=
  match address a with
  | none => True
  | some (p, i) => i = externalSlot p

private theorem thin_pin_external (p : Pin m) (i : Fin 23) {t : Finset (A m)}
    (h : ∀ a ∈ t, External a) : Thin (pinNeighbors p i) t := by
  intro a b ha ha' hb hb'
  obtain ⟨r, _, rfl⟩ := mem_pin ha
  obtain ⟨s, _, rfl⟩ := mem_pin hb
  have hr := h _ ha'
  have hs := h _ hb'
  simp only [External, address_pin] at hr hs
  exact congrArg (pinVertex p) (hr.trans hs.symm)

private theorem switch_external (lit : Occ m → ℕ × Bool) (j : Switch m) :
    ∀ a ∈ neighbors lit (.inl j), External a := by
  intro a ha
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · rfl
  · rfl
  · unfold switchPort
    split_ifs <;> simp [External, address, externalSlot]

private theorem connector_external (z : Connector m) :
    ∀ a ∈ connectorNeighbors z, External a := by
  rcases z with ⟨o, i⟩ | ⟨o, i⟩ <;> fin_cases i <;>
    simp [connectorNeighbors, External, address, externalSlot, pinVertex]

private theorem thin_connectors {z z' : Connector m} (h : z ≠ z') :
    Thin (connectorNeighbors z) (connectorNeighbors z') := by
  rcases z with ⟨o, i⟩ | ⟨o, i⟩ <;> rcases z' with ⟨o', i'⟩ | ⟨o', i'⟩ <;>
    simp only [connectorNeighbors] <;> (try split_ifs) <;> apply thin_triple <;>
    simp [pinVertex] at * <;> grind

private theorem thin_connector_switch (lit : Occ m → ℕ × Bool) (z : Connector m)
    (j : Switch m) : Thin (connectorNeighbors z) (neighbors lit (.inl j)) := by
  rcases z with ⟨o, i⟩ | ⟨o, i⟩ <;> simp only [connectorNeighbors] <;>
    (try split_ifs) <;> apply thin_triple <;> simp only [neighbors, switchPort] <;>
    split_ifs <;> simp [pinVertex]

/-- Distinct switches have distinct external ports. -/
theorem Internal.Gadget.switchPort_injective {lit : Occ m → ℕ × Bool} :
    Function.Injective (switchPort lit) := by
  rintro ⟨o, i⟩ ⟨o', i'⟩ h
  have hoo : o = o' := by
    unfold switchPort at h
    split_ifs at h <;> simp_all
  subst o'
  cases hp : (lit o).2 <;> fin_cases i <;> fin_cases i' <;> simp_all [switchPort]

/-- A switch's port is not itself a guarded switch. -/
theorem Internal.Gadget.switchPort_ne_switch {lit : Occ m → ℕ × Bool} (j x : Switch m) :
    switchPort lit j ≠ .inl (.inl x) := by
  unfold switchPort
  split_ifs <;> simp

/-- The second coordinate steps backwards modulo three, including at the wrap. -/
theorem Internal.Gadget.prevSwitch_snd (lit : Occ m → ℕ × Bool) (j : Switch m) :
    (prevSwitch lit j).2 = j.2 - 1 := by
  unfold prevSwitch
  split
  · rename_i h
    rw [h]
    rfl
  · rfl

/-- A switch differs from its predecessor even for a single occurrence. -/
theorem Internal.Gadget.prev_ne (lit : Occ m → ℕ × Bool) (j : Switch m) :
    prevSwitch lit j ≠ j := by
  intro e
  apply (by decide : ∀ i : Fin 3, i - 1 ≠ i) j.2
  simpa only [prevSwitch_snd] using congrArg Prod.snd e

private theorem thin_switches (lit : Occ m → ℕ × Bool) {j k : Switch m} (hjk : j ≠ k) :
    Thin (neighbors lit (.inl j)) (neighbors lit (.inl k)) := by
  have hport := (switchPort_injective (lit := lit)).ne hjk
  have hn := switchPort_ne_switch (lit := lit)
  have hn' (i t : Switch m) := (hn i t).symm
  simp only [neighbors]
  apply thin_triple
  by_cases h : j = prevSwitch lit k
  · have h₂ : prevSwitch lit j ≠ k := by
      intro e
      apply (by decide : ∀ i : Fin 3, i - 1 - 1 ≠ i) k.2
      simpa only [h, prevSwitch_snd] using congrArg Prod.snd e
    right; right
    simp [h₂, ← h, prev_ne, hn, hn', hport]
  · right; left
    simp [h, hjk, hn, hn', hport]

private theorem thin_rows (lit : Occ m → ℕ × Bool) {u v : U m} (h : u ≠ v) :
    Thin (neighbors lit u) (neighbors lit v) := by
  rcases u with j | z | ⟨p, i⟩ <;> rcases v with k | z' | ⟨q, j'⟩
  · exact thin_switches lit (fun e => h (by rw [e]))
  · exact (thin_connector_switch lit z' j).symm
  · exact (thin_pin_external q j' (switch_external lit j)).symm
  · exact thin_connector_switch lit z k
  · exact thin_connectors (fun e => h (by rw [e]))
  · exact (thin_pin_external q j' (connector_external z)).symm
  · exact thin_pin_external p i (switch_external lit k)
  · exact thin_pin_external p i (connector_external z')
  · exact thin_pins (fun e => h (by rw [e]))

end

/-- The finite vertex type of the gadget graph, with the guarded part on the left. -/
abbrev PhiVertex (φ : CNF) := A (clauses φ).length ⊕ U (clauses φ).length

/-- The guarded side of the gadget graph of `φ`. -/
def guardedPhi (φ : CNF) : PhiVertex φ → Prop
  | .inl _ => True
  | .inr _ => False

/-- The bipartite graph of variable cycles, clause links, sinks and pins for `φ`. -/
def Bphi (φ : CNF) : SimpleGraph (PhiVertex φ) where
  Adj x y :=
    match x, y with
    | .inl a, .inr u | .inr u, .inl a => a ∈ neighbors (literal φ) u
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

/-- Adjacency in the formula graph is decidable by testing membership in a neighbourhood. -/
instance instDecidableRelBphiAdj (φ : CNF) : DecidableRel (Bphi φ).Adj := by
  intro x y
  cases x <;> cases y <;> dsimp [Bphi] <;> infer_instance

/-- No two guarded vertices of the formula graph are adjacent. -/
theorem Bphi_guarded (φ : CNF) :
    ∀ v w, guardedPhi φ v → guardedPhi φ w → ¬ (Bphi φ).Adj v w := by
  rintro (v | v) (w | w) hv hw h
  · exact h
  · exact hw
  · exact hv
  · exact hv

/-- No two unguarded vertices of the formula graph are adjacent. -/
theorem Bphi_unguarded (φ : CNF) :
    ∀ v w, ¬ guardedPhi φ v → ¬ guardedPhi φ w → ¬ (Bphi φ).Adj v w := by
  rintro (v | v) (w | w) hv hw h
  · exact hv trivial
  · exact hv trivial
  · exact hw trivial
  · exact h

/-- Two distinct vertices of the formula graph have at most one common neighbour. -/
theorem Bphi_no_four_cycle (φ : CNF) :
    ∀ u u' a b, u ≠ u' → a ≠ b → (Bphi φ).Adj u a → (Bphi φ).Adj u b →
      (Bphi φ).Adj u' a → (Bphi φ).Adj u' b → False := by
  rintro (u | u) (v | v) (a | a) (b | b) huv hab hua hub hva hvb <;>
    try first | exact hua | exact hub | exact hva
  · have h : a ≠ b := fun e => hab (by rw [e])
    exact huv (congrArg Sum.inl (thin_rows (literal φ) h hua hub hva hvb))
  · have h : u ≠ v := fun e => huv (by rw [e])
    exact hab (congrArg Sum.inl (thin_rows (literal φ) h hua hva hub hvb))

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
