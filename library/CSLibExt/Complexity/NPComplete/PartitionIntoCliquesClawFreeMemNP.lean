/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesClawFreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesSparseCertificate
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# PARTITION INTO CLIQUES on claw-free graphs belongs to NP

This file proves `partitionIntoCliquesClawFree_mem_NP`: PARTITION INTO CLIQUES restricted to
claw-free graphs is in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesClawFree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open PartitionIntoCliquesSparseCertificate

-- Three distinct leaves, no two of them joined.
private def Leaves (E : List (ℕ × ℕ)) (a b d : ℕ) : Prop :=
  a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ ¬ Joined E a b ∧ ¬ Joined E a d ∧ ¬ Joined E b d

-- The edge `g` meets the centre `c`, and its other end is a third leaf.
private def AtCentre₂ (E : List (ℕ × ℕ)) (c l₁ l₂ : ℕ) (g : ℕ × ℕ) : Prop :=
  (g.1 = c ∧ Leaves E l₁ l₂ g.2) ∨ (g.2 = c ∧ Leaves E l₁ l₂ g.1)

-- The edge `f` meets the centre `c`, and its other end is a second leaf.
private def AtCentre (E : List (ℕ × ℕ)) (c l₁ : ℕ) (f g : ℕ × ℕ) : Prop :=
  (f.1 = c ∧ AtCentre₂ E c l₁ f.2 g) ∨ (f.2 = c ∧ AtCentre₂ E c l₁ f.1 g)

-- The three edges form a claw, with its centre at one end of `e`.
private def Claw (E : List (ℕ × ℕ)) (e f g : ℕ × ℕ) : Prop :=
  AtCentre E e.1 e.2 f g ∨ AtCentre E e.2 e.1 f g

variable {n K : ℕ} {E : List (ℕ × ℕ)}

-- Three edges at one centre with pairwise unjoined far ends form a claw triple of the list.
private theorem claw_of_joined {c l₁ l₂ l₃ : ℕ} (h₁ : Joined E c l₁) (h₂ : Joined E c l₂)
    (h₃ : Joined E c l₃) (hl : Leaves E l₁ l₂ l₃) : ∃ e ∈ E, ∃ f ∈ E, ∃ g ∈ E, Claw E e f g := by
  rcases joined_def.mp h₁ with h₁ | h₁ <;> rcases joined_def.mp h₂ with h₂ | h₂ <;>
    rcases joined_def.mp h₃ with h₃ | h₃ <;>
    exact ⟨_, h₁, _, h₂, _, h₃, by simp [Claw, AtCentre, AtCentre₂, hl]⟩

-- A claw triple of the list gives three joined pairs at one centre.
private theorem joined_of_claw {e f g : ℕ × ℕ} (he : e ∈ E) (hf : f ∈ E) (hg : g ∈ E)
    (h : Claw E e f g) :
    ∃ c l₁ l₂ l₃, Joined E c l₁ ∧ Joined E c l₂ ∧ Joined E c l₃ ∧ Leaves E l₁ l₂ l₃ := by
  obtain ⟨a, b⟩ := e
  obtain ⟨r, s⟩ := f
  obtain ⟨x, y⟩ := g
  simp only [Claw, AtCentre, AtCentre₂] at h
  rcases h with (⟨rfl, ⟨rfl, hl⟩ | ⟨rfl, hl⟩⟩ | ⟨rfl, ⟨rfl, hl⟩ | ⟨rfl, hl⟩⟩) |
    (⟨rfl, ⟨rfl, hl⟩ | ⟨rfl, hl⟩⟩ | ⟨rfl, ⟨rfl, hl⟩ | ⟨rfl, hl⟩⟩)
  all_goals
    simp only [joined_def]
    first
      | exact ⟨_, _, _, _, .inl he, .inl hf, .inl hg, hl⟩
      | exact ⟨_, _, _, _, .inl he, .inl hf, .inr hg, hl⟩
      | exact ⟨_, _, _, _, .inl he, .inr hf, .inl hg, hl⟩
      | exact ⟨_, _, _, _, .inl he, .inr hf, .inr hg, hl⟩
      | exact ⟨_, _, _, _, .inr he, .inl hf, .inl hg, hl⟩
      | exact ⟨_, _, _, _, .inr he, .inl hf, .inr hg, hl⟩
      | exact ⟨_, _, _, _, .inr he, .inr hf, .inl hg, hl⟩
      | exact ⟨_, _, _, _, .inr he, .inr hf, .inr hg, hl⟩

private theorem noClaw_iff (hw : GraphColoring.WellFormed (n, E, n)) :
    (∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E, ¬ Claw E e f g) ↔ (Graph (n, E, K)).IsClawFree := by
  have bound {a b : ℕ} (h : Joined E a b) : a < n ∧ b < n ∧ a ≠ b := by
    rcases joined_def.mp h with h | h
    · exact ⟨(hw.2 _ h).1, (hw.2 _ h).2.1, (hw.2 _ h).2.2.1⟩
    · exact ⟨(hw.2 _ h).2.1, (hw.2 _ h).1, fun hab => (hw.2 _ h).2.2.1 hab.symm⟩
  constructor
  · rintro h ⟨c, l₁, l₂, l₃, -, -, -, h₁₂, h₁₃, h₂₃, a₁, a₂, a₃, n₁₂, n₁₃, n₂₃⟩
    have hl : Leaves E l₁ l₂ l₃ :=
      ⟨Fin.val_ne_of_ne h₁₂, Fin.val_ne_of_ne h₁₃, Fin.val_ne_of_ne h₂₃,
        fun hj => n₁₂ ⟨h₁₂, joined_def.mp hj⟩, fun hj => n₁₃ ⟨h₁₃, joined_def.mp hj⟩,
        fun hj => n₂₃ ⟨h₂₃, joined_def.mp hj⟩⟩
    obtain ⟨e, he, f, hf, g, hg, hc⟩ :=
      claw_of_joined (joined_def.mpr a₁.2) (joined_def.mpr a₂.2) (joined_def.mpr a₃.2) hl
    exact h e he f hf g hg hc
  · intro h e he f hf g hg hc
    obtain ⟨c, l₁, l₂, l₃, j₁, j₂, j₃, hl⟩ := joined_of_claw he hf hg hc
    let C : Fin n := ⟨c, (bound j₁).1⟩
    let L₁ : Fin n := ⟨l₁, (bound j₁).2.1⟩
    let L₂ : Fin n := ⟨l₂, (bound j₂).2.1⟩
    let L₃ : Fin n := ⟨l₃, (bound j₃).2.1⟩
    have ne {u v : Fin n} (huv : (u : ℕ) ≠ v) : u ≠ v := fun h => huv (congrArg Fin.val h)
    have adj {u v : Fin n} (huv : Joined E u v) : (Graph (n, E, K)).Adj u v :=
      ⟨ne (bound huv).2.2, joined_def.mp huv⟩
    exact h ⟨C, L₁, L₂, L₃, ne (bound j₁).2.2, ne (bound j₂).2.2, ne (bound j₃).2.2,
      ne hl.1, ne hl.2.1, ne hl.2.2.1, adj j₁, adj j₂, adj j₃,
      fun ha => hl.2.2.2.1 (joined_def.mpr ha.2), fun ha => hl.2.2.2.2.1 (joined_def.mpr ha.2),
      fun ha => hl.2.2.2.2.2 (joined_def.mpr ha.2)⟩

/-! ### Looking for a claw on the input tape -/

private def leaves (G a b d : List Bool) : Bool :=
  !decide (decodeNat a = decodeNat b) && !decide (decodeNat a = decodeNat d) &&
    !decide (decodeNat b = decodeNat d) && !joined G a b && !joined G a d && !joined G b d

private def atCentre₂ (G c l₁ l₂ g : List Bool) : Bool :=
  (decide (decodeNat (firstFrame g) = decodeNat c) && leaves G l₁ l₂ (afterFrame g)) ||
    (decide (decodeNat (afterFrame g) = decodeNat c) && leaves G l₁ l₂ (firstFrame g))

private def atCentre (G c l₁ f g : List Bool) : Bool :=
  (decide (decodeNat (firstFrame f) = decodeNat c) && atCentre₂ G c l₁ (afterFrame f) g) ||
    (decide (decodeNat (afterFrame f) = decodeNat c) && atCentre₂ G c l₁ (firstFrame f) g)

-- A claw needs three edges at its centre, so triples of input edges find every claw without
-- enumerating the vertices.
private def noClaw (G e f g : List Bool) : Bool :=
  !(atCentre G (firstFrame e) (afterFrame e) f g || atCentre G (afterFrame e) (firstFrame e) f g)

-- On decoded edges, the test on bit strings is the claw condition.
private theorem noClaw_decode {G a b d : List Bool} {u v r s x y : ℕ} (he : bitDecode G = some E)
    (ha : bitDecode a = some (u, v)) (hb : bitDecode b = some (r, s))
    (hd : bitDecode d = some (x, y)) : noClaw G a b d = true ↔ ¬ Claw E (u, v) (r, s) (x, y) := by
  have fa := decode_pair_fields ha
  have fb := decode_pair_fields hb
  have fd := decode_pair_fields hd
  simp only [Option.some.inj fa.1, Option.some.inj fa.2, Option.some.inj fb.1, Option.some.inj fb.2,
    Option.some.inj fd.1, Option.some.inj fd.2, noClaw, atCentre, atCentre₂, leaves, Claw, AtCentre,
    AtCentre₂, Leaves, Bool.not_eq_true', Bool.eq_false_iff, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, joined_iff he, ne_eq, and_assoc]

private theorem claw_check {G : List Bool} (he : bitDecode G = some E) :
    triples noClaw G G = true ↔ ∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E, ¬ Claw E e f g :=
  triples_iff he _ fun _ _ _ _ _ _ ha hb hd => noClaw_decode he ha hb hd

private theorem polyLeaves {G a b d : List Bool → List Bool} (hg : IsPolyTime G)
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hd : IsPolyTime d) :
    IsPolyTime fun s => leaves (G s) (a s) (b s) (d s) :=
  combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (polyNatEq ha hb)) (polyNotB (polyNatEq ha hd))) (polyNotB (polyNatEq hb hd)))
    (polyNotB (polyJoined hg ha hb))) (polyNotB (polyJoined hg ha hd)))
    (polyNotB (polyJoined hg hb hd))

private theorem polyAtCentre₂ {G c l₁ l₂ g : List Bool → List Bool} (hG : IsPolyTime G)
    (hc : IsPolyTime c) (h₁ : IsPolyTime l₁) (h₂ : IsPolyTime l₂) (hg : IsPolyTime g) :
    IsPolyTime fun s => atCentre₂ (G s) (c s) (l₁ s) (l₂ s) (g s) :=
  combine Bool.or
    (combine Bool.and (polyNatEq (hg.comp polyFirstFrame) hc)
      (polyLeaves hG h₁ h₂ (hg.comp polyAfterFrame)))
    (combine Bool.and (polyNatEq (hg.comp polyAfterFrame) hc)
      (polyLeaves hG h₁ h₂ (hg.comp polyFirstFrame)))

private theorem polyAtCentre {G c l₁ f g : List Bool → List Bool} (hG : IsPolyTime G)
    (hc : IsPolyTime c) (h₁ : IsPolyTime l₁) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => atCentre (G s) (c s) (l₁ s) (f s) (g s) :=
  combine Bool.or
    (combine Bool.and (polyNatEq (hf.comp polyFirstFrame) hc)
      (polyAtCentre₂ hG hc h₁ (hf.comp polyAfterFrame) hg))
    (combine Bool.and (polyNatEq (hf.comp polyAfterFrame) hc)
      (polyAtCentre₂ hG hc h₁ (hf.comp polyFirstFrame) hg))

private theorem polyClawCheck {G : List Bool → List Bool} (hg : IsPolyTime G) :
    IsPolyTime fun s => triples noClaw (G s) (G s) := by
  have hE := polyFirstFrame.comp polyFirstFrame
  have he := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hf := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  have hc : IsPolyTime fun s => noClaw (firstFrame (firstFrame s))
      (firstFrame (afterFrame (firstFrame s))) (afterFrame (afterFrame (firstFrame s)))
      (afterFrame s) :=
    polyNotB (combine Bool.or
      (polyAtCentre hE (he.comp polyFirstFrame) (he.comp polyAfterFrame) hf polyAfterFrame)
      (polyAtCentre hE (he.comp polyAfterFrame) (he.comp polyFirstFrame) hf polyAfterFrame))
  exact polyTriples hc hg hg

-- The verifier behind `partitionIntoCliquesClawFree_mem_NP`.
private def verify : List Bool × List Bool → Bool := verifyWith fun G => triples noClaw G G

/-! ### NP membership -/

/-- **PARTITION INTO CLIQUES for claw-free graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesClawFree_mem_NP :
    partitionIntoCliquesClawFreeDec ∈ Cslib.Complexity.NP :=
  -- The sparse-certificate verifier, with the claw search over triples of input edges.
  mem_NP_of_edgeCheck (P := fun i => (Graph i).IsClawFree) (ok := fun G => triples noClaw G G)
    polyClawCheck (fun he hw => (claw_check he).trans (noClaw_iff hw))
    (fun x i hx => by
      simp only [partitionIntoCliquesClawFreeDec, hx, decide_eq_true_eq]
      exact Iff.rfl)
    (fun x hx => by simp [partitionIntoCliquesClawFreeDec, hx])

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesClawFree
