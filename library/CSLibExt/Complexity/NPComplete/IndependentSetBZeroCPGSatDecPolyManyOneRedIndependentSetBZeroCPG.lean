/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IndependentSetBZeroCPGDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to independent set on B₀-CPG graphs

The reduction goes through monotone 3-SAT. It constructs a grid of horizontal and vertical
segments. Rows transmit a choice of polarity and columns transmit a choice of literal for each
clause. A blocker at a cell prevents the two choices from selecting conflicting literals.

Each segment contains a designated grid point. An independent set reaches the required size
exactly when it selects one segment at every designated point. Such a selection exists exactly
when the formula is satisfiable. Bounded enumeration of the segments and their contacts produces
the encoded instance in polynomial time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetBZeroCPG

open Cslib.Logic.LegacyPL (CNF CNFClause CNFSat)

private def literalAt (φ : CNF) (j : ℕ) : Option (ℕ × Bool) :=
  (φ[j / 3]?).bind fun C => C[j % 3]?

/-- Row `2 * i + s` can prohibit the literal with the variable at position `i` and sign `s`. -/
private def bans (φ : CNF) (r c : ℕ) : Prop :=
  ∃ x, (literalAt φ (r / 2)).map Prod.fst = some x ∧
    literalAt φ c = some (x, decide (r % 2 = 1))

private structure GridSolution (φ : CNF) where
  horizontal : ℕ → ℕ → Prop
  vertical : ℕ → ℕ → Prop
  rowMonotone : ∀ r, Monotone (horizontal r)
  colMonotone : ∀ c, Monotone (fun r => vertical r c)
  rowStart : ∀ i < 3 * φ.length, horizontal (2 * i) 0 ∨ horizontal (2 * i + 1) 0
  colStart : ∀ i < φ.length, ∃ j < 3, (literalAt φ (3 * i + j)).isSome ∧
    vertical 0 (3 * i + j)
  compatible : ∀ r c, r < 6 * φ.length → c < 3 * φ.length →
    horizontal r c → vertical r c → ¬ bans φ r c

private theorem literalAt_clause (φ : CNF) {i j : ℕ} (hi : i < φ.length) (hj : j < 3) :
    literalAt φ (3 * i + j) = φ[i][j]? := by
  have hdiv : (3 * i + j) / 3 = i := by omega
  have hmod : (3 * i + j) % 3 = j := by omega
  simp [literalAt, hdiv, hmod, hi]

private theorem gridSolution_iff (φ : CNF) (hφ : ∀ C ∈ φ, List.length C ≤ 3) :
    Nonempty (GridSolution φ) ↔ CNFSat φ := by
  classical
  constructor
  · rintro ⟨g⟩
    let value (x : ℕ) := decide (∃ c < 3 * φ.length,
      g.vertical 0 c ∧ literalAt φ c = some (x, true))
    refine ⟨value, fun C hC => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
    obtain ⟨j, hj, hjSome, hv⟩ := g.colStart i hi
    let c := 3 * i + j
    have hc : c < 3 * φ.length := by dsimp [c]; omega
    change (literalAt φ c).isSome at hjSome
    obtain ⟨⟨x, s⟩, hlit⟩ := Option.isSome_iff_exists.mp hjSome
    have hmem : (x, s) ∈ φ[i] := by
      rw [literalAt_clause φ hi hj] at hlit
      obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.mp hlit
      exact he ▸ List.getElem_mem h
    refine ⟨x, s, hmem, ?_⟩
    cases s
    · apply decide_eq_false
      rintro ⟨d, hd, hdv, hdlit⟩
      have hx : (literalAt φ c).map Prod.fst = some x := by simp [hlit]
      rcases g.rowStart c hc with h | h
      · refine g.compatible (2 * c) c (by omega) hc
          (g.rowMonotone _ (Nat.zero_le _) h) (g.colMonotone _ (Nat.zero_le _) hv)
          ⟨x, ?_, ?_⟩
        · simpa [show 2 * c / 2 = c by omega] using hx
        · simpa [show (2 * c) % 2 ≠ 1 by omega] using hlit
      · refine g.compatible (2 * c + 1) d (by omega) hd
          (g.rowMonotone _ (Nat.zero_le _) h) (g.colMonotone _ (Nat.zero_le _) hdv)
          ⟨x, ?_, ?_⟩
        · simpa [show (2 * c + 1) / 2 = c by omega] using hx
        · simpa [show (2 * c + 1) % 2 = 1 by omega] using hdlit
    · exact decide_eq_true ⟨c, hc, hv, hlit⟩
  · rintro ⟨value, hs⟩
    let horizontal (r : ℕ) (_ : ℕ) : Prop :=
      ∀ x, (literalAt φ (r / 2)).map Prod.fst = some x → value x ≠ decide (r % 2 = 1)
    let vertical (_ : ℕ) (c : ℕ) : Prop :=
      ∃ x s, literalAt φ c = some (x, s) ∧ value x = s
    refine ⟨⟨horizontal, vertical, fun _ _ _ _ h => h, fun _ _ _ _ h => h,
      ?_, ?_, ?_⟩⟩
    · intro i _
      have h₀ : 2 * i / 2 = i := by omega
      have h₁ : (2 * i + 1) / 2 = i := by omega
      have hm₀ : (2 * i) % 2 ≠ 1 := by omega
      have hm₁ : (2 * i + 1) % 2 = 1 := by omega
      rcases h : (literalAt φ i).map Prod.fst with _ | x
      · left
        simp only [horizontal, h₀, h, reduceCtorEq, false_implies, implies_true]
      · by_cases he : value x = true
        · left
          simp only [horizontal, h₀, hm₀, h, Option.some.injEq, decide_false]
          rintro _ rfl
          simp [he]
        · right
          simp only [horizontal, h₁, hm₁, h, Option.some.injEq, decide_true]
          rintro _ rfl
          exact he
    · intro i hi
      have hC : φ[i] ∈ φ := List.getElem_mem hi
      obtain ⟨x, s, hl, he⟩ := hs _ hC
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hl
      have hj₃ : j < 3 := lt_of_lt_of_le hj (hφ _ hC)
      have hlit : literalAt φ (3 * i + j) = some (x, s) := by
        rw [literalAt_clause φ hi hj₃, List.getElem?_eq_getElem hj, hget]
      exact ⟨j, hj₃, by simp [hlit], x, s, hlit, he⟩
    · rintro r c _ _ hr ⟨x, s, hx, hval⟩ ⟨y, hy, hban⟩
      have heq : (x, s) = (y, decide (r % 2 = 1)) := Option.some.inj (hx.symm.trans hban)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hr x hy hval

private abbrev Pin := Fin 33

/-- Orient a local point by quarter turns, starting with the east-facing tile boundary. -/
private def turn (d : Fin 4) (p : ℕ × ℕ) : ℕ × ℕ :=
  match d.val with
  | 0 => p
  | 1 => (100 - p.2, p.1)
  | 2 => (100 - p.1, 100 - p.2)
  | _ => (p.2, 100 - p.1)

private def orient (d : Fin 4) (s : ((ℕ × ℕ) × (ℕ × ℕ))) : ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let p := turn d s.1
  let q := turn d s.2
  ((min p.1 q.1, min p.2 q.2), (max p.1 q.1, max p.2 q.2))

private def eastShape (p : Fin 8) : ((ℕ × ℕ) × (ℕ × ℕ)) :=
  match p.val with
  | 0 => ((50, 50), (80, 50))
  | 1 => ((95, 50), (100, 50))
  | 2 => ((80, 50), (87, 50))
  | 3 => ((87, 50), (95, 50))
  | 4 => ((50, 70), (90, 70))
  | 5 => ((90, 55), (90, 70))
  | 6 => ((90, 55), (97, 55))
  | _ => ((97, 50), (97, 55))

private def arm (p : Fin 4) : Pin := ⟨p, by omega⟩
private def terminal (p : Fin 4) : Pin := ⟨4 + p, by omega⟩
private def path (d : Fin 4) (p : Fin 6) : Pin := ⟨8 + 6 * d + p, by omega⟩
private def blocker : Pin := 32

private def shape (banned : Bool) (p : Pin) : ((ℕ × ℕ) × (ℕ × ℕ)) :=
  if h : p.val < 4 then
    orient ⟨p, h⟩ (eastShape 0)
  else if h' : p.val < 8 then
    orient ⟨p.val - 4, by omega⟩ (eastShape 1)
  else if h'' : p.val < 32 then
    orient ⟨(p.val - 8) / 6, by omega⟩ (eastShape ⟨2 + (p.val - 8) % 6, by omega⟩)
  else
    if banned then ((49, 64), (50, 64)) else ((48, 64), (49, 64))

private def lowerCorner (s t : ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ × ℕ :=
  (max s.1.1 t.1.1, max s.1.2 t.1.2)

private def upperCorner (s t : ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ × ℕ :=
  (min s.2.1 t.2.1, min s.2.2 t.2.2)

private def meet (s t : ((ℕ × ℕ) × (ℕ × ℕ))) : Prop := lowerCorner s t ≤ upperCorner s t

private instance instDecidableMeet (s t : ((ℕ × ℕ) × (ℕ × ℕ))) : Decidable (meet s t) :=
  inferInstanceAs (Decidable (lowerCorner s t ≤ upperCorner s t))

private theorem meet_iff {s t : ((ℕ × ℕ) × (ℕ × ℕ))} :
    meet s t ↔ (Set.Icc s.1 s.2 ∩ Set.Icc t.1 t.2).Nonempty := by
  constructor
  · intro h
    refine ⟨lowerCorner s t, ?_⟩
    simp only [meet, lowerCorner, upperCorner, Prod.le_def, le_min_iff] at h
    exact ⟨⟨⟨le_max_left .., le_max_left ..⟩, h.1.1, h.2.1⟩,
      ⟨⟨le_max_right .., le_max_right ..⟩, h.1.2, h.2.2⟩⟩
  · rintro ⟨p, ⟨⟨hs, hsp⟩, ⟨ht, htp⟩⟩⟩
    exact ⟨le_min (max_le hs.1 ht.1 |>.trans hsp.1) (max_le hs.1 ht.1 |>.trans htp.1),
      le_min (max_le hs.2 ht.2 |>.trans hsp.2) (max_le hs.2 ht.2 |>.trans htp.2)⟩

private def endpointMeet (s t : ((ℕ × ℕ) × (ℕ × ℕ))) : Prop :=
  meet s t → lowerCorner s t = upperCorner s t ∧
    (lowerCorner s t = s.1 ∨ lowerCorner s t = s.2 ∨
      lowerCorner s t = t.1 ∨ lowerCorner s t = t.2)

private instance instDecidableEndpointMeet (s t : ((ℕ × ℕ) × (ℕ × ℕ))) : Decidable (endpointMeet s t) := by
  unfold endpointMeet
  infer_instance

private theorem disjointInterior {s t : ((ℕ × ℕ) × (ℕ × ℕ))} (h : endpointMeet s t) :
    PartitionIntoCliquesBZeroCPG.interiorPoints s ∩
      PartitionIntoCliquesBZeroCPG.interiorPoints t = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ ⟨⟨hs, hs'⟩, ⟨ht, ht'⟩⟩
  change (2 * s.1.1 ≤ x ∧ 2 * s.1.2 ≤ y) ∧
    (x ≤ 2 * s.2.1 ∧ y ≤ 2 * s.2.2) at hs
  change (2 * t.1.1 ≤ x ∧ 2 * t.1.2 ≤ y) ∧
    (x ≤ 2 * t.2.1 ∧ y ≤ 2 * t.2.2) at ht
  have hl : 2 * (lowerCorner s t).1 ≤ x ∧ 2 * (lowerCorner s t).2 ≤ y := by
    change 2 * max s.1.1 t.1.1 ≤ x ∧ 2 * max s.1.2 t.1.2 ≤ y
    omega
  have hu : x ≤ 2 * (upperCorner s t).1 ∧ y ≤ 2 * (upperCorner s t).2 := by
    change x ≤ 2 * min s.2.1 t.2.1 ∧ y ≤ 2 * min s.2.2 t.2.2
    omega
  have hm : meet s t := ⟨by omega, by omega⟩
  obtain ⟨he, ha⟩ := h hm
  rw [← he] at hu
  have hp : (x, y) = PartitionIntoCliquesBZeroCPG.double (lowerCorner s t) :=
    Prod.ext (by simpa [PartitionIntoCliquesBZeroCPG.double] using Nat.le_antisymm hu.1 hl.1)
      (by simpa [PartitionIntoCliquesBZeroCPG.double] using Nat.le_antisymm hu.2 hl.2)
  rcases ha with ha | ha | ha | ha
  · exact hs' (Or.inl (hp.trans (congrArg _ ha)))
  · exact hs' (Or.inr (hp.trans (congrArg _ ha)))
  · exact ht' (Or.inl (hp.trans (congrArg _ ha)))
  · exact ht' (Or.inr (hp.trans (congrArg _ ha)))

private def next (d : Fin 4) : Fin 4 := ⟨(d.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

private def blocked (d a : Fin 4) : Prop := a = d ∨ a = next d

private instance instDecidableBlocked (d a : Fin 4) : Decidable (blocked d a) := by
  unfold blocked
  infer_instance

private theorem path_contacts₁ : ∀ (b : Bool) (d : Fin 4),
    meet (shape b (arm d)) (shape b (path d 0)) ∧
    meet (shape b (path d 1)) (shape b (terminal d)) ∧
    meet (shape b (path d 0)) (shape b (path d 1)) := by
  decide +kernel

private theorem path_contacts₂ : ∀ (b : Bool) (d : Fin 4),
    meet (shape b (arm (next d))) (shape b (path d 2)) ∧
    meet (shape b (path d 3)) (shape b (path d 4)) ∧
    meet (shape b (path d 5)) (shape b (terminal d)) ∧
    meet (shape b (path d 2)) (shape b (path d 3)) ∧
    meet (shape b (path d 4)) (shape b (path d 5)) := by
  decide +kernel

private theorem blocker_contact : meet (shape true (arm 1)) (shape true blocker) := by
  decide +kernel

private theorem terminal_available {b : Bool} {I : Pin → Prop} {a d : Fin 4}
    (independent : ∀ p q, p ≠ q → meet (shape b p) (shape b q) → I p → ¬ I q)
    (ha : I (arm a)) (hd : I (terminal d))
    (h₁ : I (path d 0) ∨ I (path d 1))
    (h₂ : I (path d 2) ∨ I (path d 3))
    (h₃ : I (path d 4) ∨ I (path d 5)) : ¬ blocked d a := by
  intro hab
  rcases hab with he | he
  · subst a
    obtain ⟨h0, h1, _⟩ := path_contacts₁ b d
    rcases h₁ with h | h
    · exact independent _ _ (by simp [Fin.ext_iff, arm, path]; omega) h0 ha h
    · exact independent _ _ (by simp [Fin.ext_iff, path, terminal]; omega) h1 h hd
  · subst a
    obtain ⟨h2, h3, h5, _, _⟩ := path_contacts₂ b d
    have hp3 : I (path d 3) := h₂.resolve_left fun h =>
      independent _ _ (by simp [Fin.ext_iff, arm, path, next]; omega) h2 ha h
    have hp5 : I (path d 5) := h₃.resolve_left fun h =>
      independent _ _ (by simp [Fin.ext_iff, path]) h3 hp3 h
    exact independent _ _ (by simp [Fin.ext_iff, path, terminal]; omega) h5 hp5 hd

private def port (e n w s : Bool) (d : Fin 4) : Bool :=
  match d.val with
  | 0 => e
  | 1 => n
  | 2 => w
  | _ => s

private def tileChoice (a : Fin 4) (ports : Fin 4 → Bool) (p : Pin) : Bool :=
  if p.val < 4 then p.val == a.val
  else if h : p.val < 8 then ports ⟨p.val - 4, by omega⟩
  else if h' : p.val < 32 then
    let selected := ports ⟨(p.val - 8) / 6, by omega⟩
    if p.val % 2 = 0 then selected else !selected
  else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
-- The finite check enumerates segment pairs for each central state and set of selected ports.
private theorem tileChoice_independent :
    ∀ (b : Bool) (a : Fin 4) (e n w s : Bool),
    (b = true → a ≠ 1) →
    (∀ d, port e n w s d = true → ¬ blocked d a) →
    ∀ p q, p ≠ q → tileChoice a (port e n w s) p = true →
      tileChoice a (port e n w s) q = true → ¬ meet (shape b p) (shape b q) := by
  decide +kernel

/-- Idle slots are isolated, even in the tiles with boundary segments. -/
private def idle (p : Pin) : ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let x := 2 + 3 * (p.val % 11)
  let y := 2 + 3 * (p.val / 11)
  ((x, y), (x + 1, y))

private def westShape (odd : Bool) (p : Pin) : ((ℕ × ℕ) × (ℕ × ℕ)) :=
  match p.val with
  | 0 => ((50, 50), (100, 50))
  | 1 => if odd then ((50, 0), (50, 80)) else ((50, 20), (50, 100))
  | _ => idle p

private def southSide (right : Bool) (p : Pin) : ((ℕ × ℕ) × (ℕ × ℕ)) :=
  match p.val with
  | 0 => ((50, 62), (50, 100))
  | 1 => if right then ((0, 50), (50, 50)) else ((50, 50), (100, 50))
  | 2 => ((50, 50), (50, 62))
  | _ => idle p

/-- Each of the three Boolean flags blocks one of the three clause choices. -/
private def southMiddle (blocked : ℕ) (p : Pin) : ((ℕ × ℕ) × (ℕ × ℕ)) :=
  match p.val with
  | 0 => ((0, 50), (50, 50))
  | 1 => ((50, 50), (50, 75))
  | 2 => ((50, 50), (100, 50))
  | 3 => ((50, 75), (50, 100))
  | 4 => if blocked.testBit 0 then ((25, 49), (25, 50)) else idle p
  | 5 => if blocked.testBit 1 then ((49, 60), (50, 60)) else idle p
  | 6 => if blocked.testBit 2 then ((75, 49), (75, 50)) else idle p
  | _ => idle p

private def layout (m : Fin 17) (p : Pin) : ((ℕ × ℕ) × (ℕ × ℕ)) :=
  match m.val with
  | 0 => shape false p
  | 1 => shape true p
  | 2 => westShape false p
  | 3 => westShape true p
  | 4 => if p = 0 then ((0, 50), (10, 50)) else idle p
  | 5 => if p = 0 then ((50, 0), (50, 10)) else idle p
  | 6 => southSide false p
  | 7 => southSide true p
  | 16 => idle p
  | k => southMiddle (k - 8) p

private def boundary (m : Fin 17) (d : Fin 4) : Option Pin :=
  match m.val, d.val with
  | 0, _ | 1, _ => some (terminal d)
  | 2, 0 | 3, 0 | 5, 3 | 4, 2 => some 0
  | 2, 1 | 3, 3 | 6, 0 | 7, 2 => some 1
  | 6, 1 | 7, 1 => some 0
  | 16, _ => none
  | k, 0 => if 8 ≤ k then some 2 else none
  | k, 1 => if 8 ≤ k then some 3 else none
  | k, 2 => if 8 ≤ k then some 0 else none
  | _, _ => none

private theorem layout_size :
    ∀ (m : Fin 17) (p : Pin), (layout m p).1 ≤ (layout m p).2 ∧
      (layout m p).2.1 ≤ 100 ∧ (layout m p).2.2 ≤ 100 := by
  decide +kernel

private theorem layout_proper (m : Fin 17) (p : Pin) :
    (layout m p).1 < (layout m p).2 ∧
      ((layout m p).1.1 = (layout m p).2.1 ∨ (layout m p).1.2 = (layout m p).2.2) := by
  rw [Prod.lt_iff]
  revert m p
  decide +kernel

private def faceGeometry (s : ((ℕ × ℕ) × (ℕ × ℕ))) (east north west south : Bool) : Prop :=
  (if east then s.1.1 < 100 ∧ s.2 = (100, 50) ∧ s.1.2 = 50 else s.2.1 < 100) ∧
  (if north then s.1.2 < 100 ∧ s.2 = (50, 100) ∧ s.1.1 = 50 else s.2.2 < 100) ∧
  (if west then 0 < s.2.1 ∧ s.1 = (0, 50) ∧ s.2.2 = 50 else 0 < s.1.1) ∧
  (if south then 0 < s.2.2 ∧ s.1 = (50, 0) ∧ s.2.1 = 50 else 0 < s.1.2)

private instance instDecidableFaceGeometry (s : ((ℕ × ℕ) × (ℕ × ℕ))) (e n w d : Bool) :
    Decidable (faceGeometry s e n w d) := by
  unfold faceGeometry
  infer_instance

private theorem layout_faces : ∀ (m : Fin 17) (p : Pin), faceGeometry (layout m p)
    (boundary m 0 == some p) (boundary m 1 == some p)
    (boundary m 2 == some p) (boundary m 3 == some p) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
-- This finite check covers each of the border and interior layouts.
private theorem layout_endpointMeet :
    ∀ (m : Fin 17) (p q : Pin), p ≠ q → endpointMeet (layout m p) (layout m q) := by
  decide +kernel

private def translate (x y : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (100 * x + p.1, 100 * y + p.2)

private def place (x y : ℕ) (s : ((ℕ × ℕ) × (ℕ × ℕ))) : ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (translate x y s.1, translate x y s.2)

private theorem meet_place (x y : ℕ) (s t : ((ℕ × ℕ) × (ℕ × ℕ))) :
    meet (place x y s) (place x y t) ↔ meet s t := by
  simp [meet, lowerCorner, upperCorner, place, translate, Prod.le_def, max_le_iff, le_min_iff]

private theorem place_endpointMeet (x y : ℕ) {s t : ((ℕ × ℕ) × (ℕ × ℕ))} (h : endpointMeet s t) :
    endpointMeet (place x y s) (place x y t) := by
  have hl : lowerCorner (place x y s) (place x y t) = translate x y (lowerCorner s t) := by
    apply Prod.ext <;> simp only [place, translate, lowerCorner] <;> omega
  have hu : upperCorner (place x y s) (place x y t) = translate x y (upperCorner s t) := by
    apply Prod.ext <;> simp only [place, translate, upperCorner] <;> omega
  intro hm
  obtain ⟨he, hs | hs | hs | hs⟩ := h ((meet_place x y s t).1 hm)
  all_goals
    refine ⟨by rw [hl, hu, he], ?_⟩
  · exact Or.inl (by rw [hl, hs]; rfl)
  · exact Or.inr (Or.inl (by rw [hl, hs]; rfl))
  · exact Or.inr (Or.inr (Or.inl (by rw [hl, hs]; rfl)))
  · exact Or.inr (Or.inr (Or.inr (by rw [hl, hs]; rfl)))

private theorem interior_box {m : Fin 17} {p : Pin} {x y : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ PartitionIntoCliquesBZeroCPG.interiorPoints (place x y (layout m p))) :
    200 * x < z.1 ∧ z.1 < 200 * (x + 1) ∧
      200 * y < z.2 ∧ z.2 < 200 * (y + 1) := by
  let s := layout m p
  obtain ⟨⟨hlo, hhi⟩, hz'⟩ := hz
  change (2 * (100 * x + s.1.1) ≤ z.1 ∧ 2 * (100 * y + s.1.2) ≤ z.2) at hlo
  change (z.1 ≤ 2 * (100 * x + s.2.1) ∧ z.2 ≤ 2 * (100 * y + s.2.2)) at hhi
  obtain ⟨h₁, hx, hy⟩ := layout_size m p
  have hface := layout_faces m p
  change faceGeometry s _ _ _ _ at hface
  obtain ⟨he, hn, hw, hs⟩ := hface
  have hne₁ : z ≠ (2 * (100 * x + s.1.1), 2 * (100 * y + s.1.2)) :=
    fun h => hz' (Or.inl h)
  have hne₂ : z ≠ (2 * (100 * x + s.2.1), 2 * (100 * y + s.2.2)) :=
    fun h => hz' (Or.inr h)
  have extPoint {u v : ℕ} (h1 : z.1 = u) (h2 : z.2 = v) : z = (u, v) := Prod.ext h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h
    apply hne₁
    split at hw
    · have h0 := congrArg Prod.fst hw.2.1
      have h50 := congrArg Prod.snd hw.2.1
      exact extPoint (by omega) (by omega)
    · omega
  · by_contra h
    apply hne₂
    split at he
    · have h100 := congrArg Prod.fst he.2.1
      have h50 := congrArg Prod.snd he.2.1
      exact extPoint (by omega) (by omega)
    · omega
  · by_contra h
    apply hne₁
    split at hs
    · have h50 := congrArg Prod.fst hs.2.1
      have h0 := congrArg Prod.snd hs.2.1
      exact extPoint (by omega) (by omega)
    · omega
  · by_contra h
    apply hne₂
    split at hn
    · have h50 := congrArg Prod.fst hn.2.1
      have h100 := congrArg Prod.snd hn.2.1
      exact extPoint (by omega) (by omega)
    · omega

private theorem tiles_interior {p q : Pin} {x y x' y' : ℕ} {m n : Fin 17}
    (hne : x ≠ x' ∨ y ≠ y') :
    PartitionIntoCliquesBZeroCPG.interiorPoints (place x y (layout m p)) ∩
      PartitionIntoCliquesBZeroCPG.interiorPoints (place x' y' (layout n q)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hp, hq⟩
  have hp' := interior_box hp
  have hq' := interior_box hq
  rcases hne with hne | hne <;> omega

private theorem meet_comm (s t : ((ℕ × ℕ) × (ℕ × ℕ))) : meet s t ↔ meet t s := by
  simp only [meet_iff, Set.inter_comm]

private theorem meet_components {s t : ((ℕ × ℕ) × (ℕ × ℕ))} :
    meet s t ↔ s.1.1 ≤ s.2.1 ∧ s.1.1 ≤ t.2.1 ∧ t.1.1 ≤ s.2.1 ∧ t.1.1 ≤ t.2.1 ∧
      s.1.2 ≤ s.2.2 ∧ s.1.2 ≤ t.2.2 ∧ t.1.2 ≤ s.2.2 ∧ t.1.2 ≤ t.2.2 := by
  simp only [meet, lowerCorner, upperCorner, Prod.le_def, max_le_iff, le_min_iff]
  tauto

/-- An eastward contact between distinct tiles must use the two horizontal boundary slots. -/
private theorem meet_east {x y x' y' : ℕ} {m n : Fin 17} {p q : Pin} (hx : x < x') :
    meet (place x y (layout m p)) (place x' y' (layout n q)) ↔
      x' = x + 1 ∧ y' = y ∧ boundary m 0 = some p ∧ boundary n 2 = some q := by
  let s := layout m p
  let t := layout n q
  have hs := layout_size m p
  have ht := layout_size n q
  have hsf := (layout_faces m p).1
  have htf := (layout_faces n q).2.2.1
  change (if boundary m 0 == some p then
    s.1.1 < 100 ∧ s.2 = (100, 50) ∧ s.1.2 = 50 else s.2.1 < 100) at hsf
  change (if boundary n 2 == some q then
    0 < t.2.1 ∧ t.1 = (0, 50) ∧ t.2.2 = 50 else 0 < t.1.1) at htf
  change s.1 ≤ s.2 ∧ s.2.1 ≤ 100 ∧ s.2.2 ≤ 100 at hs
  change t.1 ≤ t.2 ∧ t.2.1 ≤ 100 ∧ t.2.2 ≤ 100 at ht
  change meet (place x y s) (place x' y' t) ↔ _
  clear_value s t
  simp only [Prod.le_def] at hs ht
  rw [meet_components]
  simp only [place, translate]
  by_cases he' : boundary m 0 = some p <;> by_cases hw' : boundary n 2 = some q <;>
    simp [he', hw', Prod.ext_iff] at hsf htf ⊢ <;> omega

/-- A northward contact between distinct tiles must use the two vertical boundary slots. -/
private theorem meet_north {x y x' y' : ℕ} {m n : Fin 17} {p q : Pin} (hy : y < y') :
    meet (place x y (layout m p)) (place x' y' (layout n q)) ↔
      x' = x ∧ y' = y + 1 ∧ boundary m 1 = some p ∧ boundary n 3 = some q := by
  let s := layout m p
  let t := layout n q
  have hs := layout_size m p
  have ht := layout_size n q
  have hsf := (layout_faces m p).2.1
  have htf := (layout_faces n q).2.2.2
  change (if boundary m 1 == some p then
    s.1.2 < 100 ∧ s.2 = (50, 100) ∧ s.1.1 = 50 else s.2.2 < 100) at hsf
  change (if boundary n 3 == some q then
    0 < t.2.2 ∧ t.1 = (50, 0) ∧ t.2.1 = 50 else 0 < t.1.2) at htf
  change s.1 ≤ s.2 ∧ s.2.1 ≤ 100 ∧ s.2.2 ≤ 100 at hs
  change t.1 ≤ t.2 ∧ t.2.1 ≤ 100 ∧ t.2.2 ≤ 100 at ht
  change meet (place x y s) (place x' y' t) ↔ _
  clear_value s t
  simp only [Prod.le_def] at hs ht
  rw [meet_components]
  simp only [place, translate]
  by_cases he' : boundary m 1 = some p <;> by_cases hw' : boundary n 3 = some q <;>
    simp [he', hw', Prod.ext_iff] at hsf htf ⊢ <;> omega

open Cslib.Complexity.Karp (pairs mem_pairs pairs_nodup)

private def ascendingPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter (i < ·)).map (i, ·)

private theorem ascendingPairs_perm (n : ℕ) : (ascendingPairs n).Perm (pairs n) := by
  apply List.Perm.flatMap_left
  intro i _
  exact (((List.reverse_perm (List.range n)).symm).filter _).map _

private theorem mem_ascendingPairs {n u v : ℕ} :
    (u, v) ∈ ascendingPairs n ↔ u < v ∧ v < n :=
  (ascendingPairs_perm _).mem_iff.trans mem_pairs

private def contactEdges {n : ℕ} (P : Fin n → ((ℕ × ℕ) × (ℕ × ℕ))) : List (ℕ × ℕ) :=
  (ascendingPairs n).filter fun (u, v) =>
    if h : u < n ∧ v < n then decide (meet (P ⟨u, h.1⟩) (P ⟨v, h.2⟩)) else false

private abbrev contactInstance {n : ℕ} (P : Fin n → ((ℕ × ℕ) × (ℕ × ℕ))) (k : ℕ) :
    IndependentSetBZeroCPGInstance := (n, contactEdges P, k)

private theorem contactEdges_mem {n : ℕ} {P : Fin n → ((ℕ × ℕ) × (ℕ × ℕ))} {u v : Fin n} :
    (u.val, v.val) ∈ contactEdges P ↔ u.val < v.val ∧ meet (P u) (P v) := by
  simp [contactEdges, u.isLt, v.isLt, mem_ascendingPairs]

private theorem contactGraph_adj {n k : ℕ} {P : Fin n → ((ℕ × ℕ) × (ℕ × ℕ))} {u v : Fin n} :
    (Graph (contactInstance P k)).Adj u v ↔ u ≠ v ∧ meet (P u) (P v) := by
  change (u ≠ v ∧ ((u.val, v.val) ∈ contactEdges P ∨ (v.val, u.val) ∈ contactEdges P)) ↔ _
  rw [contactEdges_mem, contactEdges_mem, meet_comm (P v) (P u), ← or_and_right]
  constructor
  · exact fun ⟨hne, _, hm⟩ => ⟨hne, hm⟩
  · intro ⟨hne, hm⟩
    exact ⟨hne, lt_or_gt_of_ne (fun h => hne (Fin.ext h)), hm⟩

private theorem contact_wellFormed {n k : ℕ} (P : Fin n → ((ℕ × ℕ) × (ℕ × ℕ)))
    (proper : ∀ v, (P v).1 < (P v).2 ∧
      ((P v).1.1 = (P v).2.1 ∨ (P v).1.2 = (P v).2.2))
    (separated : ∀ u v, u ≠ v →
      PartitionIntoCliquesBZeroCPG.interiorPoints (P u) ∩
        PartitionIntoCliquesBZeroCPG.interiorPoints (P v) = ∅)
    (hk : 0 < k) (hkn : k ≤ n) : WellFormed (contactInstance P k) := by
  refine ⟨⟨((ascendingPairs_perm n).nodup_iff.mpr (pairs_nodup n)).filter _, ?_⟩,
    ⟨P, proper, separated, ?_⟩, hk, hkn⟩
  · rintro ⟨u, v⟩ huv
    have b := mem_ascendingPairs.1 (List.mem_of_mem_filter huv)
    refine ⟨b.1.trans b.2, b.2, b.1.ne, fun hvu => ?_⟩
    exact b.1.not_gt ((mem_ascendingPairs.1 (List.mem_of_mem_filter hvu)).1)
  · intro u v huv
    simp [contactGraph_adj, huv, meet_iff]

private def occupied {n : ℕ} (key : Fin n → ℕ × ℕ) : Finset (ℕ × ℕ) :=
  Finset.univ.image key

private theorem independent_iff_pick {n : ℕ} (P : Fin n → ((ℕ × ℕ) × (ℕ × ℕ))) (key : Fin n → ℕ × ℕ)
    (onSegment : ∀ v, key v ∈ Set.Icc (P v).1 (P v).2) :
    IndependentSetBZeroCPGFeasible (contactInstance P (occupied key).card) ↔
      ∃ pick : (occupied key) → Fin n,
        (∀ g, key (pick g) = g.val) ∧ Pairwise (fun g h => ¬ meet (P (pick g)) (P (pick h))) := by
  classical
  constructor
  · rintro ⟨s, hs, hi⟩
    have hinj : Set.InjOn key (s : Set (Fin n)) := by
      intro v hv w hw he
      by_contra hne
      exact hi hv hw hne (contactGraph_adj.2 ⟨hne,
        meet_iff.2 ⟨key v, onSegment v, he.symm ▸ onSegment w⟩⟩)
    have hsub : s.image key ⊆ occupied key := Finset.image_subset_image (Finset.subset_univ _)
    have heq : s.image key = occupied key := Finset.eq_of_subset_of_card_le hsub
      (by rwa [Finset.card_image_of_injOn hinj])
    have pickable (g : occupied key) : ∃ v ∈ s, key v = g.val :=
      Finset.mem_image.1 (heq.symm ▸ g.property)
    choose pick hp hkey using pickable
    refine ⟨pick, hkey, fun g h hne ht => ?_⟩
    have hn : pick g ≠ pick h := fun hgh =>
      hne (Subtype.ext ((hkey g).symm.trans ((congrArg key hgh).trans (hkey h))))
    exact hi (hp g) (hp h) hn (contactGraph_adj.2 ⟨hn, ht⟩)
  · rintro ⟨pick, hkey, hi⟩
    have hinj : Function.Injective pick := fun _ _ h =>
      Subtype.ext ((hkey _).symm.trans ((congrArg key h).trans (hkey _)))
    refine ⟨Finset.univ.image pick, ?_, ?_⟩
    · simp [Finset.card_image_of_injective _ hinj]
    · intro v hv w hw hne hadj
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hw
      exact hi (hne ∘ congrArg pick) (contactGraph_adj.1 hadj).2

private def sidePoint (d : Fin 4) : ℕ × ℕ := turn d (100, 50)

private def cellKey (b : Bool) (p : Pin) : ℕ × ℕ :=
  if p.val < 4 then (50, 50)
  else if h : p.val < 8 then sidePoint ⟨p.val - 4, by omega⟩
  else if h' : p.val < 32 then
    let d : Fin 4 := ⟨(p.val - 8) / 6, by omega⟩
    let j := (p.val - 8) % 6
    turn d (if j < 2 then (87, 50) else if j < 4 then (90, 70) else (97, 55))
  else (shape b p).1

private def localKey (m : Fin 17) (p : Pin) : ℕ × ℕ :=
  match m.val, p.val with
  | 0, _ => cellKey false p
  | 1, _ => cellKey true p
  | 2, 0 | 3, 0 => sidePoint 0
  | 2, 1 => sidePoint 1
  | 3, 1 | 5, 0 => sidePoint 3
  | 4, 0 => sidePoint 2
  | 6, 0 | 7, 0 => sidePoint 1
  | 6, 1 | 6, 2 | 7, 1 | 7, 2 => (50, 50)
  | 16, _ => (layout m p).1
  | k, j => if 8 ≤ k then
      if j < 3 then (50, 50) else if j = 3 then sidePoint 1 else (layout m p).1
    else (layout m p).1

private theorem localKey_mem : ∀ (m : Fin 17) (p : Pin), localKey m p ∈
    Set.Icc (layout m p).1 (layout m p).2 := by
  change ∀ (m : Fin 17) (p : Pin), (layout m p).1 ≤ localKey m p ∧
    localKey m p ≤ (layout m p).2
  decide +kernel

private def banBit (φ : CNF) (r c : ℕ) : Bool :=
  match literalAt φ (r / 2), literalAt φ c with
  | some (u, _), some (v, sign) => u == v && sign == decide (r % 2 = 1)
  | _, _ => false

private theorem banBit_true (φ : CNF) (r c : ℕ) : banBit φ r c = true ↔ bans φ r c := by
  unfold banBit bans
  cases h : literalAt φ (r / 2) with
  | none => simp
  | some v =>
    cases h' : literalAt φ c with
    | none => simp
    | some w =>
      rcases v with ⟨u, t⟩
      rcases w with ⟨v, s⟩
      simp [eq_comm (a := u)]

private def mask (p q r : Bool) : ℕ := p.toNat + 2 * q.toNat + 4 * r.toNat

private def clauseMode (φ : CNF) (c : ℕ) : Fin 17 :=
  if c % 3 = 0 then 6 else if c % 3 = 2 then 7 else
    let i := c / 3
    let b := mask (literalAt φ (3 * i)).isNone
      (literalAt φ (3 * i + 1)).isNone (literalAt φ (3 * i + 2)).isNone
    ⟨8 + b, by
      dsimp [b, mask]
      have ha := Bool.toNat_le ((literalAt φ (3 * i)).isNone)
      have hb := Bool.toNat_le ((literalAt φ (3 * i + 1)).isNone)
      have hc := Bool.toNat_le ((literalAt φ (3 * i + 2)).isNone)
      omega⟩

private def boardMode (φ : CNF) (x y : ℕ) : Fin 17 :=
  if x = 0 then
    if 0 < y ∧ y ≤ 6 * φ.length then if y % 2 = 1 then 2 else 3 else 16
  else if y = 0 then
    if x ≤ 3 * φ.length then clauseMode φ (x - 1) else 16
  else if x ≤ 3 * φ.length ∧ y ≤ 6 * φ.length then
    if banBit φ (y - 1) (x - 1) then 1 else 0
  else if x = 3 * φ.length + 1 ∧ y ≤ 6 * φ.length then 4
  else if y = 6 * φ.length + 1 ∧ x ≤ 3 * φ.length then 5
  else 16

private abbrev Board (m : ℕ) := Fin (3 * m + 2) × Fin (6 * m + 2) × Pin

private def boardIndex (m : ℕ) :
    Board m ≃ Fin ((3 * m + 2) * ((6 * m + 2) * 33)) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

private def boardSegment (φ : CNF) (v : Board φ.length) : ((ℕ × ℕ) × (ℕ × ℕ)) :=
  place v.1 v.2.1 (layout (boardMode φ v.1 v.2.1) v.2.2)

private def boardKey (φ : CNF) (v : Board φ.length) : ℕ × ℕ :=
  translate v.1 v.2.1 (localKey (boardMode φ v.1 v.2.1) v.2.2)

private theorem boardKey_mem (φ : CNF) (v : Board φ.length) :
    boardKey φ v ∈ Set.Icc (boardSegment φ v).1 (boardSegment φ v).2 := by
  have h := localKey_mem (boardMode φ v.1 v.2.1) v.2.2
  simpa [boardKey, boardSegment, place, translate, Prod.le_def] using h

private theorem board_proper (φ : CNF) (v : Board φ.length) :
    (boardSegment φ v).1 < (boardSegment φ v).2 ∧
      ((boardSegment φ v).1.1 = (boardSegment φ v).2.1 ∨
        (boardSegment φ v).1.2 = (boardSegment φ v).2.2) := by
  have h := layout_proper (boardMode φ v.1 v.2.1) v.2.2
  simpa [boardSegment, place, translate, Prod.lt_iff] using h

private theorem board_separated (φ : CNF) {v w : Board φ.length} (hne : v ≠ w) :
    PartitionIntoCliquesBZeroCPG.interiorPoints (boardSegment φ v) ∩
      PartitionIntoCliquesBZeroCPG.interiorPoints (boardSegment φ w) = ∅ := by
  rcases v with ⟨x, y, p⟩
  rcases w with ⟨x', y', q⟩
  by_cases hx : x = x'
  · subst x'
    by_cases hy : y = y'
    · subst y'
      have hpq : p ≠ q := fun h => hne (by rw [h])
      exact disjointInterior (place_endpointMeet _ _ (layout_endpointMeet _ _ _ hpq))
    · exact tiles_interior (Or.inr (fun h => hy (Fin.ext h)))
  · exact tiles_interior (Or.inl (fun h => hx (Fin.ext h)))

/-- The contact graph of the formula's grid, with one required choice per designated point. -/
private def gridInstance (φ : CNF) : IndependentSetBZeroCPGInstance :=
  let idx := (boardIndex φ.length).symm
  contactInstance (boardSegment φ ∘ idx) (occupied (boardKey φ ∘ idx)).card

/-- The grid instance has a straight-segment model and a positive bound at most its order. -/
private theorem gridInstance_wellFormed (φ : CNF) : WellFormed (gridInstance φ) := by
  let idx := (boardIndex φ.length).symm
  change WellFormed (contactInstance (boardSegment φ ∘ idx) (occupied (boardKey φ ∘ idx)).card)
  apply contact_wellFormed _ (fun v => board_proper φ (idx v))
    (fun _ _ h => board_separated φ (idx.injective.ne h))
  · apply Finset.card_pos.mpr
    exact ⟨boardKey φ (idx 0), Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  · exact (Finset.card_image_le).trans (by simp)

private structure Saturated (φ : CNF) where
  chosen : Board φ.length → Prop
  independent : ∀ v w, v ≠ w → chosen v → chosen w →
    ¬ meet (boardSegment φ v) (boardSegment φ w)
  covers : ∀ v, ∃ w, chosen w ∧ boardKey φ w = boardKey φ v

private theorem gridInstance_feasible_iff (φ : CNF) :
    IndependentSetBZeroCPGFeasible (gridInstance φ) ↔ Nonempty (Saturated φ) := by
  classical
  let idx := boardIndex φ.length
  refine (independent_iff_pick (boardSegment φ ∘ idx.symm) (boardKey φ ∘ idx.symm)
    (fun v => boardKey_mem φ (idx.symm v))).trans ?_
  constructor
  · rintro ⟨pick, hkey, hi⟩
    refine ⟨⟨fun v => ∃ g, v = idx.symm (pick g), ?_, ?_⟩⟩
    · rintro _ _ hne ⟨g, rfl⟩ ⟨h, rfl⟩
      exact hi (fun e => hne (congrArg (idx.symm ∘ pick) e))
    · intro v
      let g : occupied (boardKey φ ∘ idx.symm) :=
        ⟨boardKey φ v, Finset.mem_image.2 ⟨idx v, Finset.mem_univ _, by simp⟩⟩
      exact ⟨idx.symm (pick g), ⟨g, rfl⟩, hkey g⟩
  · rintro ⟨s⟩
    have avail (g : occupied (boardKey φ ∘ idx.symm)) :
        ∃ v : Board φ.length, s.chosen v ∧ boardKey φ v = g.val := by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 g.property
      exact (s.covers (idx.symm a)).imp fun v hv => ⟨hv.1, hv.2.trans ha⟩
    choose chooseVertex hchoose hkey using avail
    refine ⟨idx ∘ chooseVertex, ?_, ?_⟩
    · intro g
      simpa using hkey g
    · intro g h hne
      have h₀ : chooseVertex g ≠ chooseVertex h := fun he =>
        hne (Subtype.ext ((hkey g).symm.trans ((congrArg (boardKey φ) he).trans (hkey h))))
      simpa using s.independent _ _ h₀ (hchoose g) (hchoose h)

private theorem key_bounds (m : Fin 17) (p : Pin) :
    (localKey m p).1 ≤ 100 ∧ (localKey m p).2 ≤ 100 :=
  ⟨(localKey_mem _ _).2.1.trans (layout_size m p).2.1,
    (localKey_mem _ _).2.2.trans (layout_size m p).2.2⟩

private theorem local_cover_of_inside {φ : CNF} (s : Saturated φ)
    (x : Fin (3 * φ.length + 2)) (y : Fin (6 * φ.length + 2)) (p : Pin)
    (hx₁ : 0 < (localKey (boardMode φ x y) p).1)
    (hx₂ : (localKey (boardMode φ x y) p).1 < 100)
    (hy₁ : 0 < (localKey (boardMode φ x y) p).2)
    (hy₂ : (localKey (boardMode φ x y) p).2 < 100) :
    ∃ q, s.chosen (x, y, q) ∧
      localKey (boardMode φ x y) q = localKey (boardMode φ x y) p := by
  obtain ⟨⟨x', y', q⟩, hq, he⟩ := s.covers (x, y, p)
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  simp only [boardKey, translate] at ex ey
  have hb := key_bounds (boardMode φ x' y') q
  have hxx' : x' = x := Fin.ext (by omega)
  have hyy' : y' = y := Fin.ext (by omega)
  subst x' y'
  exact ⟨q, hq, Prod.ext (Nat.add_left_cancel ex) (Nat.add_left_cancel ey)⟩

private theorem mode_interior {φ : CNF} {x y : ℕ}
    (hx : 0 < x) (hw : x ≤ 3 * φ.length) (hy : 0 < y) (hh : y ≤ 6 * φ.length) :
    boardMode φ x y = if banBit φ (y - 1) (x - 1) then 1 else 0 := by
  simp [boardMode, hx.ne', hw, hy.ne', hh]

private theorem mode_west {φ : CNF} {y : ℕ} (hy : 0 < y) (hh : y ≤ 6 * φ.length) :
    boardMode φ 0 y = if y % 2 = 1 then 2 else 3 := by
  simp [boardMode, hy, hh]

private theorem mode_bottom {φ : CNF} {x : ℕ} (hx : 0 < x) (hw : x ≤ 3 * φ.length) :
    boardMode φ x 0 = clauseMode φ (x - 1) := by
  simp [boardMode, hx.ne', hw]

private def cellMode (b : Bool) : Fin 17 := if b then 1 else 0

private theorem cellMode_shape (b : Bool) (p : Pin) : layout (cellMode b) p = shape b p := by
  cases b <;> rfl

private theorem cellMode_boundary (b : Bool) (d : Fin 4) :
    boundary (cellMode b) d = some (terminal d) := by
  cases b <;> rfl

private theorem cellMode_key (b : Bool) (p : Pin) : localKey (cellMode b) p = cellKey b p := by
  cases b <;> rfl

private theorem armKey_class : ∀ (b : Bool) (p : Pin),
    cellKey b p = (50, 50) ↔ p.val < 4 := by
  decide +kernel

private theorem pathKey_class : ∀ (b : Bool) (d : Fin 4) (i : Fin 3) (p : Pin),
    cellKey b p = cellKey b (path d ⟨2 * i.val, by omega⟩) ↔
      p = path d ⟨2 * i.val, by omega⟩ ∨ p = path d ⟨2 * i.val + 1, by omega⟩ := by
  decide +kernel

private theorem pathKey_inside : ∀ (b : Bool) (d : Fin 4) (i : Fin 3),
    let k := cellKey b (path d ⟨2 * i.val, by omega⟩)
    0 < k.1 ∧ k.1 < 100 ∧ 0 < k.2 ∧ k.2 < 100 := by
  decide +kernel

private theorem blockerKey_class : ∀ (b : Bool) (p : Pin),
    cellKey b p = cellKey b blocker ↔ p = blocker := by
  decide +kernel

private theorem armKey (b : Bool) (a : Fin 4) : cellKey b (arm a) = (50, 50) :=
  (armKey_class _ _).2 a.isLt

private theorem terminalKey (b : Bool) (d : Fin 4) :
    cellKey b (terminal d) = sidePoint d := by
  revert b d
  decide +kernel

private theorem blockerKey_inside : ∀ (b : Bool),
    let k := cellKey b blocker
    0 < k.1 ∧ k.1 < 100 ∧ 0 < k.2 ∧ k.2 < 100 := by
  decide +kernel

private theorem Saturated.chooseArm {φ : CNF} (s : Saturated φ)
    {x : Fin (3 * φ.length + 2)} {y : Fin (6 * φ.length + 2)} {b : Bool}
    (hb : boardMode φ x y = cellMode b) : ∃ a : Fin 4, s.chosen (x, y, arm a) := by
  obtain ⟨p, hp, hk⟩ := local_cover_of_inside s x y (arm 0)
    (by simp [hb, cellMode_key, armKey]) (by simp [hb, cellMode_key, armKey])
    (by simp [hb, cellMode_key, armKey]) (by simp [hb, cellMode_key, armKey])
  have h := (armKey_class b p).1 (by simpa [hb, cellMode_key, armKey] using hk)
  exact ⟨⟨p, h⟩, hp⟩

private theorem Saturated.choosePath {φ : CNF} (s : Saturated φ)
    {x : Fin (3 * φ.length + 2)} {y : Fin (6 * φ.length + 2)} {b : Bool}
    (hb : boardMode φ x y = cellMode b) (d : Fin 4) (i : Fin 3) :
    s.chosen (x, y, path d ⟨2 * i.val, by omega⟩) ∨
      s.chosen (x, y, path d ⟨2 * i.val + 1, by omega⟩) := by
  obtain ⟨hx, hx', hy, hy'⟩ := pathKey_inside b d i
  obtain ⟨p, hp, hk⟩ := local_cover_of_inside s x y (path d ⟨2 * i.val, by omega⟩)
    (by simpa [hb, cellMode_key] using hx) (by simpa [hb, cellMode_key] using hx')
    (by simpa [hb, cellMode_key] using hy) (by simpa [hb, cellMode_key] using hy')
  rcases (pathKey_class b d i p).1 (by simpa [hb, cellMode_key] using hk) with h | h
  · exact Or.inl (h ▸ hp)
  · exact Or.inr (h ▸ hp)

private theorem Saturated.chooseBlocker {φ : CNF} (s : Saturated φ)
    {x : Fin (3 * φ.length + 2)} {y : Fin (6 * φ.length + 2)} {b : Bool}
    (hb : boardMode φ x y = cellMode b) : s.chosen (x, y, blocker) := by
  obtain ⟨hx, hx', hy, hy'⟩ := blockerKey_inside b
  obtain ⟨p, hp, hk⟩ := local_cover_of_inside s x y blocker
    (by simpa [hb, cellMode_key] using hx) (by simpa [hb, cellMode_key] using hx')
    (by simpa [hb, cellMode_key] using hy) (by simpa [hb, cellMode_key] using hy')
  exact (blockerKey_class b p).1 (by simpa [hb, cellMode_key] using hk) ▸ hp

private theorem Saturated.localIndependent {φ : CNF} (s : Saturated φ)
    {x : Fin (3 * φ.length + 2)} {y : Fin (6 * φ.length + 2)} {p q : Pin}
    (hne : p ≠ q) (hm : meet (layout (boardMode φ x y) p) (layout (boardMode φ x y) q))
    (hp : s.chosen (x, y, p)) : ¬ s.chosen (x, y, q) :=
  fun hq => s.independent _ _ (fun h => hne (congrArg (fun v : Board φ.length => v.2.2) h))
    hp hq ((meet_place ..).2 hm)

private theorem Saturated.cell_terminal_available {φ : CNF} (s : Saturated φ)
    {x : Fin (3 * φ.length + 2)} {y : Fin (6 * φ.length + 2)} {b : Bool}
    (hb : boardMode φ x y = cellMode b) {a d : Fin 4}
    (ha : s.chosen (x, y, arm a)) (hd : s.chosen (x, y, terminal d)) :
    ¬ blocked d a := by
  refine terminal_available (b := b) (I := fun p => s.chosen (x, y, p)) ?_ ha hd
    (s.choosePath hb d 0) (s.choosePath hb d 1) (s.choosePath hb d 2)
  intro p q hne hm hp
  apply s.localIndependent hne _ hp
  simpa [hb, cellMode_shape] using hm

private theorem Saturated.not_banned_arm {φ : CNF} (s : Saturated φ)
    {x : Fin (3 * φ.length + 2)} {y : Fin (6 * φ.length + 2)}
    (hb : boardMode φ x y = cellMode true) : ¬ s.chosen (x, y, arm 1) := by
  intro h
  exact s.localIndependent (p := arm 1) (q := blocker) (by decide) (by
    simpa [hb, cellMode_shape] using blocker_contact) h (s.chooseBlocker hb)

private theorem key_incidence : ∀ (m : Fin 17) (p : Pin),
    ((localKey m p).1 = 100 → boundary m 0 = some p) ∧
    ((localKey m p).2 = 100 → boundary m 1 = some p) ∧
    ((localKey m p).1 = 0 → boundary m 2 = some p) ∧
    ((localKey m p).2 = 0 → boundary m 3 = some p) := by
  decide +kernel

private theorem Saturated.east {φ : CNF} (s : Saturated φ)
    {x x' : Fin (3 * φ.length + 2)} {y : Fin (6 * φ.length + 2)} {p q : Pin}
    (hx : x'.val = x.val + 1)
    (hp : localKey (boardMode φ x y) p = (100, 50))
    (hq : boundary (boardMode φ x' y) 2 = some q) :
    s.chosen (x, y, p) ∨ s.chosen (x', y, q) := by
  obtain ⟨⟨a, b, r⟩, hr, he⟩ := s.covers (x, y, p)
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  simp only [boardKey, translate, hp] at ex ey
  have hb := key_bounds (boardMode φ a b) r
  have hy : b = y := Fin.ext (by omega)
  subst b
  have hax : a = x ∨ a = x' := by
    have : a.val = x.val ∨ a.val = x'.val := by omega
    exact this.imp Fin.ext Fin.ext
  rcases hax with ha | ha
  · subst a
    have h₁ := (key_incidence _ _).1 (show (localKey (boardMode φ x y) r).1 = 100 by omega)
    have h₂ := (key_incidence _ _).1 (congrArg Prod.fst hp)
    exact Or.inl (Option.some.inj (h₁.symm.trans h₂) ▸ hr)
  · subst a
    have h₁ := (key_incidence _ _).2.2.1 (show (localKey (boardMode φ x' y) r).1 = 0 by omega)
    exact Or.inr (Option.some.inj (h₁.symm.trans hq) ▸ hr)

private theorem Saturated.north {φ : CNF} (s : Saturated φ)
    {x : Fin (3 * φ.length + 2)} {y y' : Fin (6 * φ.length + 2)} {p q : Pin}
    (hy : y'.val = y.val + 1)
    (hp : localKey (boardMode φ x y) p = (50, 100))
    (hq : boundary (boardMode φ x y') 3 = some q) :
    s.chosen (x, y, p) ∨ s.chosen (x, y', q) := by
  obtain ⟨⟨a, b, r⟩, hr, he⟩ := s.covers (x, y, p)
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  simp only [boardKey, translate, hp] at ex ey
  have hb := key_bounds (boardMode φ a b) r
  have hx : a = x := Fin.ext (by omega)
  subst a
  have hby : b = y ∨ b = y' := by
    have : b.val = y.val ∨ b.val = y'.val := by omega
    exact this.imp Fin.ext Fin.ext
  rcases hby with hb' | hb'
  · subst b
    have h₁ := (key_incidence _ _).2.1 (show (localKey (boardMode φ x y) r).2 = 100 by omega)
    have h₂ := (key_incidence _ _).2.1 (congrArg Prod.snd hp)
    exact Or.inl (Option.some.inj (h₁.symm.trans h₂) ▸ hr)
  · subst b
    have h₁ := (key_incidence _ _).2.2.2 (show (localKey (boardMode φ x y') r).2 = 0 by omega)
    exact Or.inr (Option.some.inj (h₁.symm.trans hq) ▸ hr)

private def cellX (φ : CNF) (c : ℕ) (hc : c < 3 * φ.length) : Fin (3 * φ.length + 2) :=
  ⟨c + 1, by omega⟩

private def cellY (φ : CNF) (r : ℕ) (hr : r < 6 * φ.length) : Fin (6 * φ.length + 2) :=
  ⟨r + 1, by omega⟩

private theorem cell_mode (φ : CNF) {r c : ℕ} (hr : r < 6 * φ.length) (hc : c < 3 * φ.length) :
    boardMode φ (cellX φ c hc) (cellY φ r hr) = cellMode (banBit φ r c) := by
  change boardMode φ (c + 1) (r + 1) = cellMode (banBit φ r c)
  rw [mode_interior (by omega) (by omega) (by omega) (by omega)]
  rfl

private theorem blocked_opposite : ∀ (a : Fin 4) (d : Fin 4), ¬ blocked d a ↔
    blocked ⟨(d.val + 2) % 4, Nat.mod_lt _ (by decide)⟩ a := by
  decide +kernel

private theorem blocked_pair : ∀ a : Fin 4, blocked 0 a → blocked 1 a → a = 1 := by
  decide +kernel

open Classical in
private noncomputable def cellState {φ : CNF} (s : Saturated φ) (r c : ℕ) : Fin 4 :=
  if h : r < 6 * φ.length ∧ c < 3 * φ.length then
    (s.chooseArm (cell_mode φ h.1 h.2)).choose
  else 3

private theorem cellState_chosen {φ : CNF} (s : Saturated φ)
    {r c : ℕ} (hr : r < 6 * φ.length) (hc : c < 3 * φ.length) :
    s.chosen (cellX φ c hc, cellY φ r hr, arm (cellState s r c)) := by
  simpa only [cellState, dite_eq_left (And.intro hr hc)] using
    (s.chooseArm (cell_mode φ hr hc)).choose_spec

private theorem cellState_not_both {φ : CNF} (s : Saturated φ) {r c : ℕ}
    (hr : r < 6 * φ.length) (hc : c < 3 * φ.length)
    (hx : blocked 0 (cellState s r c)) (hy : blocked 1 (cellState s r c)) :
    ¬ bans φ r c := by
  intro hb
  have hs : cellState s r c = 1 := blocked_pair _ hx hy
  have hm : boardMode φ (cellX φ c hc) (cellY φ r hr) = cellMode true := by
    rw [cell_mode, (banBit_true ..).2 hb]
  exact s.not_banned_arm hm (hs ▸ cellState_chosen s hr hc)

private theorem cellState_east {φ : CNF} (s : Saturated φ) {r c : ℕ}
    (hr : r < 6 * φ.length) (hc' : c + 1 < 3 * φ.length)
    (hb : blocked 0 (cellState s r c)) : blocked 0 (cellState s r (c + 1)) := by
  let hc : c < 3 * φ.length := by omega
  have hport := s.east (x := cellX φ c hc) (x' := cellX φ (c + 1) hc') (y := cellY φ r hr)
    (p := terminal 0) (q := terminal 2) rfl
    (by rw [cell_mode, cellMode_key, terminalKey]; rfl) (by rw [cell_mode, cellMode_boundary])
  have hw := hport.resolve_left fun h =>
    s.cell_terminal_available (cell_mode φ hr hc) (cellState_chosen s hr hc) h hb
  exact (blocked_opposite _ 2).1
    (s.cell_terminal_available (cell_mode φ hr hc') (cellState_chosen s hr hc') hw)

private theorem cellState_north {φ : CNF} (s : Saturated φ) {r c : ℕ}
    (hr' : r + 1 < 6 * φ.length) (hc : c < 3 * φ.length)
    (hb : blocked 1 (cellState s r c)) : blocked 1 (cellState s (r + 1) c) := by
  let hr : r < 6 * φ.length := by omega
  have hport := s.north (x := cellX φ c hc) (y := cellY φ r hr) (y' := cellY φ (r + 1) hr')
    (p := terminal 1) (q := terminal 3) rfl
    (by rw [cell_mode, cellMode_key, terminalKey]; rfl) (by rw [cell_mode, cellMode_boundary])
  have hw := hport.resolve_left fun h =>
    s.cell_terminal_available (cell_mode φ hr hc) (cellState_chosen s hr hc) h hb
  exact (blocked_opposite _ 3).1
    (s.cell_terminal_available (cell_mode φ hr' hc) (cellState_chosen s hr' hc) hw)

private theorem west_contact : ∀ (o : Bool), meet (westShape o 1) (westShape o 0) := by
  decide +kernel

private theorem west_activates {φ : CNF} (s : Saturated φ) {r : ℕ}
    (hr : r < 6 * φ.length) (hc : 0 < 3 * φ.length)
    (hs : s.chosen (0, cellY φ r hr, 1)) : blocked 0 (cellState s r 0) := by
  let y := cellY φ r hr
  have hm : boardMode φ 0 y = if (r + 1) % 2 = 1 then 2 else 3 :=
    mode_west (by dsimp [y, cellY]; omega) (by dsimp [y, cellY]; omega)
  have hk : localKey (boardMode φ 0 y) 0 = (100, 50) := by
    rw [hm]
    split <;> rfl
  have ht := s.east (x := 0) (x' := cellX φ 0 hc) (y := y) (p := 0) (q := terminal 2)
    rfl hk (by rw [cell_mode, cellMode_boundary])
  have hor := ht.resolve_left fun h => s.localIndependent (by decide) (by
    rw [Fin.val_zero, hm]
    split
    · exact west_contact false
    · exact west_contact true) hs h
  exact (blocked_opposite _ 2).1
    (s.cell_terminal_available (cell_mode φ hr hc) (cellState_chosen s hr hc) hor)

private theorem rowStarts {φ : CNF} (s : Saturated φ) {i : ℕ} (hi : i < 3 * φ.length) :
    blocked 0 (cellState s (2 * i) 0) ∨ blocked 0 (cellState s (2 * i + 1) 0) := by
  let hr₀ : 2 * i < 6 * φ.length := by omega
  let hr₁ : 2 * i + 1 < 6 * φ.length := by omega
  let y₀ := cellY φ (2 * i) hr₀
  let y₁ := cellY φ (2 * i + 1) hr₁
  have h₀ : boardMode φ 0 y₀ = 2 := by
    rw [mode_west (by dsimp [y₀, cellY]; omega) (by dsimp [y₀, cellY]; omega), ite_eq_left]
    dsimp [y₀, cellY]
    omega
  have h₁ : boardMode φ 0 y₁ = 3 := by
    rw [mode_west (by dsimp [y₁, cellY]; omega) (by dsimp [y₁, cellY]; omega), ite_eq_right]
    dsimp [y₁, cellY]
    omega
  have hs := s.north (x := 0) (y := y₀) (y' := y₁) (p := 1) (q := 1)
    (by dsimp [y₀, y₁, cellY])
    (by rw [Fin.val_zero, h₀]; rfl) (by rw [Fin.val_zero, h₁]; rfl)
  exact hs.imp (west_activates s hr₀ (by omega)) (west_activates s hr₁ (by omega))

private def middleMode (a b c : Bool) : Fin 17 := ⟨8 + mask a b c, by
  have ha := Bool.toNat_le a
  have hb := Bool.toNat_le b
  have hc := Bool.toNat_le c
  unfold mask
  omega⟩

private theorem south_modes (φ : CNF) (i : ℕ) :
    clauseMode φ (3 * i) = 6 ∧
    clauseMode φ (3 * i + 2) = 7 ∧
    clauseMode φ (3 * i + 1) =
      middleMode (literalAt φ (3 * i)).isNone (literalAt φ (3 * i + 1)).isNone
        (literalAt φ (3 * i + 2)).isNone := by
  have hl : 3 * i % 3 = 0 := by omega
  have hm : (3 * i + 1) % 3 = 1 := by omega
  have hr : (3 * i + 2) % 3 = 2 := by omega
  have hd : (3 * i + 1) / 3 = i := by omega
  simp [clauseMode, hl, hm, hr, hd, middleMode]

private def trianglePin (j : Fin 3) : Pin := ⟨j.val, by omega⟩
private def missingPin (j : Fin 3) : Pin := ⟨4 + j.val, by omega⟩

private theorem clauseCore_key : ∀ (a b c : Bool) (p : Pin),
    localKey (middleMode a b c) p = (50, 50) ↔ p.val < 3 := by
  decide +kernel

private theorem missingKey_class : ∀ (a b c : Bool) (j : Fin 3) (p : Pin),
    localKey (middleMode a b c) p = localKey (middleMode a b c) (missingPin j) ↔
      p = missingPin j := by
  decide +kernel

private theorem missingKey_inside : ∀ (a b c : Bool) (j : Fin 3),
    let k := localKey (middleMode a b c) (missingPin j)
    0 < k.1 ∧ k.1 < 100 ∧ 0 < k.2 ∧ k.2 < 100 := by
  decide +kernel

private def missing (a b c : Bool) (j : Fin 3) : Bool :=
  match j.val with
  | 0 => a
  | 1 => b
  | _ => c

private theorem missing_contact : ∀ (a b c : Bool) (j : Fin 3), missing a b c j = true →
    meet (layout (middleMode a b c) (trianglePin j))
      (layout (middleMode a b c) (missingPin j)) := by
  decide +kernel

private theorem Saturated.clausePin {φ : CNF} (s : Saturated φ)
    {x : Fin (3 * φ.length + 2)} {a b c : Bool}
    (hm : boardMode φ x (0 : Fin (6 * φ.length + 2)).val = middleMode a b c) :
    ∃ j : Fin 3, s.chosen (x, 0, trianglePin j) ∧ missing a b c j = false := by
  have hk : localKey (boardMode φ x (0 : Fin (6 * φ.length + 2)).val) 0 = (50, 50) := by
    rw [hm, clauseCore_key]
    decide
  obtain ⟨p, hs, he⟩ := local_cover_of_inside s x 0 0
    (by rw [hk]; decide) (by rw [hk]; decide) (by rw [hk]; decide) (by rw [hk]; decide)
  rw [hk] at he
  have hp : p.val < 3 := (clauseCore_key a b c p).1 (by simpa only [hm] using he)
  let j : Fin 3 := ⟨p, hp⟩
  have hj : s.chosen (x, 0, trianglePin j) := hs
  refine ⟨j, hj, Bool.eq_false_iff.mpr fun h => ?_⟩
  obtain ⟨hl, hu, hl', hu'⟩ := missingKey_inside a b c j
  obtain ⟨q, hq, hqk⟩ := local_cover_of_inside s x 0 (missingPin j)
    (by simpa only [hm] using hl) (by simpa only [hm] using hu)
    (by simpa only [hm] using hl') (by simpa only [hm] using hu')
  have hqm := (missingKey_class a b c j q).1 (by simpa only [hm] using hqk)
  exact s.localIndependent (p := trianglePin j) (q := missingPin j)
    (by simp [Fin.ext_iff, trianglePin, missingPin]) (by rw [hm]; exact missing_contact _ _ _ _ h)
    hj (hqm ▸ hq)

private theorem sideClause_paths : ∀ (b : Bool) (p : Pin),
    localKey (if b then 7 else 6) 1 = (50, 50) ∧
    (localKey (if b then 7 else 6) p = (50, 50) ↔ p = 1 ∨ p = 2) ∧
    meet (layout (if b then 7 else 6) 2) (layout (if b then 7 else 6) 0) ∧
    localKey (if b then 7 else 6) 0 = (50, 100) := by
  decide +kernel

private theorem middleClause_ports : ∀ a b c : Bool,
    boundary (middleMode a b c) 2 = some 0 ∧ boundary (middleMode a b c) 0 = some 2 ∧
    localKey (middleMode a b c) 3 = (50, 100) ∧
    meet (layout (middleMode a b c) 1) (layout (middleMode a b c) 3) := by
  decide +kernel

private theorem Saturated.sideMate {φ : CNF} (s : Saturated φ)
    {x : Fin (3 * φ.length + 2)} {b : Bool}
    (hm : boardMode φ x (0 : Fin (6 * φ.length + 2)).val = if b then 7 else 6)
    (hn : ¬ s.chosen (x, 0, 1)) : ¬ s.chosen (x, 0, 0) := by
  have hk : localKey (boardMode φ x (0 : Fin (6 * φ.length + 2)).val) 1 = (50, 50) := by
    rw [hm]
    exact (sideClause_paths b 1).1
  obtain ⟨p, hp, hkey⟩ := local_cover_of_inside s x 0 1
    (by rw [hk]; decide) (by rw [hk]; decide) (by rw [hk]; decide) (by rw [hk]; decide)
  rw [hk] at hkey
  have he := (sideClause_paths b p).2.1.1 (by simpa only [hm] using hkey)
  have hp₂ : s.chosen (x, 0, 2) := (he.resolve_left fun e => hn (e ▸ hp)) ▸ hp
  exact s.localIndependent (by decide) (by rw [hm]; exact (sideClause_paths b 0).2.2.1) hp₂

private theorem south_activates {φ : CNF} (s : Saturated φ) {c : ℕ}
    (hc : c < 3 * φ.length) (hr : 0 < 6 * φ.length) (p : Pin)
    (hk : localKey (boardMode φ (cellX φ c hc) (0 : Fin (6 * φ.length + 2)).val) p = (50, 100))
    (hn : ¬ s.chosen (cellX φ c hc, 0, p)) : blocked 1 (cellState s 0 c) := by
  have ht := s.north (x := cellX φ c hc) (y := 0) (y' := cellY φ 0 hr) (p := p) (q := terminal 3)
    rfl hk (by rw [cell_mode, cellMode_boundary])
  exact (blocked_opposite _ 3).1
    (s.cell_terminal_available (cell_mode φ hr hc) (cellState_chosen s hr hc) (ht.resolve_left hn))

private theorem colStarts {φ : CNF} (s : Saturated φ) {i : ℕ} (hi : i < φ.length) :
    ∃ j < 3, (literalAt φ (3 * i + j)).isSome ∧ blocked 1 (cellState s 0 (3 * i + j)) := by
  let hl : 3 * i < 3 * φ.length := by omega
  let hm : 3 * i + 1 < 3 * φ.length := by omega
  let hr : 3 * i + 2 < 3 * φ.length := by omega
  have hn : 0 < 6 * φ.length := by omega
  let x₀ := cellX φ (3 * i) hl
  let x₁ := cellX φ (3 * i + 1) hm
  let x₂ := cellX φ (3 * i + 2) hr
  let b₀ := (literalAt φ (3 * i)).isNone
  let b₁ := (literalAt φ (3 * i + 1)).isNone
  let b₂ := (literalAt φ (3 * i + 2)).isNone
  have hb₀ : boardMode φ x₀ (0 : Fin (6 * φ.length + 2)).val = 6 :=
    (mode_bottom (by dsimp [x₀, cellX]; omega) (by dsimp [x₀, cellX]; omega)).trans
      (south_modes φ i).1
  have hb₁ : boardMode φ x₁ (0 : Fin (6 * φ.length + 2)).val = middleMode b₀ b₁ b₂ :=
    (mode_bottom (by dsimp [x₁, cellX]; omega) (by dsimp [x₁, cellX]; omega)).trans
      (south_modes φ i).2.2
  have hb₂ : boardMode φ x₂ (0 : Fin (6 * φ.length + 2)).val = 7 :=
    (mode_bottom (by dsimp [x₂, cellX]; omega) (by dsimp [x₂, cellX]; omega)).trans
      (south_modes φ i).2.1
  obtain ⟨j, hjs, hjm⟩ := s.clausePin hb₁
  have hflag : (literalAt φ (3 * i + j.val)).isNone = false := by
    have hjv := j.isLt
    have hjcases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hjcases with h | h | h <;> simpa only [missing, h, b₀, b₁, b₂, Nat.add_zero] using hjm
  refine ⟨j.val, j.isLt, ?_, ?_⟩
  · cases h : literalAt φ (3 * i + j.val) with
    | none => simp [h] at hflag
    | some _ => rfl
  have choice : j = 0 ∨ j = 1 ∨ j = 2 := by
    have h := j.isLt
    have he : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    exact he.imp Fin.ext (Or.imp Fin.ext Fin.ext)
  obtain ⟨hw, he, hk, hi'⟩ := middleClause_ports b₀ b₁ b₂
  rcases choice with rfl | rfl | rfl
  · have hlocal : ¬ s.chosen (x₀, 0, 1) := by
      intro ha
      apply s.independent (x₀, 0, 1) (x₁, 0, 0) (by
        intro h
        have h' := congrArg (fun v : Board φ.length => v.1.val) h
        dsimp [x₀, x₁, cellX] at h'
        omega) ha hjs
      apply (meet_east (by dsimp [x₀, x₁, cellX]; omega)).2
      exact ⟨rfl, rfl, by rw [hb₀]; rfl, by rw [hb₁]; exact hw⟩
    exact south_activates s hl hn 0 (by
      change localKey (boardMode φ x₀ (0 : Fin (6 * φ.length + 2)).val) 0 = _
      rw [hb₀]
      rfl) (s.sideMate (b := false) hb₀ hlocal)
  · exact south_activates s hm hn 3 (by
      change localKey (boardMode φ x₁ (0 : Fin (6 * φ.length + 2)).val) 3 = _
      rw [hb₁]
      exact hk) (s.localIndependent (by decide) (by
        change meet (layout (boardMode φ x₁ (0 : Fin (6 * φ.length + 2)).val) 1)
          (layout (boardMode φ x₁ (0 : Fin (6 * φ.length + 2)).val) 3)
        rw [hb₁]
        exact hi') hjs)
  · have hlocal : ¬ s.chosen (x₂, 0, 1) := by
      intro ha
      apply s.independent (x₁, 0, 2) (x₂, 0, 1) (by
        intro h
        have h' := congrArg (fun v : Board φ.length => v.1.val) h
        dsimp [x₁, x₂, cellX] at h'
        omega) hjs ha
      apply (meet_east (by dsimp [x₁, x₂, cellX]; omega)).2
      exact ⟨by dsimp [x₁, x₂, cellX], rfl, by rw [hb₁]; exact he, by rw [hb₂]; rfl⟩
    exact south_activates s hr hn 0 (by
      change localKey (boardMode φ x₂ (0 : Fin (6 * φ.length + 2)).val) 0 = _
      rw [hb₂]
      rfl) (s.sideMate (b := true) hb₂ hlocal)

/-- An independent set reaching the grid instance's bound yields a satisfying assignment. -/
private theorem gridInstance_sound (φ : CNF) (hφ : ∀ C ∈ φ, List.length C ≤ 3)
    (h : IndependentSetBZeroCPGFeasible (gridInstance φ)) : CNFSat φ := by
  obtain ⟨s⟩ := (gridInstance_feasible_iff φ).1 h
  let horizontal (r c : ℕ) := 3 * φ.length ≤ c ∨ blocked 0 (cellState s r c)
  let vertical (r c : ℕ) := 6 * φ.length ≤ r ∨ blocked 1 (cellState s r c)
  apply (gridSolution_iff φ hφ).1
  refine ⟨⟨horizontal, vertical, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r
    apply monotone_nat_of_le_succ
    intro c hc
    by_cases h₀ : c + 1 < 3 * φ.length
    · by_cases hh : r < 6 * φ.length
      · exact Or.inr (cellState_east s hh h₀ (hc.resolve_left (by omega)))
      · exact Or.inr (by
          have h := hc.resolve_left (by omega : ¬ 3 * φ.length ≤ c)
          simpa [cellState, hh] using h)
    · exact Or.inl (Nat.le_of_not_gt h₀)
  · intro c
    apply monotone_nat_of_le_succ
    intro r hr
    by_cases h₀ : r + 1 < 6 * φ.length
    · by_cases hw : c < 3 * φ.length
      · exact Or.inr (cellState_north s h₀ hw (hr.resolve_left (by omega)))
      · exact Or.inr (by
          have h := hr.resolve_left (by omega : ¬ 6 * φ.length ≤ r)
          simpa [cellState, hw] using h)
    · exact Or.inl (Nat.le_of_not_gt h₀)
  · intro i hi
    exact (rowStarts s hi).imp Or.inr Or.inr
  · intro i hi
    obtain ⟨j, hj, hp, hv⟩ := colStarts s hi
    exact ⟨j, hj, hp, Or.inr hv⟩
  · intro r c hr hc hh hv
    exact cellState_not_both s hr hc (hh.resolve_left (by omega)) (hv.resolve_left (by omega))

private def stateOf (h v : Bool) : Fin 4 :=
  if h then if v then 1 else 0 else if v then 2 else 3

private def pickMode (m : Fin 17) (h v : Bool) (j : Fin 3) (p : Pin) : Bool :=
  match m.val with
  | 0 | 1 => tileChoice (stateOf h v) (port (!h) (!v) h v) p
  | 2 | 3 => if p = 0 then !h else if p = 1 then h else true
  | 4 => if p = 0 then h else true
  | 5 => if p = 0 then v else true
  | 6 | 7 => if p = 0 ∨ p = 1 then !v else if p = 2 then v else true
  | 16 => true
  | _ => if p.val < 3 then p.val == j.val else if p = 3 then !v else true

private def modeAllows (m : Fin 17) (h v : Bool) (j : Fin 3) : Prop :=
  (m = 1 → (h && v) = false) ∧
    (8 ≤ m.val → m.val < 16 → (m.val - 8).testBit j.val = false ∧ v = (j == 1))

private instance instDecidableModeAllows (m : Fin 17) (h v : Bool) (j : Fin 3) :
    Decidable (modeAllows m h v j) := by
  unfold modeAllows
  infer_instance

private theorem interior_ports_valid : ∀ h v : Bool,
    ∀ d, port (!h) (!v) h v d = true → ¬ blocked d (stateOf h v) := by
  decide +kernel

private theorem interior_state_valid : ∀ h v : Bool, (h && v) = false → stateOf h v ≠ 1 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
-- The finite check enumerates segment pairs for the boundary tiles and all selector settings.
private theorem border_pick_independent :
    ∀ (m : Fin 17) (h v : Bool) (j : Fin 3), 2 ≤ m.val →
    modeAllows m h v j → ∀ p q, p ≠ q → pickMode m h v j p = true →
      pickMode m h v j q = true → ¬ meet (layout m p) (layout m q) := by
  decide +kernel

private theorem pick_independent (m : Fin 17) (h v : Bool) (j : Fin 3)
    (ha : modeAllows m h v j) (p q : Pin) (hne : p ≠ q)
    (hp : pickMode m h v j p = true) (hq : pickMode m h v j q = true) :
    ¬ meet (layout m p) (layout m q) := by
  by_cases hm : 2 ≤ m.val
  · exact border_pick_independent m h v j hm ha p q hne hp hq
  have hm' : m = 0 ∨ m = 1 := by
    have : m.val = 0 ∨ m.val = 1 := by omega
    exact this.imp Fin.ext Fin.ext
  rcases hm' with rfl | rfl
  · exact tileChoice_independent false _ _ _ _ _ (by simp)
      (interior_ports_valid h v) p q hne hp hq
  · exact tileChoice_independent true _ _ _ _ _ (fun _ => interior_state_valid h v (ha.1 rfl))
      (interior_ports_valid h v) p q hne hp hq

private def innerKey (q : ℕ × ℕ) : Prop := 0 < q.1 ∧ q.1 < 100 ∧ 0 < q.2 ∧ q.2 < 100

private instance instDecidableInnerKey (q : ℕ × ℕ) : Decidable (innerKey q) := by
  unfold innerKey
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
-- Each interior group is checked for a selected representative.
private theorem pick_local_cover :
    ∀ (m : Fin 17) (h v : Bool) (j : Fin 3) (p : Pin),
    innerKey (localKey m p) → ∃ q : Pin,
      localKey m q = localKey m p ∧ pickMode m h v j q = true := by
  decide +kernel

private theorem local_key_either : ∀ (m : Fin 17) (p : Pin), innerKey (localKey m p) ∨
    ∃ d : Fin 4, localKey m p = sidePoint d ∧ boundary m d = some p := by
  decide +kernel

private structure Filling (φ : CNF) where
  value : ℕ → Bool
  choice : ℕ → Fin 3
  literal : ∀ i < φ.length, ∃ x sign,
    literalAt φ (3 * i + (choice i).val) = some (x, sign) ∧ value x = sign

private theorem filling_of_sat (φ : CNF) (hφ : ∀ C ∈ φ, List.length C ≤ 3) (hs : CNFSat φ) :
    Nonempty (Filling φ) := by
  classical
  obtain ⟨val, hv⟩ := hs
  have candidate (i : ℕ) (hi : i < φ.length) : ∃ j : Fin 3, ∃ x sign,
      literalAt φ (3 * i + j.val) = some (x, sign) ∧ val x = sign := by
    have hm : φ[i] ∈ φ := List.getElem_mem hi
    obtain ⟨x, sign, hl, hs⟩ := hv _ hm
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 hl
    have hj' := hj.trans_le (hφ _ hm)
    exact ⟨⟨j, hj'⟩, x, sign, by rw [literalAt_clause φ hi hj',
      List.getElem?_eq_getElem hj, he], hs⟩
  refine ⟨⟨val, fun i => if hi : i < φ.length then (candidate i hi).choose else 0, ?_⟩⟩
  intro i hi
  simpa only [dite_eq_left hi] using (candidate i hi).choose_spec

private def Filling.row {φ : CNF} (f : Filling φ) (r : ℕ) : Bool :=
  let assigned := ((literalAt φ (r / 2)).map (fun a => f.value a.1)).getD false
  assigned != decide (r % 2 = 1)

private theorem Filling.row_flip {φ : CNF} (f : Filling φ) (i : ℕ) :
    f.row (2 * i + 1) = !f.row (2 * i) := by
  rw [Filling.row, Filling.row]
  simp only [show (2 * i + 1) / 2 = i by omega, show 2 * i / 2 = i by omega,
    show (2 * i + 1) % 2 = 1 by omega, show (2 * i) % 2 ≠ 1 by omega,
    decide_true, decide_false]
  cases ((literalAt φ i).map (fun a => f.value a.1)).getD false <;> rfl

private def Filling.col {φ : CNF} (f : Filling φ) (c : ℕ) : Bool :=
  c % 3 == (f.choice (c / 3)).val

private theorem Filling.col_choice {φ : CNF} (f : Filling φ) (i : ℕ) (j : Fin 3) :
    f.col (3 * i + j.val) = (j == f.choice i) := by
  have h := j.isLt
  simp only [Filling.col, show (3 * i + j.val) / 3 = i by omega,
    show (3 * i + j.val) % 3 = j.val by omega]
  rfl

private theorem Filling.allowed_cell {φ : CNF} (f : Filling φ) {r c : ℕ}
    (hc : c < 3 * φ.length) (hb : banBit φ r c = true) :
    (f.row r && f.col c) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨ha, hd⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨x, hx, he⟩ := (banBit_true ..).1 hb
  have hi : c / 3 < φ.length := by omega
  have hc' : 3 * (c / 3) + (f.choice (c / 3)).val = c := by
    have hf : c % 3 = (f.choice (c / 3)).val := beq_iff_eq.mp hd
    omega
  obtain ⟨y, s, hys, hv⟩ := f.literal _ hi
  rw [hc', he] at hys
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hys)
  unfold Filling.row at ha
  have hmap : (Option.map (fun a : ℕ × Bool => f.value a.1) (literalAt φ (r / 2))).getD false =
      f.value x := by
    change ((literalAt φ (r / 2)).map (f.value ∘ Prod.fst)).getD false = _
    rw [← Option.map_map, hx]
    rfl
  simp [hmap, hv] at ha

private def boardChosen {φ : CNF} (f : Filling φ) (x y : ℕ) (p : Pin) : Bool :=
  pickMode (boardMode φ x y) (f.row (y - 1)) (f.col (x - 1)) (f.choice ((x - 1) / 3)) p

private theorem middleMode_bits : ∀ (a b c : Bool) (j : Fin 3),
    (middleMode a b c).val ≥ 8 ∧ (middleMode a b c).val < 16 ∧
    ((middleMode a b c).val - 8).testBit j.val = missing a b c j := by
  decide +kernel

private theorem trivialMode (m : Fin 17) (h v : Bool) (j : Fin 3)
    (hm : m ≠ 1) (hl : m.val < 8 ∨ 16 ≤ m.val) : modeAllows m h v j :=
  ⟨fun e => False.elim (hm e), fun _ _ => by omega⟩

private theorem choice_beq_comm : ∀ a b : Fin 3, (a == b) = (b == a) := by
  decide +kernel

private theorem Filling.allowed_tile {φ : CNF} (f : Filling φ) (x y : ℕ) :
    modeAllows (boardMode φ x y) (f.row (y - 1)) (f.col (x - 1)) (f.choice ((x - 1) / 3)) := by
  unfold boardMode
  split_ifs
  all_goals try (exact trivialMode _ _ _ _ (by decide) (by decide))
  · unfold clauseMode
    split_ifs with hl hr
    · exact trivialMode _ _ _ _ (by decide) (by decide)
    · exact trivialMode _ _ _ _ (by decide) (by decide)
    let i := (x - 1) / 3
    let a := (literalAt φ (3 * i)).isNone
    let b := (literalAt φ (3 * i + 1)).isNone
    let c := (literalAt φ (3 * i + 2)).isNone
    change modeAllows (middleMode a b c) (f.row (y - 1)) (f.col (x - 1)) (f.choice i)
    have hlt : i < φ.length := by dsimp [i]; omega
    obtain ⟨n, sign, hsome, _⟩ := f.literal i hlt
    have hmissing : missing a b c (f.choice i) = false := by
      have hj := (f.choice i).isLt
      have hcases : (f.choice i).val = 0 ∨ (f.choice i).val = 1 ∨ (f.choice i).val = 2 := by omega
      rcases hcases with h | h | h <;> simp [h, a, b, c, missing] at hsome ⊢ <;> simp [hsome]
    have hm : (x - 1) % 3 = 1 := by omega
    refine ⟨fun heq => ?_, fun _ _ => ⟨?_, ?_⟩⟩
    · have h := (middleMode_bits a b c (f.choice i)).1
      rw [heq] at h
      exact ((by decide : ¬ 8 ≤ (1 : Fin 17).val) h).elim
    · rwa [(middleMode_bits a b c (f.choice i)).2.2]
    · have h : (x - 1) = 3 * i + (1 : Fin 3).val := by dsimp [i]; omega
      rw [h, f.col_choice]
      exact choice_beq_comm _ _
  · refine ⟨fun _ => f.allowed_cell (by omega) (by assumption), fun h _ => ?_⟩
    change 8 ≤ 1 at h
    omega

private abbrev Profile := Option (Bool × Bool)

private def complementPort : Profile → Profile := Option.map fun (on, key) => (!on, key)

private def boundaryProfile (m : Fin 17) (h v : Bool) (j : Fin 3) (d : Fin 4) : Profile :=
  (boundary m d).map fun p => (pickMode m h v j p, decide (localKey m p = sidePoint d))

private def profileTable (m d : ℕ) (h v : Bool) (j : Fin 3) : Profile :=
  match m, d with
  | 0, 0 | 1, 0 | 2, 0 | 3, 0 => some (!h, true)
  | 0, 1 | 1, 1 | 6, 1 | 7, 1 => some (!v, true)
  | 0, 2 | 1, 2 | 4, 2 => some (h, true)
  | 0, 3 | 1, 3 | 5, 3 => some (v, true)
  | 2, 1 | 3, 3 => some (h, true)
  | 6, 0 | 7, 2 => some (!v, false)
  | 16, _ => none
  | k, 0 => if 8 ≤ k then some (j == 2, false) else none
  | k, 1 => if 8 ≤ k then some (!v, true) else none
  | k, 2 => if 8 ≤ k then some (j == 0, false) else none
  | _, _ => none

private theorem boundaryProfile_table : ∀ (m : Fin 17) (h v : Bool) (j : Fin 3) (d : Fin 4),
    boundaryProfile m h v j d = profileTable m.val d.val h v j := by
  decide +kernel

private theorem middleProfile (a b c h v : Bool) (j : Fin 3) :
    profileTable (middleMode a b c).val 0 h v j = some (j == 2, false) ∧
    profileTable (middleMode a b c).val 1 h v j = some (!v, true) ∧
    profileTable (middleMode a b c).val 2 h v j = some (j == 0, false) ∧
    profileTable (middleMode a b c).val 3 h v j = none := by
  revert a b c h v j
  decide +kernel

private theorem cellProfile (b h v : Bool) (j : Fin 3) :
    profileTable (cellMode b).val 0 h v j = some (!h, true) ∧
    profileTable (cellMode b).val 1 h v j = some (!v, true) ∧
    profileTable (cellMode b).val 2 h v j = some (h, true) ∧
    profileTable (cellMode b).val 3 h v j = some (v, true) := by
  revert b h v j
  decide +kernel

private def boardProfile {φ : CNF} (f : Filling φ) (x y : ℕ) (d : Fin 4) : Profile :=
  boundaryProfile (boardMode φ x y) (f.row (y - 1)) (f.col (x - 1)) (f.choice ((x - 1) / 3)) d

private theorem westFace {φ : CNF} (f : Filling φ) (y : ℕ) :
    boardProfile f 0 y 2 = none := by
  unfold boardProfile
  rw [boundaryProfile_table]
  by_cases h : 0 < y ∧ y ≤ 6 * φ.length
  · rw [mode_west h.1 h.2]
    split_ifs <;> rfl
  · have hm : boardMode φ 0 y = 16 := by simp [boardMode, h]
    rw [hm]
    rfl

private theorem eastFace {φ : CNF} (f : Filling φ) (y : ℕ) :
    boardProfile f (3 * φ.length + 1) y 0 = none := by
  unfold boardProfile
  rw [boundaryProfile_table]
  have hx' : ¬ 3 * φ.length + 1 ≤ 3 * φ.length := by omega
  simp [boardMode, hx', profileTable]
  split_ifs <;> rfl

private theorem southFace {φ : CNF} (f : Filling φ) (x : ℕ) :
    boardProfile f x 0 3 = none := by
  unfold boardProfile
  rw [boundaryProfile_table]
  by_cases hx : x = 0
  · subst x
    rfl
  by_cases hw : x ≤ 3 * φ.length
  · rw [mode_bottom (Nat.pos_of_ne_zero hx) hw]
    unfold clauseMode
    split_ifs
    all_goals first | rfl | exact (middleProfile _ _ _ _ _ _).2.2.2
  · have he : boardMode φ x 0 = 16 := by simp [boardMode, hx, hw]
    rw [he]
    rfl

private theorem northFace {φ : CNF} (f : Filling φ) (x : ℕ) :
    boardProfile f x (6 * φ.length + 1) 1 = none := by
  unfold boardProfile
  rw [boundaryProfile_table]
  have hy' : ¬ 6 * φ.length + 1 ≤ 6 * φ.length := by omega
  simp [boardMode, hy', profileTable]
  split_ifs <;> rfl

private theorem top_mode (φ : CNF) (x : ℕ) :
    boardMode φ x (6 * φ.length + 1) = if 0 < x ∧ x ≤ 3 * φ.length then 5 else 16 := by
  have h : ¬ 6 * φ.length + 1 ≤ 6 * φ.length := by omega
  by_cases hx : x = 0
  · subst x
    simp [boardMode, h]
  · simp [boardMode, hx, Nat.pos_of_ne_zero hx, h]

private theorem right_mode (φ : CNF) (y : ℕ) :
    boardMode φ (3 * φ.length + 1) y = if 0 < y ∧ y ≤ 6 * φ.length then 4 else 16 := by
  have h : ¬ 3 * φ.length + 1 ≤ 3 * φ.length := by omega
  by_cases hy : y = 0
  · subst y
    simp [boardMode, h]
  · simp [boardMode, hy, Nat.pos_of_ne_zero hy, h]

private theorem eastProfile_fit {φ : CNF} (f : Filling φ) {x y : ℕ}
    (hx : x ≤ 3 * φ.length) (hy : y ≤ 6 * φ.length + 1) :
    boardProfile f x y 0 = complementPort (boardProfile f (x + 1) y 2) := by
  unfold boardProfile
  rw [boundaryProfile_table, boundaryProfile_table]
  simp only [show (0 : Fin 4).val = 0 from rfl, show (2 : Fin 4).val = 2 from rfl]
  by_cases hy₀ : y = 0
  · subst y
    by_cases hx₀ : x = 0
    · subst x
      by_cases hp : 0 < φ.length
      · rw [mode_bottom (φ := φ) (x := 1) (by decide) (by omega)]
        rfl
      · have hz : φ = [] := List.length_eq_zero_iff.mp (by omega)
        subst φ
        rfl
    by_cases he : x = 3 * φ.length
    · have hf : boardMode φ (x + 1) 0 = 16 := by
        simp [boardMode, show ¬ x + 1 ≤ 3 * φ.length by omega]
      rw [hf, mode_bottom (by omega) hx]
      have hr : (x - 1) % 3 = 2 := by omega
      simp [clauseMode, hr, profileTable, complementPort]
    have hm₀ := mode_bottom (φ := φ) (x := x) (by omega) hx
    have hm₁ := mode_bottom (φ := φ) (x := x + 1) (by omega) (by omega)
    rw [hm₀, hm₁]
    have his : x - 1 = 3 * ((x - 1) / 3) + (x - 1) % 3 := by omega
    let i := (x - 1) / 3
    change x - 1 = 3 * i + (x - 1) % 3 at his
    have hcases : (x - 1) % 3 = 0 ∨ (x - 1) % 3 = 1 ∨ (x - 1) % 3 = 2 := by omega
    rcases hcases with hh | hh | hh
    · have z₀ : x - 1 = 3 * i := by omega
      have z₁ : x + 1 - 1 = 3 * i + 1 := by omega
      rw [z₀, z₁, (south_modes φ i).1, (south_modes φ i).2.2]
      rw [(middleProfile _ _ _ _ _ _).2.2.1]
      have d : (3 * i + 1) / 3 = i := by omega
      rw [d, choice_beq_comm (f.choice i) 0]
      simpa [profileTable, complementPort] using congrArg
        (fun b => some (!b, false)) (f.col_choice i 0)
    · have z₀ : x - 1 = 3 * i + 1 := by omega
      have z₁ : x + 1 - 1 = 3 * i + 2 := by omega
      rw [z₀, z₁, (south_modes φ i).2.2, (south_modes φ i).2.1]
      rw [(middleProfile _ _ _ _ _ _).1]
      have d : (3 * i + 1) / 3 = i := by omega
      simpa [profileTable, complementPort, d, choice_beq_comm] using congrArg
        (fun b => some (b, false)) (f.col_choice i 2).symm
    · have z₀ : x - 1 = 3 * i + 2 := by omega
      have z₁ : x + 1 - 1 = 3 * (i + 1) := by omega
      rw [z₀, z₁, (south_modes φ i).2.1, (south_modes φ (i + 1)).1]
      rfl
  by_cases hy' : y ≤ 6 * φ.length
  · by_cases hx₀ : x = 0
    · subst x
      have hwp : 1 ≤ 3 * φ.length := by omega
      rw [mode_west (by omega) hy', mode_interior (by decide) hwp (by omega) hy']
      change _ = complementPort (profileTable (cellMode _).val 2 _ _ _)
      rw [(cellProfile _ _ _ _).2.2.1]
      split <;> rfl
    rw [mode_interior (by omega) hx (by omega) hy']
    change profileTable (cellMode _).val 0 _ _ _ = _
    rw [(cellProfile _ _ _ _).1]
    by_cases he : x + 1 ≤ 3 * φ.length
    · rw [mode_interior (by omega) he (by omega) hy']
      change _ = complementPort (profileTable (cellMode _).val 2 _ _ _)
      rw [(cellProfile _ _ _ _).2.2.1]
      rfl
    · have hed : x + 1 = 3 * φ.length + 1 := by omega
      have hf : boardMode φ (x + 1) y = 4 := by
        simp [boardMode, hy₀, hy', hed]
      rw [hf]
      rfl
  have htop : y = 6 * φ.length + 1 := by omega
  subst y
  rw [top_mode, top_mode]
  split_ifs <;> rfl

private theorem northProfile_fit {φ : CNF} (f : Filling φ) {x y : ℕ}
    (hx : x ≤ 3 * φ.length + 1) (hy : y ≤ 6 * φ.length) :
    boardProfile f x y 1 = complementPort (boardProfile f x (y + 1) 3) := by
  unfold boardProfile
  rw [boundaryProfile_table, boundaryProfile_table]
  simp only [show (1 : Fin 4).val = 1 from rfl, show (3 : Fin 4).val = 3 from rfl]
  by_cases hx₀ : x = 0
  · subst x
    by_cases hy₀ : y = 0
    · subst y
      by_cases h : 1 ≤ 6 * φ.length
      · rw [mode_west (by decide) h]
        rfl
      · have hz : φ = [] := List.length_eq_zero_iff.mp (by omega)
        subst φ
        rfl
    by_cases he : y + 1 ≤ 6 * φ.length
    · rw [mode_west (by omega) hy, mode_west (by omega) he]
      by_cases ho : y % 2 = 1
      · have ho' : (y + 1) % 2 ≠ 1 := by omega
        rw [ite_eq_left ho, ite_eq_right ho']
        have h₀ : y - 1 = 2 * (y / 2) := by omega
        have h₁ : y + 1 - 1 = 2 * (y / 2) + 1 := by omega
        simp [profileTable, complementPort, h₀, h₁, f.row_flip]
      · have ho' : (y + 1) % 2 = 1 := by omega
        rw [ite_eq_right ho, ite_eq_left ho']
        rfl
    · have ho : y % 2 ≠ 1 := by omega
      have hf : boardMode φ 0 (y + 1) = 16 := by simp [boardMode, he]
      rw [mode_west (by omega) hy, ite_eq_right ho, hf]
      rfl
  by_cases hw : x ≤ 3 * φ.length
  · by_cases hy₀ : y = 0
    · subst y
      have h : 1 ≤ 6 * φ.length := by omega
      rw [mode_bottom (by omega) hw, mode_interior (by omega) hw (by decide) h]
      change _ = complementPort (profileTable (cellMode _).val 3 _ _ _)
      rw [(cellProfile _ _ _ _).2.2.2]
      unfold clauseMode
      split_ifs
      all_goals first | rfl | exact (middleProfile _ _ _ _ _ _).2.1
    rw [mode_interior (by omega) hw (by omega) hy]
    change profileTable (cellMode _).val 1 _ _ _ = _
    rw [(cellProfile _ _ _ _).2.1]
    by_cases he : y + 1 ≤ 6 * φ.length
    · rw [mode_interior (by omega) hw (by omega) he]
      change _ = complementPort (profileTable (cellMode _).val 3 _ _ _)
      rw [(cellProfile _ _ _ _).2.2.2]
      rfl
    · have hed : y + 1 = 6 * φ.length + 1 := by omega
      have hf : boardMode φ x (y + 1) = 5 := by
        simp [boardMode, hx₀, hw, hed]
      rw [hf]
      rfl
  have hright : x = 3 * φ.length + 1 := by omega
  subst x
  rw [right_mode, right_mode]
  split_ifs <;> rfl

private theorem complementPort_complementPort (p : Profile) :
    complementPort (complementPort p) = p := by
  rcases p with _ | ⟨b, k⟩ <;> simp [complementPort]

private theorem boardChosen_eq {φ : CNF} (f : Filling φ) (x y : ℕ) (p : Pin) :
    boardChosen f x y p =
      pickMode (boardMode φ x y) (f.row (y - 1)) (f.col (x - 1)) (f.choice ((x - 1) / 3)) p :=
  rfl

private theorem fit_conflict {φ : CNF} (f : Filling φ)
    {x y x' y' : ℕ} {d d' : Fin 4} {p q : Pin}
    (hf : boardProfile f x y d = complementPort (boardProfile f x' y' d'))
    (hp : boundary (boardMode φ x y) d = some p)
    (hq : boundary (boardMode φ x' y') d' = some q)
    (ha : boardChosen f x y p = true) (hb : boardChosen f x' y' q = true) : False := by
  change boardChosen f x y p = true at ha
  simp [boardProfile, boundaryProfile, complementPort, hp, hq, ← boardChosen_eq, ha, hb] at hf

private theorem fit_cover {φ : CNF} (f : Filling φ) {v : Board φ.length}
    (x' : Fin (3 * φ.length + 2)) (y' : Fin (6 * φ.length + 2)) {d d' : Fin 4}
    (hf : boardProfile f v.1 v.2.1 d = complementPort (boardProfile f x' y' d'))
    (hb : boundary (boardMode φ v.1 v.2.1) d = some v.2.2)
    (hk : localKey (boardMode φ v.1 v.2.1) v.2.2 = sidePoint d)
    (hpos : translate v.1 v.2.1 (sidePoint d) = translate x' y' (sidePoint d')) :
    ∃ w : Board φ.length, boardChosen f w.1 w.2.1 w.2.2 = true ∧
      boardKey φ w = boardKey φ v := by
  by_cases hv : boardChosen f v.1 v.2.1 v.2.2 = true
  · exact ⟨v, hv, rfl⟩
  have hv' : boardChosen f v.1 v.2.1 v.2.2 = false := Bool.eq_false_iff.mpr hv
  cases hq : boundary (boardMode φ x' y') d' with
  | none =>
    simp [boardProfile, boundaryProfile, complementPort, hb, hq] at hf
  | some q =>
    have he : boardChosen f x' y' q = true ∧
        localKey (boardMode φ x' y') q = sidePoint d' := by
      simpa [boardProfile, boundaryProfile, complementPort, hb, hq, ← boardChosen_eq, hk, hv']
        using hf.symm
    exact ⟨(x', y', q), he.1, by simp only [boardKey, he.2, hk, hpos]⟩

private theorem live_border {φ : CNF} (f : Filling φ) {x y : ℕ} {p : Pin} {d : Fin 4}
    (hb : boundary (boardMode φ x y) d = some p) : boardProfile f x y d ≠ none := by
  simp [boardProfile, boundaryProfile, hb]

private theorem Filling.covers_board {φ : CNF} (f : Filling φ) (v : Board φ.length) :
    ∃ w : Board φ.length, boardChosen f w.1 w.2.1 w.2.2 = true ∧
      boardKey φ w = boardKey φ v := by
  obtain ⟨x, y, p⟩ := v
  rcases local_key_either (boardMode φ x y) p with hi | ⟨d, hk, hb⟩
  · obtain ⟨q, he, hq⟩ := pick_local_cover _ (f.row (y.val - 1)) (f.col (x.val - 1))
      (f.choice ((x.val - 1) / 3)) p hi
    exact ⟨(x, y, q), hq, by simp [boardKey, he]⟩
  have hx := x.isLt
  have hy := y.isLt
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
    have hd := d.isLt
    have hs : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 := by omega
    exact hs.imp Fin.ext (Or.imp Fin.ext (Or.imp Fin.ext Fin.ext))
  rcases hcases with rfl | rfl | rfl | rfl
  · have hxa : x.val ≤ 3 * φ.length := by
      by_contra hn
      have he : x.val = 3 * φ.length + 1 := by omega
      exact live_border f hb (he ▸ eastFace f y)
    let x' : Fin (3 * φ.length + 2) := ⟨x.val + 1, by omega⟩
    exact fit_cover f x' y (eastProfile_fit f hxa (by omega)) hb hk
      (by apply Prod.ext <;> simp [translate, sidePoint, turn, x']; omega)
  · have hya : y.val ≤ 6 * φ.length := by
      by_contra hn
      have he : y.val = 6 * φ.length + 1 := by omega
      exact live_border f hb (he ▸ northFace f x)
    let y' : Fin (6 * φ.length + 2) := ⟨y.val + 1, by omega⟩
    exact fit_cover f x y' (northProfile_fit f (by omega) hya) hb hk
      (by apply Prod.ext <;> simp [translate, sidePoint, turn, y']; omega)
  · have hxa : 0 < x.val := by
      by_contra hn
      have he : x.val = 0 := by omega
      exact live_border f hb (he ▸ westFace f y)
    let x' : Fin (3 * φ.length + 2) := ⟨x.val - 1, by omega⟩
    have hf := eastProfile_fit f (x := x'.val) (y := y.val) (by dsimp [x']; omega) (by omega)
    have hx' : x'.val + 1 = x.val := by dsimp [x']; omega
    have hrev := congrArg complementPort hf.symm
    rw [complementPort_complementPort, hx'] at hrev
    exact fit_cover f x' y hrev hb hk (by
      apply Prod.ext <;> simp [translate, sidePoint, turn, x']; omega)
  · have hya : 0 < y.val := by
      by_contra hn
      have he : y.val = 0 := by omega
      exact live_border f hb (he ▸ southFace f x)
    let y' : Fin (6 * φ.length + 2) := ⟨y.val - 1, by omega⟩
    have hf := northProfile_fit f (x := x.val) (y := y'.val) (by omega)
      (by dsimp [y']; omega)
    have hy' : y'.val + 1 = y.val := by dsimp [y']; omega
    have hrev := congrArg complementPort hf.symm
    rw [complementPort_complementPort, hy'] at hrev
    exact fit_cover f x y' hrev hb hk (by
      apply Prod.ext <;> simp [translate, sidePoint, turn, y']; omega)

private theorem Filling.independent_board {φ : CNF} (f : Filling φ)
    (v w : Board φ.length) (hne : v ≠ w)
    (hv : boardChosen f v.1 v.2.1 v.2.2 = true) (hw : boardChosen f w.1 w.2.1 w.2.2 = true) :
    ¬ meet (boardSegment φ v) (boardSegment φ w) := by
  have westToEast (v w : Board φ.length) (h : v.1.val < w.1.val)
      (hv : boardChosen f v.1 v.2.1 v.2.2 = true) (hw : boardChosen f w.1 w.2.1 w.2.2 = true)
      (hm : meet (boardSegment φ v) (boardSegment φ w)) : False := by
    obtain ⟨hx, hy, ha, hb⟩ := (meet_east h).1 hm
    have hf := eastProfile_fit f (x := v.1.val) (y := v.2.1.val)
      (by have := w.1.isLt; omega) (by have := v.2.1.isLt; omega)
    exact fit_conflict f (by simpa only [hx, hy] using hf) ha hb hv hw
  have southToNorth (v w : Board φ.length) (h : v.2.1.val < w.2.1.val)
      (hv : boardChosen f v.1 v.2.1 v.2.2 = true) (hw : boardChosen f w.1 w.2.1 w.2.2 = true)
      (hm : meet (boardSegment φ v) (boardSegment φ w)) : False := by
    obtain ⟨hx, hy, ha, hb⟩ := (meet_north h).1 hm
    have hf := northProfile_fit f (x := v.1.val) (y := v.2.1.val)
      (by have := v.1.isLt; omega) (by have := w.2.1.isLt; omega)
    exact fit_conflict f (by simpa only [hx, hy] using hf) ha hb hv hw
  intro hm
  rcases lt_trichotomy v.1.val w.1.val with hx | hx | hx
  · exact westToEast v w hx hv hw hm
  · rcases lt_trichotomy v.2.1.val w.2.1.val with hy | hy | hy
    · exact southToNorth v w hy hv hw hm
    · rcases v with ⟨x, y, p⟩
      rcases w with ⟨x', y', q⟩
      obtain rfl : x = x' := Fin.ext hx
      obtain rfl : y = y' := Fin.ext hy
      have hpq : p ≠ q := fun h => hne (congrArg (fun a => (x, y, a)) h)
      exact pick_independent _ _ _ _ (f.allowed_tile x y) _ _ hpq hv hw ((meet_place ..).1 hm)
    · exact southToNorth w v hy hw hv ((meet_comm ..).1 hm)
  · exact westToEast w v hx hw hv ((meet_comm ..).1 hm)

/-- A satisfying assignment gives an independent set reaching the bound of the grid instance. -/
private theorem gridInstance_complete (φ : CNF) (hφ : ∀ C ∈ φ, List.length C ≤ 3)
    (hs : CNFSat φ) : IndependentSetBZeroCPGFeasible (gridInstance φ) := by
  obtain ⟨f⟩ := filling_of_sat φ hφ hs
  exact (gridInstance_feasible_iff φ).2 ⟨⟨fun v => boardChosen f v.1 v.2.1 v.2.2 = true,
    f.independent_board, f.covers_board⟩⟩

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode bitDecode_bitEncode)

/-- The encoded grid preserves satisfiability for clauses of at most three literals. -/
private theorem gridInstance_accepts_iff (φ : CNF) (hφ : ∀ C ∈ φ, List.length C ≤ 3) :
    independentSetBZeroCPGDec (bitEncode (gridInstance φ)) = true ↔ CNFSat φ := by
  simp only [independentSetBZeroCPGDec, bitDecode_bitEncode, decide_eq_true_eq,
    gridInstance_wellFormed, true_and]
  exact ⟨gridInstance_sound φ hφ, gridInstance_complete φ hφ⟩

open Cslib.CookLevin (satDec)

/-! ### Bounded iteration on bitstrings -/

open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.BitstringEncoding (delimit length_delimit)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode
  polyLengthLe polySize)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyPair polyScan polyDelimit scan)

/-- The counter and context set a space allowance for appending the results of the loop. -/
private noncomputable def enumerationState (q : Polynomial ℕ)
    (ctx cursor output : List Bool) : List Bool :=
  let input := delimit ctx ++ cursor
  delimit ctx ++ (delimit cursor ++
    (delimit (List.replicate ((Polynomial.X * q).eval input.length) false) ++ output))

private noncomputable def enumerationCandidate (q : Polynomial ℕ) (emit : List Bool → List Bool)
    (s : List Bool) : List Bool :=
  let ctx := firstFrame s
  let cursor := (firstFrame (afterFrame s)).tail
  let output := afterFrame (afterFrame (afterFrame s))
  enumerationState q ctx cursor (emit (delimit ctx ++ cursor) ++ output)

private noncomputable def enumerationStep (q : Polynomial ℕ) (emit : List Bool → List Bool)
    (s : List Bool) : List Bool :=
  if (firstFrame (afterFrame s)).isEmpty then s
  else if (enumerationCandidate q emit s).length ≤ s.length then enumerationCandidate q emit s
  else s

private theorem polyIdentity : IsPolyTime (fun x : List Bool => x) := polyDecode polyEncode

private theorem polyEnumerationState (q : Polynomial ℕ) {ctx cursor output : List Bool → List Bool}
    (hc : IsPolyTime ctx) (hi : IsPolyTime cursor) (ho : IsPolyTime output) :
    IsPolyTime (fun s => enumerationState q (ctx s) (cursor s) (output s)) :=
  polyPack hc (polyPack hi (polyPack ((polyPack hc hi).comp (polySize _)) ho))

private theorem polyEnumerationStep (q : Polynomial ℕ) {emit : List Bool → List Bool}
    (hemit : IsPolyTime emit) : IsPolyTime (enumerationStep q emit) := by
  have hc := polyFirstFrame
  have hcursor := polyAfterFrame.comp polyFirstFrame
  have hi := hcursor.comp polyTail
  have ho := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hn : IsPolyTime (enumerationCandidate q emit) :=
    polyEnumerationState q hc hi (polyAppend ((polyPack hc hi).comp hemit) ho)
  unfold enumerationStep
  simpa only [Function.comp_apply, decide_eq_true_eq] using
    polyIte (hcursor.comp polyIsEmpty) polyIdentity
      (polyIte ((polyPair polyIdentity hn).comp polyLengthLe) hn polyIdentity)

private theorem enumerationStep_cons (q : Polynomial ℕ) {emit : List Bool → List Bool}
    (hq : ∀ s, (emit s).length ≤ q.eval s.length) (ctx cursor output : List Bool) (b : Bool) :
    enumerationStep q emit (enumerationState q ctx (b :: cursor) output) =
      enumerationState q ctx cursor (emit (delimit ctx ++ cursor) ++ output) := by
  have h₁ := hq (delimit ctx ++ cursor)
  let k := (delimit ctx ++ cursor).length
  have h₂ : k * q.eval k + q.eval k ≤ (k + 1) * q.eval (k + 1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_left _ (MetaMathlibExt.TM2Composition.eval_mono q (Nat.le_succ k))
  have hn : enumerationCandidate q emit (enumerationState q ctx (b :: cursor) output) =
      enumerationState q ctx cursor (emit (delimit ctx ++ cursor) ++ output) := by
    simp [enumerationCandidate, enumerationState]
  have h₃ : (enumerationState q ctx cursor (emit (delimit ctx ++ cursor) ++ output)).length ≤
      (enumerationState q ctx (b :: cursor) output).length := by
    have hk : (delimit ctx ++ b :: cursor).length = k + 1 := by
      simp [k, Nat.add_assoc]
    have hk' : 2 * ctx.length + 1 + cursor.length = k := by simp [k]
    simp only [enumerationState, Polynomial.eval_mul, Polynomial.eval_X, hk]
    simp only [List.length_append, length_delimit, List.length_cons, List.length_replicate, hk']
    change (emit (delimit ctx ++ cursor)).length ≤ q.eval k at h₁
    omega
  have hnonempty : (firstFrame (afterFrame (enumerationState q ctx (b :: cursor) output))).isEmpty =
      false := by simp [enumerationState]
  simp only [enumerationStep, hnonempty, Bool.false_eq_true, ite_false, hn, ite_eq_left h₃]

/-- Enumerate the output blocks in increasing order of the lengths of counter suffixes. -/
private def enumerate (emit : List Bool → List Bool) (ctx : List Bool) : List Bool → List Bool
  | [] => []
  | _ :: tail => enumerate emit ctx tail ++ emit (delimit ctx ++ tail)

private theorem enumerationStep_iterate (q : Polynomial ℕ) {emit : List Bool → List Bool}
    (hq : ∀ s, (emit s).length ≤ q.eval s.length) (ctx cursor output : List Bool) (n : ℕ)
    (hn : cursor.length ≤ n) :
    (enumerationStep q emit)^[n] (enumerationState q ctx cursor output) =
      enumerationState q ctx [] (enumerate emit ctx cursor ++ output) := by
  induction n generalizing cursor output with
  | zero =>
    have : cursor = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)
    subst cursor
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases cursor with
    | nil =>
      have hs : enumerationStep q emit (enumerationState q ctx [] output) =
          enumerationState q ctx [] output := by simp [enumerationStep, enumerationState]
      rw [hs]
      exact ih [] output (Nat.zero_le n)
    | cons b tail =>
      rw [enumerationStep_cons q hq]
      simpa only [enumerate, List.append_assoc] using
        ih tail (emit (delimit ctx ++ tail) ++ output) (by simpa using hn)

private theorem polyEnumerate {ctx cursor : List Bool → List Bool} (hc : IsPolyTime ctx)
    (hi : IsPolyTime cursor) {emit : List Bool → List Bool} (hemit : IsPolyTime emit) :
    IsPolyTime (fun s => enumerate emit (ctx s) (cursor s)) := by
  obtain ⟨q, hq⟩ := hemit.length_bound
  have hiter := IsPolyTime.iterate (polyEnumerationStep q hemit) 0 (fun s => by
    simp only [length_bitEncode_bits, Nat.add_zero, enumerationStep]
    split
    · exact le_rfl
    · split
      next h => exact Nat.mul_le_mul_left _ h
      · exact le_rfl)
  have hinit := polyEnumerationState q hc hi (polyConst [])
  convert (hinit.comp hiter).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    using 2 with s
  simp only [Function.comp_apply]
  have hlen : (cursor s).length ≤
      (bitEncode (enumerationState q (ctx s) (cursor s) [])).length + 1 := by
    simp only [length_bitEncode_bits, enumerationState, List.length_append, length_delimit]
    omega
  rw [enumerationStep_iterate q hq _ _ _ _ hlen]
  simp [enumerationState]

/-! ### Unary counters for clause positions and grid coordinates -/

private def unary (n : ℕ) : List Bool := List.replicate n false

private theorem enumerate_unary (emit : List Bool → List Bool) (ctx : List Bool) (n : ℕ) :
    enumerate emit ctx (unary n) =
      (List.range n).flatMap (fun i => emit (delimit ctx ++ unary i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact congrArg (· ++ emit (delimit ctx ++ unary n)) ih

open Cslib.Complexity.PolynomialEncoding.UnaryNat (component run_raw)
open Cslib.Complexity.Karp
open MetaMathlibExt
open Computability (encodeNat decodeNat)

private theorem polyLengthAsNat : IsPolyTime (fun s : List Bool => encodeNat s.length) := by
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := component false) (cX := EmitSS.K.A)
    (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
    (Equiv.refl Bool) _ (710 * Polynomial.X + 306) rfl
  intro s
  let initial := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (s.map fun _ => EmitSS.U)
  have hstack : initial .A = TM2Program.cnt EmitSS.U s.length := by
    simp [initial, TM2Program.cnt]
  obtain ⟨v, T, hr, hOut, _⟩ := run_raw s.length [] false initial hstack
    (by simp [initial]) (by simp [initial]) (by simp [initial]) (by simp [initial])
  exact ⟨v, T, by simpa [initial, component] using hr, by simpa using hOut⟩

private abbrev TimedNat (f : List Bool → ℕ) := IsPolyTime (fun s => unary (f s))

private theorem timedConst (n : ℕ) : TimedNat (fun _ => n) := polyConst (unary n)

private theorem timedLength {f : List Bool → List Bool} (hf : IsPolyTime f) :
    TimedNat (fun s => (f s).length) := by
  simpa only [TimedNat, Function.comp_def, unary, Polynomial.eval_X] using
    hf.comp (polySize Polynomial.X)

private theorem timedAdd {a b : List Bool → ℕ} (ha : TimedNat a) (hb : TimedNat b) :
    TimedNat (fun s => a s + b s) := by
  simpa only [TimedNat, unary, List.replicate_add] using polyAppend ha hb

private theorem timedMulConst (n : ℕ) {f : List Bool → ℕ} (hf : TimedNat f) :
    TimedNat (fun s => n * f s) := by
  have he (a : ℕ) : (Polynomial.C n * Polynomial.X : Polynomial ℕ).eval a = n * a := by
    simp
  convert hf.comp (polySize (Polynomial.C n * Polynomial.X)) using 2 with s
  simp only [Function.comp_apply, unary, List.length_replicate, he]

private theorem timedPred {f : List Bool → ℕ} (hf : TimedNat f) :
    TimedNat (fun s => f s - 1) := by
  convert hf.comp polyTail using 2 with s
  cases h : f s <;> simp [h, unary, List.replicate_succ]

private theorem timedEncode {f : List Bool → ℕ} (hf : TimedNat f) :
    IsPolyTime (fun s => encodeNat (f s)) := by
  simpa [Function.comp_def, unary] using hf.comp polyLengthAsNat

private theorem timedLe {a b : List Bool → ℕ} (ha : TimedNat a) (hb : TimedNat b) :
    IsPolyTime (fun s => decide (a s ≤ b s)) := by
  simpa [Function.comp_def, unary] using (polyPair hb ha).comp polyLengthLe

private theorem timedEq {a b : List Bool → ℕ} (ha : TimedNat a) (hb : TimedNat b) :
    IsPolyTime (fun s => decide (a s = b s)) := by
  convert polyNatEq (timedEncode ha) (timedEncode hb) using 2 with s
  simp

private theorem timedIte {g : List Bool → Bool} {a b : List Bool → ℕ} (hg : IsPolyTime g)
    (ha : TimedNat a) (hb : TimedNat b) : TimedNat (fun s => if g s then a s else b s) := by
  convert polyIte hg ha hb using 2 with s
  cases h : g s <;> simp [h]

private theorem timedIf {g : List Bool → Prop} [DecidablePred g] {a b : List Bool → ℕ}
    (hg : IsPolyTime (fun s => decide (g s))) (ha : TimedNat a) (hb : TimedNat b) :
    TimedNat (fun s => if g s then a s else b s) := by
  simpa only [decide_eq_true_eq] using timedIte hg ha hb

private def divisionStep (d : ℕ) (r : Fin (d + 1)) (_ : Bool) : Fin (d + 1) × List Bool :=
  if h : r.val + 1 < d + 1 then (⟨r.val + 1, h⟩, []) else (0, [false])

private theorem divisionScan (d : ℕ) (r : Fin (d + 1)) (s : List Bool) :
    scan (divisionStep d) (fun _ => []) r s = unary ((r.val + s.length) / (d + 1)) := by
  induction s generalizing r with
  | nil =>
    simp [scan, Nat.div_eq_of_lt r.isLt, unary]
  | cons b s ih =>
    by_cases h : r.val + 1 < d + 1
    · simpa [scan, divisionStep, h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using ih ⟨r.val + 1, h⟩
    · have hr : r.val + 1 = d + 1 := by have := r.isLt; omega
      have hn : r.val + (s.length + 1) = s.length + (d + 1) := by omega
      simp [scan, divisionStep, h, ih, hn, Nat.add_div_right, unary, List.replicate_succ]

private theorem timedDiv (d : ℕ) {f : List Bool → ℕ} (hf : TimedNat f) :
    TimedNat (fun s => f s / (d + 1)) := by
  simpa only [TimedNat, Function.comp_def, divisionScan, unary, Fin.val_zero, zero_add,
    List.length_replicate] using
    hf.comp (polyScan (divisionStep d) (fun _ => []) 0)

private def residueStep (d : ℕ) (r : Fin (d + 1)) (b : Bool) : Fin (d + 1) × List Bool :=
  ((divisionStep d r b).1, [])

private theorem residueScan (d : ℕ) (r : Fin (d + 1)) (s : List Bool) :
    scan (residueStep d) (fun k => unary k.val) r s = unary ((r.val + s.length) % (d + 1)) := by
  induction s generalizing r with
  | nil =>
    simp [scan, Nat.mod_eq_of_lt r.isLt]
  | cons b s ih =>
    rw [scan]
    change scan (residueStep d) (fun k => unary k.val) (residueStep d r b).1 s = _
    rw [ih]
    by_cases h : r.val + 1 < d + 1
    · simp [residueStep, divisionStep, h, Nat.add_comm, Nat.add_left_comm]
    · have hn : r.val + (s.length + 1) = s.length + (d + 1) := by have := r.isLt; omega
      simp [residueStep, divisionStep, h, hn]

private theorem timedMod (d : ℕ) {f : List Bool → ℕ} (hf : TimedNat f) :
    TimedNat (fun s => f s % (d + 1)) := by
  convert hf.comp (polyScan (residueStep d) (fun k => unary k.val) 0) using 2 with s
  simpa only [Function.comp_apply, unary, Fin.val_zero, zero_add, List.length_replicate] using
    (residueScan d 0 (unary (f s))).symm

open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open MetaMathlibExt.BitstringEncoding (undelimitBlocks)
open MetaMathlibExt.BinaryNatEncoding (bitEncode_nat)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private def clauseCount (s : List Bool) : ℕ := (frameMarks s).length

private theorem timedClauseCount : TimedNat clauseCount :=
  timedLength (polyScan _ _ _)

private theorem encodeList_eq {α : Type} [MetaMathlibExt.BitstringEncoding α] (xs : List α) :
    bitEncode xs = (xs.map (delimit ∘ bitEncode)).flatten := by
  change ((xs.map bitEncode).map delimit).flatten = _
  rw [List.map_map]

private theorem clauseCount_encode (φ : CNF) : clauseCount (bitEncode φ) = φ.length := by
  rw [clauseCount, encodeList_eq, ← List.map_map, frameMarks_frames]
  simp

private theorem frameAt_encode {α : Type} [MetaMathlibExt.BitstringEncoding α]
    (xs : List α) (i : ℕ) :
    frameAt (encodeNat i) (bitEncode xs) = (xs[i]?).elim [] bitEncode := by
  rw [encodeList_eq, ← List.map_map]
  rw [frameAt, MetaMathlibExt.BitstringEncoding.undelimitBlocks_flatten_delimit]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, Option.getD]
  cases xs[i]? <;> rfl

private theorem encodeProd_eq {α β : Type}
    [MetaMathlibExt.BitstringEncoding α] [MetaMathlibExt.BitstringEncoding β] (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private def literalWord (s : List Bool) (i : ℕ) : List Bool :=
  frameAt (encodeNat (i % 3)) (frameAt (encodeNat (i / 3)) s)

private theorem literalWord_encode (φ : CNF) (i : ℕ) :
    literalWord (bitEncode φ) i = (literalAt φ i).elim [] bitEncode := by
  rw [literalWord, frameAt_encode]
  unfold literalAt
  cases φ[i / 3]? with
  | none => rfl
  | some c => exact frameAt_encode c _

private theorem polyLiteralWord {φ : List Bool → List Bool} {j : List Bool → ℕ}
    (hφ : IsPolyTime φ) (hj : TimedNat j) :
    IsPolyTime (fun s => literalWord (φ s) (j s)) :=
  polyFrameAt (timedEncode (timedMod 2 hj)) (polyFrameAt (timedEncode (timedDiv 2 hj)) hφ)

private def wordAbsent (s : List Bool) (j : ℕ) : Bool :=
  (literalWord s j).isEmpty

private theorem wordAbsent_encode (φ : CNF) (j : ℕ) :
    wordAbsent (bitEncode φ) j = (literalAt φ j).isNone := by
  unfold wordAbsent
  rw [literalWord_encode]
  cases literalAt φ j with
  | none => rfl
  | some p =>
    change (delimit (bitEncode p.1) ++ bitEncode p.2).isEmpty = false
    cases (bitEncode p.1) <;> rfl

private def wordBan (s : List Bool) (r c : ℕ) : Bool :=
  let a := literalWord s (r / 2)
  let b := literalWord s c
  !a.isEmpty && !b.isEmpty &&
    decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    (afterFrame b).headD false == decide (r % 2 = 1)

private theorem wordBan_encode (φ : CNF) (r c : ℕ) :
    wordBan (bitEncode φ) r c = banBit φ r c := by
  simp only [wordBan, banBit, literalWord_encode]
  cases ha : literalAt φ (r / 2) <;> cases hb : literalAt φ c
  case none.none => rfl
  case none.some => rfl
  case some.none =>
    simp only [Option.elim_none, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_and]
  case some.some a b =>
    simp only [Option.elim_some]
    rcases a with ⟨u, su⟩
    rcases b with ⟨v, sv⟩
    have hbool (b : Bool) : bitEncode b = [b] := rfl
    simp only [encodeProd_eq, bitEncode_nat, hbool]
    have nonempty (w : List Bool) (b : Bool) : (delimit w ++ [b]).isEmpty = false := by
      cases w <;> rfl
    apply Bool.eq_iff_iff.2
    simp [nonempty]

private theorem polyWordBan {φ : List Bool → List Bool} {r c : List Bool → ℕ}
    (hφ : IsPolyTime φ) (hr : TimedNat r) (hc : TimedNat c) :
    IsPolyTime (fun s => wordBan (φ s) (r s) (c s)) := by
  have a := polyLiteralWord hφ (timedDiv 1 hr)
  have b := polyLiteralWord hφ hc
  have hsign := combine BEq.beq (polyHead (b.comp polyAfterFrame))
    (timedEq (timedMod 1 hr) (timedConst 1))
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and (polyNotB (a.comp polyIsEmpty)) (polyNotB (b.comp polyIsEmpty)))
      (polyNatEq (a.comp polyFirstFrame) (b.comp polyFirstFrame))) hsign

private def wordMode (s : List Bool) (x y : ℕ) : ℕ :=
  let n := clauseCount s
  let c := x - 1
  if x = 0 then
    if 0 < y ∧ y ≤ 6 * n then if y % 2 = 1 then 2 else 3 else 16
  else if y = 0 then
    if x ≤ 3 * n then
      if c % 3 = 0 then 6 else if c % 3 = 2 then 7 else
        let j := 3 * (c / 3)
        8 + mask (wordAbsent s j) (wordAbsent s (j + 1)) (wordAbsent s (j + 2))
    else 16
  else if x ≤ 3 * n ∧ y ≤ 6 * n then
    if wordBan s (y - 1) c then 1 else 0
  else if x = 3 * n + 1 ∧ y ≤ 6 * n then 4
  else if y = 6 * n + 1 ∧ x ≤ 3 * n then 5
  else 16

private theorem wordMode_encode (φ : CNF) (x y : ℕ) :
    wordMode (bitEncode φ) x y = (boardMode φ x y).val := by
  simp only [wordMode, boardMode, clauseCount_encode, clauseMode, wordAbsent_encode, wordBan_encode]
  split <;> split <;> try rfl
  all_goals repeat' (first | split | rfl)

private theorem timedWordMode {φ : List Bool → List Bool} {x y : List Bool → ℕ}
    (hφ : IsPolyTime φ) (hx : TimedNat x) (hy : TimedNat y) :
    TimedNat (fun s => wordMode (φ s) (x s) (y s)) := by
  have hn := hφ.comp timedClauseCount
  have ht := timedMulConst 3 hn
  have hu := timedMulConst 6 hn
  have hc := timedPred hx
  have hj := timedMulConst 3 (timedDiv 2 hc)
  have hf {p : List Bool → ℕ} (hp : TimedNat p) :
      TimedNat (fun s => (wordAbsent (φ s) (p s)).toNat) := by
    convert timedIte ((polyLiteralWord hφ hp).comp polyIsEmpty) (timedConst 1) (timedConst 0)
      using 2 with s
    simp only [Function.comp_apply, wordAbsent]
    have hb (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
    exact hb _
  have hmask := timedAdd (timedAdd (hf hj) (timedMulConst 2 (hf (timedAdd hj (timedConst 1)))))
    (timedMulConst 4 (hf (timedAdd hj (timedConst 2))))
  have hxl := timedLe hx ht
  have hyl := timedLe hy hu
  have hy0 := timedEq hy (timedConst 0)
  have hand {p q : List Bool → Prop} [DecidablePred p] [DecidablePred q]
      (hp : IsPolyTime fun s => decide (p s)) (hq : IsPolyTime fun s => decide (q s)) :
      IsPolyTime (fun s => decide (p s ∧ q s)) := by
    convert combine Bool.and hp hq using 2 with s
  have hp : IsPolyTime (fun s => decide (0 < y s)) := by
    simpa [Nat.pos_iff_ne_zero] using polyNotB hy0
  unfold wordMode
  refine timedIf (timedEq hx (timedConst 0))
    (timedIf (hand hp hyl)
      (timedIf (timedEq (timedMod 1 hy) (timedConst 1)) (timedConst 2) (timedConst 3))
      (timedConst 16)) ?_
  refine timedIf hy0 (timedIf hxl ?_ (timedConst 16)) ?_
  · exact timedIf (timedEq (timedMod 2 hc) (timedConst 0)) (timedConst 6)
      (timedIf (timedEq (timedMod 2 hc) (timedConst 2)) (timedConst 7)
        (timedAdd (timedConst 8) hmask))
  · exact timedIf (hand hxl hyl)
      (timedIte (polyWordBan hφ (timedPred hy) hc) (timedConst 1) (timedConst 0))
      (timedIf (hand (timedEq hx (timedAdd ht (timedConst 1))) hyl) (timedConst 4)
        (timedIf (hand (timedEq hy (timedAdd hu (timedConst 1))) hxl) (timedConst 5)
          (timedConst 16)))

private theorem timedRangeCount {ctx : List Bool → List Bool} (hc : IsPolyTime ctx)
    {n : List Bool → ℕ} (hn : TimedNat n) {p : List Bool → Bool} (hp : IsPolyTime p) :
    TimedNat (fun s =>
      ((List.range (n s)).filter fun i => p (delimit (ctx s) ++ unary i)).length) := by
  have he := polyEnumerate hc hn (polyIte hp (polyConst [false]) (polyConst []))
  convert he using 2 with s
  rw [enumerate_unary]
  let q := fun i => p (delimit (ctx s) ++ unary i)
  change unary ((List.range (n s)).filter q).length =
    (List.range (n s)).flatMap (fun i => if q i then [false] else [])
  generalize List.range (n s) = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases h : q i
    · simp only [List.filter_cons, List.flatMap_cons, h, Bool.false_eq_true, ite_false,
        List.nil_append, ih]
    · simp only [List.filter_cons, List.flatMap_cons, h, ite_true, List.length_cons]
      have hs (n : ℕ) : unary (n + 1) = false :: unary n := List.replicate_succ
      rw [hs, ih]
      rfl

private def binaryLe (a b : List Bool) : Bool := !(decide (decodeNat b < decodeNat a))

private theorem binaryLe_encode (a b : ℕ) :
    binaryLe (encodeNat a) (encodeNat b) = decide (a ≤ b) := by
  simp [binaryLe, ← decide_not]

private theorem polyBinaryLe {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => binaryLe (a s) (b s)) :=
  polyNotB (polyNatLt hb ha)

private theorem countLt (n k : ℕ) :
    ((List.range n).filter fun i => decide (i < k)).length = min n k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n < k
    · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
    · simp [h, Nat.min_eq_right (Nat.le_of_not_gt h),
        Nat.min_eq_right ((Nat.le_of_not_gt h).trans (Nat.le_succ n))]

private theorem timedQuotient {a d : List Bool → ℕ} (ha : TimedNat a) (hd : TimedNat d) :
    TimedNat (fun s => a s / d s) := by
  have hc := polyPack ha hd
  let bound : List Bool → ℕ := fun w => (firstFrame (firstFrame w)).length
  let divisor : List Bool → ℕ := fun w => (afterFrame (firstFrame w)).length
  let index : List Bool → ℕ := fun w => (afterFrame w).length + 1
  have hb : TimedNat bound := timedLength (polyFirstFrame.comp polyFirstFrame)
  have he : TimedNat divisor := timedLength (polyFirstFrame.comp polyAfterFrame)
  have hi : TimedNat index := timedAdd (timedLength polyAfterFrame) (timedConst 1)
  have hp := polyBinaryLe (polyEncodeMul (timedEncode hi) (timedEncode he)) (timedEncode hb)
  have hh := timedRangeCount hc ha hp
  have h0 := timedEq hd (timedConst 0)
  convert timedIte h0 (timedConst 0) hh using 2 with s
  simp only [unary, List.length_replicate, firstFrame_delimit, afterFrame_delimit, bound,
    divisor, index, binaryLe_encode, Computability.decode_encodeNat, decide_eq_true_eq]
  by_cases h : d s = 0
  · simp [h]
  · rw [ite_eq_right (by simpa using h)]
    simp only [← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h), Nat.add_one_le_iff]
    rw [countLt, Nat.min_eq_right (Nat.div_le_self _ _)]

private theorem timedRemainder {a d : List Bool → ℕ} (ha : TimedNat a) (hd : TimedNat d) :
    TimedNat (fun s => a s % d s) := by
  have hq := timedQuotient ha hd
  let base := fun s => encodeNat (a s / d s * d s)
  have hbase : IsPolyTime base := by
    simpa [base] using polyEncodeMul (timedEncode hq) (timedEncode hd)
  have hc := polyPack hbase ha
  have hp := polyBinaryLe
    (polyEncodeAdd (polyFirstFrame.comp polyFirstFrame)
      (timedEncode (timedAdd (timedLength polyAfterFrame) (timedConst 1))))
    (timedEncode (timedLength (polyFirstFrame.comp polyAfterFrame)))
  convert timedRangeCount hc ha hp using 2 with s
  simp only [Function.comp_apply, base, firstFrame_delimit, afterFrame_delimit, binaryLe_encode,
    unary, List.length_replicate, Computability.decode_encodeNat]
  have ht (i : ℕ) : a s / d s * d s + (i + 1) ≤ a s ↔ i < a s % d s := by
    have := Nat.mod_add_div (a s) (d s)
    rw [Nat.mul_comm] at this
    omega
  simp only [ht, countLt, Nat.min_eq_right (Nat.mod_le _ _)]

/-! ### Emitting the graph and counting its designated points -/

private def tileCountX (s : List Bool) : ℕ := 3 * clauseCount s + 2
private def tileCountY (s : List Bool) : ℕ := 6 * clauseCount s + 2
private def vertexCount (s : List Bool) : ℕ := tileCountX s * (tileCountY s * 33)

private theorem timedTileCountY : TimedNat tileCountY :=
  timedAdd (timedMulConst 6 timedClauseCount) (timedConst 2)

private theorem timedVertexCount : TimedNat vertexCount := by
  let p : Polynomial ℕ := (3 * Polynomial.X + 2) * ((6 * Polynomial.X + 2) * 33)
  convert timedClauseCount.comp (polySize p) using 2 with s
  simp [unary, vertexCount, tileCountX, tileCountY, p]

private def vertexX (s : List Bool) (j : ℕ) : ℕ := j / (33 * tileCountY s)
private def vertexY (s : List Bool) (j : ℕ) : ℕ := (j % (33 * tileCountY s)) / 33

private def recordFields (seg : ((ℕ × ℕ) × (ℕ × ℕ))) (key : ℕ × ℕ) : List ℕ :=
  [seg.1.1, seg.1.2, seg.2.1, seg.2.2, key.1, key.2]

private def localRecords : List (List (List ℕ)) :=
  List.ofFn fun m : Fin 17 => List.ofFn fun p : Pin => recordFields (layout m p) (localKey m p)

private def coordinate (fields : List Bool) (i : ℕ) : List Bool := frameAt (encodeNat i) fields

private def recordWord (s : List Bool) (j : ℕ) : List Bool :=
  let x := vertexX s j
  let y := vertexY s j
  let fields := coordinate (coordinate (bitEncode localRecords) (wordMode s x y)) (j % 33)
  (List.range 6).flatMap fun i =>
    delimit (encodeNat (100 * (if i % 2 = 0 then x else y) + decodeNat (coordinate fields i)))

private theorem polyCoordinate {f : List Bool → List Bool} {i : List Bool → ℕ}
    (hf : IsPolyTime f) (hi : TimedNat i) :
    IsPolyTime (fun s => coordinate (f s) (i s)) :=
  polyFrameAt (timedEncode hi) hf

private theorem polyRecordFields {fields : List Bool → List Bool} {x y : List Bool → ℕ}
    (hf : IsPolyTime fields) (hx : TimedNat x) (hy : TimedNat y) (l : List ℕ) :
    IsPolyTime (fun s => l.flatMap fun i =>
      delimit (encodeNat (100 * (if i % 2 = 0 then x s else y s) +
        decodeNat (coordinate (fields s) i)))) := by
  induction l with
  | nil => exact polyConst []
  | cons i l ih =>
    have ht : TimedNat (fun s => if i % 2 = 0 then x s else y s) := by
      by_cases h : i % 2 = 0 <;> simp only [h, ite_true, ite_false] <;> assumption
    have ha : IsPolyTime (fun s => encodeNat (100 * (if i % 2 = 0 then x s else y s) +
        decodeNat (coordinate (fields s) i))) := by
      simpa only [Computability.decode_encodeNat] using
        polyEncodeAdd (timedEncode (timedMulConst 100 ht)) (polyCoordinate hf (timedConst i))
    exact polyPack ha ih

set_option maxRecDepth 3000 in
private theorem polyRecordWord {f : List Bool → List Bool} {j : List Bool → ℕ}
    (hf : IsPolyTime f) (hj : TimedNat j) : IsPolyTime (fun s => recordWord (f s) (j s)) := by
  have hy0 := timedMulConst 33 (hf.comp timedTileCountY)
  have hx := timedQuotient hj hy0
  have hy := timedDiv 32 (timedRemainder hj hy0)
  have hm := timedWordMode hf hx hy
  have hpin := timedMod 32 hj
  have hrecord := polyCoordinate (polyCoordinate (polyConst (bitEncode localRecords)) hm) hpin
  unfold recordWord
  exact polyRecordFields hrecord hx hy _

private theorem boardIndex_val {m : ℕ} (v : Board m) :
    (boardIndex m v).val = v.1.val * ((6 * m + 2) * 33) + v.2.1.val * 33 + v.2.2.val := by
  change (finProdFinEquiv (v.1, finProdFinEquiv v.2)).val = _
  simp only [finProdFinEquiv_apply_val]
  ac_rfl

private theorem encodeTranslatedRecord (x y : ℕ) (seg : ((ℕ × ℕ) × (ℕ × ℕ))) (key : ℕ × ℕ) :
    ((List.range 6).flatMap fun i => delimit
      (encodeNat (100 * (if i % 2 = 0 then x else y) +
        decodeNat (coordinate (bitEncode (recordFields seg key)) i)))) =
      bitEncode (recordFields (place x y seg) (translate x y key)) := by
  conv_rhs => rw [encodeList_eq]
  have hl : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [hl]
  simp [recordFields, coordinate, frameAt_encode, place, translate]

private theorem recordWord_encode (φ : CNF) (v : Board φ.length) :
    recordWord (bitEncode φ) (boardIndex φ.length v).val =
      bitEncode (recordFields (boardSegment φ v) (boardKey φ v)) := by
  have hm : wordMode (bitEncode φ) v.1 v.2.1 = (boardMode φ v.1 v.2.1).val :=
    wordMode_encode _ _ _
  have hi := boardIndex_val v
  have hlt : v.2.1.val * 33 + v.2.2.val < 33 * (6 * φ.length + 2) := by
    have := v.2.1.isLt
    have := v.2.2.isLt
    omega
  have hr : (boardIndex φ.length v).val % (33 * (6 * φ.length + 2)) =
      v.2.1.val * 33 + v.2.2.val := by
    rw [hi, Nat.add_assoc, Nat.mul_comm (6 * φ.length + 2) 33, Nat.mul_comm v.1.val,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hx : vertexX (bitEncode φ) (boardIndex φ.length v).val = v.1.val := by
    unfold vertexX tileCountY
    rw [clauseCount_encode, hi, Nat.add_assoc, Nat.mul_comm (6 * φ.length + 2) 33]
    rw [Nat.mul_comm v.1.val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hy : vertexY (bitEncode φ) (boardIndex φ.length v).val = v.2.1.val := by
    unfold vertexY tileCountY
    rw [clauseCount_encode, hr, Nat.mul_comm v.2.1.val, Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt v.2.2.isLt, Nat.add_zero]
  have hp : (boardIndex φ.length v).val % 33 = v.2.2.val := by
    rw [hi, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm _ 33,
      Nat.mul_add_mod, Nat.mod_eq_of_lt v.2.2.isLt]
  have hfields :
      coordinate (coordinate (bitEncode localRecords) (boardMode φ v.1 v.2.1).val) v.2.2.val =
        bitEncode (recordFields (layout (boardMode φ v.1 v.2.1) v.2.2)
          (localKey (boardMode φ v.1 v.2.1) v.2.2)) := by
    simp only [localRecords, coordinate, frameAt_encode, List.getElem?_ofFn,
      Fin.isLt, dite_eq_left, Option.elim_some]
  simp only [recordWord, hx, hy, hp, hm, hfields, boardSegment, boardKey]
  exact encodeTranslatedRecord _ _ _ _

private def inputRecord (s : List Bool) : List Bool :=
  recordWord (firstFrame s) (afterFrame s).length

private def emitRecord : List Bool → List Bool := delimit ∘ inputRecord

private def collectRecords (s : List Bool) : List Bool :=
  enumerate emitRecord s (unary (vertexCount s))

private theorem polyInputRecord : IsPolyTime inputRecord := by
  unfold inputRecord
  exact polyRecordWord (f := firstFrame) (j := fun s => (afterFrame s).length)
    polyFirstFrame (timedLength polyAfterFrame)

private theorem polyEmitRecord : IsPolyTime emitRecord := by
  unfold emitRecord
  exact IsPolyTime.comp (f := inputRecord) (g := delimit) polyInputRecord polyDelimit

private theorem polyCollectRecords : IsPolyTime collectRecords := by
  unfold collectRecords
  exact polyEnumerate (emit := emitRecord) polyIdentity timedVertexCount polyEmitRecord

private def boardRecords (φ : CNF) : List (List ℕ) :=
  List.ofFn fun j =>
    let v := (boardIndex φ.length).symm j
    recordFields (boardSegment φ v) (boardKey φ v)

private theorem boardRecords_length (φ : CNF) :
    (boardRecords φ).length = (3 * φ.length + 2) * ((6 * φ.length + 2) * 33) :=
  List.length_ofFn

set_option maxRecDepth 3000 in
private theorem collectRecords_encode (φ : CNF) :
    collectRecords (bitEncode φ) = bitEncode (boardRecords φ) := by
  rw [collectRecords, enumerate_unary]
  simp only [emitRecord, Function.comp_apply, inputRecord, firstFrame_delimit, afterFrame_delimit,
    unary, List.length_replicate, vertexCount, tileCountX, tileCountY, clauseCount_encode]
  rw [List.flatMap_def]
  conv_rhs => rw [encodeList_eq]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, boardRecords_length]
  · intro j hj hj'
    simp only [List.getElem_map, List.getElem_range, boardRecords, List.getElem_ofFn,
      Function.comp_apply]
    have hjn : j < (3 * φ.length + 2) * ((6 * φ.length + 2) * 33) := by
      simpa only [List.length_map, List.length_range] using hj
    let k : Fin ((3 * φ.length + 2) * ((6 * φ.length + 2) * 33)) := ⟨j, hjn⟩
    have hk := recordWord_encode φ ((boardIndex φ.length).symm k)
    simpa only [Equiv.apply_symm_apply] using congrArg delimit hk

private theorem boardRecordAt (φ : CNF)
    (j : Fin ((3 * φ.length + 2) * ((6 * φ.length + 2) * 33))) :
    coordinate (bitEncode (boardRecords φ)) j.val =
      bitEncode (recordFields (boardSegment φ ((boardIndex φ.length).symm j))
        (boardKey φ ((boardIndex φ.length).symm j))) := by
  rw [coordinate, frameAt_encode, boardRecords, List.getElem?_ofFn, dite_eq_left j.isLt]
  rfl

private def coordinateTest (cmp : List Bool → List Bool → Bool)
    (a b : List Bool) (coords : ℕ × ℕ) :=
  cmp (coordinate a coords.1) (coordinate b coords.2)

private def recordsMeet (a b : List Bool) : Bool :=
  ([(0, 2), (1, 3)].all (coordinateTest binaryLe a b)) &&
    ([(0, 2), (1, 3)].all (coordinateTest binaryLe b a))

private theorem recordsMeet_encode {s t : ((ℕ × ℕ) × (ℕ × ℕ))} {k l : ℕ × ℕ}
    (hs : s.1 ≤ s.2) (ht : t.1 ≤ t.2) :
    recordsMeet (bitEncode (recordFields s k)) (bitEncode (recordFields t l)) =
      decide (meet s t) := by
  apply Bool.eq_iff_iff.2
  simp only [recordsMeet, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    coordinateTest, coordinate, frameAt_encode, recordFields, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.elim_some, bitEncode_nat, binaryLe_encode,
    decide_eq_true_eq]
  rw [meet_components]
  simp only [Prod.le_def] at hs ht
  tauto

private theorem polyRecordsMeet {a b : List Bool → List Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => recordsMeet (a s) (b s)) := by
  have two {p q : List Bool → List Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
      IsPolyTime (fun s => [(0, 2), (1, 3)].all (coordinateTest binaryLe (p s) (q s))) := by
    simpa only [List.all_cons, List.all_nil, Bool.and_true, coordinateTest] using
      combine Bool.and (polyBinaryLe (polyCoordinate hp (timedConst 0))
        (polyCoordinate hq (timedConst 2))) (polyBinaryLe (polyCoordinate hp (timedConst 1))
        (polyCoordinate hq (timedConst 3)))
  exact combine Bool.and (two ha hb) (two hb ha)

private def edgeChunk (records : List Bool) (i j : ℕ) : List Bool :=
  if decide (i < j) && recordsMeet (coordinate records i) (coordinate records j)
  then delimit (bitEncode (i, j))
  else []

private theorem polyEdgeChunk {f : List Bool → List Bool} {i j : List Bool → ℕ} (hf : IsPolyTime f)
    (hi : TimedNat i) (hj : TimedNat j) :
    IsPolyTime (fun s => edgeChunk (f s) (i s) (j s)) := by
  have hlt := polyNatLt (timedEncode hi) (timedEncode hj)
  have hcmp := polyRecordsMeet (polyCoordinate hf hi) (polyCoordinate hf hj)
  have ht : IsPolyTime (fun s => decide (i s < j s)) := by simpa using hlt
  exact polyIte (combine Bool.and ht hcmp)
    ((polyPack (timedEncode hi) (timedEncode hj)).comp polyDelimit) (polyConst [])

private def edgeBytes (r : List Bool) : List Bool :=
  let count := unary (clauseCount r)
  enumerate (fun w =>
    let r := firstFrame w
    enumerate (fun t => edgeChunk (firstFrame (firstFrame t))
      (afterFrame (firstFrame t)).length (afterFrame t).length) w (unary (clauseCount r)))
    r count

private theorem polyEdgeBytes : IsPolyTime edgeBytes :=
  polyEnumerate polyIdentity timedClauseCount
    (polyEnumerate polyIdentity (polyFirstFrame.comp timedClauseCount)
      (polyEdgeChunk (polyFirstFrame.comp polyFirstFrame)
        (timedLength (polyFirstFrame.comp polyAfterFrame)) (timedLength polyAfterFrame)))

private theorem edgeBytes_encode (φ : CNF) :
    edgeBytes (bitEncode (boardRecords φ)) = bitEncode (gridInstance φ).2.1 := by
  let n := ((3 * φ.length + 2) * ((6 * φ.length + 2) * 33))
  let P : Fin n → ((ℕ × ℕ) × (ℕ × ℕ)) := boardSegment φ ∘ (boardIndex φ.length).symm
  let R := bitEncode (boardRecords φ)
  have hn : clauseCount R = n := by
    simp only [R]
    rw [clauseCount, encodeList_eq, ← List.map_map, frameMarks_frames]
    simp only [List.length_replicate, List.length_map, boardRecords_length, n]
  change edgeBytes R = bitEncode (contactEdges P)
  rw [edgeBytes, enumerate_unary]
  simp only [firstFrame_delimit, afterFrame_delimit, hn, enumerate_unary]
  simp only [unary, List.length_replicate]
  have hchunks (i j : ℕ) (hi : i < n) (hj : j < n) :
      edgeChunk R i j = if i < j ∧ meet (P ⟨i, hi⟩) (P ⟨j, hj⟩) then
        delimit (bitEncode (i, j)) else [] := by
    let u : Fin n := ⟨i, hi⟩
    let v : Fin n := ⟨j, hj⟩
    have hr (k : Fin n) :
        coordinate R k.val = bitEncode (recordFields (P k)
          (boardKey φ ((boardIndex φ.length).symm k))) := by
      exact boardRecordAt φ k
    have hu : (P u).1 ≤ (P u).2 := (board_proper φ ((boardIndex φ.length).symm u)).1.le
    have hv : (P v).1 ≤ (P v).2 := (board_proper φ ((boardIndex φ.length).symm v)).1.le
    change (if decide (i < j) && recordsMeet (coordinate R u.val) (coordinate R v.val)
        then _ else _) = _
    rw [hr u, hr v, recordsMeet_encode hu hv]
    by_cases hlt : i < j <;> by_cases hm : meet (P u) (P v) <;> simp [hlt, hm, u, v]
  rw [encodeList_eq]
  rw [← List.flatMap_def]
  simp only [contactEdges, ascendingPairs, List.filter_flatMap, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i hi
  have hi' := List.mem_range.1 hi
  rw [List.filter_map, List.flatMap_map]
  rw [List.filter_filter]
  let pred := fun j =>
    (if h : i < n ∧ j < n then decide (meet (P ⟨i, h.1⟩) (P ⟨j, h.2⟩)) else false) &&
      decide (i < j)
  suffices ∀ js : List ℕ, (∀ j ∈ js, j < n) →
      js.flatMap (edgeChunk R i) =
        (js.filter pred).flatMap (fun j => delimit (bitEncode (i, j))) by
    exact this (List.range n) (fun j hj => List.mem_range.1 hj)
  intro js
  induction js with
  | nil => intro _; rfl
  | cons j js ih =>
    intro hb
    have hj := hb j List.mem_cons_self
    have ht := ih fun k hk => hb k (List.mem_cons_of_mem _ hk)
    rw [List.flatMap_cons, hchunks i j hi' hj]
    by_cases hlt : i < j <;> by_cases hm : meet (P ⟨i, hi'⟩) (P ⟨j, hj⟩) <;>
      simp [pred, hlt, hm, hi', hj, ht]

private def recordsSameKey (a b : List Bool) : Bool :=
  decide (decodeNat (coordinate a 4) = decodeNat (coordinate b 4)) &&
  decide (decodeNat (coordinate a 5) = decodeNat (coordinate b 5))

private theorem polyRecordsSameKey {a b : List Bool → List Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => recordsSameKey (a s) (b s)) :=
  combine Bool.and
    (polyNatEq (polyCoordinate ha (timedConst 4)) (polyCoordinate hb (timedConst 4)))
    (polyNatEq (polyCoordinate ha (timedConst 5)) (polyCoordinate hb (timedConst 5)))

private def firstOccurrence (r : List Bool) (i : ℕ) : Bool :=
  !((List.range i).any fun j => recordsSameKey (coordinate r i) (coordinate r j))

private theorem polyFirstOccurrence {r : List Bool → List Bool} {i : List Bool → ℕ}
    (hr : IsPolyTime r) (hi : TimedNat i) :
    IsPolyTime (fun s => firstOccurrence (r s) (i s)) := by
  have hp := polyRecordsSameKey
    (polyCoordinate (polyFirstFrame.comp polyFirstFrame)
      (timedLength (polyFirstFrame.comp polyAfterFrame)))
    (polyCoordinate (polyFirstFrame.comp polyFirstFrame) (timedLength polyAfterFrame))
  have hm := timedRangeCount (polyPack hr hi) hi hp
  have hh := hm.comp polyIsEmpty
  convert hh using 2 with s
  simp only [Function.comp_apply, unary, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate, firstOccurrence]
  let p := fun j => recordsSameKey (coordinate (r s) (i s)) (coordinate (r s) j)
  change (!((List.range (i s)).any p)) =
    (List.replicate (((List.range (i s)).filter p).length) false).isEmpty
  generalize List.range (i s) = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h, List.replicate_succ, ih]

private def keyCount (r : List Bool) : ℕ :=
  ((List.range (clauseCount r)).filter (firstOccurrence r)).length

private theorem timedKeyCount : TimedNat keyCount := by
  have h := timedRangeCount polyIdentity timedClauseCount
    (polyFirstOccurrence polyFirstFrame (timedLength polyAfterFrame))
  simpa only [TimedNat, keyCount, firstFrame_delimit, afterFrame_delimit, unary,
    List.length_replicate] using h

private theorem recordsSameKey_encode (s t : ((ℕ × ℕ) × (ℕ × ℕ))) (k l : ℕ × ℕ) :
    recordsSameKey (bitEncode (recordFields s k)) (bitEncode (recordFields t l)) = true ↔
      k = l := by
  simp [recordsSameKey, coordinate, frameAt_encode, recordFields, Prod.ext_iff]

set_option maxHeartbeats 700000 in
-- The counted representatives are the least indices in their finite fibers.
private theorem keyCount_encode (φ : CNF) :
    keyCount (bitEncode (boardRecords φ)) = (gridInstance φ).2.2 := by
  let n := ((3 * φ.length + 2) * ((6 * φ.length + 2) * 33))
  let K : Fin n → ℕ × ℕ := boardKey φ ∘ (boardIndex φ.length).symm
  let R := bitEncode (boardRecords φ)
  have hn : clauseCount R = n := by
    dsimp only [R]
    rw [clauseCount, encodeList_eq, ← List.map_map, frameMarks_frames]
    simp only [List.length_replicate, List.length_map, boardRecords_length, n]
  let first : Fin n → Prop := fun i => ∀ j : Fin n, j < i → K j ≠ K i
  classical
  have hm (i : Fin n) : firstOccurrence R i.val = true ↔ first i := by
    have hs (j : Fin n) :
        coordinate R j.val = bitEncode (recordFields (boardSegment φ
          ((boardIndex φ.length).symm j)) (K j)) := by
      exact boardRecordAt φ j
    simp only [firstOccurrence, Bool.not_eq_true', List.any_eq_false, List.mem_range, first]
    refine ⟨?_, ?_⟩
    · intro h j hj
      have hh := h j.val hj
      rw [hs i, hs j] at hh
      exact fun he => hh ((recordsSameKey_encode _ _ _ _).2 he.symm)
    · intro h j hj
      let j' : Fin n := ⟨j, hj.trans i.isLt⟩
      change ¬ recordsSameKey (coordinate R i.val) (coordinate R j'.val) = true
      rw [hs i, hs j']
      exact fun he => h j' hj (((recordsSameKey_encode _ _ _ _).1 he).symm)
  let s := Finset.univ.filter first
  have hs : s.image K = occupied K := by
    apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.subset_univ _))
    intro g hg
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hg
    let fiber := Finset.univ.filter (fun j : Fin n => K j = g)
    have hne : fiber.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    let j := fiber.min' hne
    have hj := (Finset.mem_filter.1 (fiber.min'_mem hne)).2
    refine Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hj⟩
    intro l hl hKl
    exact hl.not_ge (fiber.min'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hKl.trans hj⟩))
  have hi : Set.InjOn K s := by
    intro a ha b hb heq
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim ((Finset.mem_filter.1 hb).2 a h heq)
    · exact h
    · exact False.elim ((Finset.mem_filter.1 ha).2 b h heq.symm)
  change ((List.range (clauseCount R)).filter (firstOccurrence R)).length = (occupied K).card
  rw [hn, ← hs, Finset.card_image_of_injOn hi]
  let l := (List.finRange n).filter (fun i => decide (first i))
  have hl : l.toFinset = s := by
    ext i
    simp [l, s]
  have hnodup : l.Nodup := (List.nodup_finRange _).filter _
  rw [← hl, List.toFinset_card_of_nodup hnodup]
  have hmap : l.map Fin.val = (List.range n).filter (firstOccurrence R) := by
    have he : l = (List.finRange n).filter (fun i => firstOccurrence R i.val) := by
      apply List.filter_congr
      intro i _
      exact Bool.eq_iff_iff.2 ((by simp only [decide_eq_true_eq, hm]))
    rw [he]
    change ((List.finRange n).filter (firstOccurrence R ∘ Fin.val)).map Fin.val = _
    rw [← List.filter_map, List.map_coe_finRange_eq_range]
  simpa using (congrArg List.length hmap).symm

/-- Encode the graph order, contact edges and number of distinct designated points. -/
private def encodeRecordGraph (records : List Bool) : List Bool :=
  let order := encodeNat (clauseCount records)
  let bound := encodeNat (keyCount records)
  delimit order ++ (delimit (edgeBytes records) ++ bound)

private theorem polyEncodeRecordGraph : IsPolyTime encodeRecordGraph :=
  polyPack (timedEncode timedClauseCount) (polyPack polyEdgeBytes (timedEncode timedKeyCount))

private theorem encodeRecordGraph_correct (φ : CNF) :
    encodeRecordGraph (collectRecords (bitEncode φ)) = bitEncode (gridInstance φ) := by
  rw [encodeRecordGraph, collectRecords_encode, edgeBytes_encode, keyCount_encode]
  have hn : clauseCount (bitEncode (boardRecords φ)) = (gridInstance φ).1 := by
    rw [clauseCount, encodeList_eq, ← List.map_map, frameMarks_frames]
    simp only [List.length_replicate, List.length_map, boardRecords_length]
    rfl
  rw [hn]
  rfl

/-! ### Decoding the source language and composing the reductions -/

open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat
  (MonotoneThreeSatInstance MonotoneThreeSatFeasible monotoneThreeSatDec
    monotoneThreeSat_npComplete)

/-- Normalize each payload of the framed list, in its original order. -/
private def normalizeBlocks (f : List Bool → List Bool) (s : List Bool) : List Bool :=
  (List.range (clauseCount s)).flatMap fun i => delimit (f (coordinate s i))

private theorem polyNormalizeBlocks {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (normalizeBlocks f) := by
  have loop : IsPolyTime (fun s => enumerate
      (fun t => delimit (f (coordinate (firstFrame t) (afterFrame t).length)))
      s (unary (clauseCount s))) :=
    polyEnumerate polyIdentity timedClauseCount
      (((polyCoordinate polyFirstFrame (timedLength polyAfterFrame)).comp hf).comp polyDelimit)
  have cursorLength (i : ℕ) : (unary i).length = i := List.length_replicate
  change IsPolyTime (fun s : List Bool =>
    (List.range (clauseCount s)).flatMap fun i => delimit (f (coordinate s i)))
  simpa only [enumerate_unary, firstFrame_delimit, afterFrame_delimit, cursorLength] using loop

private theorem normalizeBlocks_correct {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {f : List Bool → List Bool} (hf : ∀ {p a}, bitDecode (α := α) p = some a → f p = bitEncode a)
    {s : List Bool} {xs : List α} (h : bitDecode s = some xs) :
    normalizeBlocks f s = bitEncode xs := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨bs, hb, hx⟩ := Option.bind_eq_some_iff.mp h
  have hbs := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  rw [encodeList_eq]
  rw [normalizeBlocks]
  simp only [coordinate, frameAt, hb, Computability.decode_encodeNat]
  have hcount : clauseCount s = bs.length := by
    rw [clauseCount, hbs, frameMarks_frames, List.length_replicate]
  rw [hcount]
  have hrel := List.mapM_eq_some_iff_forall₂.mp hx
  have he : (List.range bs.length).flatMap (fun i => delimit (f (bs.getD i []))) =
      (bs.map (delimit ∘ f)).flatten := by
    rw [List.flatMap_def]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi')]
  rw [he]
  clear h hb hx hbs hcount he
  induction hrel with
  | nil => rfl
  | cons h hd ih =>
    simp [hf h, ih]

open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)

private def normalizeLiteral (s : List Bool) : List Bool :=
  delimit (normalizeNat (firstFrame s)) ++ afterFrame s

private theorem normalizeLiteral_correct {s : List Bool} {l : ℕ × Bool}
    (h : bitDecode s = some l) : normalizeLiteral s = bitEncode l := by
  obtain ⟨v, b⟩ := l
  obtain ⟨hn, hsign⟩ := decode_pair_fields h
  change some (decodeNat (firstFrame s)) = some v at hn
  have hs := bool_eq_of_decode hsign
  change delimit (normalizeNat (firstFrame s)) ++ afterFrame s = delimit (encodeNat v) ++ [b]
  rw [hs, normalizeNat_eq_encode_decode, Option.some.inj hn]

private def normalizeFormula := normalizeBlocks (normalizeBlocks normalizeLiteral)

private theorem polyNormalizeFormula : IsPolyTime normalizeFormula :=
  polyNormalizeBlocks (polyNormalizeBlocks
    (polyPack (polyFirstFrame.comp isPolyTime_normalizeNat) polyAfterFrame))

private def clauseValid (n c : List Bool) : Bool :=
  frameCountEq (encodeNat 3) c &&
    allF (fun b lit => decide (decodeNat (firstFrame lit) < decodeNat b)) n c &&
    (allF (fun _ lit => (afterFrame lit).headD false) [] c ||
      allF (fun _ lit => !(afterFrame lit).headD false) [] c)

private theorem polyClauseValid :
    IsPolyTime (fun s => clauseValid (firstFrame s) (afterFrame s)) := by
  have hsign := polyHead (polyAfterFrame.comp polyAfterFrame)
  exact combine Bool.and
    (combine Bool.and (polyFrameCountEq (polyConst _) polyAfterFrame)
      (polyAllF (P := fun b lit => decide (decodeNat (firstFrame lit) < decodeNat b))
        (polyNatLt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
        polyFirstFrame polyAfterFrame))
    (combine Bool.or
      (polyAllF (P := fun _ lit => (afterFrame lit).headD false) hsign
        (polyConst []) polyAfterFrame)
      (polyAllF (P := fun _ lit => !(afterFrame lit).headD false) (polyNotB hsign)
        (polyConst []) polyAfterFrame))

private theorem clauseValid_correct {n c : List Bool} {v : ℕ} {C : CNFClause}
    (hn : decodeNat n = v) (hc : bitDecode c = some C) :
    clauseValid n c = true ↔ C.length = 3 ∧ (∀ l ∈ C, l.1 < v) ∧
      ((∀ l ∈ C, l.2 = true) ∨ (∀ l ∈ C, l.2 = false)) := by
  have hv {p : List Bool} {l : ℕ × Bool} (h : bitDecode p = some l) :
      decodeNat (firstFrame p) = l.1 := by
    obtain ⟨j, b⟩ := l
    exact Option.some.inj (decode_pair_fields h).1
  have hs {p : List Bool} {l : ℕ × Bool} (h : bitDecode p = some l) :
      (afterFrame p).headD false = l.2 := by
    obtain ⟨j, b⟩ := l
    rw [bool_eq_of_decode (decode_pair_fields h).2]
    rfl
  unfold clauseValid
  rw [frameCountEq_decode hc,
    allF_decode hc (Q := fun l => decide (l.1 < v)) (fun p l h => by rw [hv h, hn]),
    allF_decode hc (Q := Prod.snd) (fun p l h => hs h),
    allF_decode hc (Q := fun l => !l.2) (fun p l h => by rw [hs h])]
  simp [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, and_assoc]

private def validMonotone (s : List Bool) : Bool :=
  (bitDecode (α := MonotoneThreeSatInstance) s).isSome &&
    allF clauseValid (firstFrame s) (afterFrame s)

private theorem polyValidMonotone : IsPolyTime validMonotone :=
  combine Bool.and
    ((polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_bool)))) _ polyIdentity)
    (polyAllF (P := clauseValid) polyClauseValid polyFirstFrame polyAfterFrame)

private theorem validMonotone_correct {s : List Bool} {n : ℕ} {φ : CNF}
    (h : bitDecode s = some (n, φ)) :
    validMonotone s = true ↔ MonotoneThreeSat.WellFormed (n, φ) := by
  classical
  obtain ⟨hn, hs⟩ := decode_pair_fields h
  change some (decodeNat (firstFrame s)) = some n at hn
  let Q (C : CNFClause) : Prop :=
    C.length = 3 ∧ (∀ l ∈ C, l.1 < n) ∧
      ((∀ l ∈ C, l.2 = true) ∨ (∀ l ∈ C, l.2 = false))
  have hx := allF_decode hs (P := clauseValid) (Q := fun C => decide (Q C))
    (fun p C hc => Bool.eq_iff_iff.2 (by
      rw [decide_eq_true_eq, clauseValid_correct (Option.some.inj hn) hc]))
  unfold validMonotone
  rw [h, hx]
  simp only [Option.isSome_some, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
  rfl

private def monotoneToGrid (s : List Bool) : List Bool :=
  if validMonotone s then
    encodeRecordGraph (collectRecords (normalizeFormula (afterFrame s)))
  else []

private theorem polyMonotoneToGrid : IsPolyTime monotoneToGrid := by
  let records := collectRecords ∘ normalizeFormula ∘ afterFrame
  have hrec : IsPolyTime records :=
    (polyAfterFrame.comp polyNormalizeFormula).comp polyCollectRecords
  exact polyIte (g := validMonotone) (f := encodeRecordGraph ∘ records) polyValidMonotone
    (hrec.comp polyEncodeRecordGraph) (polyConst [])

private theorem monotoneFeasible {n : ℕ} {φ : CNF}
    (h : MonotoneThreeSat.WellFormed (n, φ)) :
    MonotoneThreeSatFeasible (n, φ) ↔ CNFSat φ := by
  rw [Cslib.Logic.LegacyPL.cnfSat_iff_exists_satisfies]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨fun j => a.getD j false, ha⟩
  · rintro ⟨a, ha⟩
    let data := List.ofFn (fun j : Fin n => a j.val)
    refine ⟨data, List.length_ofFn, ?_⟩
    intro C hC
    obtain ⟨l, hl, hval⟩ := ha C hC
    have hvar := (h C hC).2.1 l hl
    refine ⟨l, hl, ?_⟩
    change data.getD l.1 false = l.2
    change a l.1 = l.2 at hval
    rwa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hvar]

private theorem monotoneToGrid_correct (s : List Bool) :
    monotoneThreeSatDec s = independentSetBZeroCPGDec (monotoneToGrid s) ∧
      (monotoneToGrid s = [] ∨ ∃ i, WellFormed i ∧ monotoneToGrid s = bitEncode i) := by
  classical
  have hnil : independentSetBZeroCPGDec [] = false := rfl
  cases h : bitDecode (α := MonotoneThreeSatInstance) s with
  | none => simp [monotoneThreeSatDec, monotoneToGrid, validMonotone, h, hnil]
  | some i =>
    rcases i with ⟨n, φ⟩
    by_cases hw : MonotoneThreeSat.WellFormed (n, φ)
    · have hs : normalizeFormula (afterFrame s) = bitEncode φ :=
        normalizeBlocks_correct (normalizeBlocks_correct normalizeLiteral_correct)
          (decode_pair_fields h).2
      have hlen : ∀ C ∈ φ, List.length C ≤ 3 := fun C hC => (hw C hC).1.le
      simp only [monotoneThreeSatDec, monotoneToGrid, h, (validMonotone_correct h).2 hw,
        ite_true, hs, encodeRecordGraph_correct]
      refine ⟨?_, .inr ⟨_, gridInstance_wellFormed φ, rfl⟩⟩
      rw [Bool.eq_iff_iff, decide_eq_true_eq, gridInstance_accepts_iff _ hlen,
        and_iff_right hw, monotoneFeasible hw]
    · have he := Bool.eq_false_iff.mpr (mt (validMonotone_correct h).1 hw)
      simp [monotoneThreeSatDec, monotoneToGrid, h, he, hnil, hw]

/-- A polynomial-time reduction from SAT to independent set on B₀-CPG graphs whose output
on every bit string is either empty or the encoding of a well-formed instance. -/
public theorem exists_sat_reduction :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧
      (∀ x, satDec x = independentSetBZeroCPGDec (f x)) ∧
      ∀ x, f x = [] ∨ ∃ i, WellFormed i ∧ f x = bitEncode i := by
  obtain ⟨g, hg, h⟩ := monotoneThreeSat_npComplete.2 satDec
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact ⟨monotoneToGrid ∘ g, hg.comp polyMonotoneToGrid,
    fun x => (h x).trans (monotoneToGrid_correct (g x)).1,
    fun x => (monotoneToGrid_correct (g x)).2⟩

/-- **SAT reduces to INDEPENDENT SET on B₀-CPG graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT20]; Champseix, Galby, Munaro
and Ries (2021). -/
public theorem satDec_polyManyOneRed_independentSetBZeroCPG :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentSetBZeroCPGDec
    := by
  obtain ⟨f, hf, h, _⟩ := exists_sat_reduction
  exact ⟨f, hf, h⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetBZeroCPG
