/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Cuts

/-!
# A clause row of horizontal marks

Slot `x` represents a cut after cell `x`. A row of gaps of size two can carry a
rightward phase, in which each cut uses the second slot. A pair of gaps of size three
can break this phase only if a middle slot is available. In a literal tile the rows
above and below exclude both middles when the literal is false.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari

/-- Occupied slots are never consecutive horizontally and never coincide vertically
in adjacent rows. -/
structure Slots where
  hit : ℕ → ℕ → Prop
  horizontal : ∀ r x, hit r x → ¬hit r (x + 1)
  vertical : ∀ r x, hit r x → ¬hit (r + 1) x

/-- Internal cuts, numbered by the cell immediately to their left. -/
def Cuts.slots {i : TatamibariInstance} (s : Cuts i) : Slots where
  hit r x := r < i.1 ∧ x + 1 < i.2.1 ∧ s.edge r (x + 1)
  horizontal := by
    rintro r x ⟨hr, _, h⟩ ⟨_, hu, g⟩
    have := s.spacing r hr _ _ (by omega) hu.le h g
    omega
  vertical := by
    rintro r x ⟨_, hx, h⟩ ⟨hr, _, g⟩
    exact s.staggered r hr _ (by omega) hx h g

namespace Slots

/-- Each successive gap, starting at column `x` of row `r`, contains an occupied slot. -/
def Hits (s : Slots) (r x : ℕ) : List ℕ → Prop
  | [] => True
  | d :: ds => (∃ z < d, s.hit r (x + z)) ∧ s.Hits r (x + d) ds

variable {s : Slots} {r x : ℕ}

/-- Splitting a sequence of gaps advances the starting column by the sum of the prefix. -/
theorem hits_append (s : Slots) (r x : ℕ) (ds es : List ℕ) :
    s.Hits r x (ds ++ es) ↔ s.Hits r x ds ∧ s.Hits r (x + ds.sum) es := by
  induction ds generalizing x with
  | nil => simp [Hits]
  | cons d ds ih => simp [Hits, ih, and_assoc, Nat.add_assoc]

/-- On a run of occupied binary gaps, exclusion of the initial slot propagates to the first
slot immediately beyond the run. -/
theorem binary_run {n : ℕ} (h : s.Hits r x (List.replicate n 2))
    (hx : ¬s.hit r x) : ¬s.hit r (x + 2 * n) := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [List.replicate_succ, Hits] at h
    obtain ⟨⟨z, hz, hit⟩, tail⟩ := h
    have : z = 1 := by
      by_contra he
      exact hx (by rwa [show z = 0 by omega, Nat.add_zero] at hit)
    subst z
    rw [show x + 2 * (n + 1) = x + 2 + 2 * n by omega]
    exact ih tail (s.horizontal r _ hit)

private theorem ternary (h : ∃ z < 3, s.hit r (x + z))
    (hx : ¬s.hit r x) (hm : ¬s.hit r (x + 1)) : ¬s.hit r (x + 3) := by
  obtain ⟨z, hz, hit⟩ := h
  have : z = 2 := by
    rcases show z = 0 ∨ z = 1 ∨ z = 2 by omega with rfl | rfl | eq
    · exact (hx hit).elim
    · exact (hm hit).elim
    · exact eq
  subst z
  exact s.horizontal r _ hit

/-- If two successive ternary gaps each have a hit and their middle slots are blocked,
exclusion of the first slot propagates beyond the two gaps. -/
theorem ternary_pair (h : s.Hits r x [3, 3]) (h₁ : ¬s.hit r (x + 1))
    (h₂ : ¬s.hit r (x + 4)) (hx : ¬s.hit r x) : ¬s.hit r (x + 6) :=
  ternary h.2.1 (ternary h.1 hx h₁) h₂

/-- A positive literal places the two ternary gaps after six binary gaps, a negative
literal after four. Both patterns occupy 26 slots. -/
def literalGaps (positive : Bool) : List ℕ :=
  List.replicate (if positive then 6 else 4) 2 ++ [3, 3] ++
    List.replicate (if positive then 4 else 6) 2

/-- A row adjacent to `r` occupies slot `x`. -/
def Blocked (s : Slots) (r x : ℕ) : Prop :=
  ∃ y, (y + 1 = r ∨ r + 1 = y) ∧ s.hit y x

private theorem blocked (h : s.Blocked r x) : ¬s.hit r x := by
  rintro hit
  obtain ⟨y, a | b, g⟩ := h
  · exact s.vertical y x g (a.symm ▸ hit)
  · exact s.vertical r x hit (b.symm ▸ g)

/-- The literal gaps occur on this row. Adjacent rows block the auxiliary
middle slot and the slot of the inverted signal. The blocking rows may coincide. -/
def Literal (s : Slots) (r x : ℕ) (positive bit : Bool) : Prop :=
  s.Hits r x (literalGaps positive) ∧
    s.Blocked r (x + if positive then 16 else 9) ∧ s.Blocked r (x + if bit then 12 else 13)

/-- For either polarity, if the bit does not match, exclusion of the first slot
propagates through the literal tile. -/
theorem false_literal {positive bit : Bool} (h : s.Literal r x positive bit)
    (hne : bit ≠ positive) (hx : ¬s.hit r x) : ¬s.hit r (x + 26) := by
  obtain ⟨hits, aux, sig⟩ := h
  rw [literalGaps, hits_append, hits_append] at hits
  obtain ⟨⟨ha, hb⟩, hc⟩ := hits
  cases positive <;> cases bit <;> try contradiction
  · exact binary_run hc (ternary_pair hb (blocked aux) (blocked sig) (binary_run ha hx))
  · exact binary_run hc (ternary_pair hb (blocked sig) (blocked aux) (binary_run ha hx))

/-- Gaps of the auxiliary row across from the signal. The singleton lies at
slot 16 for a positive literal and at slot 9 for a negative one. -/
def auxiliaryGaps (positive : Bool) : List ℕ :=
  if positive then [3, 2, 2, 3, 3, 3, 1, 3, 3, 3] else [3, 3, 3, 1, 3, 3, 3, 2, 2, 3]

private theorem singleton {ds : List ℕ} (h : s.Hits r x (1 :: ds)) : s.hit r x := by
  obtain ⟨z, hz, g⟩ := h.1
  rwa [show z = 0 by omega, Nat.add_zero] at g

/-- An adjacent auxiliary row and an adjacent signal at the odd-row offset, together
with the clause row's prescribed gaps, give the literal constraints. -/
theorem literal_of_hits {a b : ℕ} {positive bit : Bool}
    (ha : a + 1 = r ∨ r + 1 = a) (hb : b + 1 = r ∨ r + 1 = b)
    (h : s.Hits r x (literalGaps positive)) (aux : s.Hits a x (auxiliaryGaps positive))
    (sig : s.hit b (x + if bit then 12 else 13)) : s.Literal r x positive bit := by
  refine ⟨h, ⟨a, ha, ?_⟩, b, hb, sig⟩
  cases positive
  · exact singleton aux.2.2.2
  · exact singleton aux.2.2.2.2.2.2

/-- The left cap starts with a forced slot at 11 before seven binary gaps. -/
def startGaps : List ℕ := [3, 3, 3, 2, 1] ++ List.replicate 7 2

/-- The right cap ends the binary run with a forced slot at 14. -/
def endGaps : List ℕ := List.replicate 7 2 ++ [1, 2, 3, 3, 3]

/-- A clause suffix beginning at slot `x`, ending in a right cap. The list records
the polarity and bit at each literal, omitting through tiles. -/
inductive Suffix (s : Slots) (r : ℕ) : ℕ → List (Bool × Bool) → Prop
  | cap {x : ℕ} : s.Hits r x endGaps → Suffix s r x []
  | through {x : ℕ} {l : List (Bool × Bool)} : s.Hits r x (List.replicate 13 2) →
      Suffix s r (x + 26) l →
      Suffix s r x l
  | literal {x : ℕ} {l : List (Bool × Bool)} {p b : Bool} : s.Literal r x p b →
      Suffix s r (x + 26) l →
      Suffix s r x ((p, b) :: l)

/-- A suffix entered with its first slot excluded must contain a literal whose
signal agrees with its polarity. -/
theorem Suffix.satisfied {l : List (Bool × Bool)} (h : s.Suffix r x l)
    (hx : ¬s.hit r x) : ∃ b, (b, b) ∈ l := by
  induction h with
  | cap cap =>
    rw [endGaps, hits_append] at cap
    exact (binary_run cap.1 hx (singleton cap.2)).elim
  | through h _ ih => exact ih (binary_run h hx)
  | @literal x l p b h _ ih =>
    by_cases he : b = p
    · subst b
      exact ⟨p, List.mem_cons_self ..⟩
    obtain ⟨z, hz⟩ := ih (false_literal h he hx)
    exact ⟨z, List.mem_cons_of_mem _ hz⟩

/-- A left cap followed by through and literal tiles and a right cap forces a true
literal. The conclusion holds for every separated choice of occupied slots. -/
theorem clause_satisfied {l : List (Bool × Bool)} (h : s.Hits r x startGaps)
    (hs : s.Suffix r (x + 26) l) : ∃ b, (b, b) ∈ l := by
  rw [startGaps, hits_append] at h
  have h₁ : s.hit r (x + 11) := singleton h.1.2.2.2.2
  exact hs.satisfied (binary_run h.2 (s.horizontal r _ h₁))

end Slots

/-- For a system of cuts, a chain of positive gaps within a board row has an occupied
slot in each gap if every prefix ends at a marked cell, including the empty prefix.
Additional marked cells inside a gap are allowed. -/
theorem Cuts.hits_of_marks {i : TatamibariInstance} (s : Cuts i) {r x : ℕ} {ds : List ℕ}
    (hr : r < i.1) (hw : x + ds.sum < i.2.1) (hp : ∀ d ∈ ds, 0 < d)
    (hm : ∀ as bs, ds = as ++ bs → Marked i r (x + as.sum)) :
    s.slots.Hits r x ds := by
  induction ds generalizing x with
  | nil => trivial
  | cons d ds ih =>
    have hd := hp d (by simp)
    simp only [List.sum_cons] at hw
    have hl : Marked i r x := by simpa using hm [] (d :: ds) rfl
    have hu : Marked i r (x + d) := by simpa using hm [d] ds rfl
    obtain ⟨b, he, hb, hb'⟩ := s.separate r hr x (x + d) (by omega) hl hu
    refine ⟨⟨b - x - 1, by omega, hr, by omega, ?_⟩, ih (by omega)
      (fun d' h => hp d' (List.mem_cons_of_mem _ h)) ?_⟩
    · rwa [show x + (b - x - 1) + 1 = b by omega]
    · intro as bs e
      simpa only [List.sum_cons, Nat.add_assoc] using hm (d :: as) bs (by simp [e])

end MetaMathlibExt.Complexity.NPComplete.Tatamibari
