/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Bounded

/-!
# Address arithmetic for rectangular enumerations

The quotient is determined by two multiplication tests, except at divisor zero,
where it is zero. A single bounded selector therefore provides division even for
degenerate array dimensions. Remainders follow by subtraction.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

variable {X : Type} {c : X → Word} {n m : X → ℕ}

/-- An available count remains available under one more index frame. -/
theorem Counts.up (h : Counts c n) (m : X → ℕ) : Counts (push c m) (fun u => n u.1) :=
  h.pull (u := Sigma.fst) (outer c m)

/-- A word remains available under one more index frame. -/
theorem Writes.up {f : X → Word} (h : Writes c f) (m : X → ℕ) :
    Writes (push c m) (fun u => f u.1) := h.pull (u := Sigma.fst) (outer c m)

/-- A test remains available under one more index frame. -/
theorem Checks.up {p : X → Prop} (h : Checks c p) (m : X → ℕ) :
    Checks (push c m) (fun u => p u.1) := h.pull (u := Sigma.fst) (outer c m)

/-- Divide two unary counts, using `Nat.div_eq_of_lt_le` and selection over a range
bounded by the numerator plus one. -/
theorem Counts.div (a : Counts c n) (b : Counts c m) : Counts c (fun x => n x / m x) := by
  let r (x) := n x + 1
  let i (x) : Fin (r x) := ⟨n x / m x,Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩
  apply recover (a.add (num c 1)) i
  have u := index c r
  have v := b.up r
  have w := a.up r
  have z := v.eq (num _ 0)
  have lo := (u.mul v).le w
  have hi := w.lt ((u.add (num _ 1)).mul v)
  apply ((z.both (u.eq (num _ 0))).either (lo.both hi)).congr
  rintro ⟨x,j⟩
  simp only [Fin.ext_iff,i]
  by_cases hm : m x = 0
  · simp [hm]
  rw [or_iff_right (fun h => hm h.1)]
  constructor
  · exact fun h => (Nat.div_eq_of_lt_le h.1 h.2).symm
  · intro h
    rw [h]
    exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hm)).mp
      (Nat.lt_succ_self _)⟩

/-- Remainder of two unary counts by `Nat.mod_eq_sub_mul_div`. -/
theorem Counts.mod (a : Counts c n) (b : Counts c m) : Counts c (fun x => n x % m x) :=
  (a.sub (b.mul (a.div b))).congr fun _ => Nat.mod_eq_sub_mul_div.symm

/-- A fixed proposition has a constant polynomial-time test. -/
theorem fixed (c : X → Word) (p : Prop) : Checks c (fun _ => p) := by
  by_cases h : p
  · exact ((num c 0).eq (num c 0)).congr fun _ => by simp [h]
  · exact ((num c 0).lt (num c 0)).congr fun _ => by simp [h]

/-- Universal quantification over a Boolean uses just two tests. -/
theorem allBool (p : X → Bool → Prop) (h : ∀ b, Checks c (fun x => p x b)) :
    Checks c (fun x => ∀ b, p x b) :=
  ((h false).both (h true)).congr fun _ => by simp [Bool.forall_bool]

/-- Existential quantification over a Boolean uses just two tests. -/
theorem anyBool (p : X → Bool → Prop) (h : ∀ b, Checks c (fun x => p x b)) :
    Checks c (fun x => ∃ b, p x b) :=
  ((h false).either (h true)).congr fun _ => by simp [Bool.exists_bool]

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code
