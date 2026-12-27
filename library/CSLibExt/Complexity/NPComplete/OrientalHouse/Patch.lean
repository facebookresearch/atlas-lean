/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Expansion

/-!
# Gluing crossings along their four leads

The region of a port is the crossing in the formula array that owns it.
Rotation stays in a region. A matched pair within a region is checked there,
while a pair in different regions identifies two neighboring leads. The
wires at the outside of the array may end at internal nodes. In particular,
the west and east boundary conditions are part of the corresponding local
relations, not assumptions on a global assignment.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

/-- The four leads at a crossing. -/
inductive Side
  | west | north | east | south
  deriving DecidableEq

namespace Signed

open Side

variable {D : Type} [DecidableEq D] {G : Signed D} {m n : ℕ}

/-- Opposite end of an original signed segment. -/
def other (d : D × Bool) := (d.1, !d.2)

/-- The directed version of the two possible joins between neighboring crossings. -/
def Link (pin : ℕ → ℕ → Side → D) (m n : ℕ) (x y : D) :=
  ∃ i j, i < m ∧ j < n ∧
    ((j + 1 < n ∧ x = pin i j east ∧ y = pin i (j + 1) west) ∨
     (i + 1 < m ∧ x = pin i j south ∧ y = pin (i + 1) j north))

/-- A partition of a network into a rectangular array of crossings. Each
neighboring pair of crossings is connected through the corresponding leads. -/
structure Patches (G : Signed D) (m n : ℕ) where
  owner : D × Bool → ℕ × ℕ
  pin : ℕ → ℕ → Side → D × Bool
  bound (x) : (owner x).1 < m ∧ (owner x).2 < n
  localRot (x) : owner (G.rot x) = owner x
  localPin (i j) : i < m → j < n → ∀ d, owner (pin i j d) = (i, j)
  join (x y) : Link pin m n x y → other x = y ∧ G.inv x.1 = false
  split (x) : owner (other x) ≠ owner x →
    Link pin m n x (other x) ∨ Link pin m n (other x) x

namespace Patches

variable (P : G.Patches m n)

/-- All constraints internal to one crossing. No values outside that crossing matter. -/
def Valid (i j : ℕ) (v : D × Bool → Bool) :=
  ∀ d, P.owner d = (i, j) → G.Rule v d ∧
    (P.owner (other d) = (i, j) → v (other d) = (v d ^^ G.inv d.1))

/-- The four boundary values visible at a crossing. -/
def Leads (i j : ℕ) (v : D × Bool → Bool) (w a e b : Bool) :=
  v (P.pin i j west) = w ∧ v (P.pin i j north) = a ∧
  v (P.pin i j east) = e ∧ v (P.pin i j south) = b

/-- A solution on one crossing with the four prescribed lead values. -/
def Allows (i j : ℕ) (w a e b : Bool) :=
  ∃ v, P.Valid i j v ∧ P.Leads i j v w a e b

/-- Realizing each pair of touching leads with the same value is necessary
and sufficient to realize their union. -/
theorem glue : G.Feasible ↔ ∃ h v : ℕ → ℕ → Bool, ∀ i j, i < m → j < n →
    P.Allows i j (h i j) (v i j) (h i (j + 1)) (v (i + 1) j) := by
  constructor
  · rintro ⟨a, value, rule⟩
    have same (d : D × Bool) : a (other d) = (a d ^^ G.inv d.1) := by
      rcases d with ⟨e, _ | _⟩
      · exact value e
      · change a (e, false) = (a (e, true) ^^ G.inv e)
        rw [value, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    let h (i j : ℕ) := if j < n then a (P.pin i j west) else a (P.pin i (j - 1) east)
    let v (i j : ℕ) := if i < m then a (P.pin i j north) else a (P.pin (i - 1) j south)
    refine ⟨h, v, fun i j hi hj => ⟨a, fun d _ => ⟨rule d, fun _ => same d⟩,
      (ite_eq_left hj).symm, (ite_eq_left hi).symm, ?_, ?_⟩⟩
    · unfold h
      split
      · next h' =>
        have e := P.join _ _ ⟨i, j, hi, hj, .inl ⟨h', rfl, rfl⟩⟩
        rw [← e.1, same, e.2, Bool.xor_false]
      · rfl
    · unfold v
      split
      · next h' =>
        have e := P.join _ _ ⟨i, j, hi, hj, .inr ⟨h', rfl, rfl⟩⟩
        rw [← e.1, same, e.2, Bool.xor_false]
      · rfl
  rintro ⟨h, v, pick⟩
  choose f hf pins using pick
  let val (d : D × Bool) := f (P.owner d).1 (P.owner d).2 (P.bound d).1 (P.bound d).2 d
  have localEq {d i j} (hi : i < m) (hj : j < n) (e : P.owner d = (i, j)) :
      val d = f i j hi hj d := by
    unfold val
    generalize_proofs a b
    revert a b
    rw [e]
    exact fun _ _ => rfl
  have boundary (i j) (hi : i < m) (hj : j < n) :
      P.Leads i j val (h i j) (v i j) (h i (j + 1)) (v (i + 1) j) := by
    unfold Leads
    simp only [fun d => localEq hi hj (P.localPin i j hi hj d)]
    exact pins i j hi hj
  have cross (x y) (link : Link P.pin m n x y) : val x = val y := by
    obtain ⟨i, j, hi, hj, ⟨h₁, rfl, rfl⟩ | ⟨h₁, rfl, rfl⟩⟩ := link
    · exact (boundary _ _ hi hj).2.2.1.trans (boundary _ _ hi h₁).1.symm
    · exact (boundary _ _ hi hj).2.2.2.trans (boundary _ _ h₁ hj).2.1.symm
  refine ⟨val, ?_, ?_⟩
  · intro j
    let d := (j, false)
    change val (other d) = (val d ^^ G.inv d.1)
    by_cases e : P.owner (other d) = P.owner d
    · obtain ⟨hi, hj⟩ := P.bound d
      rw [localEq hi hj e]
      exact (hf _ _ hi hj d rfl).2 e
    rcases P.split d e with l | l
    · rw [(P.join _ _ l).2, Bool.xor_false]; exact (cross _ _ l).symm
    · rw [show G.inv d.1 = false from (P.join _ _ l).2, Bool.xor_false]; exact cross _ _ l
  intro d
  obtain ⟨hi, hj⟩ := P.bound d
  have rule := (hf _ _ hi hj d rfl).1
  unfold Rule
  rw [localEq hi hj (P.localRot d), localEq hi hj ((P.localRot (G.rot d)).trans (P.localRot d))]
  exact rule

/-- The crossing relation with end conditions only on the left and right edges. -/
def Transfer (mask : Option Bool) (first last : Prop) (w a e b : Bool) : Prop :=
  (first → w = false) ∧ (last → e = true) ∧ Logic.run mask w a = some [b, e]

/-- For a finite network with at least one column, local equivalences at all crossings,
including the two boundary conditions, identify exact-one feasibility with array satisfiability. -/
theorem array [Finite D] (hn : 0 < n) (bits : List Bool)
    (localRule : ∀ i j, i < m → j < n → ∀ w a e b,
      P.Allows i j w a e b ↔ Transfer (Logic.maskAt n bits i j) (j = 0) (j + 1 = n) w a e b) :
    (∃ v, G.expand.net.Consistent v ∧ G.expand.net.Exact v) ↔ Logic.ArraySat m n bits := by
  rw [← G.expand.feasible_iff, G.feasible_iff, P.glue]
  constructor
  · rintro ⟨h, v, cells⟩
    refine ⟨h, v, fun i hi => ?_⟩
    have run (j) (hj : j < n) := (localRule _ _ hi hj _ _ _ _).mp (cells _ _ hi hj)
    have last := (run (n - 1) (by omega)).2.1 (by omega)
    rw [Nat.sub_add_cancel hn] at last
    exact ⟨(run 0 hn).1 rfl, last, fun j hj => (run j hj).2.2⟩
  rintro ⟨h, v, rows⟩
  refine ⟨h, v, fun i j hi hj => (localRule _ _ hi hj _ _ _ _).mpr ?_⟩
  obtain ⟨start, finish, step⟩ := rows i hi
  exact ⟨fun e => by rw [e, start], fun e => by rw [e, finish], step j hj⟩

end Patches

end Signed

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
