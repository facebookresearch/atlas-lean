/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires
import Mathlib.Data.Fin.VecNotation

/-!
# Clauses of a signed cell and their incidence cycles

Each of the fourteen NAND gates contributes one ternary and two
binary clauses. There is a unit clause for the data bit. Across a
seam two binary clauses impose equality. Within each variable ring
the signs alternate, so the decision at any one position determines
the truth value carried by the entire ring.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Clauses

variable {V X : Type}

/-- A list of variables with the respective truth values satisfying
the indicated literals. -/
abbrev Clause (V : Type) := List (V × Bool)

/-- At least one listed literal holds. -/
def Hit (u : V → Bool) (l : Clause V) : Prop := ∃ a ∈ l, u a.1 = a.2

/-- The assignment meets each clause of the list. -/
def Models (u : V → Bool) (ls : List (Clause V)) := ∀ l ∈ ls, Hit u l

/-- All variables in the clause have the same color. -/
def Mono (p : V → Prop) (l : Clause V) := ∀ a ∈ l, ∀ b ∈ l, p a.1 = p b.1

/-- Cell variables. Each triple with a common prefix names the three
internal bits of one XOR gate. -/
inductive Bit
  | w | n | e | s | c | r | u | d
  | cf | cg | ch | rf | rg | rh | sf | sg | sh
  deriving DecidableEq

open Bit

/-- The three clauses of a NAND gate with the first input inverted
when `flip` is true. -/
def nand (x y z : Bit) (flip : Bool) : List (Clause Bit) :=
  [[(x, flip), (y, false), (z, false)], [(x, !flip), (z, true)], [(y, true), (z, true)]]

/-- The twelve clauses of a four-NAND implementation of XOR. -/
def parity (x y z f g h : Bit) :=
  nand x y f false ++ nand x f g false ++ nand y f h false ++ nand g h z false

/-- The forty-three clauses of one cell before connecting neighboring
cells and imposing the west and east boundary values. -/
def localList (live neg : Bool) :=
  parity w n c cf cg ch ++ parity n c r rf rg rh ++ parity w c s sf sg sh ++
    nand n d u neg ++ nand r u e true ++ [[(d, live)]]

private theorem append (a : V → Bool) (l t : List (Clause V)) :
    Models a (l ++ t) ↔ Models a l ∧ Models a t := by simp [Models]; grind

private theorem gate (a : Bit → Bool) (x y z : Bit) (flip : Bool) :
    Models a (nand x y z flip) ↔ a z = !((a x ^^ flip) && a y) := by
  rw [CubicTile.nand_iff]
  cases flip <;> simp [nand, Models, Hit, -Prod.exists]

private theorem xor_gates (a : Bit → Bool) (x y z f g h : Bit) :
    Models a (parity x y z f g h) ↔ CubicTile.XorGates (a x) (a y) (a f) (a g) (a h) (a z) := by
  simp [parity, append, gate, CubicTile.XorGates]

/-- The boundary values extend to a model of the local clauses exactly
when they obey the cell relation. -/
theorem model_iff (live neg west north east south : Bool) :
    (∃ a, Models a (localList live neg) ∧ a w = west ∧ a n = north ∧
      a e = east ∧ a s = south) ↔ CubicTile.Cell live neg west north east south := by
  have he (a : Bit → Bool) : Models a [[(d, live)]] ↔ a d = live := by simp [Models, Hit]
  simp only [localList, append, xor_gates, gate, he, Bool.xor_true]
  constructor
  · rintro ⟨a, ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, rfl⟩, rfl, rfl, rfl, rfl⟩
    exact ⟨![a w, a n, a cf, a cg, a ch, a c, a rf, a rg, a rh, a r, a sf, a sg, a sh, a s,
      a d, a u, a e], ⟨h₁, h₂, h₃, h₄, h₅⟩, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨b, ⟨h₁, h₂, h₃, h₄, h₅⟩, rfl, rfl, rfl, rfl, rfl⟩
    let bits : Bit → Bool
      | .w => b 0 | .n => b 1 | .cf => b 2 | .cg => b 3 | .ch => b 4 | .c => b 5
      | .rf => b 6 | .rg => b 7 | .rh => b 8 | .r => b 9
      | .sf => b 10 | .sg => b 11 | .sh => b 12 | .s => b 13
      | .d => b 14 | .u => b 15 | .e => b 16
    exact ⟨bits, ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem color_gate {p : Bit → Prop} {x y z : Bit} {f : Bool}
    (h : ∀ l ∈ nand x y z f, Mono p l) : p x = p z ∧ p y = p z := by
  have hm := h _ List.mem_cons_self
  exact ⟨hm _ List.mem_cons_self (z, false) (by simp), hm (y, false) (by simp) (z, false) (by simp)⟩

private theorem color_xor {p : Bit → Prop} {x y z f g h : Bit}
    (hp : ∀ l ∈ parity x y z f g h, Mono p l) :
    p x = p y ∧ p x = p z ∧ p x = p f ∧ p x = p g ∧ p x = p h := by
  simp only [parity, List.forall_mem_append] at hp
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hp
  have := color_gate h₁
  have := color_gate h₂
  have := color_gate h₃
  have := color_gate h₄
  grind

/-- If every clause is monochromatic, every variable in the cell has
the same color as the west port. -/
theorem mono_cell {p : Bit → Prop} {live neg : Bool}
    (h : ∀ l ∈ localList live neg, Mono p l) (x : Bit) : p x = p w := by
  simp only [localList, List.forall_mem_append] at h
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, _⟩ := h
  have := color_xor h₁
  have := color_xor h₂
  have := color_xor h₃
  have := color_gate h₄
  have := color_gate h₅
  cases x <;> grind

/-- A variable in a particular cell, with row and column starting at zero. -/
abbrev Name := ℕ × ℕ × Bit

/-- Clause of one site, including its row and column numbers. -/
def lift (i j : ℕ) (l : Clause Bit) : Clause Name := l.map fun t => ((i, j, t.1), t.2)

/-- A horizontal or vertical link between two variables. Choosing both
values of `t` imposes equality of the variables. -/
def link (x y : Name) (t : Bool) : Clause Name := [(x, t), (y, !t)]

variable (m n₀ : ℕ) (b : List Bool)

/-- Clauses internal to a cell, after consulting the literal mask. -/
def localAt (n₀ : ℕ) (b : List Bool) (i j : ℕ) :=
  let p := CubicTile.flags n₀ b i j
  localList (p.1 || p.2) p.2

/-- All internal clauses, seam equalities, and unit clauses at the
two horizontal ends of each row. At width zero only the west clause remains in each row. -/
inductive Sheet : Clause Name → Prop
  | body (i j : ℕ) (hi : i < m) (hj : j < n₀) (l : Clause Bit)
      (h : l ∈ localAt n₀ b i j) : Sheet (lift i j l)
  | west (i : ℕ) (hi : i < m) : Sheet [((i, 0, w), false)]
  | east (i j : ℕ) (hi : i < m) (hj : j + 1 = n₀) : Sheet [((i, j, e), true)]
  | horizontal (i j : ℕ) (hi : i < m) (hj : j + 1 < n₀) (t : Bool) :
      Sheet (link (i, j, e) (i, j + 1, w) t)
  | vertical (i j : ℕ) (hi : i + 1 < m) (hj : j < n₀) (t : Bool) :
      Sheet (link (i, j, s) (i + 1, j, n) t)

private theorem link_iff (a : Name → Bool) (x y : Name) :
    (∀ t, Hit a (link x y t)) ↔ a x = a y := by
  simp [Hit, link, -Prod.exists]
  cases a x <;> cases a y <;> simp

private theorem hit_lift (a : Name → Bool) (i j : ℕ) (l : Clause Bit) :
    Hit a (lift i j l) ↔ Hit (fun x => a (i, j, x)) l := by
  unfold Hit lift
  constructor
  · rintro ⟨x, hx, hv⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, hy, hv⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨_, List.mem_map_of_mem hx, h⟩

variable {m n₀ b}

private theorem read_model {a : Name → Bool}
    (ha : ∀ l, Sheet m n₀ b l → Hit a l) {i j : ℕ} (hi : i < m) (hj : j < n₀) :
    let p := CubicTile.flags n₀ b i j
    CubicTile.Cell (p.1 || p.2) p.2 (a (i, j, w)) (a (i, j, n)) (a (i, j, e)) (a (i, j, s)) := by
  apply (model_iff ..).mp
  exact ⟨fun x => a (i, j, x), fun l hl => (hit_lift _ _ _ _).mp
    (ha _ (.body i j hi hj l hl)), rfl, rfl, rfl, rfl⟩

private theorem sheet_solves (hn : 0 < n₀) {a : Name → Bool}
    (ha : ∀ l, Sheet m n₀ b l → Hit a l) : CubicTile.GridSat m n₀ b := by
  let h (i j : ℕ) := if j = 0 then false else a (i, j - 1, e)
  let v (i j : ℕ) := if i = 0 then a (i, j, n) else a (i - 1, j, s)
  refine ⟨h, v, ?_⟩
  intro i hi
  refine ⟨rfl, ?_, ?_⟩
  · simpa [h, hn.ne', Hit] using ha _ (.east i (n₀ - 1) hi (by omega))
  intro j hj
  have hw : h i j = a (i, j, w) := by
    cases j with
    | zero => exact Eq.symm (by simpa [h, Hit] using ha _ (.west i hi))
    | succ j => exact (link_iff a _ _).mp fun t => ha _ (.horizontal i j hi hj t)
  have hv : v i j = a (i, j, n) := by
    cases i with
    | zero => rfl
    | succ i => exact (link_iff a _ _).mp fun t => ha _ (.vertical i j hi hj t)
  rw [hw, hv]
  exact read_model ha hi hj

/-- For positive width, the clauses of the array are satisfiable exactly
when there is a solution in terms of shared cell boundaries. -/
theorem sheet_iff (hn : 0 < n₀) :
    (∃ a, ∀ l, Sheet m n₀ b l → Hit a l) ↔ CubicTile.GridSat m n₀ b := by
  classical
  refine ⟨fun ⟨_, h⟩ => sheet_solves hn h, ?_⟩
  rintro ⟨h, v, hh⟩
  have cells (i j : ℕ) (hi : i < m) (hj : j < n₀) :
      ∃ a, Models a (localAt n₀ b i j) ∧ a w = h i j ∧ a n = v i j ∧
        a e = h i (j + 1) ∧ a s = v (i + 1) j :=
    (model_iff ..).mpr ((hh i hi).2.2 j hj)
  choose! f hf using cells
  let a := fun x : Name => f x.1 x.2.1 x.2.2
  refine ⟨a, ?_⟩
  intro l hl
  cases hl with
  | body i j hi hj l h => exact (hit_lift a i j l).mpr ((hf i j hi hj).1 _ h)
  | west i hi =>
    exact ⟨_, List.mem_cons_self, ((hf _ _ hi hn).2.1).trans (hh i hi).1⟩
  | east i j hi hj =>
    exact ⟨_, List.mem_cons_self, ((hf i j hi (by omega)).2.2.2.1).trans
      (by rw [hj]; exact (hh i hi).2.1)⟩
  | horizontal i j hi hj t =>
    apply (link_iff a _ _).mpr _ t
    exact (hf i j hi (by omega)).2.2.2.1.trans (hf i (j+1) hi hj).2.1.symm
  | vertical i j hi hj t =>
    apply (link_iff a _ _).mpr _ t
    exact (hf i j (by omega) hj).2.2.2.2.trans (hf (i+1) j hi hj).2.2.1.symm

private theorem paint_link {p : Name → Prop} {x y : Name} {t : Bool}
    (h : Mono p (link x y t)) : p x = p y :=
  h (x, t) List.mem_cons_self (y, !t) (by simp [link])

/-- A coloring constant on every clause has a common value on every
cell variable within the rectangle. -/
theorem sheet_connected {p : Name → Prop} (h : ∀ l, Sheet m n₀ b l → Mono p l)
    {i j : ℕ} (hi : i < m) (hj : j < n₀) (x : Bit) : p (i, j, x) = p (0, 0, w) := by
  have cell (i j : ℕ) (hi : i < m) (hj : j < n₀) (y : Bit) :
      p (i, j, y) = p (i, j, w) := by
    apply mono_cell (p := fun z => p (i, j, z))
      (live := (Layout.mode m n₀ b i j).pos || (Layout.mode m n₀ b i j).neg)
      (neg := (Layout.mode m n₀ b i j).neg)
    intro l hl a ha t ht
    exact h _ (.body i j hi hj l hl) _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem ht)
  rw [cell i j hi hj x]
  have row (k : ℕ) (hk : k < n₀) : p (i, k, w) = p (i, 0, w) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have he := paint_link (h _ (.horizontal i k hi hk false))
      rw [← he, cell i k (by omega) (by omega), ih (by omega)]
  rw [row j hj]
  have hn : 0 < n₀ := by omega
  clear row
  induction i with
  | zero => rfl
  | succ i ih =>
    have he := paint_link (h _ (.vertical i 0 hi hn false))
    exact ((cell _ _ hi hn n).symm.trans he.symm).trans
      ((cell _ _ (by omega) hn s).trans (ih (by omega)))

open Incidence Equiv Equiv.Perm

variable {live : X → Bool} {r : Perm X} {q : Perm {x // live x}}

/-- The literals met on a clause orbit are precisely the members of
the list, ignoring order and repetition. -/
def Reads (q : Perm {x // live x}) (lit : X → Name × Bool) (y : {x // live x})
    (l : Clause Name) := ∀ a, a ∈ l ↔ ∃ z, q.SameCycle y z ∧ lit z = a

/-- Each position carries a signed variable in the rectangle. Positions
on the same variable cycle have the same variable and conversely. The
sign alternates at every step. The clause lists and clause orbits
represent one another in both directions. -/
structure Labels (m n₀ : ℕ) (b : List Bool) (r : Perm X)
    (q : Perm {x // live x}) (lit : X → Name × Bool) : Prop where
  bounds : ∀ x, (lit x).1.1 < m ∧ (lit x).1.2.1 < n₀
  orbit : ∀ x y, r.SameCycle x y ↔ (lit x).1 = (lit y).1
  step : ∀ x, (lit (r x)).2 = !(lit x).2
  clause : ∀ y, ∃ l, Sheet m n₀ b l ∧ Reads q lit y l
  cover : ∀ l, Sheet m n₀ b l → ∃ y, Reads q lit y l

namespace Labels

variable {lit : X → Name × Bool}

private theorem factor {α : Type} [Nonempty α] (h : Labels m n₀ b r q lit)
    (f : X → α) (hf : ∀ x, f (r x) = f x) :
    ∃ a : Name → α, ∀ x, a (lit x).1 = f x := by
  classical
  let name := fun x => (lit x).1
  have ht (x : Name) : ∃ t, ∀ y, name y = x → f y = t := by
    by_cases hx : ∃ y, name y = x
    · obtain ⟨z, rfl⟩ := hx
      refine ⟨f z, ?_⟩
      intro y hy
      exact (sameCycle_setoid_le_iff (s := Setoid.ker f)).mpr (fun x => (hf x).symm)
        ((h.orbit y z).mpr hy)
    · exact ⟨Classical.arbitrary α, fun y hy => False.elim (hx ⟨y, hy⟩)⟩
  choose a ha using ht
  exact ⟨a, fun x => (ha _ x rfl).symm⟩

/-- The array and variable-cycle labels imply connectivity of the
incidence system. -/
theorem connected (h : Labels m n₀ b r q lit) : Connected r q := by
  intro p hr hq x y
  obtain ⟨a, ha⟩ := h.factor p hr
  have hm : ∀ l, Sheet m n₀ b l → Mono a l := by
    intro l hl
    obtain ⟨z, hz⟩ := h.cover l hl
    intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := (hz _).mp hu
    obtain ⟨v', hv', rfl⟩ := (hz _).mp hv
    rw [ha, ha]
    exact (sameCycle_setoid_le_iff (s := Setoid.ker fun t : {x // live x} => p t)).mpr
      (fun t => (hq t).symm) (hu'.symm.trans hv')
  have he (x : X) : p x = a (0, 0, w) := by
    rw [← ha]
    exact sheet_connected hm (h.bounds x).1 (h.bounds x).2 _
  exact (he x).trans (he y).symm

private theorem read_iff (h : Labels m n₀ b r q lit) (a : Name → Bool) (f : X → Bool)
    (hf : ∀ x, f x = true ↔ a (lit x).1 = (lit x).2) :
    (∀ y, ∃ z, q.SameCycle y z ∧ f z = true) ↔ ∀ l, Sheet m n₀ b l → Hit a l := by
  constructor
  · intro hy l hl
    obtain ⟨y, hr⟩ := h.cover l hl
    obtain ⟨z, hz, ht⟩ := hy y
    exact ⟨_, (hr _).mpr ⟨z, hz, rfl⟩, (hf z).mp ht⟩
  · intro hl y
    obtain ⟨l, h₁, h₂⟩ := h.clause y
    obtain ⟨t, ht, ha⟩ := hl l h₁
    obtain ⟨z, hz, rfl⟩ := (h₂ t).mp ht
    exact ⟨z, hz, (hf z).mpr ha⟩

/-- For a labeled rectangle with positive width, alternating choices
serve all clauses exactly when the array of cells is solvable. -/
theorem satisfied_iff (h : Labels m n₀ b r q lit) (hn : 0 < n₀) :
    Satisfied r q ↔ CubicTile.GridSat m n₀ b := by
  rw [← sheet_iff hn]
  constructor
  · rintro ⟨f, hs, hf⟩
    obtain ⟨a, ha⟩ := h.factor (fun x => f x == (lit x).2) (by
      intro x
      simp [hs, h.step])
    refine ⟨a, (h.read_iff a f ?_).mp hf⟩
    intro x
    rw [ha]
    cases f x <;> cases (lit x).2 <;> decide
  · rintro ⟨a, ha⟩
    let f (x : X) := a (lit x).1 == (lit x).2
    refine ⟨f, ?_, (h.read_iff a f (fun _ => beq_iff_eq)).mpr ha⟩
    intro x
    have he := (h.orbit (r x) x).mp (sameCycle_apply_left.mpr (.refl _ _))
    simp only [f, he, h.step]
    cases a (lit x).1 <;> cases (lit x).2 <;> decide

/-- For a finite position type with `Labels m n₀ b r q lit` and `n₀ > 0`, let `p` be the paths
of the bundles for `system r q`. Suppose `p.OpenAt v`: every wire is subdivided and `v` is
strictly inside its wire. There is a spanning path in the opened wiring starting at `p.advance v`
if and only if the array is solvable. -/
theorem spans_iff [Finite X] (h : Labels m n₀ b r q lit) (hn : 0 < n₀)
    (d : Wires.Bundles (Arm live))
    (v : (d.paths (system r q)).Vertex) (hv : (d.paths (system r q)).OpenAt v) :
    let p := d.paths (system r q)
    Spans ((p.wiring v hv).Adj (Medial.advance (system r q))) (p.advance v) ↔
      CubicTile.GridSat m n₀ b :=
  (Wires.bundle_iff r q d h.connected v hv).trans (h.satisfied_iff hn)

end Labels

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Clauses
