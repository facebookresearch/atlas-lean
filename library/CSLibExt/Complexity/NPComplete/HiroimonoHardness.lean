/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HiroimonoDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# 3SAT reduces to HIROIMONO (Goishi Hiroi)

This module proves `sat3Dec_polyManyOneRed_hiroimono`: 3SAT (`Cslib.Complexity.Karp.sat3Dec`) has a
polynomial-time many-one reduction to HIROIMONO (`hiroimonoDec`).

The reduction is derived here. The source of the problem is recorded in
`CSLibExt.Complexity.NPComplete.HiroimonoDefs`, and membership in NP is proved in
`CSLibExt.Complexity.NPComplete.HiroimonoMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Hiroimono

open MetaMathlibExt BitstringEncoding Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

section Puzzle

/-! ### The stones and their positions -/

/-- **The stones of the puzzle** for the variables `0, …, n - 1` and the clauses `0, …, m - 1`. They
form three kinds of columns, whose stones are named here from top to bottom. The literal `(i, b)` is
true when variable `i` has the value `b`.

* *Runs.* The column of clause `j` and literal `(i, b)` carries `runA`, `runB`, `litA`, `litB`,
  `litC`, `runC` and `runD`, the three `lit` stones only if the literal occurs in the clause. For
  `j + 1 < m`, the last stone at clause `j` shares its row with the first stone at clause `j + 1`
  and with no other stone. All stones `litA` of a clause share one row, and so do all stones `litC`.
* *Links.* For `0 ≤ k ≤ n`, two columns `linkA`, `linkB`, `linkC` join the variables `k - 1` and
  `k`: the first for `c = false`, the second for `c = true`. The row in which the runs of variable
  `k` start holds the first stones of its two runs and the top stones of the two links `k`,
  alternately. The row in which these runs end holds their last stones and the bottom stones of the
  two links `k + 1`, alternately.
* *Turns.* For `0 ≤ j ≤ m`, a column `turnA`, `turnB`, `turnC` joins the clauses `j - 1` and `j`.
  Its top stone is in the row of the stones `litC` of clause `j - 1`, and its bottom stone is in the
  row of the stones `litA` of clause `j`. The first turn starts in the top row of the first link
  `n`, and the last turn ends in the bottom row of the second link `0`. -/
private inductive Stone
  | runA (j i : ℕ) (b : Bool)
  | runB (j i : ℕ) (b : Bool)
  | litA (j i : ℕ) (b : Bool)
  | litB (j i : ℕ) (b : Bool)
  | litC (j i : ℕ) (b : Bool)
  | runC (j i : ℕ) (b : Bool)
  | runD (j i : ℕ) (b : Bool)
  | linkA (k : ℕ) (c : Bool)
  | linkB (k : ℕ) (c : Bool)
  | linkC (k : ℕ) (c : Bool)
  | turnA (j : ℕ)
  | turnB (j : ℕ)
  | turnC (j : ℕ)

/-- The stones present for `n` variables and `m` clauses, where `inc j i b` says that the literal
`(i, b)` occurs in clause `j`. -/
private def Present (n m : ℕ) (inc : ℕ → ℕ → Bool → Prop) : Stone → Prop
  | .runA j i _ | .runB j i _ | .runC j i _ | .runD j i _ => j < m ∧ i < n
  | .litA j i b | .litB j i b | .litC j i b => j < m ∧ i < n ∧ inc j i b
  | .linkA k _ | .linkB k _ | .linkC k _ => k ≤ n
  | .turnA j | .turnB j | .turnC j => j ≤ m

/-- The last part of the key of the row in which the runs of the literal `(i, b)` pass from clause
`j - 1` to clause `j`. For `j = 0`, where the runs start, and for `j = m`, where they end, it is the
same for both literals of the variable `i`. -/
private def endRow (m j i : ℕ) (b : Bool) : ℕ :=
  if j = 0 then 2 * i else if j = m then 2 * i + 2 else 2 * i + cond b 1 0

/-- The column of a stone, as a key compared lexicographically. From left to right come the turns,
the runs of the literals `(i, true)`, the first links, the runs of the literals `(i, false)` and the
second links. -/
private def col : Stone → ℕ × ℕ × ℕ
  | .runA j i b | .runB j i b | .litA j i b | .litB j i b | .litC j i b | .runC j i b
  | .runD j i b => (cond b 1 3, j, i)
  | .linkA k c | .linkB k c | .linkC k c => (cond c 4 2, 0, k)
  | .turnA j | .turnB j | .turnC j => (0, j, 0)

/-- The row of a stone, as a key compared lexicographically; rows are numbered downwards. -/
private def row (n m : ℕ) : Stone → ℕ × ℕ × ℕ
  | .runA j i b => (j, 0, endRow m j i b)
  | .runB j i b => (j, 1, 2 * i + cond b 1 0)
  | .litA j _ _ => (j, 2, 0)
  | .litB j i b => (j, 3, 2 * i + cond b 1 0)
  | .litC j _ _ => (j, 4, 0)
  | .runC j i b => (j, 5, 2 * i + cond b 1 0)
  | .runD j i b => (j + 1, 0, endRow m (j + 1) i b)
  | .linkA k c => (0, 0, if c = true ∧ k = n then 2 * n + 1 else 2 * k)
  | .linkB k c => (0, 1, 2 * n + 1 + k + cond c (n + 1) 0)
  | .linkC k c => (m, if c = true ∧ k = 0 then 2 else 0, 2 * k)
  | .turnA j => if j = 0 then (0, 0, 2 * n) else (j - 1, 4, 0)
  | .turnB j => (j, 1, 2 * n)
  | .turnC j => (j, 2, 0)

/-- The strict lexicographic order on keys. -/
private def KeyLt (a b : ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)

/-- The four directions on the board. -/
private inductive Dir
  | up | dn | lf | rt

/-- The opposite direction. -/
private def Dir.opp : Dir → Dir
  | .up => .dn
  | .dn => .up
  | .lf => .rt
  | .rt => .lf

/-- The stone `b` lies on a common grid line with `a`, in direction `d` from `a`. -/
private def Side (n m : ℕ) : Dir → Stone → Stone → Prop
  | .up, a, b => col b = col a ∧ KeyLt (row n m b) (row n m a)
  | .dn, a, b => col b = col a ∧ KeyLt (row n m a) (row n m b)
  | .lf, a, b => row n m b = row n m a ∧ KeyLt (col b) (col a)
  | .rt, a, b => row n m b = row n m a ∧ KeyLt (col a) (col b)

variable {n m : ℕ} {inc : ℕ → ℕ → Bool → Prop} {a b c : Stone} {d e : Dir}

private theorem Side.symm (h : Side n m d a b) : Side n m d.opp b a := by
  cases d <;> exact ⟨h.1.symm, h.2⟩

private theorem Side.trans (h : Side n m d a b) (h' : Side n m d b c) : Side n m d a c := by
  cases d <;> refine ⟨h'.1.trans h.1, ?_⟩ <;> have h1 := h.2 <;> have h2 := h'.2 <;>
    unfold KeyLt at * <;> omega

private theorem Side.irrefl : ¬ Side n m d a a := by
  cases d <;> simp [Side, KeyLt]

private theorem Side.ne (h : Side n m d a b) : a ≠ b := by
  rintro rfl
  exact h.irrefl

private theorem Side.unique (h : Side n m d a b) (h' : Side n m e a b) : d = e := by
  cases d <;> cases e <;> simp only [Side, KeyLt, reduceCtorEq] at * <;> grind

/-! ### The stones of one column and of one row -/

/-- Case distinction on a stone whose column or row is known. -/
local macro "locate" x:term:max h:ident : tactic => `(tactic|
  (rcases $x:term with ⟨_, _, (_ | _)⟩ | ⟨_, _, (_ | _)⟩ | ⟨_, _, (_ | _)⟩ | ⟨_, _, (_ | _)⟩ |
      ⟨_, _, (_ | _)⟩ | ⟨_, _, (_ | _)⟩ | ⟨_, _, (_ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _)⟩ |
      ⟨_, (_ | _)⟩ | _ | _ | _ <;>
    simp only [col, row, endRow, Present, Bool.cond_true, Bool.cond_false] at * <;>
    first
      | grind
      | (cases $h:ident; exact .inr ⟨_, _, rfl⟩)))

variable {x : Stone} {j i k : ℕ}

private theorem run_col {b : Bool} (h : col x = (cond b 1 3, j, i)) :
    x = .runA j i b ∨ x = .runB j i b ∨ x = .litA j i b ∨ x = .litB j i b ∨ x = .litC j i b ∨
      x = .runC j i b ∨ x = .runD j i b := by
  cases b <;> locate x h

private theorem link_col {c : Bool} (h : col x = (cond c 4 2, 0, k)) :
    x = .linkA k c ∨ x = .linkB k c ∨ x = .linkC k c := by
  cases c <;> locate x h

private theorem turn_col (h : col x = (0, j, 0)) : x = .turnA j ∨ x = .turnB j ∨ x = .turnC j := by
  locate x h

variable (hx : Present n m inc x)
include hx

private theorem runB_row {b : Bool} (hi : i < n) (h : row n m x = row n m (.runB j i b)) :
    x = .runB j i b := by
  cases b <;> locate x h

private theorem litB_row {b : Bool} (h : row n m x = row n m (.litB j i b)) :
    x = .litB j i b := by
  cases b <;> locate x h

private theorem runC_row {b : Bool} (h : row n m x = row n m (.runC j i b)) :
    x = .runC j i b := by
  cases b <;> locate x h

private theorem linkB_row {c : Bool} (hk : k ≤ n) (h : row n m x = row n m (.linkB k c)) :
    x = .linkB k c := by
  cases c <;> locate x h

private theorem first_row (hm : 0 < m) (h : row n m x = row n m (.linkC 0 false)) :
    x = .linkC 0 false := by
  locate x h

private theorem last_row (h : row n m x = row n m (.linkA n true)) :
    x = .linkA n true := by
  locate x h

private theorem litA_row (hj : j < m) (h : row n m x = (j, 2, 0)) :
    x = .turnC j ∨ ∃ i b, x = .litA j i b := by
  locate x h

private theorem litC_row (h : row n m x = (j, 4, 0)) :
    x = .turnA (j + 1) ∨ ∃ i b, x = .litC j i b := by
  locate x h

private theorem start_row (hm : 0 < m) (hk : k < n) (h : row n m x = (0, 0, 2 * k)) :
    x = .runA 0 k true ∨ x = .linkA k false ∨ x = .runA 0 k false ∨ x = .linkA k true := by
  locate x h

private theorem end_row (hm : 0 < m) (h : row n m x = (m, 0, 2 * k + 2)) :
    x = .runD (m - 1) k true ∨ x = .linkC (k + 1) false ∨ x = .runD (m - 1) k false ∨
      x = .linkC (k + 1) true := by
  locate x h

private theorem next_row {b : Bool} (hj : j + 1 < m) (hi : i < n)
    (h : row n m x = (j + 1, 0, 2 * i + cond b 1 0)) : x = .runD j i b ∨ x = .runA (j + 1) i b := by
  cases b <;> locate x h

private theorem enter_row (hm : 0 < m) (h : row n m x = (0, 0, 2 * n)) :
    x = .linkA n false ∨ x = .turnA 0 := by
  locate x h

private theorem exit_row (h : row n m x = (m, 2, 0)) : x = .turnC m ∨ x = .linkC 0 true := by
  locate x h

omit hx

/-! ### Solutions as pickup times -/

/-- A solution, given by the time `t a < N` at which each stone `a` is picked up: consecutive
stones lie on a common grid line, all stones between them were picked up before, and the direction
is not reversed. -/
private structure Solution (n m : ℕ) (inc : ℕ → ℕ → Bool → Prop) (t : Stone → ℕ) (N : ℕ) :
    Prop where
  inj : ∀ {a b}, Present n m inc a → Present n m inc b → t a = t b → a = b
  lt : ∀ {a}, Present n m inc a → t a < N
  surj : ∀ k < N, ∃ a, Present n m inc a ∧ t a = k
  line : ∀ {a b}, Present n m inc a → Present n m inc b → t b = t a + 1 → ∃ d, Side n m d a b
  between : ∀ {a b c d}, Present n m inc a → Present n m inc b → Present n m inc c →
    t b = t a + 1 → Side n m d a c → Side n m d c b → t c < t a
  turn : ∀ {a b c d}, Present n m inc a → Present n m inc b → Present n m inc c →
    t b = t a + 1 → t c = t b + 1 → Side n m d b a → ¬ Side n m d b c

/-- The stones `a` and `b` are picked up one directly after the other. -/
private def Adj (t : Stone → ℕ) (a b : Stone) : Prop := t b = t a + 1 ∨ t a = t b + 1

variable {t : Stone → ℕ} {N : ℕ}

private theorem Adj.symm (h : Adj t a b) : Adj t b a := Or.symm h

namespace Solution

variable (H : Solution n m inc t N)
include H

private theorem adj_side (ha : Present n m inc a) (hb : Present n m inc b) (h : Adj t a b) :
    ∃ d, Side n m d a b := by
  rcases h with h | h
  · exact H.line ha hb h
  · obtain ⟨d, hd⟩ := H.line hb ha h
    exact ⟨_, hd.symm⟩

/-- In each direction a stone has at most one pickup neighbor. -/
private theorem uniq (ha : Present n m inc a) (hb : Present n m inc b) (hc : Present n m inc c)
    (h : Adj t a b) (h' : Adj t a c) (hd : Side n m d a b) (hd' : Side n m d a c) : b = c := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact H.inj hb hc (by omega)
  · exact (H.turn hc ha hb h' h hd' hd).elim
  · exact (H.turn hb ha hc h h' hd hd').elim
  · exact H.inj hb hc (by omega)

/-- A stone has at most two pickup neighbors. -/
private theorem two (hb : Present n m inc b) (hc : Present n m inc c) (hx : Present n m inc x)
    (h : Adj t a b) (h' : Adj t a c) (h'' : Adj t a x) : b = c ∨ b = x ∨ c = x := by
  unfold Adj at h h' h''
  by_cases e : t b = t c
  · exact .inl (H.inj hb hc e)
  by_cases e' : t b = t x
  · exact .inr (.inl (H.inj hb hx e'))
  · exact .inr (.inr (H.inj hc hx (by omega)))

/-- The stones between two pickup neighbors were picked up before both. -/
private theorem jump (ha : Present n m inc a) (hb : Present n m inc b) (hc : Present n m inc c)
    (h : Adj t a b) (h₁ : Side n m d a c) (h₂ : Side n m d c b) : t c < t a ∧ t c < t b := by
  rcases h with h | h
  · have := H.between ha hb hc h h₁ h₂; omega
  · have := H.between hb ha hc h h₂.symm h₁.symm; omega

/-- A stone that is neither the first nor the last one has two pickup neighbors, in different
directions. If each of them lies in direction `f` or gives `q`, then `q` holds. -/
private theorem resolve_neighbors (ha : Present n m inc a) (h0 : t a ≠ 0) (h1 : t a + 1 ≠ N)
    {f : Dir} {q : Prop}
    (h : ∀ x e, Present n m inc x → Adj t a x → Side n m e a x → e = f ∨ q) : q := by
  have := H.lt ha
  obtain ⟨b, hb, hb'⟩ := H.surj (t a - 1) (by omega)
  obtain ⟨c, hc, hc'⟩ := H.surj (t a + 1) (by omega)
  have ab : Adj t a b := .inr (by omega)
  have ac : Adj t a c := .inl (by omega)
  obtain ⟨d, hd⟩ := H.adj_side ha hb ab
  obtain ⟨e, he⟩ := H.adj_side ha hc ac
  rcases h b d hb ab hd with rfl | h2
  · rcases h c e hc ac he with rfl | h2
    · exact (H.turn hb ha hc (by omega) (by omega) hd he).elim
    · exact h2
  · exact h2

variable (hm : 0 < m)
include hm

/-- The first and the last stone of a solution are the two stones that have neighbors in one
direction only. -/
private theorem ends : (t (.linkC 0 false) = 0 ∧ t (.linkA n true) + 1 = N) ∨
    (t (.linkA n true) = 0 ∧ t (.linkC 0 false) + 1 = N) := by
  have hS : Present n m inc (.linkC 0 false) := Nat.zero_le _
  have hT : Present n m inc (.linkA n true) := le_refl n
  have h1 : t (.linkC 0 false) = 0 ∨ t (.linkC 0 false) + 1 = N := by
    by_contra! h
    refine H.resolve_neighbors hS h.1 h.2 (f := .up) fun x d hx _ h => ?_
    cases d
    · exact .inl rfl
    · rcases link_col (c := false) h.1 with rfl | rfl | rfl <;>
        simp only [Side, row, KeyLt] at h <;> grind
    all_goals exact (Side.irrefl (first_row hx hm h.1 ▸ h)).elim
  have h2 : t (.linkA n true) = 0 ∨ t (.linkA n true) + 1 = N := by
    by_contra! h
    refine H.resolve_neighbors hT h.1 h.2 (f := .dn) fun x d hx _ h => ?_
    cases d
    · rcases link_col (c := true) h.1 with rfl | rfl | rfl <;>
        simp only [Side, row, KeyLt] at h <;> grind
    · exact .inl rfl
    all_goals exact (Side.irrefl (last_row hx h.1 ▸ h)).elim
  have h3 : t (.linkC 0 false) ≠ t (.linkA n true) := fun h => by simpa using H.inj hS hT h
  omega

/-- `resolve_neighbors` for a stone other than the two end stones of `ends`. -/
private theorem resolve (ha : Present n m inc a) (hS : a ≠ .linkC 0 false)
    (hT : a ≠ .linkA n true) (f : Dir) {q : Prop}
    (h : ∀ x e, Present n m inc x → Adj t a x → Side n m e a x → e = f ∨ q) : q := by
  have h1 : t a ≠ t (.linkC 0 false) := fun h => hS (H.inj ha (Nat.zero_le _) h)
  have h2 : t a ≠ t (.linkA n true) := fun h => hT (H.inj ha (le_refl n) h)
  have := H.ends hm
  exact H.resolve_neighbors ha (by omega) (by omega) h

/-- A stone alone in its row has a pickup neighbor above and one below. -/
private theorem vertical (ha : Present n m inc a) (hS : a ≠ .linkC 0 false)
    (hT : a ≠ .linkA n true) (h : ∀ x, Present n m inc x → row n m x = row n m a → x = a) :
    (∃ b, Present n m inc b ∧ Adj t a b ∧ Side n m .up a b) ∧
      ∃ c, Present n m inc c ∧ Adj t a c ∧ Side n m .dn a c := by
  constructor
  · refine H.resolve hm ha hS hT .dn fun x e hx ax sx => ?_
    cases e
    · exact .inr ⟨x, hx, ax, sx⟩
    · exact .inl rfl
    all_goals exact (Side.irrefl (h x hx sx.1 ▸ sx)).elim
  · refine H.resolve hm ha hS hT .up fun x e hx ax sx => ?_
    cases e
    · exact .inl rfl
    · exact .inr ⟨x, hx, ax, sx⟩
    all_goals exact (Side.irrefl (h x hx sx.1 ▸ sx)).elim

end Solution

/-! ### Clause crossings -/

/-- The five middle stones `u`, `y`, `v`, `z`, `w` of a run with a crossing, in direction `d`,
with their possible pickup neighbors. -/
private structure Column (n m : ℕ) (inc : ℕ → ℕ → Bool → Prop) (t : Stone → ℕ) (d : Dir)
    (u y v z w : Stone) : Prop where
  mem : Present n m inc u ∧ Present n m inc y ∧ Present n m inc v ∧ Present n m inc z ∧
    Present n m inc w
  uy : Side n m d u y
  yv : Side n m d y v
  vz : Side n m d v z
  zw : Side n m d z w
  u_adj : Adj t u w ∨ Adj t u y ∨ Adj t u v ∨ Adj t u z
  w_adj : Adj t u w ∨ Adj t w z ∨ Adj t w v ∨ Adj t w y
  v_up : Adj t v u ∨ Adj t v y
  v_dn : Adj t v w ∨ Adj t v z
  y_adj : ∀ {x e}, Present n m inc x → Adj t y x → Side n m e y x →
    e = d.opp ∧ x = u ∨ e = d ∧ (x = v ∨ x = z ∨ x = w) ∨ e ≠ d ∧ e ≠ d.opp
  z_adj : ∀ {x e}, Present n m inc x → Adj t z x → Side n m e z x →
    e = d ∧ x = w ∨ e = d.opp ∧ (x = v ∨ x = y ∨ x = u) ∨ e ≠ d ∧ e ≠ d.opp

private theorem Dir.opp_opp (d : Dir) : d.opp.opp = d := by cases d <;> rfl

namespace Column

variable {u y v z w : Stone}

private theorem flip (C : Column n m inc t d u y v z w) : Column n m inc t d.opp w z v y u where
  mem := ⟨C.mem.2.2.2.2, C.mem.2.2.2.1, C.mem.2.2.1, C.mem.2.1, C.mem.1⟩
  uy := C.zw.symm
  yv := C.vz.symm
  vz := C.yv.symm
  zw := C.uy.symm
  u_adj := C.w_adj.imp_left Adj.symm
  w_adj := C.u_adj.imp_left Adj.symm
  v_up := C.v_dn
  v_dn := C.v_up
  y_adj hx h h' := by rw [Dir.opp_opp, and_comm (a := _ ≠ d.opp)]; exact C.z_adj hx h h'
  z_adj hx h h' := by rw [Dir.opp_opp, and_comm (a := _ ≠ d.opp)]; exact C.y_adj hx h h'

variable (C : Column n m inc t d u y v z w) (H : Solution n m inc t N)
include C H

/-- If `y` has one pickup neighbor in its row and one in its column, then the outer stones `u` and
`w` are pickup neighbors. -/
private theorem turn {e' : Dir} (hx : Present n m inc x) (ax : Adj t y x) (sx : Side n m e y x)
    (he : e ≠ d ∧ e ≠ d.opp) (hc : Present n m inc c) (ac : Adj t y c) (sc : Side n m e' y c)
    (he' : e' = d ∨ e' = d.opp) : Adj t u w := by
  obtain ⟨hu, hy, hv, hz, hw⟩ := C.mem
  have huv := C.uy.trans C.yv
  have hvw := C.vz.trans C.zw
  -- `c` is the only pickup neighbor of `y` in its column
  have only : ∀ {r f}, Present n m inc r → Side n m f y r → f = d ∨ f = d.opp → Adj t y r →
      r = c := by
    intro r f hr sr hf ar
    rcases H.two hx hc hr ax ac ar with rfl | rfl | rfl
    · obtain rfl := sx.unique sc
      exact (he'.elim he.1 he.2).elim
    · obtain rfl := sx.unique sr
      exact (hf.elim he.1 he.2).elim
    · rfl
  rcases C.y_adj hc ac sc with ⟨-, rfl⟩ | ⟨-, rfl | rfl | rfl⟩ | h
  · rcases C.v_up with h | h
    · exact (C.yv.ne (H.uniq hu hy hv ac.symm h.symm C.uy huv)).elim
    · exact (huv.ne.symm (only hv C.yv (.inl rfl) h.symm)).elim
  · rcases C.u_adj with h | h | h | h
    · exact h
    · exact (huv.ne (only hu C.uy.symm (.inr rfl) h.symm)).elim
    · exact (C.uy.ne (H.uniq hv hu hy h.symm ac.symm huv.symm C.yv.symm)).elim
    · rcases C.v_dn with k | k
      · have := H.jump hu hz hv h huv C.vz
        have := H.jump hv hw hz k C.vz C.zw
        omega
      · exact (huv.ne (H.uniq hz hu hv h.symm k.symm (huv.trans C.vz).symm C.vz.symm)).elim
  · rcases C.v_up with h | h
    · have := H.jump hu hv hy h.symm C.uy C.yv
      have := H.jump hy hz hv ac C.yv C.vz
      omega
    · exact (C.vz.ne (only hv C.yv (.inl rfl) h.symm)).elim
  · rcases C.v_up with h | h
    · have := H.jump hu hv hy h.symm C.uy C.yv
      have := H.jump hy hw hv ac C.yv hvw
      omega
    · exact (hvw.ne (only hv C.yv (.inl rfl) h.symm)).elim
  · exact (he'.elim h.1 h.2).elim

/-- If the outer stones `u` and `w` are not pickup neighbors, then `v` is joined to `u`, directly or
through `y`. -/
private theorem half (hm : 0 < m) (hS : y ≠ .linkC 0 false) (hT : y ≠ .linkA n true)
    (h : ¬ Adj t u w) : Adj t v u ∨ Adj t v y ∧ Adj t y u := by
  refine C.v_up.imp_right fun hvy => ⟨hvy, H.resolve hm C.mem.2.1 hS hT d fun x e hx ax sx => ?_⟩
  rcases C.y_adj hx ax sx with ⟨-, rfl⟩ | ⟨he, -⟩ | he
  · exact .inr ax
  · exact .inl he
  · exact (h (C.turn H hx ax sx he C.mem.2.2.1 hvy.symm C.yv (.inl rfl))).elim

end Column

/-! ### The runs -/

namespace Solution

variable (H : Solution n m inc t N) (hm : 0 < m)
include H hm

section run

variable {b : Bool} (hj : j < m) (hi : i < n)
include hj hi

/-- The two upper and the two lower stones of a run are pickup neighbors. The two inner stones
`runB` and `runC` are pickup neighbors too, or the literal occurs in the clause and the pickup
neighbors of the five middle stones are as in `Column`. -/
private theorem run_ends : Adj t (.runB j i b) (.runA j i b) ∧ Adj t (.runC j i b) (.runD j i b) ∧
    (Adj t (.runB j i b) (.runC j i b) ∨ inc j i b ∧
      Column n m inc t .dn (.runB j i b) (.litA j i b) (.litB j i b) (.litC j i b)
        (.runC j i b)) := by
  have hB : Present n m inc (.runB j i b) := ⟨hj, hi⟩
  have hC : Present n m inc (.runC j i b) := ⟨hj, hi⟩
  obtain ⟨⟨p, hp, ap, sp⟩, u, hu, au, su⟩ := H.vertical hm hB (by simp) (by simp)
    fun x hx => runB_row hx hi
  obtain ⟨⟨w, hw, aw, sw⟩, q, hq, aq, sq⟩ := H.vertical hm hC (by simp) (by simp)
    fun x hx => runC_row hx
  obtain rfl : p = .runA j i b := by
    rcases run_col sp.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Side, row, KeyLt] at sp ⊢
  obtain rfl : q = .runD j i b := by
    rcases run_col sq.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Side, row, KeyLt] at sq ⊢
  -- the outer stones have no other neighbor in the column
  have hA : ∀ {x}, x ≠ .runB j i b → Present n m inc x → Adj t x (.runA j i b) →
      ¬ Side n m .up x (.runA j i b) := fun hne hx h h' =>
    hne (H.uniq hp hx hB h.symm ap.symm h'.symm sp.symm)
  have hD : ∀ {x}, x ≠ .runC j i b → Present n m inc x → Adj t x (.runD j i b) →
      ¬ Side n m .dn x (.runD j i b) := fun hne hx h h' =>
    hne (H.uniq hq hx hC h.symm aq.symm h'.symm sq.symm)
  refine ⟨ap, aq, ?_⟩
  by_cases hv : inc j i b
  · refine .inr ⟨hv, ?_⟩
    have hY : Present n m inc (.litA j i b) := ⟨hj, hi, hv⟩
    have hV : Present n m inc (.litB j i b) := ⟨hj, hi, hv⟩
    have hZ : Present n m inc (.litC j i b) := ⟨hj, hi, hv⟩
    obtain ⟨⟨r, hr, ar, sr⟩, s, hs, as, ss⟩ := H.vertical hm hV (by simp) (by simp)
      fun x hx => litB_row hx
    refine ⟨⟨hB, hY, hV, hZ, hC⟩, by simp [Side, col, row, KeyLt], by simp [Side, col, row, KeyLt],
      by simp [Side, col, row, KeyLt], by simp [Side, col, row, KeyLt], ?_, ?_, ?_, ?_,
      fun {x e} hx ax sx => ?_, fun {x e} hx ax sx => ?_⟩
    · rcases run_col su.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | (simp [Side, row, KeyLt] at su; done)
          | exact (hD (by simp) hB au su).elim
          | simp [au]
    · rcases run_col sw.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | (simp [Side, row, KeyLt] at sw; done)
          | exact (hA (by simp) hC aw sw).elim
          | simp [aw, aw.symm]
    · rcases run_col sr.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | (simp [Side, row, KeyLt] at sr; done)
          | exact (hA (by simp) hV ar sr).elim
          | simp [ar]
    · rcases run_col ss.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | (simp [Side, row, KeyLt] at ss; done)
          | exact (hD (by simp) hV as ss).elim
          | simp [as]
    all_goals
      cases e
      case lf | rt => simp [Dir.opp]
      all_goals
        rcases run_col sx.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
            | (simp [Side, row, KeyLt] at sx; done)
            | exact (hA (by simp) (by assumption) ax sx).elim
            | exact (hD (by simp) (by assumption) ax sx).elim
            | simp [Dir.opp]
  · refine .inl ?_
    rcases run_col su.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Side, row, KeyLt] at su
    · exact (su.irrefl).elim
    case inr.inr.inr.inr.inr.inl => exact au
    case inr.inr.inr.inr.inr.inr => exact (hD (by simp) hB au su).elim
    all_goals exact (hv hu.2.2).elim

end run

end Solution

/-! ### Stones picked up before every used crossing -/

/-- The middle stones `litB` of the *used* crossings: those whose outer stones `runB` and `runC` are
pickup neighbors. -/
private def Used (t : Stone → ℕ) : Stone → Prop
  | .litB j i b => Adj t (.runB j i b) (.runC j i b)
  | _ => False

/-- The stone `a` is *early*: it is picked up before the middle stone of every used crossing. -/
private def Early (n m : ℕ) (inc : ℕ → ℕ → Bool → Prop) (t : Stone → ℕ) (a : Stone) : Prop :=
  ∀ c, Present n m inc c → Used t c → t a < t c

namespace Solution

variable (H : Solution n m inc t N)
include H

/-- Two pickup neighbors that are no middle stones of used crossings are both early or both not. -/
private theorem early_iff (ha : Present n m inc a) (hb : Present n m inc b) (h : Adj t a b)
    (ha' : ¬ Used t a) (hb' : ¬ Used t b) : Early n m inc t a ↔ Early n m inc t b := by
  constructor <;> intro h' c hc hc' <;> have := h' c hc hc' <;> unfold Adj at h
  · have : t b ≠ t c := fun e => hb' (H.inj hb hc e ▸ hc')
    omega
  · have : t a ≠ t c := fun e => ha' (H.inj ha hc e ▸ hc')
    omega

variable (hm : 0 < m)
include hm

section run

variable {b : Bool} (hi : i < n)
include hi

/-- The stones above and below a crossing are both early or both not. -/
private theorem early_crossing (hj : j < m) :
    Early n m inc t (.runB j i b) ↔ Early n m inc t (.runC j i b) := by
  obtain ⟨-, -, h | ⟨-, C⟩⟩ := H.run_ends hm hj hi (b := b)
  · exact H.early_iff (show Present n m inc (.runB j i b) from ⟨hj, hi⟩)
      (show Present n m inc (.runC j i b) from ⟨hj, hi⟩) h id id
  obtain ⟨hu, hy, hv, hz, hw⟩ := C.mem
  by_cases h : Adj t (.runB j i b) (.runC j i b)
  · exact H.early_iff hu hw h id id
  have e1 : Early n m inc t (.litB j i b) ↔ Early n m inc t (.runB j i b) := by
    rcases C.half H hm (by simp) (by simp) h with h1 | ⟨h1, h2⟩
    · exact H.early_iff hv hu h1 h id
    · exact (H.early_iff hv hy h1 h id).trans (H.early_iff hy hu h2 id id)
  have e2 : Early n m inc t (.litB j i b) ↔ Early n m inc t (.runC j i b) := by
    rcases C.flip.half H hm (by simp) (by simp) (fun h' => h h'.symm) with h1 | ⟨h1, h2⟩
    · exact H.early_iff hv hw h1 h id
    · exact (H.early_iff hv hz h1 h id).trans (H.early_iff hz hw h2 id id)
  exact e1.symm.trans e2

/-- The stones `runA`, `runB` and `runD` of one literal, at all clauses, are all early or all
not. -/
private theorem early_run : ∀ j < m,
    (Early n m inc t (.runA 0 i b) ↔ Early n m inc t (.runB j i b)) ∧
      (Early n m inc t (.runA 0 i b) ↔ Early n m inc t (.runD j i b)) := by
  have step : ∀ j < m, (Early n m inc t (.runA j i b) ↔ Early n m inc t (.runB j i b)) ∧
      (Early n m inc t (.runA j i b) ↔ Early n m inc t (.runD j i b)) := by
    intro j hj
    have hP : ∀ {a}, (a = .runA j i b ∨ a = .runB j i b ∨ a = .runC j i b ∨ a = .runD j i b) →
        Present n m inc a := by rintro a (rfl | rfl | rfl | rfl) <;> exact ⟨hj, hi⟩
    obtain ⟨h1, h2, -⟩ := H.run_ends hm hj hi (b := b)
    have h1 := H.early_iff (hP (by simp)) (hP (by simp)) h1.symm id id
    exact ⟨h1, (h1.trans (H.early_crossing hm hi hj)).trans
      (H.early_iff (hP (by simp)) (hP (by simp)) h2 id id)⟩
  intro j hj
  induction j with
  | zero => exact step 0 hj
  | succ j ih =>
    have hq : Present n m inc (.runD j i b) := ⟨by omega, hi⟩
    have h0 : Early n m inc t (.runD j i b) ↔ Early n m inc t (.runA (j + 1) i b) := by
      refine H.resolve hm hq (by simp) (by simp) .up fun x e hx ax sx => ?_
      have hr : row n m (.runD j i b) = (j + 1, 0, 2 * i + cond b 1 0) := by
        simp [row, endRow, hj.ne]
      cases e
      case up => exact .inl rfl
      case dn =>
        rcases run_col sx.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Side, row, KeyLt] at sx
      all_goals
        rcases next_row hx hj hi (sx.1.trans hr) with rfl | rfl
        · exact (sx.irrefl).elim
        · exact .inr (H.early_iff hq hx ax id id)
    have h := (ih (by omega)).2.trans h0
    exact ⟨h.trans (step _ hj).1, h.trans (step _ hj).2⟩

end run

/-- The outer stones of a link are pickup neighbors of its middle stone, and they are both early or
both not. -/
private theorem early_link {c : Bool} (hk : k ≤ n) :
    Adj t (.linkA k c) (.linkB k c) ∧ Adj t (.linkC k c) (.linkB k c) ∧
      (Early n m inc t (.linkA k c) ↔ Early n m inc t (.linkC k c)) := by
  have hB : Present n m inc (.linkB k c) := hk
  obtain ⟨⟨x, hx, ax, sx⟩, y, hy, ay, sy⟩ := H.vertical hm hB (by simp) (by simp)
    fun x hx => linkB_row hx hk
  obtain rfl : x = .linkA k c := by
    rcases link_col sx.1 with rfl | rfl | rfl
    · rfl
    · exact (sx.irrefl).elim
    · simp only [Side, row, KeyLt] at sx; omega
  obtain rfl : y = .linkC k c := by
    rcases link_col sy.1 with rfl | rfl | rfl
    · simp [Side, row, KeyLt] at sy
    · exact (sy.irrefl).elim
    · rfl
  exact ⟨ax.symm, ay.symm, (H.early_iff hB hx ax id id).symm.trans (H.early_iff hB hy ay id id)⟩

/-- The stone `s` of the row `r` has a pickup neighbor in direction `e` and no stone in the opposite
direction. It is not one of the two end stones of `ends` and no middle stone of a used crossing. -/
private structure Corner (n m : ℕ) (inc : ℕ → ℕ → Bool → Prop) (t : Stone → ℕ) (e : Dir)
    (r : ℕ × ℕ × ℕ) (s : Stone) : Prop where
  mem : Present n m inc s
  row_eq : row n m s = r
  not_used : ¬ Used t s
  ne_first : s ≠ .linkC 0 false
  ne_last : s ≠ .linkA n true
  opp : ∀ x, ¬ Side n m e.opp s x
  next : ∃ s', Present n m inc s' ∧ Adj t s s' ∧ Side n m e s s'

/-- If a row consists of four corners, then its first or third stone is early exactly when its
second or fourth is: within the row, each of the former is a pickup neighbor of one of the
latter. -/
private theorem early_row {a b c d : Stone} {e : Dir} {r : ℕ × ℕ × ℕ} (he : e = .up ∨ e = .dn)
    (hr : ∀ x, Present n m inc x → row n m x = r → x = a ∨ x = b ∨ x = c ∨ x = d)
    (hs : ∀ s, s = a ∨ s = b ∨ s = c ∨ s = d → Corner n m inc t e r s)
    (hab : Side n m .rt a b) (hbc : Side n m .rt b c) (hcd : Side n m .rt c d) :
    Early n m inc t a ∨ Early n m inc t c ↔ Early n m inc t b ∨ Early n m inc t d := by
  -- each stone has exactly one pickup neighbor in the row
  have partner : ∀ s, s = a ∨ s = b ∨ s = c ∨ s = d → ∃ x, (x = a ∨ x = b ∨ x = c ∨ x = d) ∧
      x ≠ s ∧ Adj t s x ∧ ∀ y, y = a ∨ y = b ∨ y = c ∨ y = d → Adj t s y → y = x := by
    intro s hsl
    have C := hs s hsl
    obtain ⟨s', hs', as, ss⟩ := C.next
    have ne' : ∀ {x}, row n m x = r → s' ≠ x := by
      rintro x hx rfl
      rcases he with rfl | rfl <;> simp [Side, KeyLt, hx, C.row_eq] at ss
    obtain ⟨x, hx, hxr, hxs, ax⟩ : ∃ x, Present n m inc x ∧ row n m x = r ∧ x ≠ s ∧ Adj t s x := by
      refine H.resolve hm C.mem C.ne_first C.ne_last e fun x f hx ax sx => ?_
      cases f
      case lf | rt => exact .inr ⟨x, hx, sx.1.trans C.row_eq, sx.ne.symm, ax⟩
      all_goals
        rcases he with rfl | rfl
        all_goals first | exact .inl rfl | exact (C.opp x sx).elim
    refine ⟨x, hr x hx hxr, hxs, ax, fun y hy ay => ?_⟩
    rcases H.two hs' hx (hs y hy).mem as ax ay with h | h | h
    · exact (ne' hxr h).elim
    · exact (ne' (hs y hy).row_eq h).elim
    · exact h.symm
  have iff : ∀ {x y}, (x = a ∨ x = b ∨ x = c ∨ x = d) → (y = a ∨ y = b ∨ y = c ∨ y = d) →
      Adj t x y → (Early n m inc t x ↔ Early n m inc t y) := fun hx hy h =>
    H.early_iff (hs _ hx).mem (hs _ hy).mem h (hs _ hx).not_used (hs _ hy).not_used
  have mem : ∀ {x}, (x = a ∨ x = b ∨ x = c ∨ x = d) → Present n m inc x := fun hx => (hs _ hx).mem
  have hac := hab.trans hbc
  obtain ⟨p, hp, hpa, ap, up⟩ := partner a (by simp)
  obtain ⟨q, hq, hqb, aq, uq⟩ := partner b (by simp)
  obtain ⟨s, hs', hsc, as, us⟩ := partner c (by simp)
  rcases hp with rfl | rfl | rfl | rfl
  · exact (hpa rfl).elim
  · rcases hs' with rfl | rfl | rfl | rfl
    · exact (hbc.ne.symm (up _ (by simp) as.symm)).elim
    · exact (hac.ne ((uq _ (by simp) ap.symm).trans (uq _ (by simp) as.symm).symm)).elim
    · exact (hsc rfl).elim
    · rw [iff (by simp) (by simp) ap, iff (by simp) (by simp) as]
  · rcases hq with rfl | rfl | rfl | rfl
    · exact (hbc.ne (up _ (by simp) aq.symm)).elim
    · exact (hqb rfl).elim
    · exact (hab.ne ((us _ (by simp) ap.symm).trans (us _ (by simp) aq.symm).symm)).elim
    · have h1 := H.jump (mem (by simp)) (mem (by simp)) (mem (by simp)) ap hab hbc
      have h2 := H.jump (mem (by simp)) (mem (by simp)) (mem (by simp)) aq hbc hcd
      omega
  · rcases hq with rfl | rfl | rfl | rfl
    · exact ((hbc.trans hcd).ne (up _ (by simp) aq.symm)).elim
    · exact (hqb rfl).elim
    · rw [iff (by simp) (by simp) ap, ← iff (by simp) (by simp) aq, or_comm]
    · obtain ⟨y, -, -, -, ud⟩ := partner _ (.inr (.inr (.inr rfl)))
      exact (hab.ne ((ud _ (by simp) ap.symm).trans (ud _ (by simp) aq.symm).symm)).elim

/-- In the row where the runs of variable `k` start, one of the two runs is early exactly when one
of the two links is. -/
private theorem early_start (hk : k < n) :
    Early n m inc t (.runA 0 k true) ∨ Early n m inc t (.runA 0 k false) ↔
      Early n m inc t (.linkA k false) ∨ Early n m inc t (.linkA k true) := by
  have hrun : ∀ b, Corner n m inc t .dn (0, 0, 2 * k) (.runA 0 k b) := fun b =>
    { mem := ⟨hm, hk⟩
      row_eq := by simp [row, endRow]
      not_used := id
      ne_first := by simp
      ne_last := by simp
      opp x hx := by
        rcases run_col hx.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Side, Dir.opp, row, KeyLt] at hx
      next := ⟨.runB 0 k b, ⟨hm, hk⟩, (H.run_ends hm hm hk).1.symm,
        by simp [Side, col, row, KeyLt]⟩ }
  have hlink : ∀ c, Corner n m inc t .dn (0, 0, 2 * k) (.linkA k c) := fun c =>
    { mem := hk.le
      row_eq := by simp [row, hk.ne]
      not_used := id
      ne_first := by simp
      ne_last := by simp [hk.ne]
      opp x hx := by
        rcases link_col hx.1 with rfl | rfl | rfl <;> simp [Side, Dir.opp, row, KeyLt] at hx
        omega
      next := ⟨.linkB k c, hk.le, (H.early_link hm hk.le).1, by simp [Side, col, row, KeyLt]⟩ }
  refine H.early_row hm (.inr rfl) (fun x hx => start_row hx hm hk) ?_ ?_ ?_ ?_
  · rintro s (rfl | rfl | rfl | rfl)
    exacts [hrun _, hlink _, hrun _, hlink _]
  all_goals exact ⟨by simp [row, endRow, hk.ne], by simp [col, KeyLt]⟩

/-- In the row where the runs of variable `k` end, one of the two runs is early exactly when one of
the next two links is. -/
private theorem early_end (hk : k < n) :
    Early n m inc t (.runD (m - 1) k true) ∨ Early n m inc t (.runD (m - 1) k false) ↔
      Early n m inc t (.linkC (k + 1) false) ∨ Early n m inc t (.linkC (k + 1) true) := by
  have hm' : m - 1 + 1 = m := by omega
  have hj : m - 1 < m := by omega
  have hrun : ∀ b, Corner n m inc t .up (m, 0, 2 * k + 2) (.runD (m - 1) k b) := fun b =>
    { mem := ⟨hj, hk⟩
      row_eq := by simp [row, endRow, hm', hm.ne']
      not_used := id
      ne_first := by simp
      ne_last := by simp
      opp x hx := by
        rcases run_col hx.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Side, Dir.opp, row, KeyLt] at hx
      next := ⟨.runC (m - 1) k b, ⟨hj, hk⟩, (H.run_ends hm hj hk).2.1.symm,
        by simp [Side, col, row, KeyLt]⟩ }
  have hlink : ∀ c, Corner n m inc t .up (m, 0, 2 * k + 2) (.linkC (k + 1) c) := fun c =>
    { mem := hk
      row_eq := by simp [row, Nat.mul_succ]
      not_used := id
      ne_first := by simp
      ne_last := by simp
      opp x hx := by
        rcases link_col hx.1 with rfl | rfl | rfl <;>
          simp [Side, Dir.opp, row, KeyLt] at hx <;> omega
      next := ⟨.linkB (k + 1) c, hk, (H.early_link hm hk).2.1,
        by simp [Side, col, row, KeyLt, hm]⟩ }
  refine H.early_row hm (.inl rfl) (fun x hx => end_row hx hm) ?_ ?_ ?_ ?_
  · rintro s (rfl | rfl | rfl | rfl)
    exacts [hrun _, hlink _, hrun _, hlink _]
  all_goals exact ⟨by simp [row, endRow, hm', hm.ne', Nat.mul_succ], by simp [col, KeyLt]⟩

/-- For each variable, one of its two runs is early. -/
private theorem early_var (hk : k < n) :
    Early n m inc t (.runA 0 k true) ∨ Early n m inc t (.runA 0 k false) := by
  have hm' : m - 1 < m := by omega
  have step : ∀ k < n, (Early n m inc t (.linkA k false) ∨ Early n m inc t (.linkA k true)) ↔
      (Early n m inc t (.linkA (k + 1) false) ∨ Early n m inc t (.linkA (k + 1) true)) := by
    intro k hk
    rw [← H.early_start hm hk, (H.early_run hm hk _ hm').2, (H.early_run hm hk _ hm').2,
      H.early_end hm hk, (H.early_link hm hk).2.2, (H.early_link hm hk).2.2]
  have all : ∀ k ≤ n, (Early n m inc t (.linkA 0 false) ∨ Early n m inc t (.linkA 0 true)) ↔
      (Early n m inc t (.linkA k false) ∨ Early n m inc t (.linkA k true)) := by
    intro k
    induction k with
    | zero => exact fun _ => Iff.rfl
    | succ k ih => exact fun h => (ih (by omega)).trans (step k (by omega))
  have first : ∀ {a}, Present n m inc a → t a = 0 → ¬ Used t a → Early n m inc t a := by
    intro a ha h0 hu c hc hc'
    have : t a ≠ t c := fun e => hu (H.inj ha hc e ▸ hc')
    omega
  rw [H.early_start hm hk, ← all k hk.le]
  rcases H.ends hm with h | h
  · exact .inl ((H.early_link hm (Nat.zero_le _)).2.2.mpr (first (Nat.zero_le _) h.1 id))
  · exact (all n le_rfl).mpr (.inr (first (a := .linkA n true) (le_refl n) h.1 id))

/-- Every clause has a used crossing. -/
private theorem used_clause (hj : j < m) :
    ∃ i b, i < n ∧ inc j i b ∧ Adj t (.runB j i b) (.runC j i b) := by
  -- follow the clause row to the right until the path leaves it
  have go : ∀ M (a : Stone), Present n m inc a → M = (4 - (col a).1) * (n + 1) - (col a).2.2 →
      (a = .turnC j ∨ ∃ i b, a = .litA j i b ∧
        ∃ x, Present n m inc x ∧ Adj t a x ∧ Side n m .lf a x) →
      ∃ i b, i < n ∧ inc j i b ∧ Adj t (.runB j i b) (.runC j i b) := by
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ih =>
      intro a ha hM hcase
      have hrow : row n m a = (j, 2, 0) := by
        rcases hcase with rfl | ⟨i, b, rfl, -⟩ <;> rfl
      have right : ∀ {x}, Present n m inc x → Adj t a x → Side n m .rt a x →
          ∃ i b, i < n ∧ inc j i b ∧ Adj t (.runB j i b) (.runC j i b) := by
        intro x hx ax sx
        have hlt := sx.2
        rcases litA_row hx hj (sx.1.trans hrow) with rfl | ⟨i', b', rfl⟩
        · rcases hcase with rfl | ⟨i, b, rfl, -⟩
          · exact (sx.irrefl).elim
          · cases b <;> simp [col, KeyLt] at hlt
        · refine ih _ ?_ (.litA j i' b') hx rfl (.inr ⟨i', b', rfl, a, ha, ax.symm, sx.symm⟩)
          have := hx.2.1
          rw [hM]
          rcases hcase with rfl | ⟨i, b, rfl, -⟩
          · cases b' <;> simp only [col, Bool.cond_true, Bool.cond_false] <;> omega
          · have := ha.2.1
            cases b <;> cases b' <;>
              simp only [col, KeyLt, Bool.cond_true, Bool.cond_false] at hlt ⊢ <;> omega
      rcases hcase with rfl | ⟨i, b, rfl, x, hx, ax, sx⟩
      · refine H.resolve hm ha (by simp) (by simp) .up fun x e hx ax sx => ?_
        cases e
        · exact .inl rfl
        · rcases turn_col sx.1 with rfl | rfl | rfl
          · simp only [Side, row, KeyLt] at sx; grind
          · simp [Side, row, KeyLt] at sx
          · exact (sx.irrefl).elim
        · rcases litA_row hx hj (sx.1.trans hrow) with rfl | ⟨i', b', rfl⟩
          · exact (sx.irrefl).elim
          · cases b' <;> simp [Side, col, KeyLt] at sx
        · exact .inr (right hx ax sx)
      · obtain ⟨-, hi, hv⟩ := id ha
        obtain ⟨-, -, h | ⟨-, C⟩⟩ := H.run_ends hm hj hi (b := b)
        · exact ⟨i, b, hi, hv, h⟩
        refine H.resolve hm ha (by simp) (by simp) .lf fun x' e hx' ax' sx' => ?_
        cases e
        case lf => exact .inl rfl
        case rt => exact .inr (right hx' ax' sx')
        all_goals exact .inr ⟨i, b, hi, hv, C.turn H hx ax sx (by simp [Dir.opp]) hx' ax' sx'
          (by simp [Dir.opp])⟩
  exact go _ (.turnC j) hj.le rfl (.inl rfl)

/-- **A solution gives a satisfying assignment.** The assignment makes a variable true when its
positive run is not early. -/
private theorem exists_assignment :
    ∃ σ : ℕ → Bool, ∀ j < m, ∃ i b, inc j i b ∧ σ i = b := by
  classical
  refine ⟨fun k => !decide (Early n m inc t (.runA 0 k true)), fun j hj => ?_⟩
  obtain ⟨i, b, hi, hv, hA⟩ := H.used_clause hm hj
  refine ⟨i, b, hv, ?_⟩
  have h1 : ¬ Early n m inc t (.runA 0 i b) := by
    rw [(H.early_run hm hi j hj).1]
    intro h
    have h2 := h (.litB j i b) ⟨hj, hi, hv⟩ hA
    have h3 := H.jump (d := .dn) (show Present n m inc (.runB j i b) from ⟨hj, hi⟩)
      (show Present n m inc (.runC j i b) from ⟨hj, hi⟩)
      (show Present n m inc (.litB j i b) from ⟨hj, hi, hv⟩) hA
      (by simp [Side, col, row, KeyLt]) (by simp [Side, col, row, KeyLt])
    omega
  have h2 := H.early_var hm hi
  cases b
  · simp [h2.resolve_right h1]
  · simp [h1]

end Solution

/-! ### The route of a satisfying assignment -/

/-- The part of the route in which the run of the literal `(i, b)` is collected: the first part for
the false literals and the third part for the true ones. -/
private def phase (σ : ℕ → Bool) (i : ℕ) (b : Bool) : ℕ := if σ i = b then 3 else 1

/-- The pickup time of a stone, as a key compared lexicographically, for the assignment `σ` and the
true literal `(ci j, σ (ci j))` chosen in each clause `j`. -/
private def time (σ : ℕ → Bool) (ci : ℕ → ℕ) : Stone → ℕ × ℕ × ℕ × ℕ
  | .runA j i b => (phase σ i b, i, j + 1, 1)
  | .runB j i b => (phase σ i b, i, j + 1, 2)
  | .litA j i b => if i = ci j ∧ σ i = b then (2, j, 1, 3) else (phase σ i b, i, j + 1, 3)
  | .litB j i b => if i = ci j ∧ σ i = b then (2, j, 1, 4) else (phase σ i b, i, j + 1, 4)
  | .litC j i b => if i = ci j ∧ σ i = b then (2, j, 1, 5) else (phase σ i b, i, j + 1, 5)
  | .runC j i b => (phase σ i b, i, j + 1, 6)
  | .runD j i b => (phase σ i b, i, j + 1, 7)
  | .linkA k c => (cond c 3 1, k, 0, 2)
  | .linkB k c => (cond c 3 1, k, 0, 1)
  | .linkC k c => (cond c 3 1, k, 0, 0)
  | .turnA j => (2, j, 0, 0)
  | .turnB j => (2, j, 0, 1)
  | .turnC j => (2, j, 0, 2)

/-- The strict lexicographic order on pickup times. -/
private def TimeLt (a b : ℕ × ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ (a.2.2.1 < b.2.2.1 ∨
    a.2.2.1 = b.2.2.1 ∧ a.2.2.2 < b.2.2.2))

section

variable (n m : ℕ) (inc : ℕ → ℕ → Bool → Prop) (σ : ℕ → Bool) (ci : ℕ → ℕ)

/-- The moves of the route, each from a stone to the next one, with its direction. -/
private inductive Move : Stone → Stone → Dir → Prop
  | linkC {k : ℕ} {c : Bool} : k ≤ n → Move (.linkC k c) (.linkB k c) .up
  | linkB {k : ℕ} {c : Bool} : k ≤ n → Move (.linkB k c) (.linkA k c) .up
  | start {k : ℕ} {c b : Bool} : k < n → (σ k = b ↔ c = true) →
      Move (.linkA k c) (.runA 0 k b) (if c = true ∨ b = true then .lf else .rt)
  | enter : Move (.linkA n false) (.turnA 0) .lf
  | runA {j i : ℕ} {b : Bool} : j < m → i < n → Move (.runA j i b) (.runB j i b) .dn
  | cross {j i : ℕ} {b : Bool} : j < m → i < n → inc j i b → ¬ (i = ci j ∧ σ i = b) →
      Move (.runB j i b) (.litA j i b) .dn
  | skip {j i : ℕ} {b : Bool} : j < m → i < n → (inc j i b → i = ci j ∧ σ i = b) →
      Move (.runB j i b) (.runC j i b) .dn
  | litA {j i : ℕ} {b : Bool} : j < m → i < n → inc j i b → Move (.litA j i b) (.litB j i b) .dn
  | litB {j i : ℕ} {b : Bool} : j < m → i < n → inc j i b → Move (.litB j i b) (.litC j i b) .dn
  | litC {j i : ℕ} {b : Bool} : j < m → i < n → inc j i b → ¬ (i = ci j ∧ σ i = b) →
      Move (.litC j i b) (.runC j i b) .dn
  | leave {j : ℕ} {b : Bool} : j < m → ci j < n → inc j (ci j) b → σ (ci j) = b →
      Move (.litC j (ci j) b) (.turnA (j + 1)) .lf
  | runC {j i : ℕ} {b : Bool} : j < m → i < n → Move (.runC j i b) (.runD j i b) .dn
  | next {j i : ℕ} {b : Bool} : j + 1 < m → i < n → Move (.runD j i b) (.runA (j + 1) i b) .rt
  | finish {j i : ℕ} {b c : Bool} : j + 1 = m → i < n → (σ i = b ↔ c = true) →
      Move (.runD j i b) (.linkC (i + 1) c) (if c = true ∨ b = true then .rt else .lf)
  | turnA {j : ℕ} : j ≤ m → Move (.turnA j) (.turnB j) .dn
  | turnB {j : ℕ} : j ≤ m → Move (.turnB j) (.turnC j) .dn
  | clause {j : ℕ} {b : Bool} : j < m → ci j < n → inc j (ci j) b → σ (ci j) = b →
      Move (.turnC j) (.litA j (ci j) b) .rt
  | exit : Move (.turnC m) (.linkC 0 true) .rt

end

variable {σ : ℕ → Bool} {ci : ℕ → ℕ}

namespace Move

private theorem mem (hm : 0 < m) (h : Move n m inc σ ci a b d) :
    Present n m inc a ∧ Present n m inc b := by
  cases h <;> simp_all [Present] <;> omega

/-- Every stone but the last one has a next stone. -/
private theorem exists_move (hc : ∀ j < m, ci j < n ∧ inc j (ci j) (σ (ci j)))
    (ha : Present n m inc a) (hT : a ≠ .linkA n true) : ∃ b d, Move n m inc σ ci a b d := by
  classical
  rcases a with ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ |
    ⟨k, c⟩ | ⟨k, c⟩ | ⟨k, c⟩ | j | j | j
  · exact ⟨_, _, .runA ha.1 ha.2⟩
  · by_cases h : inc j i b → i = ci j ∧ σ i = b
    · exact ⟨_, _, .skip ha.1 ha.2 h⟩
    · rw [Classical.not_imp] at h
      exact ⟨_, _, .cross ha.1 ha.2 h.1 h.2⟩
  · exact ⟨_, _, .litA ha.1 ha.2.1 ha.2.2⟩
  · exact ⟨_, _, .litB ha.1 ha.2.1 ha.2.2⟩
  · by_cases h : i = ci j ∧ σ i = b
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, .leave ha.1 ha.2.1 ha.2.2 rfl⟩
    · exact ⟨_, _, .litC ha.1 ha.2.1 ha.2.2 h⟩
  · exact ⟨_, _, .runC ha.1 ha.2⟩
  · rcases (Nat.succ_le_of_lt ha.1).lt_or_eq with hj | hj
    · exact ⟨_, _, .next hj ha.2⟩
    · exact ⟨_, _, .finish (c := σ i == b) hj ha.2 (by simp)⟩
  · rcases (show k ≤ n from ha).lt_or_eq with hk | rfl
    · exact ⟨_, _, .start (b := σ k == c) hk (by cases c <;> simp)⟩
    · cases c
      · exact ⟨_, _, .enter⟩
      · exact (hT rfl).elim
  · exact ⟨_, _, .linkB ha⟩
  · exact ⟨_, _, .linkC ha⟩
  · exact ⟨_, _, .turnA ha⟩
  · exact ⟨_, _, .turnB ha⟩
  · rcases (show j ≤ m from ha).lt_or_eq with hj | rfl
    · exact ⟨_, _, .clause hj (hc j hj).1 (hc j hj).2 rfl⟩
    · exact ⟨_, _, .exit⟩

private theorem time_lt (h : Move n m inc σ ci a b d) : TimeLt (time σ ci a) (time σ ci b) := by
  cases h <;> simp only [time, TimeLt, phase] <;> grind

private theorem side (hm : 0 < m) (h : Move n m inc σ ci a b d) : Side n m d a b := by
  cases h <;> (try split_ifs) <;> simp_all [Side, col, row, KeyLt, endRow] <;> grind

/-- The route never reverses its direction. -/
private theorem no_reverse (h : Move n m inc σ ci a b d) (h' : Move n m inc σ ci b c e) :
    e ≠ d.opp := by
  cases h <;> cases h' <;> (try split_ifs) <;> simp_all [Dir.opp]

end Move

/-- Bounds on the four parts of a pickup time. -/
private theorem time_bounds (hc : Present n m inc c) :
    (time σ ci c).2.2.2 ≤ 7 ∧ ((time σ ci c).2.2.1 = 0 → (time σ ci c).2.2.2 ≤ 2) ∧
    (1 ≤ (time σ ci c).2.2.1 → 1 ≤ (time σ ci c).2.2.2) ∧
    ((time σ ci c).1 = 2 → (time σ ci c).2.2.1 ≤ 1 ∧ (time σ ci c).2.1 ≤ m ∧
      ((time σ ci c).2.2.1 = 1 →
        3 ≤ (time σ ci c).2.2.2 ∧ (time σ ci c).2.2.2 ≤ 5 ∧ (time σ ci c).2.1 < m)) ∧
    ((time σ ci c).1 ≠ 2 → (time σ ci c).2.1 ≤ n ∧ (time σ ci c).2.2.1 ≤ m ∧
      (1 ≤ (time σ ci c).2.2.1 → (time σ ci c).2.1 < n)) ∧
    ∀ j i b, (time σ ci c).1 = phase σ i b → (time σ ci c).2.1 = i →
      (time σ ci c).2.2.1 = j + 1 → 3 ≤ (time σ ci c).2.2.2 → (time σ ci c).2.2.2 ≤ 5 →
      inc j i b ∧ ¬ (i = ci j ∧ σ i = b) := by
  have h2 : ∀ i b, phase σ i b ≠ 2 := fun i b => by unfold phase; split_ifs <;> omega
  have hp : ∀ i b b', phase σ i b' = phase σ i b → b' = b := fun i b b' => by
    unfold phase; cases b <;> cases b' <;> cases σ i <;> simp
  rcases c with ⟨j', i', b'⟩ | ⟨j', i', b'⟩ | ⟨j', i', b'⟩ | ⟨j', i', b'⟩ | ⟨j', i', b'⟩ |
    ⟨j', i', b'⟩ | ⟨j', i', b'⟩ | ⟨k', _ | _⟩ | ⟨k', _ | _⟩ | ⟨k', _ | _⟩ | j' | j' | j'
  case litA | litB | litC =>
    by_cases hs : i' = ci j' ∧ σ i' = b'
    · simp only [time, Present, ite_eq_left hs] at hc ⊢; grind
    · simp only [time, Present, ite_eq_right hs] at hc ⊢; grind
  all_goals simp only [time, Present] at hc ⊢; grind

private theorem time_inj (h : time σ ci a = time σ ci b) : a = b := by
  rcases a with ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ |
    ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨k, _ | _⟩ | ⟨k, _ | _⟩ | ⟨k, _ | _⟩ | j | j | j <;>
  rcases b with ⟨j', i', b'⟩ | ⟨j', i', b'⟩ | ⟨j', i', b'⟩ | ⟨j', i', b'⟩ | ⟨j', i', b'⟩ |
    ⟨j', i', b'⟩ | ⟨j', i', b'⟩ | ⟨k', _ | _⟩ | ⟨k', _ | _⟩ | ⟨k', _ | _⟩ | j' | j' | j' <;>
  simp only [time] at h <;> grind [phase]

/-- No stone is picked up later than the stone `linkA n true`. -/
private theorem time_last (hc : Present n m inc c) :
    ¬ TimeLt (time σ ci (.linkA n true)) (time σ ci c) := by
  have h : ∀ i b, phase σ i b ≤ 3 := fun i b => by unfold phase; split_ifs <;> omega
  rcases c with ⟨j', i', b'⟩ | ⟨j', i', b'⟩ | ⟨j', i', b'⟩ | ⟨j', i', b'⟩ | ⟨j', i', b'⟩ |
    ⟨j', i', b'⟩ | ⟨j', i', b'⟩ | ⟨k', _ | _⟩ | ⟨k', _ | _⟩ | ⟨k', _ | _⟩ | j' | j' | j' <;>
    simp only [time, Present, TimeLt] at hc ⊢ <;> grind

namespace Move

/-- No stone is picked up between the two ends of a move. -/
private theorem next_time (h : Move n m inc σ ci a b d) (hc : Present n m inc c) :
    ¬ TimeLt (time σ ci a) (time σ ci c) ∨ ¬ TimeLt (time σ ci c) (time σ ci b) := by
  have hb := time_bounds (σ := σ) (ci := ci) hc
  generalize time σ ci c = t at hb ⊢
  obtain ⟨p, x, s, r⟩ := t
  cases h <;> simp only [time, TimeLt] at hb ⊢ <;> grind [phase]

/-- Every stone strictly between the two ends of a move was picked up before the move, if in each
clause row the chosen literal is the first true one. -/
private theorem between (hm : 0 < m)
    (hmin : ∀ j < m, ∀ i b, i < n → inc j i b → σ i = b →
      ¬ KeyLt (cond b 1 3, j, i) (cond (σ (ci j)) 1 3, j, ci j))
    (h : Move n m inc σ ci a b d) (hc : Present n m inc c) (h₁ : Side n m d a c)
    (h₂ : Side n m d c b) : TimeLt (time σ ci c) (time σ ci a) := by
  cases h
  case linkC | linkB =>
    rcases link_col h₁.1 with rfl | rfl | rfl <;> simp [Side, row, KeyLt, hm.ne'] at h₁ h₂
  case turnA | turnB =>
    rcases turn_col h₁.1 with rfl | rfl | rfl <;> simp only [Side, row, KeyLt] at h₁ h₂ <;>
      grind
  case start k c' b' hk hb =>
    have hr : row n m (.linkA k c') = (0, 0, 2 * k) := by simp [row, hk.ne]
    have hc : c = .runA 0 k true ∨ c = .linkA k false ∨ c = .runA 0 k false ∨ c = .linkA k true :=
      start_row hc hm hk (by split_ifs at h₁ <;> exact h₁.1.trans hr)
    rcases hc with rfl | rfl | rfl | rfl <;> cases c' <;> cases b' <;>
      simp [Side, col, KeyLt, time, TimeLt, phase] at hb h₁ h₂ ⊢
    simp [hb]
  case enter =>
    rcases enter_row hc hm (h₁.1.trans (by simp [row])) with rfl | rfl
    · exact (h₁.irrefl).elim
    · exact (h₂.irrefl).elim
  case skip j i b hj hi hv =>
    rcases run_col h₁.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inl | inr.inr.inr.inl | inr.inr.inr.inr.inl =>
      obtain ⟨h, h'⟩ := hv hc.2.2
      simp [time, TimeLt, phase, ← h, h']
    all_goals first | simp [Side, row, KeyLt] at h₁; done | simp [Side, row, KeyLt] at h₂
  case leave j b hj hi hv hb =>
    rcases litC_row hc h₁.1 with rfl | ⟨i', b', rfl⟩
    · exact (h₂.irrefl).elim
    · have h1 : ¬ σ i' = b' := fun e => hmin j hj i' b' hc.2.1 hc.2.2 e (hb ▸ h₁.2)
      simp [time, TimeLt, phase, h1, hb]
  case next j i b hj hi =>
    rcases next_row (b := b) hc hj hi (h₁.1.trans (by simp [row, endRow, hj.ne])) with rfl | rfl
    · exact (h₁.irrefl).elim
    · exact (h₂.irrefl).elim
  case finish j i b' c' hj hi hb =>
    have hr : row n m (.runD j i b') = (m, 0, 2 * i + 2) := by simp [row, endRow, hj, hm.ne']
    have hc := end_row hc hm (k := i) (by split_ifs at h₁ <;> exact h₁.1.trans hr)
    obtain rfl : j = m - 1 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> cases c' <;> cases b' <;>
      simp [Side, col, KeyLt, time, TimeLt, phase] at hb h₁ h₂ ⊢ <;> simp [hb]
  case clause j b hj hi hv hb =>
    rcases litA_row hc hj h₁.1 with rfl | ⟨i', b', rfl⟩
    · exact (h₁.irrefl).elim
    · have h1 : ¬ σ i' = b' := fun e => hmin j hj i' b' hc.2.1 hc.2.2 e (hb ▸ h₂.2)
      simp [time, TimeLt, phase, h1]
  case exit =>
    rcases exit_row hc h₁.1 with rfl | rfl
    · exact (h₁.irrefl).elim
    · exact (h₂.irrefl).elim
  all_goals
    rcases run_col h₁.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | simp [Side, row, KeyLt] at h₁; done | simp [Side, row, KeyLt] at h₂

end Move

/-! ### The board -/

/-- The number with the three given digits in base `D`. -/
private def digits (D : ℕ) (a : ℕ × ℕ × ℕ) : ℕ := (a.1 * D + a.2.1) * D + a.2.2

private theorem digits_lt {D : ℕ} {a b : ℕ × ℕ × ℕ} (ha : a.2.1 < D ∧ a.2.2 < D)
    (h : KeyLt a b) : digits D a < digits D b := by
  have key : ∀ {x y u v : ℕ}, u < D → x < y → x * D + u < y * D + v := by
    intro x y u v hu h
    have := Nat.mul_le_mul_right D (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨a₁, a₂, a₃⟩ := a
  obtain ⟨b₁, b₂, b₃⟩ := b
  simp only [KeyLt, digits] at *
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · exact key ha.2 (key ha.1 h)
  · exact key ha.2 (by omega)
  · omega

private theorem digits_lt_iff {D : ℕ} {a b : ℕ × ℕ × ℕ} (ha : a.2.1 < D ∧ a.2.2 < D)
    (hb : b.2.1 < D ∧ b.2.2 < D) : digits D a < digits D b ↔ KeyLt a b := by
  refine ⟨fun h => ?_, digits_lt ha⟩
  have h1 : a = b ∨ KeyLt a b ∨ KeyLt b a := by
    obtain ⟨a₁, a₂, a₃⟩ := a
    obtain ⟨b₁, b₂, b₃⟩ := b
    simp only [KeyLt, Prod.mk.injEq]
    omega
  rcases h1 with rfl | h1 | h1
  · exact (lt_irrefl _ h).elim
  · exact h1
  · exact (lt_asymm h (digits_lt hb h1)).elim

private theorem digits_inj {D : ℕ} {a b : ℕ × ℕ × ℕ} (ha : a.2.1 < D ∧ a.2.2 < D)
    (hb : b.2.1 < D ∧ b.2.2 < D) : digits D a = digits D b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h1 := mt (digits_lt_iff ha hb).2 h.not_lt
  have h2 := mt (digits_lt_iff hb ha).2 h.not_gt
  obtain ⟨a₁, a₂, a₃⟩ := a
  obtain ⟨b₁, b₂, b₃⟩ := b
  simp only [KeyLt, Prod.mk.injEq] at h1 h2 ⊢
  omega

/-- A strict bound on the last two parts of the keys of all columns and rows. -/
private def width (n m : ℕ) : ℕ := 4 * n + m + 6

/-- The encoded coordinates of a stone. -/
private def code (n m : ℕ) (a : Stone) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((digits (width n m) (col a), 0), (digits (width n m) (row n m a), 0))

/-- The point of a stone. -/
private def place (n m : ℕ) (a : Stone) : ℤ × ℤ := GeometricTravelingSalesman.point (code n m a)

/-- The point `q` lies on a common grid line with `p`, in direction `d` from `p`. -/
private def Dir.On : Dir → ℤ × ℤ → ℤ × ℤ → Prop
  | .up, p, q => q.1 = p.1 ∧ q.2 < p.2
  | .dn, p, q => q.1 = p.1 ∧ p.2 < q.2
  | .lf, p, q => q.2 = p.2 ∧ q.1 < p.1
  | .rt, p, q => q.2 = p.2 ∧ p.1 < q.1

/-- The unit vector of a direction. -/
private def Dir.vec : Dir → ℤ × ℤ
  | .up => (0, -1)
  | .dn => (0, 1)
  | .lf => (-1, 0)
  | .rt => (1, 0)

private theorem Dir.vec_opp (d : Dir) : d.opp.vec = -d.vec := by cases d <;> rfl

private theorem Dir.vec_inj (h : d.vec = e.vec) : d = e := by
  cases d <;> cases e <;> simp [Dir.vec] at h ⊢

section

variable {p q r : ℤ × ℤ}

private theorem exists_on (hpq : p ≠ q) (h : p.1 = q.1 ∨ p.2 = q.2) : ∃ d : Dir, d.On p q := by
  rcases h with h | h
  · rcases lt_trichotomy p.2 q.2 with h' | h' | h'
    · exact ⟨.dn, h.symm, h'⟩
    · exact (hpq (Prod.ext h h')).elim
    · exact ⟨.up, h.symm, h'⟩
  · rcases lt_trichotomy p.1 q.1 with h' | h' | h'
    · exact ⟨.rt, h.symm, h'⟩
    · exact (hpq (Prod.ext h' h)).elim
    · exact ⟨.lf, h.symm, h'⟩

private theorem Dir.On.line (h : d.On p q) : p.1 = q.1 ∨ p.2 = q.2 := by
  cases d
  · exact .inl h.1.symm
  · exact .inl h.1.symm
  · exact .inr h.1.symm
  · exact .inr h.1.symm

private theorem strictlyBetween_iff :
    StrictlyBetween p q r ↔ ∃ d : Dir, d.On p r ∧ d.On r q := by
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · rcases le_total p.2 q.2 with h | h
      · exact ⟨.dn, ⟨h2, by omega⟩, by omega, by omega⟩
      · exact ⟨.up, ⟨h2, by omega⟩, by omega, by omega⟩
    · rcases le_total p.1 q.1 with h | h
      · exact ⟨.rt, ⟨h2, by omega⟩, by omega, by omega⟩
      · exact ⟨.lf, ⟨h2, by omega⟩, by omega, by omega⟩
  · rintro ⟨d, h, h'⟩
    cases d <;> simp only [Dir.On, StrictlyBetween] at * <;> omega

private theorem Dir.On.direction_eq (h : d.On p q) : direction p q = d.vec := by
  cases d <;> simp only [direction, h.1, sub_self, Int.sign_zero, Dir.vec, Prod.mk.injEq, true_and,
    and_true]
  · exact Int.sign_eq_neg_one_of_neg (sub_neg.2 h.2)
  · exact Int.sign_eq_one_of_pos (sub_pos.2 h.2)
  · exact Int.sign_eq_neg_one_of_neg (sub_neg.2 h.2)
  · exact Int.sign_eq_one_of_pos (sub_pos.2 h.2)

end

private theorem bounds (hm : 0 < m) (ha : Present n m inc a) :
    ((col a).2.1 < width n m ∧ (col a).2.2 < width n m) ∧
      (row n m a).2.1 < width n m ∧ (row n m a).2.2 < width n m := by
  unfold width
  rcases a with ⟨j, i, _ | _⟩ | ⟨j, i, _ | _⟩ | ⟨j, i, _ | _⟩ | ⟨j, i, _ | _⟩ | ⟨j, i, _ | _⟩ |
    ⟨j, i, _ | _⟩ | ⟨j, i, _ | _⟩ | ⟨k, _ | _⟩ | ⟨k, _ | _⟩ | ⟨k, _ | _⟩ | j | j | j <;>
    simp only [col, row, Present, endRow, Bool.cond_true, Bool.cond_false] at * <;>
    (try split_ifs) <;> simp <;> omega

private theorem place_eq (a : Stone) : place n m a =
    ((digits (width n m) (col a) : ℤ), (digits (width n m) (row n m a) : ℤ)) := by
  simp [place, code, GeometricTravelingSalesman.point, GeometricTravelingSalesman.toInt]

private theorem side_iff (hm : 0 < m) (ha : Present n m inc a) (hb : Present n m inc b) :
    Side n m d a b ↔ d.On (place n m a) (place n m b) := by
  have h1 := bounds hm ha
  have h2 := bounds hm hb
  cases d <;> simp only [Side, Dir.On, place_eq, Int.ofNat_inj, Int.ofNat_lt, digits_inj h2.1 h1.1,
    digits_inj h2.2 h1.2, digits_lt_iff h1.1 h2.1, digits_lt_iff h2.1 h1.1, digits_lt_iff h1.2 h2.2,
    digits_lt_iff h2.2 h1.2]

private theorem place_inj (hm : 0 < m) (ha : Present n m inc a) (hb : Present n m inc b)
    (h : place n m a = place n m b) : a = b := by
  have h1 := bounds hm ha
  have h2 := bounds hm hb
  simp only [place_eq, Prod.mk.injEq, Int.ofNat_inj, digits_inj h1.1 h2.1,
    digits_inj h1.2 h2.2] at h
  obtain ⟨hc, hr⟩ := h
  rcases b with ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ |
    ⟨k, c⟩ | ⟨k, c⟩ | ⟨k, c⟩ | j | j | j
  case linkA | linkB | linkC =>
    rcases link_col hc with rfl | rfl | rfl <;> first | rfl | (simp only [row] at hr; grind)
  case turnA | turnB | turnC =>
    rcases turn_col hc with rfl | rfl | rfl <;> first | rfl | (simp only [row] at hr; grind)
  all_goals
    rcases run_col hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | simp [row] at hr

/-! ### Orders of the stones and pickup times -/

variable {l : List Stone}

private theorem stones_code : stones (l.map (code n m)) = l.map (place n m) := by
  simp [stones, place]

private theorem nodup_place (hm : 0 < m) (hl : ∀ a ∈ l, Present n m inc a) (hnd : l.Nodup) :
    (l.map (place n m)).Nodup :=
  hnd.map_on fun a ha b hb h => place_inj hm (hl a ha) (hl b hb) h

/-- If the encoded puzzle is solvable, then the pickup times of its stones form a `Solution`. -/
private theorem solution_of_feasible (hm : 0 < m) (hl : ∀ a, a ∈ l ↔ Present n m inc a)
    (hnd : l.Nodup) (h : HiroimonoFeasible (l.map (code n m))) :
    ∃ t N, Solution n m inc t N := by
  obtain ⟨order, hp, hk⟩ := h
  rw [stones_code] at hp hk
  have hno : order.Nodup := hp.nodup_iff.2 (nodup_place hm (fun a => (hl a).1) hnd)
  have hmem : ∀ {a}, Present n m inc a → place n m a ∈ order := fun {a} ha =>
    hp.mem_iff.2 (List.mem_map_of_mem ((hl a).2 ha))
  have hlt : ∀ {a}, Present n m inc a → order.idxOf (place n m a) < order.length := fun ha =>
    List.idxOf_lt_length_iff.2 (hmem ha)
  have hget : ∀ {a k} (_ : Present n m inc a) (hk' : k < order.length),
      order.idxOf (place n m a) = k → order[k] = place n m a := by
    rintro a k ha hk' rfl
    exact List.getElem_idxOf hk'
  refine ⟨fun a => order.idxOf (place n m a), order.length, ⟨?_, hlt, ?_, ?_, ?_, ?_⟩⟩
  · intro a b ha hb h
    exact place_inj hm ha hb ((List.idxOf_inj (hmem ha)).1 h)
  · intro k hk'
    obtain ⟨a, ha, he⟩ := List.mem_map.1 (hp.mem_iff.1 (List.getElem_mem hk'))
    exact ⟨a, (hl a).1 ha, by simp only [he]; exact hno.idxOf_getElem k hk'⟩
  · intro a b ha hb h
    have hlen : order.idxOf (place n m a) + 1 < order.length := h ▸ hlt hb
    have h1 := (hk _ hlen).1
    rw [hget ha _ rfl, hget hb hlen h] at h1
    obtain ⟨d, hd⟩ := exists_on (fun e => by rw [e] at h; omega) h1
    exact ⟨d, (side_iff hm ha hb).2 hd⟩
  · intro a b c d ha hb hc h h1 h2
    have hlen : order.idxOf (place n m a) + 1 < order.length := h ▸ hlt hb
    have h3 := (hk _ hlen).2.1 (place n m c) (List.mem_map_of_mem ((hl c).2 hc)) (by
      rw [hget ha _ rfl, hget hb hlen h]
      exact strictlyBetween_iff.2 ⟨d, (side_iff hm ha hc).1 h1, (side_iff hm hc hb).1 h2⟩)
    obtain ⟨i, hi, he⟩ := List.mem_take_iff_getElem.1 h3
    have h4 : order.idxOf (place n m c) = i := by rw [← he]; exact hno.idxOf_getElem i _
    omega
  · intro a b c d ha hb hc h h' h1 h2
    have hlen : order.idxOf (place n m b) + 1 < order.length := h' ▸ hlt hc
    have h3 := (hk _ hlen).2.2 (by omega)
    have ea : order[order.idxOf (place n m b) - 1] = place n m a := hget ha _ (by omega)
    rw [ea, hget hb _ rfl, hget hc hlen h', ((side_iff hm ha hb).1 h1.symm).direction_eq,
      ((side_iff hm hb hc).1 h2).direction_eq, Dir.vec_opp] at h3
    exact h3 rfl

private theorem exists_sorted {α κ : Type*} [LinearOrder κ] (l : List α) (key : α → κ)
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, key a = key b → a = b) :
    ∃ l' : List α, l'.Perm l ∧ l'.Pairwise fun a b => key a < key b := by
  have hp := List.mergeSort_perm l fun a b => decide (key a ≤ key b)
  refine ⟨_, hp, ((List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
    (fun a b c h h' => ?_) (fun a b => ?_) l).and (hp.nodup_iff.2 hnd)).imp_of_mem
    fun {a b} ha hb h => ?_⟩
  · simp only [decide_eq_true_eq] at *
    exact h.trans h'
  · simpa using le_total _ _
  · exact lt_of_le_of_ne (by simpa using h.1)
      fun e => h.2 (hinj a (hp.mem_iff.1 ha) b (hp.mem_iff.1 hb) e)

/-- The pickup time as an element of a linear order. -/
private def timeKey (σ : ℕ → Bool) (ci : ℕ → ℕ) (a : Stone) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex ((time σ ci a).1, toLex ((time σ ci a).2.1,
    toLex ((time σ ci a).2.2.1, (time σ ci a).2.2.2)))

private theorem timeKey_lt :
    timeKey σ ci a < timeKey σ ci b ↔ TimeLt (time σ ci a) (time σ ci b) := by
  simp [timeKey, TimeLt, Prod.Lex.lt_iff]

/-- If each clause `j` contains the true literal `(ci j, σ (ci j))`, and its column is the leftmost
one of a true literal of the clause, then the stones, sorted by `time`, solve the encoded puzzle. -/
private theorem feasible_of_route (hm : 0 < m) (hl : ∀ a, a ∈ l ↔ Present n m inc a)
    (hnd : l.Nodup) (hc : ∀ j < m, ci j < n ∧ inc j (ci j) (σ (ci j)))
    (hmin : ∀ j < m, ∀ i b, i < n → inc j i b → σ i = b →
      ¬ KeyLt (cond b 1 3, j, i) (cond (σ (ci j)) 1 3, j, ci j)) :
    HiroimonoFeasible (l.map (code n m)) := by
  obtain ⟨o, hp, hs⟩ := exists_sorted l (timeKey σ ci) hnd fun a _ b _ h =>
    time_inj (σ := σ) (ci := ci) (by simpa [timeKey, Prod.ext_iff] using h)
  have hin : ∀ {a}, a ∈ o ↔ Present n m inc a := fun {a} => hp.mem_iff.trans (hl a)
  have hlt : ∀ {i j : ℕ} (hi : i < o.length) (hj : j < o.length),
      i < j → timeKey σ ci o[i] < timeKey σ ci o[j] := fun hi hj h =>
    List.pairwise_iff_getElem.1 hs _ _ hi hj h
  -- consecutive stones of the sorted list are joined by a move
  have hmove : ∀ k (hk : k + 1 < o.length), ∃ d, Move n m inc σ ci o[k] o[k + 1] d := by
    intro k hk
    have ha : Present n m inc o[k] := hin.1 (List.getElem_mem _)
    have hb : Present n m inc o[k + 1] := hin.1 (List.getElem_mem _)
    have hab := hlt (by omega) hk (Nat.lt_succ_self k)
    obtain ⟨b, d, h⟩ := Move.exists_move hc ha fun e => time_last hb (e ▸ timeKey_lt.1 hab)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (hin.2 (h.mem hm).2)
    have h1 := timeKey_lt.2 h.time_lt
    have h2 : ¬ i < k + 1 := fun h' => by
      rcases (Nat.lt_succ_iff.1 h').lt_or_eq with h'' | rfl
      · exact lt_asymm h1 (hlt hi (by omega) h'')
      · exact lt_irrefl _ h1
    have h3 : ¬ k + 1 < i := fun h' => (h.next_time hb).elim (fun h4 => h4 (timeKey_lt.1 hab))
      fun h4 => h4 (timeKey_lt.1 (hlt hk hi h'))
    obtain rfl : i = k + 1 := by omega
    exact ⟨d, h⟩
  refine ⟨o.map (place n m), by rw [stones_code]; exact hp.map _, fun k hk => ?_⟩
  simp only [List.length_map] at hk
  obtain ⟨d, h⟩ := hmove k hk
  obtain ⟨ha, hb⟩ := h.mem hm
  have hd := (side_iff hm ha hb).1 (h.side hm)
  simp only [List.getElem_map]
  refine ⟨hd.line, ?_, ?_⟩
  · rw [stones_code]
    intro c hc' hbt
    obtain ⟨c, hcl, rfl⟩ := List.mem_map.1 hc'
    have hcP := (hl c).1 hcl
    obtain ⟨e, h1, h2⟩ := strictlyBetween_iff.1 hbt
    have h1 := (side_iff hm ha hcP).2 h1
    have h2 := (side_iff hm hcP hb).2 h2
    obtain rfl := (h1.trans h2).unique (h.side hm)
    have h3 := timeKey_lt.2 (h.between hm hmin hcP h1 h2)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (hin.2 hcP)
    have hik : i < k := by
      by_contra h4
      rcases (not_lt.1 h4).lt_or_eq with h5 | rfl
      · exact lt_asymm h3 (hlt (by omega) hi h5)
      · exact lt_irrefl _ h3
    rw [← List.map_take]
    exact List.mem_map_of_mem (List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩)
  · intro hk0
    obtain ⟨e, h'⟩ := hmove (k - 1) (by omega)
    have hk1 : k - 1 + 1 = k := by omega
    simp only [hk1] at h'
    rw [((side_iff hm (h'.mem hm).1 ha).1 (h'.side hm)).direction_eq, hd.direction_eq]
    exact fun h5 => h'.no_reverse h (Dir.vec_inj (by rw [Dir.vec_opp, h5, neg_neg]))

/-- **The puzzle encodes satisfiability.** If `l` lists the stones present for `n` variables and
`m ≥ 1` clauses, without repetition, then the encoded puzzle is solvable if and only if some
assignment makes a literal of each clause true. -/
private theorem feasible_iff (hm : 0 < m) (hl : ∀ a, a ∈ l ↔ Present n m inc a) (hnd : l.Nodup)
    (hinc : ∀ j i b, inc j i b → i < n) :
    HiroimonoFeasible (l.map (code n m)) ↔
      ∃ σ : ℕ → Bool, ∀ j < m, ∃ i b, inc j i b ∧ σ i = b := by
  constructor
  · intro h
    obtain ⟨t, N, H⟩ := solution_of_feasible hm hl hnd h
    exact H.exists_assignment hm
  · classical
    rintro ⟨σ, hσ⟩
    -- the first true literal of each clause row
    have hx : ∀ j, ∃ i, j < m → i < n ∧ inc j i (σ i) ∧ ∀ i' b, i' < n → inc j i' b → σ i' = b →
        ¬ KeyLt (cond b 1 3, j, i') (cond (σ i) 1 3, j, i) := by
      intro j
      by_cases hj : j < m
      · let S := (Finset.range n).filter fun i => inc j i (σ i)
        obtain ⟨i, b, hi, rfl⟩ := hσ j hj
        have hS : S.Nonempty := ⟨i, by simp [S, hi, hinc _ _ _ hi]⟩
        obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun i => cond (σ i) i (n + i)) hS
        simp only [S, Finset.mem_filter, Finset.mem_range] at hi hmin
        refine ⟨i, fun _ => ⟨hi.1, hi.2, ?_⟩⟩
        rintro i' b hi' hv rfl
        have := hmin i' ⟨hi', hv⟩
        cases h1 : σ i <;> cases h2 : σ i' <;> simp [h1, h2, KeyLt] at this ⊢ <;> omega
      · exact ⟨0, fun h => (hj h).elim⟩
    choose ci hci using hx
    exact feasible_of_route (σ := σ) (ci := ci) hm hl hnd
      (fun j hj => ⟨(hci j hj).1, (hci j hj).2.1⟩) fun j hj => (hci j hj).2.2

end Puzzle

/-! ### The formula of a graph -/

/-- A graph, given by its list of edges. -/
private abbrev Edges := List (ℕ × ℕ)

/-- A formula in conjunctive normal form; the literal `(i, b)` is true when variable `i` has the
value `b`. -/
private abbrev Formula := List (List (ℕ × Bool))

/-- The list of the vertex `0` (so that it is never empty) and the ends of all edges. -/
private def occurrences (es : Edges) : List ℕ := 0 :: (es.map Prod.fst ++ es.map Prod.snd)

/-- For the edge `e` and the occurrence `q = (v, o)` of the vertex `v` at position `o`, the clauses
that forbid equal colors at `o` and at the occurrences of the other end of `e`. -/
private def clash (es : Edges) (e q : ℕ × ℕ) : Formula :=
  if q.1 = e.1 then
    (occurrences es).zipIdx.flatMap fun r => if r.1 = e.2 then
      (List.range 3).map fun c => [(3 * q.2 + c, false), (3 * r.2 + c, false)] else []
  else []

/-- The formula of a graph. Variable `3 * o + c`, with `c < 3`, stands for color `c` at position `o`
of `occurrences es`. The clauses say that each position has a color and that positions of adjacent
vertices share no color. -/
private def formula (es : Edges) : Formula :=
  ((occurrences es).zipIdx.map fun q =>
      [(3 * q.2, true), (3 * q.2 + 1, true), (3 * q.2 + 2, true)]) ++
    es.flatMap fun e => (occurrences es).zipIdx.flatMap (clash es e)

private theorem mem_formula {es : Edges} {C : List (ℕ × Bool)} : C ∈ formula es ↔
    (∃ o v : ℕ, (occurrences es)[o]? = some v ∧
      C = [(3 * o, true), (3 * o + 1, true), (3 * o + 2, true)]) ∨
    ∃ e ∈ es, ∃ o o' c, (occurrences es)[o]? = some e.1 ∧ (occurrences es)[o']? = some e.2 ∧ c < 3 ∧
      C = [(3 * o + c, false), (3 * o' + c, false)] := by
  constructor
  · intro h
    simp only [formula, List.mem_append, List.mem_map, List.mem_flatMap] at h
    rcases h with ⟨⟨v, o⟩, h, rfl⟩ | ⟨e, he, ⟨v, o⟩, h, h'⟩
    · exact .inl ⟨o, v, List.mem_zipIdx_iff_getElem?.1 h, rfl⟩
    · refine .inr ⟨e, he, ?_⟩
      unfold clash at h'
      split_ifs at h' with hv
      · obtain ⟨⟨v', o'⟩, h1, h2⟩ := List.mem_flatMap.1 h'
        split_ifs at h2 with hv'
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h2
          subst hv hv'
          exact ⟨o, o', c, List.mem_zipIdx_iff_getElem?.1 h, List.mem_zipIdx_iff_getElem?.1 h1,
            List.mem_range.1 hc, rfl⟩
        · simp at h2
      · simp at h'
  · intro h
    simp only [formula, List.mem_append, List.mem_map, List.mem_flatMap]
    rcases h with ⟨o, v, h, rfl⟩ | ⟨e, he, o, o', c, h, h', hc, rfl⟩
    · exact .inl ⟨(v, o), List.mem_zipIdx_iff_getElem?.2 h, rfl⟩
    · refine .inr ⟨e, he, (e.1, o), List.mem_zipIdx_iff_getElem?.2 h, ?_⟩
      rw [clash, ite_eq_left rfl]
      refine List.mem_flatMap.2 ⟨(e.2, o'), List.mem_zipIdx_iff_getElem?.2 h', ?_⟩
      rw [ite_eq_left rfl]
      exact List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩

/-- No clause of the formula of a loop-free graph repeats a literal, and every variable is below
three times the number of positions. -/
private theorem formula_good {es : Edges} (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    ∀ C ∈ formula es, C.Nodup ∧ ∀ l ∈ C, l.1 < 3 * (occurrences es).length := by
  intro C hC
  rcases mem_formula.1 hC with ⟨o, v, h, rfl⟩ | ⟨e, he, o, o', c, h, h', hc, rfl⟩
  · have := (List.getElem?_eq_some_iff.1 h).1
    simp; omega
  · have h1 := (List.getElem?_eq_some_iff.1 h).1
    have h2 := (List.getElem?_eq_some_iff.1 h').1
    have h3 : o ≠ o' := by
      rintro rfl
      exact hne e he (Option.some_injective _ (h.symm.trans h'))
    simp; omega

private theorem mem_occurrences {es : Edges} {e : ℕ × ℕ} (he : e ∈ es) :
    (∃ o : ℕ, (occurrences es)[o]? = some e.1) ∧ ∃ o : ℕ, (occurrences es)[o]? = some e.2 := by
  constructor <;> refine List.mem_iff_getElem?.1 ?_ <;> simp only [occurrences, List.mem_cons,
    List.mem_append, List.mem_map]
  · exact .inr (.inl ⟨e, he, rfl⟩)
  · exact .inr (.inr ⟨e, he, rfl⟩)

/-- The formula of a graph is satisfiable exactly when the graph has a proper 3-coloring. -/
private theorem formula_sat {es : Edges} :
    (∃ σ : ℕ → Bool, ∀ C ∈ formula es, ∃ i b, (i, b) ∈ C ∧ σ i = b) ↔ ∃ c, ColProper c es := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    have h1 : ∀ v, ∃ c : Fin 3, (∃ o : ℕ, (occurrences es)[o]? = some v) →
        ∃ o : ℕ, (occurrences es)[o]? = some v ∧ σ (3 * o + c) = true := by
      intro v
      by_cases hv : ∃ o : ℕ, (occurrences es)[o]? = some v
      · obtain ⟨o, ho⟩ := hv
        obtain ⟨i, b, hi, hb⟩ := hσ _ (mem_formula.2 (.inl ⟨o, v, ho, rfl⟩))
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hi
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, fun _ => ⟨o, ho, hb⟩⟩
        · exact ⟨1, fun _ => ⟨o, ho, hb⟩⟩
        · exact ⟨2, fun _ => ⟨o, ho, hb⟩⟩
      · exact ⟨0, fun h => (hv h).elim⟩
    choose c hc using h1
    refine ⟨c, fun e he heq => ?_⟩
    obtain ⟨o, ho, h2⟩ := hc e.1 (mem_occurrences he).1
    obtain ⟨o', ho', h3⟩ := hc e.2 (mem_occurrences he).2
    rw [← heq] at h3
    obtain ⟨i, b, hi, hb⟩ :=
      hσ _ (mem_formula.2 (.inr ⟨e, he, o, o', c e.1, ho, ho', (c e.1).2, rfl⟩))
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h2] at hb; cases hb
    · rw [h3] at hb; cases hb
  · rintro ⟨c, hc⟩
    let σ : ℕ → Bool := fun x => decide ((c ((occurrences es).getD (x / 3) 0) : ℕ) = x % 3)
    have key : ∀ o v k, (occurrences es)[o]? = some v → k < 3 →
        σ (3 * o + k) = decide ((c v : ℕ) = k) := by
      intro o v k h hk
      have h1 : (3 * o + k) / 3 = o := by omega
      have h2 : (3 * o + k) % 3 = k := by omega
      simp only [σ, h1, h2, List.getD_eq_getElem?_getD, h, Option.getD_some]
    refine ⟨σ, fun C hC => ?_⟩
    rcases mem_formula.1 hC with ⟨o, v, h, rfl⟩ | ⟨e, he, o, o', k, h, h', hk, rfl⟩
    · have h3 : (c v : ℕ) = 0 ∨ (c v : ℕ) = 1 ∨ (c v : ℕ) = 2 := by have := (c v).2; omega
      rcases h3 with h3 | h3 | h3
      · exact ⟨3 * o, true, by simp, (key o v 0 h (by omega)).trans (by simp [h3])⟩
      · exact ⟨3 * o + 1, true, by simp, (key o v 1 h (by omega)).trans (by simp [h3])⟩
      · exact ⟨3 * o + 2, true, by simp, (key o v 2 h (by omega)).trans (by simp [h3])⟩
    · by_cases hk' : (c e.1 : ℕ) = k
      · exact ⟨3 * o' + k, false, by simp, (key _ _ _ h' hk).trans
          (decide_eq_false fun h4 => hc e he (Fin.ext (hk'.trans h4.symm)))⟩
      · exact ⟨3 * o + k, false, by simp, (key _ _ _ h hk).trans (decide_eq_false hk')⟩

/-! ### The list of stones -/

/-- The four stones of a run that are always present. -/
private def runs (j i : ℕ) (b : Bool) : List Stone :=
  [.runA j i b, .runB j i b, .runC j i b, .runD j i b]

/-- The three stones of the crossing of the literal `l` with clause `j`. -/
private def lits (j : ℕ) (l : ℕ × Bool) : List Stone :=
  [.litA j l.1 l.2, .litB j l.1 l.2, .litC j l.1 l.2]

/-- The stones of one column between two variables. -/
private def links (k : ℕ) (c : Bool) : List Stone := [.linkA k c, .linkB k c, .linkC k c]

/-- The stones of the column between two clauses. -/
private def turns (j : ℕ) : List Stone := [.turnA j, .turnB j, .turnC j]

/-- The stones of the puzzle of a formula in the variables `0, …, n - 1`. -/
private def layout (n : ℕ) (φ : Formula) : List Stone :=
  ((List.range φ.length).flatMap fun j => (List.range n).flatMap fun i =>
      runs j i true ++ runs j i false) ++
    (φ.zipIdx.flatMap fun q => q.1.flatMap (lits q.2)) ++
    ((List.range (n + 1)).flatMap fun k => links k true ++ links k false) ++
    (List.range (φ.length + 1)).flatMap turns

/-- The literal `(i, b)` occurs in clause `j`. -/
private def Lit (φ : Formula) (j i : ℕ) (b : Bool) : Prop := ∃ C, φ[j]? = some C ∧ (i, b) ∈ C

/-- The layout lists exactly the stones present. -/
private theorem mem_layout {n : ℕ} {φ : Formula} (hb : ∀ C ∈ φ, ∀ l ∈ C, l.1 < n) (a : Stone) :
    a ∈ layout n φ ↔ Present n φ.length (Lit φ) a := by
  have hL : ∀ j i b, (∃ q ∈ φ.zipIdx, ∃ l ∈ q.1, q.2 = j ∧ l.1 = i ∧ l.2 = b) ↔
      j < φ.length ∧ i < n ∧ Lit φ j i b := by
    intro j i b
    constructor
    · rintro ⟨⟨C, j⟩, hq, ⟨i, b⟩, hl, rfl, rfl, rfl⟩
      have h := List.mem_zipIdx_iff_getElem?.1 hq
      exact ⟨(List.getElem?_eq_some_iff.1 h).1, hb C (List.mem_of_getElem? h) _ hl, C, h, hl⟩
    · rintro ⟨-, -, C, h, hl⟩
      exact ⟨(C, j), List.mem_zipIdx_iff_getElem?.2 h, (i, b), hl, rfl, rfl, rfl⟩
  rcases a with ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ | ⟨j, i, b⟩ |
    ⟨k, c⟩ | ⟨k, c⟩ | ⟨k, c⟩ | j | j | j
  case litA | litB | litC =>
    simp only [Present, ← hL]
    simp only [layout, runs, lits, links, turns, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, false_or, reduceCtorEq, and_false, exists_false, Stone.litA.injEq,
      Stone.litB.injEq, Stone.litC.injEq, eq_comm]
  all_goals simp only [layout, runs, lits, links, turns, Present, List.mem_append, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq, and_false, exists_false,
    List.mem_range, Stone.runA.injEq, Stone.runB.injEq, Stone.runC.injEq, Stone.runD.injEq,
    Stone.linkA.injEq, Stone.linkB.injEq, Stone.linkC.injEq, Stone.turnA.injEq, Stone.turnB.injEq,
    Stone.turnC.injEq]
  all_goals first | cases b <;> grind | cases c <;> grind | grind

/-- The layout lists no stone twice. -/
private theorem nodup_layout {n : ℕ} {φ : Formula} (hnd : ∀ C ∈ φ, C.Nodup) :
    (layout n φ).Nodup := by
  have hr : ∀ k, (List.range k).Pairwise (· ≠ ·) := fun k => List.nodup_range
  have hz : φ.zipIdx.Pairwise fun q r => q.2 ≠ r.2 := by
    have h : (φ.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]; exact List.nodup_range'
    exact List.pairwise_map.1 h
  have hC : ∀ q ∈ φ.zipIdx, q.1.Nodup := fun q hq =>
    hnd _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hq))
  unfold layout
  refine List.nodup_append'.2
    ⟨List.nodup_append'.2 ⟨List.nodup_append'.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun j _ => List.nodup_flatMap.2 ⟨fun i _ => by simp [runs],
      (hr n).imp fun h => List.disjoint_left.2 fun a h1 h2 => ?_⟩,
      (hr _).imp fun h => List.disjoint_left.2 fun a h1 h2 => ?_⟩ <;>
      simp [runs] at h1 h2 <;> grind
  · refine List.nodup_flatMap.2 ⟨fun q hq => List.nodup_flatMap.2 ⟨fun l _ => by simp [lits],
      (hC q hq).imp fun h => List.disjoint_left.2 fun a h1 h2 => ?_⟩,
      hz.imp fun h => List.disjoint_left.2 fun a h1 h2 => ?_⟩ <;>
      simp [lits] at h1 h2 <;> grind
  · refine List.disjoint_left.2 fun a h1 h2 => ?_
    simp [runs, lits] at h1 h2; grind
  · refine List.nodup_flatMap.2 ⟨fun k _ => by simp [links],
      (hr _).imp fun h => List.disjoint_left.2 fun a h1 h2 => ?_⟩
    simp [links] at h1 h2; grind
  · refine List.disjoint_left.2 fun a h1 h2 => ?_
    simp [runs, lits, links] at h1 h2; grind
  · refine List.nodup_flatMap.2 ⟨fun k _ => by simp [turns],
      (hr _).imp fun h => List.disjoint_left.2 fun a h1 h2 => ?_⟩
    simp [turns] at h1 h2; grind
  · refine List.disjoint_left.2 fun a h1 h2 => ?_
    simp [runs, lits, links, turns] at h1 h2; grind

/-- The encoded puzzle of a formula in the variables `0, …, n - 1`. -/
private def board (n : ℕ) (φ : Formula) : HiroimonoInstance := (layout n φ).map (code n φ.length)

/-- The puzzle of a nonempty formula, with no repeated literal in a clause and all variables below
`n`, is well-formed, and it is solvable exactly when the formula is satisfiable. -/
private theorem board_correct {n : ℕ} {φ : Formula} (hφ : φ ≠ [])
    (hg : ∀ C ∈ φ, C.Nodup ∧ ∀ l ∈ C, l.1 < n) :
    WellFormed (board n φ) ∧ (HiroimonoFeasible (board n φ) ↔
      ∃ σ : ℕ → Bool, ∀ C ∈ φ, ∃ i b, (i, b) ∈ C ∧ σ i = b) := by
  have hm : 0 < φ.length := List.length_pos_iff.2 hφ
  have hl := mem_layout fun C hC => (hg C hC).2
  have hnd := nodup_layout (n := n) fun C hC => (hg C hC).1
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · have h1 : Stone.turnA 0 ∈ layout n φ := (hl _).2 (Nat.zero_le _)
    rw [List.map_eq_nil_iff.1 h] at h1
    simp at h1
  · rw [board, stones_code]
    exact nodup_place hm (fun a => (hl a).1) hnd
  · rw [board, feasible_iff hm hl hnd fun j i b ⟨C, h, hi⟩ =>
      (hg C (List.mem_of_getElem? h)).2 _ hi]
    refine exists_congr fun σ => ⟨fun h C hC => ?_, fun h j hj => ?_⟩
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hC
      obtain ⟨i, b, ⟨C', h1, h2⟩, h3⟩ := h j (List.getElem?_eq_some_iff.1 hj).1
      obtain rfl := Option.some_injective _ (hj.symm.trans h1)
      exact ⟨i, b, h2, h3⟩
    · obtain ⟨i, b, h1, h2⟩ := h _ (List.getElem_mem hj)
      exact ⟨i, b, ⟨_, List.getElem?_eq_getElem hj, h1⟩, h2⟩

/-! ### Polynomial time -/

section poly
open PolyRaw
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem polyIf {p : α → Prop} [DecidablePred p] {f h : α → β}
    (hp : PolyRaw fun x => decide (p x)) (hf : PolyRaw f) (hh : PolyRaw h) :
    PolyRaw fun x => if p x then f x else h x :=
  (PolyRaw.ite hp hf hh).congr fun x => by simp

private theorem polyEq {f h : α → ℕ} (hf : PolyRaw f) (hh : PolyRaw h) :
    PolyRaw fun x => decide (f x = h x) := (pair hf hh).comp natEq

private theorem polyPoint {D a b c a' b' c' : α → ℕ} (hD : PolyRaw D) (ha : PolyRaw a)
    (hb : PolyRaw b) (hc : PolyRaw c) (ha' : PolyRaw a') (hb' : PolyRaw b') (hc' : PolyRaw c') :
    PolyRaw fun x => (((digits (D x) (a x, b x, c x), 0), (digits (D x) (a' x, b' x, c' x), 0)) :
      (ℕ × ℕ) × (ℕ × ℕ)) :=
  pair (pair (natAdd (natMul (natAdd (natMul ha hD) hb) hD) hc) (const 0))
    (pair (natAdd (natMul (natAdd (natMul ha' hD) hb') hD) hc') (const 0))

variable {n m j i k : α → ℕ} (hn : PolyRaw n) (hm : PolyRaw m) (hj : PolyRaw j) (hi : PolyRaw i)
  (hk : PolyRaw k)

include hn hm in
private theorem polyWidth : PolyRaw fun x => width (n x) (m x) :=
  natAdd (natAdd (natMul (const 4) hn) hm) (const 6)

include hm hj hi in
private theorem polyEndRow (b : Bool) : PolyRaw fun x => endRow (m x) (j x) (i x) b :=
  polyIf (polyEq hj (const 0)) (natMul (const 2) hi)
    (polyIf (polyEq hj hm) (natAdd (natMul (const 2) hi) (const 2))
      (natAdd (natMul (const 2) hi) (const _)))

include hn hm hj hi in
private theorem polyRuns (b : Bool) :
    PolyRaw fun x => (runs (j x) (i x) b).map (code (n x) (m x)) := by
  have hD := polyWidth hn hm
  have h2 : PolyRaw fun x => 2 * i x + cond b 1 0 := natAdd (natMul (const 2) hi) (const _)
  exact cons (polyPoint hD (const (cond b 1 3)) hj hi hj (const 0) (polyEndRow hm hj hi b))
    (cons (polyPoint hD (const (cond b 1 3)) hj hi hj (const 1) h2)
    (cons (polyPoint hD (const (cond b 1 3)) hj hi hj (const 5) h2)
    (singleton (polyPoint hD (const (cond b 1 3)) hj hi (natAdd hj (const 1)) (const 0)
      (polyEndRow hm (natAdd hj (const 1)) hi b)))))

include hn hm hj in
private theorem polyLits {l : α → ℕ × Bool} (hl : PolyRaw l) :
    PolyRaw fun x => (lits (j x) (l x)).map (code (n x) (m x)) := by
  have hD := polyWidth hn hm
  have hi : PolyRaw fun x => (l x).1 := hl.comp fst
  have hc : ∀ u v : ℕ, PolyRaw fun x => cond (l x).2 u v := fun u v =>
    (PolyRaw.ite (hl.comp snd) (const u) (const v)).congr fun x => by cases (l x).2 <;> rfl
  have h2 : PolyRaw fun x => 2 * (l x).1 + cond (l x).2 1 0 :=
    natAdd (natMul (const 2) hi) (hc 1 0)
  exact cons (polyPoint hD (hc 1 3) hj hi hj (const 2) (const 0))
    (cons (polyPoint hD (hc 1 3) hj hi hj (const 3) h2)
    (singleton (polyPoint hD (hc 1 3) hj hi hj (const 4) (const 0))))

include hn hm hk in
private theorem polyLinks (c : Bool) :
    PolyRaw fun x => (links (k x) c).map (code (n x) (m x)) := by
  have hD := polyWidth hn hm
  have h1 : PolyRaw fun x => if c = true ∧ k x = n x then 2 * n x + 1 else 2 * k x := by
    cases c
    · exact (natMul (const 2) hk).congr fun x => by simp
    · exact (polyIf (polyEq hk hn) (natAdd (natMul (const 2) hn) (const 1))
        (natMul (const 2) hk)).congr fun x => by simp
  have h2 : PolyRaw fun x => 2 * n x + 1 + k x + cond c (n x + 1) 0 := by
    refine natAdd (natAdd (natAdd (natMul (const 2) hn) (const 1)) hk) ?_
    cases c
    · exact const 0
    · exact natAdd hn (const 1)
  have h3 : PolyRaw fun x => if c = true ∧ k x = 0 then 2 else 0 := by
    cases c
    · exact (const 0).congr fun x => by simp
    · exact (polyIf (polyEq hk (const 0)) (const 2) (const 0)).congr fun x => by simp
  exact cons (polyPoint hD (const (cond c 4 2)) (const 0) hk (const 0) (const 0) h1)
    (cons (polyPoint hD (const (cond c 4 2)) (const 0) hk (const 0) (const 1) h2)
    (singleton (polyPoint hD (const (cond c 4 2)) (const 0) hk hm h3 (natMul (const 2) hk))))

include hn hm hj in
private theorem polyTurns : PolyRaw fun x => (turns (j x)).map (code (n x) (m x)) := by
  have hD := polyWidth hn hm
  have h2 : PolyRaw fun x => 2 * n x := natMul (const 2) hn
  have h1 : PolyRaw fun x => code (n x) (m x) (.turnA (j x)) := by
    refine (polyIf (polyEq hj (const 0))
      (polyPoint hD (const 0) hj (const 0) (const 0) (const 0) h2)
      (polyPoint hD (const 0) hj (const 0) (natSub hj (const 1)) (const 4) (const 0))).congr
      fun x => ?_
    simp only [code, col, row]
    split_ifs <;> rfl
  exact cons h1 (cons (polyPoint hD (const 0) hj (const 0) hj (const 1) h2)
    (singleton (polyPoint hD (const 0) hj (const 0) hj (const 2) (const 0))))

private theorem polyBoard {n : α → ℕ} {φ : α → Formula} (hn : PolyRaw n) (hφ : PolyRaw φ)
    (r : Polynomial ℕ) (hr : ∀ a, n a ≤ r.eval (bitEncode a).length) :
    PolyRaw fun a => board (n a) (φ a) := by
  have hm : PolyRaw fun a => (φ a).length := hφ.comp length
  have rm : PolyRaw fun a => List.range (φ a).length := hφ.comp rangeLength
  have rn : PolyRaw fun a => List.range (n a) := range hn r hr
  have rn1 : PolyRaw fun a => List.range (n a + 1) := range (natAdd hn (const 1)) (r + 1)
    fun a => by simpa using hr a
  have rm1 : PolyRaw fun a => List.range ((φ a).length + 1) :=
    (cons (const ([] : List (ℕ × Bool))) hφ).comp rangeLength
  have p1 : PolyRaw fun a => (List.range (φ a).length).flatMap fun j =>
      (List.range (n a)).flatMap fun i => (runs j i true).map (code (n a) (φ a).length) ++
        (runs j i false).map (code (n a) (φ a).length) := by
    refine listFlatMap (f := fun a j => (List.range (n a)).flatMap fun i =>
      (runs j i true).map (code (n a) (φ a).length) ++
        (runs j i false).map (code (n a) (φ a).length)) rm ?_
    refine listFlatMap (h := fun p : α × ℕ => List.range (n p.1)) (f := fun p i =>
      (runs p.2 i true).map (code (n p.1) (φ p.1).length) ++
        (runs p.2 i false).map (code (n p.1) (φ p.1).length)) (fst.comp rn) ?_
    have q := fst (α := α × ℕ) (β := ℕ)
    exact append (polyRuns ((q.comp fst).comp hn) ((q.comp fst).comp hm) (q.comp snd) snd true)
      (polyRuns ((q.comp fst).comp hn) ((q.comp fst).comp hm) (q.comp snd) snd false)
  have p2 : PolyRaw fun a => (φ a).zipIdx.flatMap fun q => q.1.flatMap fun l =>
      (lits q.2 l).map (code (n a) (φ a).length) := by
    refine listFlatMapIdx (f := fun a q => q.1.flatMap fun l =>
      (lits q.2 l).map (code (n a) (φ a).length)) hφ ?_
    refine listFlatMap (h := fun p : α × (List (ℕ × Bool) × ℕ) => p.2.1) (f := fun p l =>
      (lits p.2.2 l).map (code (n p.1) (φ p.1).length)) snd_fst ?_
    have q := fst (α := α × (List (ℕ × Bool) × ℕ)) (β := ℕ × Bool)
    exact polyLits ((q.comp fst).comp hn) ((q.comp fst).comp hm) (q.comp snd_snd) snd
  have p3 : PolyRaw fun a => (List.range (n a + 1)).flatMap fun k =>
      (links k true).map (code (n a) (φ a).length) ++
        (links k false).map (code (n a) (φ a).length) :=
    listFlatMap (f := fun a k => (links k true).map (code (n a) (φ a).length) ++
      (links k false).map (code (n a) (φ a).length)) rn1
      (append (polyLinks (fst.comp hn) (fst.comp hm) snd true)
        (polyLinks (fst.comp hn) (fst.comp hm) snd false))
  have p4 : PolyRaw fun a => (List.range ((φ a).length + 1)).flatMap fun j =>
      (turns j).map (code (n a) (φ a).length) :=
    listFlatMap (f := fun a j => (turns j).map (code (n a) (φ a).length)) rm1
      (polyTurns (fst.comp hn) (fst.comp hm) snd)
  refine (append (append (append p1 p2) p3) p4).congr fun a => ?_
  simp only [board, layout, List.map_append, List.map_flatMap]

private theorem polyOccurrences : PolyRaw occurrences :=
  cons (const 0) (append
    (listMap (f := fun (_ : Edges) (e : ℕ × ℕ) => e.1) PolyRaw.id snd_fst)
    (listMap (f := fun (_ : Edges) (e : ℕ × ℕ) => e.2) PolyRaw.id snd_snd))

private theorem polyClash :
    PolyRaw fun r : (Edges × (ℕ × ℕ)) × (ℕ × ℕ) => clash r.1.1 r.1.2 r.2 := by
  have e1 := fst (α := Edges × (ℕ × ℕ)) (β := ℕ × ℕ)
  refine polyIf (polyEq snd_fst (e1.comp snd_fst)) (listFlatMapIdx
    (h := fun r : (Edges × (ℕ × ℕ)) × (ℕ × ℕ) => occurrences r.1.1)
    (f := fun r s => if s.1 = r.1.2.2 then (List.range 3).map fun c =>
      [(3 * r.2.2 + c, false), (3 * s.2 + c, false)] else [])
    ((e1.comp fst).comp polyOccurrences) ?_) nil
  have e2 := fst (α := (Edges × (ℕ × ℕ)) × (ℕ × ℕ)) (β := ℕ × ℕ)
  refine polyIf (polyEq snd_fst ((e2.comp fst).comp snd_snd)) (listMap
    (h := fun _ : ((Edges × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => List.range 3)
    (f := fun w c => [(3 * w.1.2.2 + c, false), (3 * w.2.2 + c, false)]) (const _) ?_) nil
  have e3 := fst (α := ((Edges × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) (β := ℕ)
  exact cons (pair (natAdd (natMul (const 3) ((e3.comp fst).comp snd_snd)) snd) (const false))
    (singleton (pair (natAdd (natMul (const 3) (e3.comp snd_snd)) snd) (const false)))

private theorem polyFormula : PolyRaw formula := by
  refine append (listMapIdx (h := occurrences) (f := fun (_ : Edges) q =>
    [(3 * q.2, true), (3 * q.2 + 1, true), (3 * q.2 + 2, true)]) polyOccurrences ?_)
    (listFlatMap (f := fun es e => (occurrences es).zipIdx.flatMap (clash es e)) PolyRaw.id
      (listFlatMapIdx (h := fun p : Edges × (ℕ × ℕ) => occurrences p.1)
        (f := fun p => clash p.1 p.2) (fst.comp polyOccurrences) polyClash))
  have h : PolyRaw fun p : Edges × (ℕ × ℕ) => 3 * p.2.2 := natMul (const 3) snd_snd
  exact cons (pair h (const true)) (cons (pair (natAdd h (const 1)) (const true))
    (singleton (pair (natAdd h (const 2)) (const true))))

/-- The encoded puzzle of a graph. -/
private def puzzle (es : Edges) : HiroimonoInstance :=
  board (3 * (occurrences es).length) (formula es)

private theorem polyPuzzle : PolyRaw puzzle := by
  refine polyBoard (natMul (const 3) (polyOccurrences.comp length)) polyFormula
    (Polynomial.C 6 * Polynomial.X + Polynomial.C 3) fun es => ?_
  have h := length_le_encode_list es
  simp [occurrences]
  omega

end poly

/-! ### The reduction -/

open GraphColoring.Hardness GraphColoring.Transducer

/-- For a loop-free graph `(n, es)` with the ends of its edges below `n`, the puzzle of the edges of
`target n es` is a yes-instance of HIROIMONO exactly when `(n, es)` is 3-colorable. -/
private theorem puzzle_correct {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    hiroimonoDec (bitEncode (puzzle (target n es).2.1)) = col3Dec (encodeE n es) := by
  have hlt : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hw := (wellFormed_target hlt).2
  obtain ⟨h1, h2⟩ := board_correct (φ := formula (target n es).2.1) (by simp [formula, occurrences])
    (formula_good fun e he => (hw e he).2.2.1)
  have h3 : (GraphColoring.Graph (target n es)).Colorable 3 ↔ ∃ c, ColProper c (target n es).2.1 :=
    colorable_iff_exists_colProper fun e he => ⟨(hw e he).1, (hw e he).2.1, (hw e he).2.2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, ← colorable_target_iff hb, h3, ← formula_sat, ← h2]
  simp only [hiroimonoDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun h => ⟨hlt, h.2⟩, fun h => ⟨h1, h.2⟩⟩

/-- **3SAT reduces to HIROIMONO (Goishi Hiroi).** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Andersson (2007), Theorem 1. -/
public theorem sat3Dec_polyManyOneRed_hiroimono :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec hiroimonoDec := by
  obtain ⟨F, hF, hFe⟩ := (PolyRaw.snd_fst (β := ℕ) (γ := Edges) (δ := ℕ)).comp polyPuzzle
  refine (Cslib.Complexity.CookLevin.Hardness.satDec_npHard sat3Dec sat3Dec_npComplete.1).trans
    ⟨fun x => F (convF (reduceCol x)), (isPolyTime_reduceCol.comp isPolyTime_convF).comp hF,
      fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  simp only [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE, hFe, puzzle_correct hb]

end MetaMathlibExt.Complexity.NPComplete.Hiroimono
