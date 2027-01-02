/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CookLevin.Situation
public import CSLibExt.Computability.Complexity.QuantumGates.ToffoliProgram
import CSLibExt.Computability.Complexity.PolynomialEncoding.FixedLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition

/-!
# The tableau of a run as a Toffoli program

Let $M$ be a finite multi-stack machine and $E$ an encoding of $M$
(`Cslib.Complexity.CookLevin.Situation.Enc`). `Enc.tableau` is a Toffoli program
(`Cslib.Complexity.Classes.QuantumGates.WireDef`) whose targets are the wires of a one-hot tableau
of $T$ steps of $M$: for each time $t \le T$, one wire per (label, state) code, one wire per
stack, depth below $H$ and symbol code, and, for $t < T$, the partial conjunctions that decide
which situation occurs at time $t$. The input word is read from given wires.

* `Enc.tableau_targets`: the targets are consecutive wires.
* `Enc.tableau_sources`: each pair of sources consists of two different wires below the target.
* `Enc.tableau_correct`: any assignment of bits that satisfies the defining equations of the
  program holds, at time $t$, the one-hot codes of the configuration of $M$ after $t$ steps.
* `Enc.polyRaw_tableau`: the program is generated in polynomial time.

Source: derived here, from the table-driven step `Enc.table_agree_run`.
-/

namespace Cslib.Complexity.CookLevin.Situation.Enc

open _root_.Turing
open Cslib.Complexity.Classes.QuantumGates

set_option autoImplicit false

variable {M : FinTM2} (E : Enc M)

/-! ### Wires -/

/-- **Number of window cells of a situation.** For an encoding of a finite multi-stack machine with
$K$ stacks and window depth $d$, this is $Kd$. -/
@[expose] public def winLen : ℕ := E.KK * depth M

/-- **Width of a row of the tableau.** For an encoding with $A_0$ (label, state) codes, $K$ stacks
and $g$ symbol codes, a row of height $H$ has $A_0 + KHg$ wires: one for each (label, state) code,
and one for each stack number, depth below $H$ and symbol code. -/
@[expose] public def rowWidth (H : ℕ) : ℕ := E.A0 + E.KK * H * E.g

/-- **Width of a step of the tableau.** For an encoding with $N$ situations, each with $\ell$ window
cells, a row of height $H$ and the wires that compare it with the situations take $W + N(\ell + 1)$
wires, where $W$ is the width of the row: each situation has one wire for each number, from $0$ to
$\ell$, of window cells already compared. -/
@[expose] public def stepWidth (H : ℕ) : ℕ := E.rowWidth H + E.N * (E.winLen + 1)

/-- **Wire of a (label, state) code.** In the tableau of height $H$ whose first wire is $B$, the
wire of the code $u$ at time $t$ is $B + tS + u$, where $S$ is the width of a step. -/
@[expose] public def codeWire (H B t u : ℕ) : ℕ := B + t * E.stepWidth H + u

/-- **Wire of a cell.** In the tableau of height $H$ whose first wire is $B$, the wire of stack
number $k$, depth $j$ and symbol code $x$ at time $t$ is $B + tS + A_0 + (kH + j)g + x$, where $S$
is the width of a step, $A_0$ the number of (label, state) codes and $g$ the number of symbol
codes. It is meant for $j < H$ and $x < g$ but is defined for all values. -/
@[expose] public def cellWire (H B t k j x : ℕ) : ℕ :=
  B + t * E.stepWidth H + (E.A0 + ((k * H + j) * E.g + x))

/-- **Wire of a partial comparison**: situation $i$ at time $t$ after its first $q$ window cells
have been compared, in the tableau of height $H$ whose first wire is $B$. -/
private def sitWire (H B t i q : ℕ) : ℕ :=
  B + t * E.stepWidth H + (E.rowWidth H + (i * (E.winLen + 1) + q))

private theorem cellOffset_lt {H k j x : ℕ} (hk : k < E.KK) (hj : j < H) (hx : x < E.g) :
    E.A0 + ((k * H + j) * E.g + x) < E.rowWidth H := by
  simpa only [Family.Layout.rowW, rowWidth, Nat.mul_assoc] using
    cell_off_lt (L := ⟨E.A0, E.KK, E.g, depth M⟩) hk hj hx

private theorem sitOffset_lt {N m i q : ℕ} (hi : i < N) (hq : q ≤ m) :
    i * (m + 1) + q < N * (m + 1) := by
  have := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at this
  omega

/-! ### The program -/

/-- **Sources of an input cell.** The wires $o$ and $o + 1$ hold $1$, the input word has length
$\ell$ and its bit $j$ sits on wire $w(j)$; the input stack has number $k_0$, and the symbols of
the bits true and false have codes $b_1$ and $b_0$. -/
private def inputSources (o len : ℕ) (w : ℕ → ℕ) (k₀ b₁ b₀ k j x : ℕ) : List (ℕ × ℕ) :=
  if k = k₀ ∧ j < len then
    if x = b₁ then [(o, w j)] else if x = b₀ then [(o, o + 1), (o, w j)] else []
  else if x = 0 then [(o, o + 1)] else []

/-- **Definitions of the first row**: the initial (label, state) code $u_0$, and the input word on
the input stack. -/
private def firstRow (H B o len : ℕ) (w : ℕ → ℕ) (u₀ k₀ b₁ b₀ : ℕ) : List WireDef :=
  ((List.range E.A0).map fun u =>
    (E.codeWire H B 0 u, if u = u₀ then [(o, o + 1)] else [])) ++
  (List.range E.KK).flatMap fun k => (List.range H).flatMap fun j => (List.range E.g).map fun x =>
    (E.cellWire H B 0 k j x, inputSources o len w k₀ b₁ b₀ k j x)

/-- **Sources of a partial comparison**: with no window cell compared, the current code of the
situation; with $q + 1$ cells compared, the comparison of the first $q$ cells and the cell wire
that the situation requires at place $q$ of its window. -/
private def sitSources (H B o t i : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(o, E.codeWire H B t (E.la i))]
  | q + 1 => [(E.sitWire H B t i q,
      E.cellWire H B t (q / depth M) (q % depth M) (E.wa i (q / depth M) (q % depth M)))]

/-- **Contribution of a situation to a cell of the next row**, following
`Cslib.Complexity.CookLevin.Situation.Enc.tabRow`: a pushed symbol, a cell that moves, or an empty
cell. -/
private def cellSources (H B o t k j x i : ℕ) : List (ℕ × ℕ) :=
  if j < E.pl i k then
    if E.pu i k j = x then [(o, E.sitWire H B t i E.winLen)] else []
  else if j < H - max (E.pl i k) (E.cn i k) + E.pl i k then
    [(E.sitWire H B t i E.winLen, E.cellWire H B t k (j - E.pl i k + E.cn i k) x)]
  else if x = 0 then [(o, E.sitWire H B t i E.winLen)] else []

/-- **Definitions of the situation wires of time $t$ and of the row of time $t + 1$.** -/
private def nextRow (H B o t : ℕ) : List WireDef :=
  ((List.range E.N).flatMap fun i => (List.range (E.winLen + 1)).map fun q =>
    (E.sitWire H B t i q, E.sitSources H B o t i q)) ++
  (((List.range E.A0).map fun u => (E.codeWire H B (t + 1) u,
    (List.range E.N).flatMap fun i =>
      if E.na i = u then [(o, E.sitWire H B t i E.winLen)] else [])) ++
  (List.range E.KK).flatMap fun k => (List.range H).flatMap fun j => (List.range E.g).map fun x =>
    (E.cellWire H B (t + 1) k j x, (List.range E.N).flatMap (E.cellSources H B o t k j x)))

/-- **The tableau program of a machine.** Fix an encoding of a finite multi-stack machine. For a
height $H$, a first wire $B$, a wire $o$, an input length $\ell$, wires $w(j)$, a (label, state)
code $u_0$, a stack number $k_0$, two symbol codes $b_1$ and $b_0$ and a number $T$ of steps, this
Toffoli program defines, on consecutive wires from $B$ on, the one-hot rows of height $H$ of a
tableau of the machine at the times $0, \dots, T$, and, between the rows of times $t$ and $t + 1$,
wires that compare the row of time $t$ with each situation of the machine. The row of time $0$ has
the (label, state) code $u_0$ and, on stack number $k_0$, the word of length $\ell$ whose bit $j$
is on wire $w(j)$, with $b_1$ and $b_0$ as the codes of the bits true and false; its other cells
are empty. The wires $o$ and $o + 1$ serve as the constant $1$. -/
public def tableau (H B o len : ℕ) (w : ℕ → ℕ) (u₀ k₀ b₁ b₀ T : ℕ) : List WireDef :=
  E.firstRow H B o len w u₀ k₀ b₁ b₀ ++ (List.range T).flatMap (E.nextRow H B o)

/-! ### The targets are consecutive wires -/

private theorem range_flatMap_range' (b w n : ℕ) :
    ((List.range n).flatMap fun i => List.range' (b + i * w) w) = List.range' b (n * w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, List.range'_append_1,
      Nat.succ_mul]

private theorem map_range_eq_range' (b w : ℕ) (f : ℕ → ℕ) (hf : ∀ x, f x = b + x) :
    (List.range w).map f = List.range' b w := by
  rw [List.range'_eq_map_range]
  exact List.map_congr_left fun x _ => hf x

private theorem map_fst_cells (H B t : ℕ) (S : ℕ → ℕ → ℕ → List (ℕ × ℕ)) :
    ((List.range E.KK).flatMap fun k => (List.range H).flatMap fun j =>
      (List.range E.g).map fun x => (E.cellWire H B t k j x, S k j x)).map Prod.fst =
    List.range' (B + t * E.stepWidth H + E.A0) (E.KK * H * E.g) := by
  rw [List.map_flatMap, Nat.mul_assoc, ← range_flatMap_range']
  refine List.flatMap_congr fun k _ => ?_
  rw [List.map_flatMap, ← range_flatMap_range']
  refine List.flatMap_congr fun j _ => ?_
  rw [List.map_map]
  exact map_range_eq_range' _ _ _ fun x => by
    simp only [Function.comp_apply, cellWire]
    ring

/-- **Targets of the tableau program.** The targets of the tableau program of $T$ steps and height
$H$ with first wire $B$ are, in this order, the wires $B, B + 1, \dots, B + W + TS - 1$, where $W$
is the width of a row and $S$ the width of a step.

Source: derived here. -/
public theorem tableau_targets (H B o len : ℕ) (w : ℕ → ℕ) (u₀ k₀ b₁ b₀ T : ℕ) :
    (E.tableau H B o len w u₀ k₀ b₁ b₀ T).map Prod.fst =
      List.range' B (E.rowWidth H + T * E.stepWidth H) := by
  have h₀ : (E.firstRow H B o len w u₀ k₀ b₁ b₀).map Prod.fst = List.range' B (E.rowWidth H) := by
    rw [firstRow, List.map_append, map_fst_cells, List.map_map,
      map_range_eq_range' B E.A0 _ fun u => by simp [codeWire], Nat.zero_mul, Nat.add_zero,
      List.range'_append_1, rowWidth]
  have h₁ : ∀ t, (E.nextRow H B o t).map Prod.fst =
      List.range' (B + E.rowWidth H + t * E.stepWidth H) (E.stepWidth H) := by
    intro t
    have hs : ((List.range E.N).flatMap fun i => (List.range (E.winLen + 1)).map fun q =>
        (E.sitWire H B t i q, E.sitSources H B o t i q)).map Prod.fst =
        List.range' (B + E.rowWidth H + t * E.stepWidth H) (E.N * (E.winLen + 1)) := by
      rw [List.map_flatMap, ← range_flatMap_range']
      refine List.flatMap_congr fun i _ => ?_
      rw [List.map_map]
      exact map_range_eq_range' _ _ _ fun q => by
        simp only [Function.comp_apply, sitWire]
        ring
    rw [nextRow, List.map_append, List.map_append, hs, map_fst_cells, List.map_map,
      map_range_eq_range' (B + E.rowWidth H + t * E.stepWidth H + E.N * (E.winLen + 1)) E.A0 _
        fun u => by
          simp only [Function.comp_apply, codeWire, Nat.succ_mul]
          rw [stepWidth]
          ring,
      show B + (t + 1) * E.stepWidth H + E.A0 =
        B + E.rowWidth H + t * E.stepWidth H + E.N * (E.winLen + 1) + E.A0 by
          rw [Nat.succ_mul, stepWidth]
          ring,
      List.range'_append_1, List.range'_append_1]
    congr 1
    rw [stepWidth, rowWidth]
    ring
  rw [tableau, List.map_append, List.map_flatMap, h₀,
    List.flatMap_congr fun t _ => h₁ t, range_flatMap_range', List.range'_append_1]

/-! ### The sources lie below the target -/

section Bounds

variable {H B t : ℕ}

private theorem codeWire_lt_sitWire {u : ℕ} (hu : u < E.A0) (i q : ℕ) :
    E.codeWire H B t u < E.sitWire H B t i q := by
  unfold codeWire sitWire rowWidth
  omega

private theorem cellWire_lt_sitWire {k j x : ℕ} (hk : k < E.KK) (hj : j < H) (hx : x < E.g)
    (i q : ℕ) : E.cellWire H B t k j x < E.sitWire H B t i q := by
  have := E.cellOffset_lt hk hj hx
  unfold cellWire sitWire
  omega

private theorem sitWire_lt_next {i q : ℕ} (hi : i < E.N) (hq : q ≤ E.winLen) :
    E.sitWire H B t i q < B + (t + 1) * E.stepWidth H := by
  have := sitOffset_lt hi hq
  rw [Nat.succ_mul]
  unfold sitWire
  rw [show E.stepWidth H = E.rowWidth H + E.N * (E.winLen + 1) from rfl]
  omega

-- Cell wires at time `T` lie below the end of the tableau of `T` steps.
public theorem cellWire_lt_end {T k j x : ℕ} (hk : k < E.KK) (hj : j < H) (hx : x < E.g) :
    E.cellWire H B T k j x < B + (E.rowWidth H + T * E.stepWidth H) := by
  have := E.cellOffset_lt hk hj hx
  unfold cellWire
  omega

private theorem window_index {q : ℕ} (hq : q < E.winLen) :
    q / depth M < E.KK ∧ q % depth M < depth M := by
  have hd : 0 < depth M := Nat.pos_of_ne_zero fun h => by simp [winLen, h] at hq
  exact ⟨(Nat.div_lt_iff_lt_mul hd).mpr hq, Nat.mod_lt _ hd⟩

private theorem of_mem_singleton {a b c : ℕ} {p : ℕ × ℕ} (hp : p ∈ [(a, b)])
    (h : a ≠ b ∧ a < c ∧ b < c) : p.1 ≠ p.2 ∧ p.1 < c ∧ p.2 < c := by
  rw [List.mem_singleton] at hp
  exact hp ▸ h

end Bounds

/-- **Sources of the tableau program.** Suppose that the height $H$ is at least the window depth of
the machine, that $o + 1 < B$ for the first wire $B$ of the tableau, and that, for every $j$ below
the input length, the wire $w(j)$ of input bit $j$ lies below $B$ and differs from $o$. Then every
pair of sources in every definition of the tableau program consists of two different wires below
the target of that definition.

Source: derived here. -/
public theorem tableau_sources {H B o len : ℕ} {w : ℕ → ℕ} {u₀ k₀ b₁ b₀ T : ℕ} (hH : depth M ≤ H)
    (ho : o + 1 < B) (hw : ∀ j < len, w j < B ∧ w j ≠ o) :
    ∀ d ∈ E.tableau H B o len w u₀ k₀ b₁ b₀ T, ∀ p ∈ d.2,
      p.1 ≠ p.2 ∧ p.1 < d.1 ∧ p.2 < d.1 := by
  have hcode : ∀ t u, B + t * E.stepWidth H ≤ E.codeWire H B t u := fun t u =>
    Nat.le_add_right _ _
  have hcell : ∀ t k j x, B + t * E.stepWidth H ≤ E.cellWire H B t k j x := fun t k j x =>
    Nat.le_add_right _ _
  have hsit : ∀ t i q, B ≤ E.sitWire H B t i q := fun t i q => by unfold sitWire; omega
  intro d hd p hp
  rw [tableau, List.mem_append] at hd
  rcases hd with hd | hd
  · rw [firstRow, List.mem_append] at hd
    rcases hd with hd | hd
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hd
      have := hcode 0 u
      dsimp only at hp ⊢
      split_ifs at hp
      · exact of_mem_singleton hp (by omega)
      · simp at hp
    · obtain ⟨k, -, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨j, -, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hd
      have := hcell 0 k j x
      have := hw j
      dsimp only [inputSources] at hp ⊢
      split_ifs at hp
      · exact of_mem_singleton hp (by omega)
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨by simp, by dsimp only; omega, by dsimp only; omega⟩
        · exact of_mem_singleton hp (by omega)
      · simp at hp
      · exact of_mem_singleton hp (by omega)
      · simp at hp
  · obtain ⟨t, -, hd⟩ := List.mem_flatMap.mp hd
    rw [nextRow, List.mem_append, List.mem_append] at hd
    rcases hd with hd | hd | hd
    · obtain ⟨i, -, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
      rw [List.mem_range] at hq
      cases q with
      | zero =>
        have := E.codeWire_lt_sitWire (H := H) (B := B) (t := t) (E.la_lt i) i 0
        have := hcode t (E.la i)
        exact of_mem_singleton hp (by omega)
      | succ q =>
        obtain ⟨hk, hj⟩ := E.window_index (Nat.lt_of_succ_lt_succ hq)
        have := E.cellWire_lt_sitWire (H := H) (B := B) (t := t) hk (hj.trans_le hH)
          (E.wa_lt i (q / depth M) (q % depth M)) i q
        have : E.sitWire H B t i q < E.sitWire H B t i (q + 1) := by unfold sitWire; omega
        exact of_mem_singleton hp (by omega)
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hd
      obtain ⟨i, hi, hp⟩ := List.mem_flatMap.mp hp
      have := E.sitWire_lt_next (H := H) (B := B) (t := t) (List.mem_range.mp hi) le_rfl
      have := hsit t i E.winLen
      have := hcode (t + 1) u
      split_ifs at hp
      · exact of_mem_singleton hp (by omega)
      · simp at hp
    · obtain ⟨k, hk, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨j, -, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      obtain ⟨i, hi, hp⟩ := List.mem_flatMap.mp hp
      rw [List.mem_range] at hk hx hi
      have := E.sitWire_lt_next (H := H) (B := B) (t := t) hi le_rfl
      have := hsit t i E.winLen
      have := hcell (t + 1) k j x
      rw [cellSources] at hp
      split_ifs at hp with h1 _ h2
      · exact of_mem_singleton hp (by omega)
      · simp at hp
      · have := E.cellWire_lt_sitWire (H := H) (B := B) (t := t) hk
          (E.tabRow_reads_lt H i k j (not_lt.mp h1) h2) hx i E.winLen
        exact of_mem_singleton hp (by omega)
      · exact of_mem_singleton hp (by omega)
      · simp at hp

/-! ### The program computes the tableau -/

private theorem sum_flatMap_range {α : Type} (n : ℕ) (S : ℕ → List α) (φ : α → ZMod 2) :
    (((List.range n).flatMap S).map φ).sum = ∑ i ∈ Finset.range n, ((S i).map φ).sum := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range, List.map_flatMap,
    List.flatMap_def, List.sum_flatten, List.map_map]
  rfl

/-- **The tableau program computes the run.** Let $y$ be a bit string whose bits true and false
are written on the input stack of $M$ as two different symbols, and let $c_t$ be the
configuration of $M$ after $t$ steps on this input, where a halted configuration stays put. Let
$F$ assign a bit to each wire such that the wires $o$ and $o + 1$ hold $1$, the wire $w(j)$ holds
the bit $y_j$ for every $j < |y|$, and $F$ satisfies the defining equation
$F(c) = \sum_i F(a_i) F(b_i)$ modulo $2$ of every definition of the tableau program of $T$ steps
and height $H \ge |y| + T d + d$, where $d$ is the window depth of $M$, for the codes of the
initial (label, state) pair, of the input stack and of the symbols of the bits true and false.
Then, for every $t \le T$, the wires of time $t$ hold the one-hot codes of $c_t$: the wire of the
(label, state) code $u$ holds $1$ if $u$ is the code of $c_t$ and $0$ otherwise, and the wire of
stack number $k$, depth $j < H$ and symbol code $x$ holds $1$ if $x$ is the code of the cell of
$c_t$ at depth $j$ of stack $k$ and $0$ otherwise.

Source: derived here. -/
public theorem tableau_correct {H B o T : ℕ} {w : ℕ → ℕ} {F : ℕ → ZMod 2} (sym : Bool → M.Γ M.k₀)
    (hsym : sym true ≠ sym false) (y : List Bool)
    (hF : ∀ d ∈ E.tableau H B o y.length w (E.lc (some M.main, M.initialState)) (E.kc M.k₀)
      (E.enc M.k₀ (sym true)) (E.enc M.k₀ (sym false)) T,
      F d.1 = (d.2.map fun p => F p.1 * F p.2).sum)
    (h1 : F o = 1) (h1' : F (o + 1) = 1)
    (hy : ∀ (j : ℕ) (hj : j < y.length), F (w j) = if y[j] then 1 else 0)
    (hH : y.length + T * depth M + depth M ≤ H) (t : ℕ) (ht : t ≤ T) :
    (∀ u < E.A0, F (E.codeWire H B t u) =
      if E.code (runI M (initList M (y.map sym)) t) = u then 1 else 0) ∧
    ∀ k < E.KK, ∀ j < H, ∀ x < E.g, F (E.cellWire H B t k j x) =
      if E.cell (runI M (initList M (y.map sym)) t) k j = x then 1 else 0 := by
  induction t with
  | zero =>
    have hmem : ∀ d ∈ E.firstRow H B o y.length w (E.lc (some M.main, M.initialState))
        (E.kc M.k₀) (E.enc M.k₀ (sym true)) (E.enc M.k₀ (sym false)),
        F d.1 = (d.2.map fun p => F p.1 * F p.2).sum := fun d hd =>
      hF d (List.mem_append_left _ hd)
    refine ⟨fun u hu => ?_, fun k hk j hj x hx => ?_⟩
    · have h := hmem _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hu)))
      dsimp only at h
      rw [h]
      change _ = if E.lc (some M.main, M.initialState) = u then (1 : ZMod 2) else 0
      by_cases hu' : u = E.lc (some M.main, M.initialState)
      · simp [hu', h1, h1']
      · simp [hu', Ne.symm hu']
    · have h := hmem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
        List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
          List.mem_map_of_mem (List.mem_range.mpr hx)⟩⟩))
      dsimp only at h
      rw [h]
      change _ = if E.cell (initList M (y.map sym)) k j = x then (1 : ZMod 2) else 0
      have hb : E.enc M.k₀ (sym true) ≠ E.enc M.k₀ (sym false) := by
        obtain ⟨i, hi⟩ := E.input_mem (sym true)
        obtain ⟨i', hi'⟩ := E.input_mem (sym false)
        intro h
        rw [← hi, ← hi', E.enc_dec, E.enc_dec] at h
        exact hsym (hi ▸ hi' ▸ congrArg _ (Fin.ext (Nat.succ_injective h)))
      by_cases hkj : k = E.kc M.k₀ ∧ j < y.length
      · obtain ⟨rfl, hj'⟩ := hkj
        have hc : E.cell (initList M (y.map sym)) (E.kc M.k₀) j = E.enc M.k₀ (sym y[j]) := by
          rw [E.cell_kc]
          simp [initList, hj']
        rw [hc, inputSources, ite_eq_left ⟨rfl, hj'⟩]
        have hyj := hy j hj'
        cases hv : y[j]
        · rw [hv] at hyj
          by_cases hx1 : x = E.enc M.k₀ (sym true)
          · simp [hx1, hyj, hb.symm]
          · by_cases hx0 : x = E.enc M.k₀ (sym false)
            · simp [hx0, hb.symm, hyj, h1, h1']
            · simp [hx1, hx0, Ne.symm hx0]
        · rw [hv] at hyj
          by_cases hx1 : x = E.enc M.k₀ (sym true)
          · simp [hx1, hyj, h1]
          · by_cases hx0 : x = E.enc M.k₀ (sym false)
            · simp only [hx0, hb.symm, hyj, h1, h1', hb, ite_false, ite_true, List.map_cons,
                List.map_nil, List.sum_cons, List.sum_nil]
              decide
            · simp [hx1, hx0, Ne.symm hx1]
      · have hc : E.cell (initList M (y.map sym)) k j = 0 := by
          by_cases hk₀ : k = E.kc M.k₀
          · subst hk₀
            have hj' : ¬ j < y.length := fun h' => hkj ⟨rfl, h'⟩
            rw [E.cell_kc]
            simp [initList, not_lt.mp hj']
          · have hne : E.kd k ≠ M.k₀ := fun h' => hk₀ (by rw [← h', E.kc_kd k hk])
            simp [cell, initList, hne]
        rw [hc, inputSources, ite_eq_right hkj]
        by_cases hx0 : x = 0
        · simp [hx0, h1, h1']
        · simp [hx0, Ne.symm hx0]
  | succ t ih =>
    obtain ⟨hcode, hcell⟩ := ih (by omega)
    have hh : ∀ k, ((runI M (initList M (y.map sym)) t).stk k).length ≤ H - depth M := by
      intro k
      have h2 := runI_height (initList M (y.map sym)) k t
      have h3 := initList_height (y.map sym) k
      have h4 := Nat.mul_le_mul_right (depth M) (Nat.le_of_succ_le ht)
      rw [List.length_map] at h3
      omega
    obtain ⟨hi₀, hla, hwa, hna, htab⟩ := E.table_agree_run H (y.map sym) t hh
    have hgood := E.run_good (y.map sym) t
    generalize runI M (initList M (y.map sym)) (t + 1) = c' at hna htab ⊢
    generalize runI M (initList M (y.map sym)) t = c at hcode hcell hi₀ hla hwa hna htab hgood
    have hmem : ∀ d ∈ E.nextRow H B o t, F d.1 = (d.2.map fun p => F p.1 * F p.2).sum :=
      fun d hd => hF d (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨t, List.mem_range.mpr (by omega), hd⟩))
    -- The situation wires: partial comparisons with the configuration at time `t`.
    have hsit : ∀ i < E.N, ∀ q ≤ E.winLen, F (E.sitWire H B t i q) =
        if E.la i = E.code c ∧ ∀ q' < q, E.wa i (q' / depth M) (q' % depth M) =
          E.cell c (q' / depth M) (q' % depth M) then 1 else 0 := by
      intro i hi q hq
      induction q with
      | zero =>
        have h := hmem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
          List.mem_map_of_mem (List.mem_range.mpr (Nat.succ_pos E.winLen))⟩))
        dsimp only [sitSources] at h
        rw [h, List.map_singleton, List.sum_singleton, h1, one_mul, hcode _ (E.la_lt i)]
        simp [eq_comm]
      | succ q ihq =>
        obtain ⟨hk, hj⟩ := E.window_index (Nat.lt_of_succ_le hq)
        have h := hmem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
          List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le hq))⟩))
        dsimp only [sitSources] at h
        rw [h, List.map_singleton, List.sum_singleton, ihq (Nat.le_of_succ_le hq),
          hcell _ hk _ (by omega) _ (E.wa_lt _ _ _), ite_zero_mul_ite_zero, mul_one]
        congr 1
        rw [eq_iff_iff, and_assoc]
        refine and_congr_right fun _ => ⟨fun h' q' hq' => ?_, fun h' =>
          ⟨fun q' hq' => h' q' (Nat.lt_succ_of_lt hq'), (h' q (Nat.lt_succ_self q)).symm⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq' with hq' | rfl
        · exact h'.1 q' hq'
        · exact h'.2.symm
    -- Exactly one situation occurs.
    have hone : ∀ i < E.N, F (E.sitWire H B t i E.winLen) =
        if i = E.sitIdx c then 1 else 0 := by
      intro i hi
      rw [hsit i hi _ le_rfl]
      congr 1
      rw [eq_iff_iff]
      constructor
      · rintro ⟨h2, h3⟩
        refine E.sit_inj c hgood hi h2 fun k hk j hj => ?_
        have hd := Nat.zero_lt_of_lt hj
        have h4 := h3 (k * depth M + j) ((Nat.add_lt_add_left hj _).trans_le
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk))
        rwa [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hj, Nat.zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj] at h4
      · rintro rfl
        refine ⟨hla, fun q hq => ?_⟩
        obtain ⟨hk, hj⟩ := E.window_index hq
        exact hwa _ hk _ hj
    refine ⟨fun u hu => ?_, fun k hk j hj x hx => ?_⟩
    · have h := hmem _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_range.mpr hu))))
      dsimp only at h
      rw [h, sum_flatMap_range, Finset.sum_eq_single (E.sitIdx c), hna]
      · split_ifs
        · simp [h1, hone _ hi₀]
        · simp
      · intro i hi hne
        rw [Finset.mem_range] at hi
        split_ifs
        · simp [hone _ hi, hne]
        · simp
      · exact fun h' => absurd (Finset.mem_range.mpr hi₀) h'
    · have h := hmem _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_flatMap.mpr
          ⟨j, List.mem_range.mpr hj, List.mem_map_of_mem (List.mem_range.mpr hx)⟩⟩)))
      dsimp only at h
      rw [h, sum_flatMap_range, Finset.sum_eq_single (E.sitIdx c), htab k hk j hj]
      · rw [cellSources, tabRow]
        by_cases h2 : j < E.pl (E.sitIdx c) k
        · rw [ite_eq_left h2, ite_eq_left h2]
          by_cases h3 : E.pu (E.sitIdx c) k j = x
          · simp [h3, h1, hone _ hi₀]
          · simp [h3]
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : j < H - max (E.pl (E.sitIdx c) k) (E.cn (E.sitIdx c) k) +
              E.pl (E.sitIdx c) k
          · rw [ite_eq_left h3, ite_eq_left h3, List.map_singleton, List.sum_singleton,
              hone _ hi₀, ite_eq_left rfl, one_mul,
              hcell k hk _ (E.tabRow_reads_lt H _ k j (not_lt.mp h2) h3) x hx]
          · rw [ite_eq_right h3, ite_eq_right h3]
            by_cases h4 : x = 0
            · simp [h4, h1, hone _ hi₀]
            · simp [h4, Ne.symm h4]
      · intro i hi hne
        rw [Finset.mem_range] at hi
        unfold cellSources
        split_ifs <;> simp [hone _ hi, hne]
      · exact fun h' => absurd (Finset.mem_range.mpr hi₀) h'

/-! ### Generation in polynomial time -/

section Generation

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding

variable {α : Type} [MetaMathlibExt.BitstringEncoding α] {H B o t : α → ℕ}

private theorem polyRaw_rowWidth (hH : PolyRaw H) : PolyRaw fun a => E.rowWidth (H a) :=
  PolyRaw.natAdd (PolyRaw.const _)
    (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const _) hH) (PolyRaw.const _))

private theorem polyRaw_rowStart (hH : PolyRaw H) (hB : PolyRaw B) (ht : PolyRaw t) :
    PolyRaw fun a => B a + t a * E.stepWidth (H a) :=
  PolyRaw.natAdd hB (PolyRaw.natMul ht
    (PolyRaw.natAdd (E.polyRaw_rowWidth hH) (PolyRaw.const (E.N * (E.winLen + 1)))))

private theorem polyRaw_codeWire (hH : PolyRaw H) (hB : PolyRaw B) (ht : PolyRaw t) (u : ℕ) :
    PolyRaw fun a => E.codeWire (H a) (B a) (t a) u :=
  PolyRaw.natAdd (E.polyRaw_rowStart hH hB ht) (PolyRaw.const u)

-- Cell wires are raw polynomial-time, for a fixed stack number and a fixed symbol code.
public theorem polyRaw_cellWire (hH : PolyRaw H) (hB : PolyRaw B) (ht : PolyRaw t) (k x : ℕ)
    {j : α → ℕ} (hj : PolyRaw j) :
    PolyRaw fun a => E.cellWire (H a) (B a) (t a) k (j a) x :=
  PolyRaw.natAdd (E.polyRaw_rowStart hH hB ht) (PolyRaw.natAdd (PolyRaw.const _)
    (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const k) hH) hj)
      (PolyRaw.const _)) (PolyRaw.const x)))

private theorem polyRaw_sitWire (hH : PolyRaw H) (hB : PolyRaw B) (ht : PolyRaw t) (i q : ℕ) :
    PolyRaw fun a => E.sitWire (H a) (B a) (t a) i q :=
  PolyRaw.natAdd (E.polyRaw_rowStart hH hB ht)
    (PolyRaw.natAdd (E.polyRaw_rowWidth hH) (PolyRaw.const _))

-- The loop over the cells of a row, for any raw polynomial-time sources.
private theorem polyRaw_cells (hH : PolyRaw H) (hB : PolyRaw B) (ht : PolyRaw t)
    (r : Polynomial ℕ) (hr : ∀ a, H a ≤ r.eval (bitEncode a).length)
    {S : α → ℕ → ℕ → ℕ → List (ℕ × ℕ)}
    (hS : ∀ k x, PolyRaw fun p : α × ℕ => S p.1 k p.2 x) :
    PolyRaw fun a => (List.range E.KK).flatMap fun k => (List.range (H a)).flatMap fun j =>
      (List.range E.g).map fun x => (E.cellWire (H a) (B a) (t a) k j x, S a k j x) := by
  refine PolyRaw.flatMap_fixed _ fun k _ => ?_
  refine PolyRaw.listFlatMap (f := fun a j => (List.range E.g).map fun x =>
    (E.cellWire (H a) (B a) (t a) k j x, S a k j x)) (PolyRaw.range hH r hr) ?_
  exact PolyRaw.map_fixed _ fun x _ => PolyRaw.pair (E.polyRaw_cellWire hH.comp_fst hB.comp_fst
    ht.comp_fst k x PolyRaw.snd) (hS k x)

private theorem polyRaw_firstRow (hH : PolyRaw H) (hB : PolyRaw B) (ho : PolyRaw o)
    {len : α → ℕ} (hlen : PolyRaw len) {w : α → ℕ → ℕ}
    (hw : PolyRaw fun p : α × ℕ => w p.1 p.2) (u₀ k₀ b₁ b₀ : ℕ)
    (r : Polynomial ℕ) (hr : ∀ a, H a ≤ r.eval (bitEncode a).length) :
    PolyRaw fun a => E.firstRow (H a) (B a) (o a) (len a) (w a) u₀ k₀ b₁ b₀ := by
  have hone : PolyRaw fun a => (o a, o a + 1) :=
    PolyRaw.pair ho (PolyRaw.natAdd ho (PolyRaw.const 1))
  refine PolyRaw.append ?_ (E.polyRaw_cells hH hB (PolyRaw.const 0) r hr
    (S := fun a k j x => inputSources (o a) (len a) (w a) k₀ b₁ b₀ k j x) fun k x => ?_)
  · refine PolyRaw.map_fixed _ fun u _ =>
      PolyRaw.pair (E.polyRaw_codeWire hH hB (PolyRaw.const 0) u) ?_
    split_ifs
    exacts [PolyRaw.singleton hone, PolyRaw.nil]
  · have hempty : PolyRaw fun p : α × ℕ => if x = 0 then [(o p.1, o p.1 + 1)] else [] := by
      split_ifs
      exacts [PolyRaw.singleton hone.comp_fst, PolyRaw.nil]
    by_cases hk : k = k₀
    · simp only [inputSources, hk, true_and]
      refine PolyRaw.ifProp (PolyRaw.comp (PolyRaw.pair PolyRaw.snd hlen.comp_fst) PolyRaw.natLt)
        ?_ hempty
      have h1 : PolyRaw fun p : α × ℕ => (o p.1, w p.1 p.2) := PolyRaw.pair ho.comp_fst hw
      split_ifs
      exacts [PolyRaw.singleton h1, PolyRaw.cons hone.comp_fst (PolyRaw.singleton h1), PolyRaw.nil]
    · simpa only [inputSources, hk, false_and, ite_false] using hempty

private theorem polyRaw_cellSources (hH : PolyRaw H) (hB : PolyRaw B) (ho : PolyRaw o)
    (ht : PolyRaw t) (k x i : ℕ) :
    PolyRaw fun p : α × ℕ => E.cellSources (H p.1) (B p.1) (o p.1) (t p.1) k p.2 x i := by
  have hj : PolyRaw fun p : α × ℕ => p.2 := PolyRaw.snd
  have hs := (E.polyRaw_sitWire hH hB ht i E.winLen).comp_fst (γ := ℕ)
  have h1 : PolyRaw fun p : α × ℕ => [(o p.1, E.sitWire (H p.1) (B p.1) (t p.1) i E.winLen)] :=
    PolyRaw.singleton (PolyRaw.pair ho.comp_fst hs)
  have hpu : PolyRaw (E.pu i k) := PolyRaw.of_forall_ge_eq_zero (E.pl i k) _ fun j hj => by
    rw [pu, List.getElem?_eq_none hj, Option.elim_none]
  refine PolyRaw.ifProp (PolyRaw.comp (PolyRaw.pair hj (PolyRaw.const _)) PolyRaw.natLt)
    (PolyRaw.ifProp (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp hj hpu) (PolyRaw.const x))
      PolyRaw.natEq) h1 PolyRaw.nil)
    (PolyRaw.ifProp (PolyRaw.comp (PolyRaw.pair hj (PolyRaw.natAdd (PolyRaw.natSub hH.comp_fst
      (PolyRaw.const _)) (PolyRaw.const _))) PolyRaw.natLt) ?_ ?_)
  · exact PolyRaw.singleton (PolyRaw.pair hs (E.polyRaw_cellWire hH.comp_fst hB.comp_fst
      ht.comp_fst k x (PolyRaw.natAdd (PolyRaw.natSub hj (PolyRaw.const _)) (PolyRaw.const _))))
  · split_ifs
    exacts [h1, PolyRaw.nil]

private theorem polyRaw_nextRow (hH : PolyRaw H) (hB : PolyRaw B) (ho : PolyRaw o)
    (ht : PolyRaw t) (r : Polynomial ℕ) (hr : ∀ a, H a ≤ r.eval (bitEncode a).length) :
    PolyRaw fun a => E.nextRow (H a) (B a) (o a) (t a) := by
  have ht1 : PolyRaw fun a => t a + 1 := PolyRaw.natAdd ht (PolyRaw.const 1)
  refine PolyRaw.append ?_ (PolyRaw.append ?_ (E.polyRaw_cells hH hB ht1 r hr
    (S := fun a k j x => (List.range E.N).flatMap
      (E.cellSources (H a) (B a) (o a) (t a) k j x)) fun k x => ?_))
  · refine PolyRaw.flatMap_fixed _ fun i _ => PolyRaw.map_fixed _ fun q _ =>
      PolyRaw.pair (E.polyRaw_sitWire hH hB ht i q) ?_
    cases q with
    | zero => exact PolyRaw.singleton (PolyRaw.pair ho (E.polyRaw_codeWire hH hB ht _))
    | succ q =>
      exact PolyRaw.singleton (PolyRaw.pair (E.polyRaw_sitWire hH hB ht i q)
        (E.polyRaw_cellWire hH hB ht _ _ (PolyRaw.const _)))
  · refine PolyRaw.map_fixed _ fun u _ => PolyRaw.pair (E.polyRaw_codeWire hH hB ht1 u)
      (PolyRaw.flatMap_fixed _ fun i _ => ?_)
    split_ifs
    exacts [PolyRaw.singleton (PolyRaw.pair ho (E.polyRaw_sitWire hH hB ht i _)), PolyRaw.nil]
  · exact PolyRaw.flatMap_fixed _ fun i _ => E.polyRaw_cellSources hH hB ho ht k x i

/-- **The tableau program is generated in polynomial time.** Fix an encoding of a finite
multi-stack machine and the four codes of the initial (label, state) pair, the input stack and
the two input symbols. Let the height $H$, the first wire $B$, the constant wire $o$, the input
length, the number of steps $T$ and the wire $w(a, j)$ of input bit $j$ be raw polynomial-time in
$a$, with $H(a)$ and $T(a)$ at most $r(|e(a)|)$ for a polynomial $r$ with natural-number
coefficients, where $e$ is the canonical bitstring encoding. Then the tableau program with these
parameters is raw polynomial-time in $a$.

Source: derived here. -/
public theorem polyRaw_tableau (hH : PolyRaw H) (hB : PolyRaw B) (ho : PolyRaw o)
    {len T : α → ℕ} (hlen : PolyRaw len) (hT : PolyRaw T) {w : α → ℕ → ℕ}
    (hw : PolyRaw fun p : α × ℕ => w p.1 p.2) (u₀ k₀ b₁ b₀ : ℕ)
    (r : Polynomial ℕ) (hHr : ∀ a, H a ≤ r.eval (bitEncode a).length)
    (hTr : ∀ a, T a ≤ r.eval (bitEncode a).length) :
    PolyRaw fun a => E.tableau (H a) (B a) (o a) (len a) (w a) u₀ k₀ b₁ b₀ (T a) := by
  refine PolyRaw.append (E.polyRaw_firstRow hH hB ho hlen hw u₀ k₀ b₁ b₀ r hHr) ?_
  refine PolyRaw.listFlatMap (f := fun a t => E.nextRow (H a) (B a) (o a) t)
    (PolyRaw.range hT r hTr) (E.polyRaw_nextRow hH.comp_fst hB.comp_fst ho.comp_fst PolyRaw.snd r
      fun p => (hHr p.1).trans (MetaMathlibExt.TM2Composition.eval_mono r ?_))
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

end Generation

end Cslib.Complexity.CookLevin.Situation.Enc
