/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.CookLevin.Situation
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Tableaux of a multi-stack machine as local constraints

A *tableau* for a finite multi-stack machine `M` with encoding `E` (from the Cook–Levin
development) is a row of codes per time step: a (label, state) code `lab t` and, for each stack
number `k` and depth `j < H`, a symbol code `cell t k j` (`0` for an empty cell). `StepOK` says
that row `t + 1` follows from row `t` by the situation tables of `E`: whenever a situation `i`
has the label code and the window of row `t`, row `t + 1` has the next label code of `i` and the
cells of the table-driven row update. These are the only constraints between rows, and each one
is local, which is what makes them expressible in first-order logic.

`tableau_sound`: a tableau whose first row is the initial configuration and whose rows satisfy
`StepOK` is the run of `M`. `tableau_complete`: the run of `M` satisfies `StepOK`. The stack cap
`H` must leave room for the input and `d` cells per step.

The file also records the codes of the initial and of an accepting configuration, and the
bit-by-bit layout of the canonical encoding of a graph `(n, t)`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin

namespace Tableau

open Turing Cslib.Complexity.CookLevin.Situation MetaMathlibExt.BitstringEncoding

variable {M : FinTM2} (E : Enc M)

/-- Stack heights of the run stay below the cap minus the window depth: if
$|s| + (T + 1) d + 1 \le H$ and $t \le T$, every stack of the configuration after $t$ steps of
the idle-extended run on input $s$ has length at most $H - d$. -/
private theorem run_height_le (s : List (M.Γ M.k₀)) {T H t : ℕ}
    (hH : s.length + (T + 1) * depth M + 1 ≤ H) (ht : t ≤ T) (k : M.K) :
    ((runI M (initList M s) t).stk k).length ≤ H - depth M := by
  have h1 := runI_height (initList M s) k t
  have h2 := initList_height s k
  have h3 : t * depth M ≤ T * depth M := Nat.mul_le_mul_right _ ht
  have h4 : (T + 1) * depth M = T * depth M + depth M := Nat.succ_mul _ _
  omega

/-- The table-driven row update at stack number $k$ reads only the cells of the old row at
stack number $k$ and depths below $H$. -/
private theorem tabRow_congr (H i : ℕ) (old old' : ℕ → ℕ → ℕ) (k j : ℕ)
    (h : ∀ j' < H, old k j' = old' k j') : E.tabRow H i old k j = E.tabRow H i old' k j := by
  unfold Enc.tabRow
  split_ifs with h1 h2
  · rfl
  · exact h _ (E.tabRow_reads_lt H i k j (Nat.le_of_not_lt h1) h2)
  · rfl

/-- **Local step constraint of a tableau.** For a Cook–Levin encoding of a machine, a stack cap $H$,
label codes and cell codes, row $t + 1$ follows from row $t$: for every situation $i$ whose label
code is that of row $t$ and whose window codes are the cells of row $t$ below the window depth, the
label code of row $t + 1$ is the next label code of $i$ and every cell of row $t + 1$ at a stack
number below $K$ and depth below $H$ is the table-driven row update of $i$ applied to row $t$. -/
def StepOK (H : ℕ) (lab : ℕ → ℕ) (cell : ℕ → ℕ → ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ i < E.N, E.la i = lab t → (∀ k < E.KK, ∀ j < depth M, E.wa i k j = cell t k j) →
    lab (t + 1) = E.na i ∧ ∀ k < E.KK, ∀ j < H, cell (t + 1) k j = E.tabRow H i (cell t) k j

/-- **Sound tableaux are runs.** If row $0$ of a tableau holds the codes of the initial
configuration on input $s$, the stack cap is at least $|s| + (T + 1) d + 1$ ($d$ the window
depth), and the step constraint holds at every $t < T$, then every row $t \le T$ holds the codes
of the configuration after $t$ steps of the idle-extended run of $M$ on $s$. -/
theorem tableau_sound (s : List (M.Γ M.k₀)) {T H : ℕ}
    (hH : s.length + (T + 1) * depth M + 1 ≤ H) (lab : ℕ → ℕ) (cell : ℕ → ℕ → ℕ → ℕ)
    (h0 : lab 0 = E.code (initList M s))
    (hc0 : ∀ k < E.KK, ∀ j < H, cell 0 k j = E.cell (initList M s) k j)
    (hstep : ∀ t < T, StepOK E H lab cell t) :
    ∀ t ≤ T, lab t = E.code (runI M (initList M s) t) ∧
      ∀ k < E.KK, ∀ j < H, cell t k j = E.cell (runI M (initList M s) t) k j := by
  have hd : depth M ≤ H := by
    have h4 : (T + 1) * depth M = T * depth M + depth M := Nat.succ_mul _ _
    omega
  intro t
  induction t with
  | zero => intro _; exact ⟨h0, hc0⟩
  | succ t ih =>
    intro ht
    obtain ⟨ihl, ihc⟩ := ih (by omega)
    obtain ⟨hi, hl, hw, hn, hc⟩ := E.table_agree_run H s t (run_height_le s hH (by omega))
    obtain ⟨h1, h2⟩ := hstep t (by omega) _ hi (by rw [hl, ihl])
      (fun k hk j hj => by rw [hw k hk j hj, ihc k hk j (by omega)])
    refine ⟨by rw [h1, hn], fun k hk j hj => ?_⟩
    rw [h2 k hk j hj, hc k hk j hj]
    exact tabRow_congr E H _ _ _ k j fun j' hj' => ihc k hk j' hj'

/-- **Runs are sound tableaux.** The codes of the idle-extended run of $M$ on input $s$ satisfy
the step constraint at every $t < T$ when the stack cap is at least $|s| + (T + 1) d + 1$. -/
theorem tableau_complete (s : List (M.Γ M.k₀)) {T H : ℕ}
    (hH : s.length + (T + 1) * depth M + 1 ≤ H) :
    ∀ t < T, StepOK E H (fun t => E.code (runI M (initList M s) t))
      (fun t => E.cell (runI M (initList M s) t)) t := by
  intro t ht
  unfold StepOK
  intro i hi hl hw
  obtain ⟨-, -, -, hn, hc⟩ := E.table_agree_run H s t (run_height_le s hH ht.le)
  obtain rfl := E.sit_inj _ (E.run_good s t) hi hl hw
  exact ⟨hn, hc⟩

-- Codes of a run's configurations are in range: label codes below `A0`, cell codes below `g` and at
-- most the alphabet size of their stack.
theorem code_lt (c : M.Cfg) : E.code c < E.A0 := E.lc_lt _

theorem cell_run_le (s : List (M.Γ M.k₀)) (t k j : ℕ) (hk : k < E.KK) :
    E.cell (runI M (initList M s) t) k j ≤ E.sz (E.kd k) := by
  have _ := hk
  unfold Enc.cell
  rcases h : ((runI M (initList M s) t).stk (E.kd k))[j]? with _ | x
  · exact Nat.zero_le _
  · obtain ⟨n, rfl⟩ := E.run_good s t _ x (List.mem_of_getElem? h)
    simp only [Option.elim_some, E.enc_dec]
    exact n.2

/-- **Code of the initial configuration.** For every input $s$, the label/state code of the initial
configuration on $s$ is the code of the main label with the initial state. -/
theorem code_initList (s : List (M.Γ M.k₀)) :
    E.code (initList M s) = E.lc (some M.main, M.initialState) := rfl

/-- **Cells of the initial configuration.** For an input $s$, a stack number $k < K$ and a depth
$j$, the cell code of the initial configuration on $s$ at stack number $k$ and depth $j$ is the code
of the symbol of $s$ at position $j$, or $0$ if there is none, when $k$ is the number of the input
stack, and $0$ otherwise. -/
theorem cell_initList (s : List (M.Γ M.k₀)) (k j : ℕ) (hk : k < E.KK) :
    E.cell (initList M s) k j =
      if k = E.kc M.k₀ then (s[j]?).elim 0 (E.enc M.k₀) else 0 := by
  split_ifs with h
  · subst h
    rw [E.cell_kc, Enc.initList_k₀]
  · have hne : E.kd k ≠ M.k₀ := fun he => h (by rw [← he, E.kc_kd k hk])
    unfold Enc.cell
    rw [Enc.initList_ne s _ hne]
    rfl

/-- **Acceptance read from the codes.** For an input $s$, a time $t$ and an output symbol $a$ that
is the decoding of some code of the encoding, the configuration after $t$ steps of the
idle-extended run on $s$ is accepting for $a$ if and only if its label/state code is the code of
the halted label with the initial state and its cell code on the output stack at depth $0$ is the
code of $a$. -/
theorem accepts_iff_codes (s : List (M.Γ M.k₀)) (t : ℕ) (acc : M.Γ M.k₁)
    (hacc : ∃ i, E.dec M.k₁ i = acc) :
    Accepts M (runI M (initList M s) t) acc ↔
      E.code (runI M (initList M s) t) = E.lc (none, M.initialState) ∧
        E.cell (runI M (initList M s) t) (E.kc M.k₁) 0 = E.enc M.k₁ acc := by
  obtain ⟨i, rfl⟩ := hacc
  have hg := E.run_good s t
  generalize runI M (initList M s) t = c at hg ⊢
  rw [E.cell_kc]
  unfold Accepts Enc.code
  have hinj : E.lc (c.l, c.var) = E.lc (none, M.initialState) ↔
      c.l = none ∧ c.var = M.initialState := by
    constructor
    · intro h
      have h' := congrArg E.ld h
      rw [E.ld_lc, E.ld_lc] at h'
      exact Prod.mk.inj h'
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
  rw [hinj, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rcases hl : c.stk M.k₁ with _ | ⟨x, l⟩
  · simp [E.enc_dec]
  · obtain ⟨n, rfl⟩ := hg _ x (by rw [hl]; exact List.mem_cons_self ..)
    simp only [List.head?_cons, List.getElem?_cons_zero, Option.elim_some, E.enc_dec,
      Option.some.injEq]
    constructor
    · intro h
      have h' := congrArg (E.enc M.k₁) h
      rwa [E.enc_dec, E.enc_dec] at h'
    · intro h
      rw [Fin.ext (by omega : n.val = i.val)]

/-- Entries of Mathlib's binary encoding of a natural number $n$: position $i$ holds bit $i$ of
$n$ (least significant first) for $i$ below the binary length of $n$, and nothing past it. -/
private theorem getElem?_encodePosNum (p : PosNum) (i : ℕ) :
    (Computability.encodePosNum p)[i]? =
      if i < p.natSize then some ((p : ℕ).testBit i) else none := by
  induction p generalizing i with
  | one => rcases i with _ | i <;> simp [Computability.encodePosNum, PosNum.natSize]
  | bit0 p ih =>
    rcases i with _ | i
    · simp [Computability.encodePosNum, PosNum.natSize, PosNum.cast_bit0]; omega
    · simp [Computability.encodePosNum, PosNum.natSize, PosNum.cast_bit0, ih, Nat.testBit_succ,
        show ((p : ℕ) + p) / 2 = p by omega]
  | bit1 p ih =>
    rcases i with _ | i
    · simp [Computability.encodePosNum, PosNum.natSize, PosNum.cast_bit1]; omega
    · simp [Computability.encodePosNum, PosNum.natSize, PosNum.cast_bit1, ih, Nat.testBit_succ,
        show ((p : ℕ) + p + 1) / 2 = p by omega]

theorem getElem?_encodeNat (n i : ℕ) :
    (Computability.encodeNat n)[i]? = if i < n.size then some (n.testBit i) else none := by
  have key : ∀ m : Num, (Computability.encodeNum m)[i]? =
      if i < m.natSize then some ((m : ℕ).testBit i) else none := by
    intro m
    cases m with
    | zero => simp [Computability.encodeNum, Num.natSize]
    | pos p =>
      simp only [Computability.encodeNum, Num.natSize]
      rw [getElem?_encodePosNum]
      rfl
  have := key (n : Num)
  rw [Num.natSize_to_nat, Num.to_of_nat] at this
  exact this

theorem getD_encodeNat {n i : ℕ} (h : i < n.size) :
    (Computability.encodeNat n).getD i false = n.testBit i := by
  simp only [List.getD_eq_getElem?_getD, getElem?_encodeNat, h, ↓reduceIte, Option.getD_some]

/-- Entries of the self-delimiting form of a bitstring $l$: `true` at even positions and bit
$\lfloor j/2 \rfloor$ of $l$ at odd positions $j < 2|l|$, then `false` at position $2|l|$. -/
private theorem getElem?_delimit (l : List Bool) (j : ℕ) :
    (delimit l)[j]? = if j < 2 * l.length then
      some (if j % 2 = 0 then true else l.getD (j / 2) false)
    else if j = 2 * l.length then some false else none := by
  induction l generalizing j with
  | nil => rcases j with _ | j <;> simp [delimit]
  | cons b l ih =>
    rcases j with _ | _ | j
    · simp [delimit]
    · simp only [delimit, List.getElem?_cons_succ, List.getElem?_cons_zero, List.length_cons,
        show 1 < 2 * (l.length + 1) by omega, ↓reduceIte]
      rfl
    · simp only [delimit, List.getElem?_cons_succ, ih, List.length_cons]
      have h1 : (j + 2) % 2 = j % 2 := by omega
      have h2 : (j + 2) / 2 = j / 2 + 1 := by omega
      rw [h1, h2, List.getD_cons_succ]
      split_ifs <;> first | rfl | omega

/-- Entries of the concatenation of the blocks `[true, b, false]` over a bitstring $t$. -/
private theorem getElem?_blocks (t : List Bool) (j : ℕ) :
    ((t.map fun b => [true, b, false]).flatten)[j]? =
      if j / 3 < t.length then
        some (if j % 3 = 0 then true else if j % 3 = 1 then t.getD (j / 3) false else false)
      else none := by
  induction t generalizing j with
  | nil => simp
  | cons b t ih =>
    rcases j with _ | _ | _ | j
    · simp
    · simp
    · simp
    · simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, ih, List.length_cons]
      have h1 : (j + 3) % 3 = j % 3 := by omega
      have h2 : (j + 3) / 3 = j / 3 + 1 := by omega
      rw [h1, h2, List.getD_cons_succ]
      split_ifs <;> first | rfl | omega

theorem length_blocks (t : List Bool) :
    ((t.map fun b => [true, b, false]).flatten).length = 3 * t.length := by
  induction t with
  | nil => simp
  | cons b t ih => simp [ih]; omega

/-- The canonical encoding of a graph $(n, t)$ is the self-delimiting form of the binary encoding
of $n$ followed by the blocks `[true, b, false]` for the entries $b$ of $t$. -/
private theorem bitEncode_graph (n : ℕ) (t : List Bool) :
    bitEncode ((n, t) : ℕ × List Bool) =
      delimit (Computability.encodeNat n) ++ (t.map fun b => [true, b, false]).flatten := by
  change delimit (Computability.encodeNat n) ++ ((t.map bitEncode).map delimit).flatten = _
  rw [List.map_map]
  rfl

/-- **Bit layout of the canonical encoding of a graph.** For a graph $(n, t)$ and a position $j$:
below $2b$, where $b$ is the number of binary digits of $n$, the bit one at even positions and bit
$\lfloor j/2 \rfloor$ of $n$ at odd positions; the bit zero at position $2b$; then, for each entry
$e$ of $t$, the three bits one, $e$, zero; and nothing past the end. -/
def xLayout (n : ℕ) (t : List Bool) (j : ℕ) : Option Bool :=
  if j < 2 * n.size then some (if j % 2 = 0 then true else n.testBit (j / 2))
  else if j = 2 * n.size then some false
  else if (j - 2 * n.size - 1) / 3 < t.length then
    some (if (j - 2 * n.size - 1) % 3 = 0 then true
      else if (j - 2 * n.size - 1) % 3 = 1 then t.getD ((j - 2 * n.size - 1) / 3) false
      else false)
  else none

theorem getElem?_bitEncode_graph (n : ℕ) (t : List Bool) (j : ℕ) :
    (bitEncode ((n, t) : ℕ × List Bool))[j]? = xLayout n t j := by
  have hlen : (delimit (Computability.encodeNat n)).length = 2 * n.size + 1 := by
    rw [length_delimit, BinaryNatEncoding.length_encodeNat]
  rw [bitEncode_graph]
  unfold xLayout
  rcases Nat.lt_or_ge j (2 * n.size + 1) with h | h
  · rw [List.getElem?_append_left (by rw [hlen]; exact h), getElem?_delimit,
      BinaryNatEncoding.length_encodeNat]
    split_ifs <;> first | rfl | omega | (congr 1; exact getD_encodeNat (by omega))
  · rw [List.getElem?_append_right (by rw [hlen]; exact h), getElem?_blocks, hlen,
      show j - (2 * n.size + 1) = j - 2 * n.size - 1 by omega]
    split_ifs <;> first | rfl | omega

theorem length_bitEncode_graph (n : ℕ) (t : List Bool) :
    (bitEncode ((n, t) : ℕ × List Bool)).length = 2 * n.size + 1 + 3 * t.length := by
  rw [bitEncode_graph, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
    length_blocks]

end Tableau

end MetaMathlibExt.Complexity.KeyTheorems.Fagin
