/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeCircuits.Layered
public import CSLibExt.Computability.Complexity.CookLevin.Situation
public import CSLibExt.Computability.Complexity.PairEncodingConverter

/-!
# The tableau of a multi-stack Turing machine as a layered circuit

For a finite multi-stack Turing machine $M$ with an encoding record $E$ (numbered stacks,
(label, state) codes and finite effective alphabets, from the Cook–Levin development) and a
stack cap $H$, a configuration is written as a row of bits: one bit for each (label, state) code
$u < A_0$, true exactly at the code of the configuration, and one bit for each stack number
$k < K$, depth $j < H$ and symbol code $x < g$, true exactly when the cell of stack $k$ at depth
$j$ has code $x$ (`Tableau.rowOf`).

`Tableau.layer` is a layer (in the sense of `Layer`) with one selector per situation of $E$; it
reproduces one step of $M$ on these rows as long as every stack is at most $H - d$ high, $d$ the
window depth (`Tableau.step_rowOf`, `Tableau.run_rowOf`). This rests on the table-driven step of
`Cslib.Complexity.CookLevin.Situation` (`Enc.table_agree`, `Enc.sit_inj`). The first row of a run
on the canonical encoding of a pair $(x, r)$, with $x$ fixed, is a row of literals of the bits of
$r$ (`Tableau.initLit`, `Tableau.eval_initLit`), and the output bit is read from one cell of the
halted row (`Tableau.rowOf_haltList`).

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§6.1,
  Theorem 6.7 and Remark 6.8)][arora2007complexity]
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeCircuits

open _root_.Turing MetaMathlibExt Cslib.Complexity.CookLevin.Situation Cslib.Complexity.DenseSAT

set_option autoImplicit false

namespace Tableau

variable {M : FinTM2} (E : Enc M)

/-! ### Rows of a configuration -/

/-- **Position of a cell bit.** For an encoding record $E$ with $A_0$ (label, state) codes and
symbol-code bound $g$ and a stack cap $H$, the bit of stack number $k$, depth $j$ and symbol code
$x$ sits at position $A_0 + (kH + j) g + x$ of a row. -/
def pos (H k j x : ℕ) : ℕ := E.A0 + (k * H + j) * E.g + x

/-- **Row width.** For an encoding record $E$ with $A_0$ (label, state) codes, $K$ stacks and
symbol-code bound $g$ and a stack cap $H$, rows have $A_0 + K H g$ bits. -/
def width (H : ℕ) : ℕ := E.A0 + E.KK * H * E.g

/-- **Stack number of a row position.** For a position $p \ge A_0$, the stack number
$\lfloor \lfloor (p - A_0) / g \rfloor / H \rfloor$ of the cell bit at $p$. -/
def kOf (H p : ℕ) : ℕ := (p - E.A0) / E.g / H

/-- **Depth of a row position.** For a position $p \ge A_0$, the depth
$\lfloor (p - A_0) / g \rfloor \bmod H$ of the cell bit at $p$. -/
def jOf (H p : ℕ) : ℕ := (p - E.A0) / E.g % H

/-- **Symbol code of a row position.** For a position $p \ge A_0$, the symbol code
$(p - A_0) \bmod g$ of the cell bit at $p$. -/
def xOf (p : ℕ) : ℕ := (p - E.A0) % E.g

/-- **The one-hot row of a configuration.** For an encoding record $E$, a stack cap $H$ and a
configuration $c$, the bit at a position $p < A_0$ is true exactly when $p$ is the (label, state)
code of $c$, and the bit at a position $p \ge A_0$ is true exactly when the cell of $c$ on the
stack number, at the depth of $p$ has the symbol code of $p$ (code $0$ for an empty cell). -/
def rowOf (H : ℕ) (c : M.Cfg) (p : ℕ) : Bool :=
  if p < E.A0 then decide (E.code c = p)
  else decide (E.cell c (kOf E H p) (jOf E H p) = xOf E p)

private theorem pos_decode {H k j x : ℕ} (hj : j < H) (hx : x < E.g) :
    ¬ pos E H k j x < E.A0 ∧ kOf E H (pos E H k j x) = k ∧ jOf E H (pos E H k j x) = j ∧
      xOf E (pos E H k j x) = x := by
  have e : pos E H k j x - E.A0 = x + (j + k * H) * E.g := by unfold pos; ring_nf; omega
  obtain ⟨h1, h2⟩ := div_mod_add_mul (j + k * H) x E.g hx
  obtain ⟨h3, h4⟩ := div_mod_add_mul k j H hj
  refine ⟨by unfold pos; omega, ?_, ?_, ?_⟩
  · unfold kOf; rw [e, h1, h3]
  · unfold jOf; rw [e, h1, h4]
  · unfold xOf; rw [e, h2]

private theorem rowOf_pos (H : ℕ) (c : M.Cfg) {k j x : ℕ} (hj : j < H) (hx : x < E.g) :
    rowOf E H c (pos E H k j x) = decide (E.cell c k j = x) := by
  obtain ⟨h0, h1, h2, h3⟩ := pos_decode E (k := k) hj hx
  unfold rowOf
  rw [ite_eq_right h0, h1, h2, h3]

private theorem rowOf_code (H : ℕ) (c : M.Cfg) {p : ℕ} (hp : p < E.A0) :
    rowOf E H c p = decide (E.code c = p) := by
  unfold rowOf
  rw [ite_eq_left hp]

/-- **Cell positions fit in a row.** For a stack number $k < K$, a depth $j < H$ and a symbol code
$x < g$, the position of the cell bit is below the row width. -/
theorem pos_lt {H k j x : ℕ} (hk : k < E.KK) (hj : j < H) (hx : x < E.g) :
    pos E H k j x < width E H := by
  have h1 : (k + 1) * H ≤ E.KK * H := Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at h1
  have h2 : (k * H + j + 1) * E.g ≤ E.KK * H * E.g := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at h2
  unfold pos width
  omega

private theorem decode_lt {H p : ℕ} (hp : p < width E H) (hA : ¬ p < E.A0) :
    kOf E H p < E.KK ∧ jOf E H p < H ∧ xOf E p < E.g := by
  have hg := E.g_pos
  have hH : 0 < H := Nat.pos_of_ne_zero fun h => by
    unfold width at hp; rw [h, Nat.mul_zero, Nat.zero_mul] at hp; omega
  have hlt : p - E.A0 < E.g * (H * E.KK) := by
    unfold width at hp
    have : E.KK * H * E.g = E.g * (H * E.KK) := by ring
    omega
  refine ⟨?_, Nat.mod_lt _ hH, Nat.mod_lt _ hg⟩
  unfold kOf
  exact Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul hlt)

/-! ### The layer of the machine -/

/-- **Positions read by a situation.** For a situation $i$ of the encoding record $E$ and a stack
cap $H$, the code bit of the (label, state) code of $i$ and, for every stack number $k < K$ and
depth $j < d$ ($d$ the window depth), the cell bit of $k$, $j$ and the window code of $i$ at
$k$, $j$. -/
def sit (H i : ℕ) : List ℕ :=
  E.la i :: (List.range E.KK).flatMap fun k =>
    (List.range (depth M)).map fun j => pos E H k j (E.wa i k j)

/-- **Terms of the machine layer.** For a position $p$ and a situation $i$: for a code bit
$p < A_0$, true when $p$ is the next (label, state) code of $i$ and false otherwise; for a cell
bit of stack $k$, depth $j$ and code $x$, with $P$ and $n$ the numbers of symbols situation $i$
leaves pushed on and consumes from stack $k$: whether the pushed symbol at depth $j$ has code
$x$ when $j < P$; the cell bit of $k$, depth $j - P + n$ and code $x$ of the current row when
$j < (H - \max(P, n)) + P$; and whether $x = 0$ otherwise. -/
def term (H p i : ℕ) : Term :=
  if p < E.A0 then (if E.na i = p then .on else .off)
  else if jOf E H p < E.pl i (kOf E H p) then
    (if E.pu i (kOf E H p) (jOf E H p) = xOf E p then .on else .off)
  else if jOf E H p < H - max (E.pl i (kOf E H p)) (E.cn i (kOf E H p)) + E.pl i (kOf E H p) then
    .bit (pos E H (kOf E H p) (jOf E H p - E.pl i (kOf E H p) + E.cn i (kOf E H p)) (xOf E p))
  else (if xOf E p = 0 then .on else .off)

/-- **The layer of a machine.** For an encoding record $E$ with $N$ situations and a stack cap
$H$, the layer of width $A_0 + K H g$ with one selector per situation, the selector of $i$ reading
`sit H i`, and the terms `term H`. -/
def layer (H : ℕ) : Layer := ⟨width E H, E.N, sit E H, term E H⟩

/-- **Selectors read inside a row.** If the stack cap $H$ is at least the depth of the machine,
every position read by a selector of the layer is below its width. -/
theorem layer_sit_lt {H : ℕ} (hH : depth M ≤ H) :
    ∀ i < (layer E H).N, ∀ q ∈ (layer E H).sit i, q < (layer E H).W := by
  intro i _ q hq
  simp only [layer, sit, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range] at hq
  rcases hq with rfl | ⟨k, hk, j, hj, rfl⟩
  · have := E.la_lt i
    simp only [layer, width]
    omega
  · exact pos_lt E hk (by omega) (E.wa_lt _ _ _)

/-- **Terms read inside a row.** Every bit position read by a term of the layer is below its width.
-/
theorem layer_term_lt (H : ℕ) :
    ∀ p < (layer E H).W, ∀ i < (layer E H).N, ∀ q, (layer E H).term p i = .bit q →
      q < (layer E H).W := by
  intro p hp i _ q h
  simp only [layer] at hp h ⊢
  unfold term at h
  by_cases hA : p < E.A0
  · rw [ite_eq_left hA] at h
    split_ifs at h
  rw [ite_eq_right hA] at h
  obtain ⟨hk, hj, hx⟩ := decode_lt E hp hA
  by_cases h1 : jOf E H p < E.pl i (kOf E H p)
  · rw [ite_eq_left h1] at h
    split_ifs at h
  rw [ite_eq_right h1] at h
  by_cases h2 : jOf E H p <
      H - max (E.pl i (kOf E H p)) (E.cn i (kOf E H p)) + E.pl i (kOf E H p)
  · rw [ite_eq_left h2] at h
    cases h
    exact pos_lt E hk (E.tabRow_reads_lt H i _ _ (by omega) h2) hx
  · rw [ite_eq_right h2] at h
    split_ifs at h

private theorem any_range_unique (N i₀ : ℕ) (hi : i₀ < N) (f : ℕ → Bool) :
    (List.range N).any (fun i => decide (i = i₀) && f i) = f i₀ := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨i, -, hi'⟩
    rw [Bool.and_eq_true, decide_eq_true_iff] at hi'
    obtain ⟨rfl, h⟩ := hi'
    exact h
  · intro h
    exact ⟨i₀, List.mem_range.2 hi, by rw [Bool.and_eq_true, decide_eq_true_iff]; exact ⟨rfl, h⟩⟩

/-- **Selectors on a row.** A selector is true on the row of a good configuration exactly at the
configuration's situation index. -/
theorem sit_all {H : ℕ} (hH : depth M ≤ H) (c : M.Cfg) (hc : E.Good c) (row : ℕ → Bool)
    (hrow : ∀ p < width E H, row p = rowOf E H c p) {i : ℕ} (hi : i < E.N) :
    (sit E H i).all row = decide (i = E.sitIdx c) := by
  obtain ⟨-, hl', hw'⟩ := E.sitIdx_spec c hc
  have hA : E.la i < width E H := by have := E.la_lt i; unfold width; omega
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  constructor
  · intro h
    have h0 := h (E.la i) (by simp [sit])
    rw [hrow _ hA, rowOf_code E H c (E.la_lt i), decide_eq_true_iff] at h0
    refine E.sit_inj c hc hi h0.symm fun k hk j hj => ?_
    have h1 := h (pos E H k j (E.wa i k j)) (by
      simp only [sit, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inr ⟨k, hk, j, hj, rfl⟩)
    rw [hrow _ (pos_lt E hk (by omega) (E.wa_lt _ _ _)),
      rowOf_pos E H c (by omega) (E.wa_lt _ _ _), decide_eq_true_iff] at h1
    exact h1.symm
  · rintro rfl q hq
    simp only [sit, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range] at hq
    rcases hq with rfl | ⟨k, hk, j, hj, rfl⟩
    · rw [hrow _ hA, rowOf_code E H c (E.la_lt _), decide_eq_true_iff, hl']
    · rw [hrow _ (pos_lt E hk (by omega) (E.wa_lt _ _ _)),
        rowOf_pos E H c (by omega) (E.wa_lt _ _ _), decide_eq_true_iff, hw' k hk j hj]

/-- **The machine layer performs one step.** Let $c$ be a good configuration whose stacks are all
at most $H - d$ high, $d \le H$ the window depth. If a row agrees with the one-hot row of $c$ on
the positions below the width, then the layer update of that row agrees there with the one-hot
row of the step of $M$ at $c$. -/
theorem step_rowOf {H : ℕ} (hH : depth M ≤ H) (c : M.Cfg) (hc : E.Good c)
    (hh : ∀ k, (c.stk k).length ≤ H - depth M) (row : ℕ → Bool)
    (hrow : ∀ p < width E H, row p = rowOf E H c p) {p : ℕ} (hp : p < width E H) :
    (layer E H).step row p = rowOf E H (stepI M c) p := by
  obtain ⟨hN, -, -⟩ := E.sitIdx_spec c hc
  obtain ⟨hcode, hcell⟩ := E.table_agree H c hc hh
  unfold Layer.step
  simp only [layer]
  rw [any_congr_mem fun i hi => by rw [sit_all E hH c hc row hrow (List.mem_range.1 hi)],
    any_range_unique _ _ hN]
  set i₀ := E.sitIdx c
  unfold term
  by_cases hA : p < E.A0
  · rw [ite_eq_left hA, rowOf_code E H _ hA, hcode]
    by_cases h : E.na i₀ = p
    · rw [ite_eq_left h, h]; simp [Term.eval]
    · rw [ite_eq_right h]; simp [Term.eval, h]
  rw [ite_eq_right hA]
  obtain ⟨hk, hj, hx⟩ := decode_lt E hp hA
  unfold rowOf
  rw [ite_eq_right hA, hcell _ hk _ hj]
  unfold Enc.tabRow
  by_cases h1 : jOf E H p < E.pl i₀ (kOf E H p)
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : E.pu i₀ (kOf E H p) (jOf E H p) = xOf E p
    · rw [ite_eq_left h2, h2]; simp [Term.eval]
    · rw [ite_eq_right h2]; simp [Term.eval, h2]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : jOf E H p <
      H - max (E.pl i₀ (kOf E H p)) (E.cn i₀ (kOf E H p)) + E.pl i₀ (kOf E H p)
  · rw [ite_eq_left h2, ite_eq_left h2]
    have hj' := E.tabRow_reads_lt H i₀ _ _ (by omega) h2
    simp only [Term.eval]
    rw [hrow _ (pos_lt E hk hj' hx), rowOf_pos E H c hj' hx]
  · rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : xOf E p = 0
    · rw [ite_eq_left h3, h3]; simp [Term.eval]
    · rw [ite_eq_right h3]; simp [Term.eval, Ne.symm h3]

/-- **The machine layer follows the run.** Let $s$ be an input of $M$, $d \le H$ the window
depth, and suppose that up to time $T$ every stack of the idle-extended run from the initial
configuration on $s$ is at most $H - d$ high. If a row agrees with the one-hot row of the initial
configuration below the width, then for every $t \le T$ the row after $t$ layer updates agrees
there with the one-hot row of the configuration at time $t$. -/
theorem run_rowOf (s : List (M.Γ M.k₀)) {T H : ℕ} (hH : depth M ≤ H)
    (hcap : ∀ t ≤ T, ∀ k, ((runI M (initList M s) t).stk k).length ≤ H - depth M)
    (row₀ : ℕ → Bool) (h₀ : ∀ p < width E H, row₀ p = rowOf E H (initList M s) p) :
    ∀ t ≤ T, ∀ p < width E H,
      (layer E H).run row₀ t p = rowOf E H (runI M (initList M s) t) p
  | 0, _ => h₀
  | t + 1, ht => fun p hp =>
      step_rowOf E hH _ (E.run_good s t) (hcap t (by omega)) _
        (run_rowOf s hH hcap row₀ h₀ t (by omega)) hp

/-! ### The first row -/

/-- **Symbols of the input.** The symbol at a position of an input word built from fixed bits and
$m$ variable bits: no symbol, a fixed bit $b$, or the variable bit $r_i$. -/
inductive InSym (m : ℕ) where
  /-- No symbol (past the end of the word). -/
  | none
  /-- The fixed bit `b`. -/
  | const (b : Bool)
  /-- The variable bit `i`. -/
  | var (i : Fin m)

/-- **Value of an input symbol.** On an assignment $r$ of the variable bits: no symbol, the fixed
bit $b$, or the bit $r_i$. -/
def InSym.eval {m : ℕ} : InSym m → (Fin m → Bool) → Option Bool
  | .none, _ => Option.none
  | .const b, _ => some b
  | .var i, r => some (r i)

/-- **Input symbols of a pair encoding.** For a fixed prefix $P$ and $m$ variable bits, the symbol
at position $j$ of $P$ followed by the blocks $(\mathrm{true}, r_i, \mathrm{false})$, $i < m$: the
bit $P_j$ for $j < |P|$; then, with $j' = j - |P| < 3m$, the variable bit $r_{\lfloor j'/3 \rfloor}$
if $j' \equiv 1 \pmod 3$, true if $j' \equiv 0$ and false if $j' \equiv 2$; and no symbol for
$j' \ge 3m$. -/
def inSym (P : List Bool) (m j : ℕ) : InSym m :=
  if j < P.length then .const (P.getD j false)
  else if h : j - P.length < 3 * m then
    if (j - P.length) % 3 = 1 then .var ⟨(j - P.length) / 3, by omega⟩
    else .const (decide ((j - P.length) % 3 = 0))
  else .none

private theorem getElem?_encSnd (l : List Bool) (j : ℕ) :
    (Converter.encSnd l)[j]? =
      if j < 3 * l.length then
        some (if j % 3 = 1 then l.getD (j / 3) false else decide (j % 3 = 0))
      else Option.none := by
  induction l generalizing j with
  | nil => simp [Converter.encSnd]
  | cons b l ih =>
      have e : Converter.encSnd (b :: l) = true :: b :: false :: Converter.encSnd l := by
        simp [Converter.encSnd]
      rw [e]
      match j with
      | 0 => rw [ite_eq_left (show 0 < 3 * (b :: l).length by simp)]; simp
      | 1 => rw [ite_eq_left (show 1 < 3 * (b :: l).length by simp; omega)]; simp
      | 2 => rw [ite_eq_left (show 2 < 3 * (b :: l).length by simp; omega)]; simp
      | j + 3 =>
          rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ, ih]
          have h1 : (j + 3) % 3 = j % 3 := Nat.add_mod_right j 3
          have h2 : (j + 3) / 3 = j / 3 + 1 := Nat.add_div_right j (by omega)
          rw [h1, h2, List.getD_cons_succ, List.length_cons]
          by_cases hj : j < 3 * l.length
          · rw [ite_eq_left hj, ite_eq_left (show j + 3 < 3 * (l.length + 1) by omega)]
          · rw [ite_eq_right hj, ite_eq_right (show ¬ j + 3 < 3 * (l.length + 1) by omega)]

private theorem getElem?_input (P : List Bool) {m : ℕ} (r : Fin m → Bool) (j : ℕ) :
    (P ++ Converter.encSnd (List.ofFn r))[j]? = (inSym P m j).eval r := by
  unfold inSym
  by_cases hP : j < P.length
  · rw [List.getElem?_append_left hP, ite_eq_left hP, InSym.eval, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hP]
    rfl
  rw [List.getElem?_append_right (by omega), getElem?_encSnd, List.length_ofFn, ite_eq_right hP]
  by_cases h3 : j - P.length < 3 * m
  · rw [ite_eq_left h3, dite_eq_left h3]
    by_cases h1 : (j - P.length) % 3 = 1
    · rw [ite_eq_left h1, ite_eq_left h1, InSym.eval, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn]
      simp [show (j - P.length) / 3 < m by omega]
    · rw [ite_eq_right h1, ite_eq_right h1]
      rfl
  · rw [ite_eq_right h3, dite_eq_right h3]
    rfl

/-- **Literal of a boolean function of one input.** For a function $f$ of one bit and an input
$x_i$, a literal whose value on every assignment $a$ is $f(a_i)$: a constant when $f$ is
constant, $x_i$ when $f$ is the identity and $\lnot x_i$ when $f$ is negation. -/
def litOf {m : ℕ} (f : Bool → Bool) (i : Fin m) : Lit m :=
  match f true, f false with
  | true, true => .const true
  | true, false => .pos i
  | false, true => .neg i
  | false, false => .const false

private theorem eval_litOf {m : ℕ} (f : Bool → Bool) (i : Fin m) (a : Fin m → Bool) :
    (litOf f i).eval a = f (a i) := by
  unfold litOf
  cases h1 : f true <;> cases h2 : f false <;> cases h : a i <;> simp [Lit.eval, h, h1, h2]

/-- **The literals of the first row.** For the encoding record $E$, a stack cap $H$, a fixed
prefix $P$, a number $m$ of variable bits and the map $\iota$ of input bits to input symbols,
the literal of the bit at position $p$ of the one-hot row of the initial configuration on the
input $\iota(P \cdot w)$, where $w$ is the list of blocks $(\mathrm{true}, r_i, \mathrm{false})$:
the code bits and the cells of the other stacks are constants, and a cell bit of the input stack
at depth $j$ is a constant or a literal of the variable bit at position $j$. -/
def initLit (H : ℕ) (P : List Bool) (m : ℕ) (ι : Bool → M.Γ M.k₀) (p : ℕ) : Lit m :=
  if p < E.A0 then .const (decide (E.lc (some M.main, M.initialState) = p))
  else if E.kd (kOf E H p) = M.k₀ then
    match inSym P m (jOf E H p) with
    | .none => .const (decide (0 = xOf E p))
    | .const b => .const (decide (E.enc M.k₀ (ι b) = xOf E p))
    | .var i => litOf (fun b => decide (E.enc M.k₀ (ι b) = xOf E p)) i
  else .const (decide (0 = xOf E p))

private theorem cell_initList (s : List (M.Γ M.k₀)) (k j : ℕ) :
    E.cell (initList M s) k j =
      if E.kd k = M.k₀ then (s[j]?).elim 0 (E.enc M.k₀) else 0 := by
  unfold Enc.cell
  by_cases h : E.kd k = M.k₀
  · rw [ite_eq_left h, h, Enc.initList_k₀]
  · rw [ite_eq_right h, Enc.initList_ne s _ h]
    rfl

/-- **The initial literals.** Evaluating the initial literal at position $p$ on the assignment $r$
gives bit $p$ of the row of the initial configuration on input $\iota(P \cdot \mathrm{enc}(r))$. -/
theorem eval_initLit (H : ℕ) (P : List Bool) {m : ℕ} (ι : Bool → M.Γ M.k₀) (r : Fin m → Bool)
    (p : ℕ) :
    (initLit E H P m ι p).eval r =
      rowOf E H (initList M ((P ++ Converter.encSnd (List.ofFn r)).map ι)) p := by
  unfold initLit rowOf
  by_cases hA : p < E.A0
  · rw [ite_eq_left hA, ite_eq_left hA]
    rfl
  rw [ite_eq_right hA, ite_eq_right hA, cell_initList]
  by_cases hk : E.kd (kOf E H p) = M.k₀
  · rw [ite_eq_left hk, ite_eq_left hk, List.getElem?_map, getElem?_input]
    cases inSym P m (jOf E H p) with
    | none => rfl
    | const b => rfl
    | var i => exact eval_litOf _ i r
  · rw [ite_eq_right hk, ite_eq_right hk]
    rfl

/-! ### The output bit -/

private theorem enc_ofFinTM2_le (k : M.K) (x : M.Γ k) :
    (Enc.ofFinTM2 M).enc k x ≤ (Enc.ofFinTM2 M).sz k := by
  simp only [Enc.ofFinTM2]
  split
  · exact Nat.succ_le_of_lt (Fin.is_lt _)
  · exact Nat.zero_le _

/-- **Symbol codes are below the bound.** The code of every stack symbol is below the symbol-code
bound $g$ of the encoding record of the machine. -/
theorem enc_ofFinTM2_lt (k : M.K) (x : M.Γ k) :
    (Enc.ofFinTM2 M).enc k x < (Enc.ofFinTM2 M).g :=
  Nat.lt_of_le_of_lt (enc_ofFinTM2_le k x) ((Enc.ofFinTM2 M).sz_lt_g k)

private theorem enc_ofFinTM2_inj {k : M.K} {x y : M.Γ k}
    (h : (Enc.ofFinTM2 M).enc k x = (Enc.ofFinTM2 M).enc k y)
    (hx : 0 < (Enc.ofFinTM2 M).enc k x) : x = y := by
  simp only [Enc.ofFinTM2] at h hx
  split_ifs at h hx with h1 h2
  · exact congrArg Subtype.val
      ((symSet M k).equivFin.injective (Fin.ext (Nat.add_right_cancel h)))
  omega

/-- **Reading the output.** Let $E$ be the classical encoding record of $M$, $H > 0$, and let
$\iota$ be an injective map of bits to output symbols. If the halting configuration with output
$\iota(b)$ is good, then its one-hot row has the value $b$ at the bit of the output stack, depth
$0$ and the code of $\iota(\mathrm{true})$. -/
theorem rowOf_haltList {H : ℕ} (hH : 0 < H) (ι : Bool → M.Γ M.k₁) (hι : Function.Injective ι)
    (b : Bool) (hc : (Enc.ofFinTM2 M).Good (haltList M [ι b])) :
    rowOf (Enc.ofFinTM2 M) H (haltList M [ι b])
      (pos (Enc.ofFinTM2 M) H ((Enc.ofFinTM2 M).kc M.k₁) 0
        ((Enc.ofFinTM2 M).enc M.k₁ (ι true))) = b := by
  set E := Enc.ofFinTM2 M
  have hstk : (haltList M [ι b]).stk M.k₁ = [ι b] := by simp [haltList]
  rw [rowOf_pos E H _ hH (enc_ofFinTM2_lt _ _), E.cell_kc, hstk]
  have e : ([ι b][0]?).elim 0 (E.enc M.k₁) = E.enc M.k₁ (ι b) := rfl
  rw [e]
  cases b with
  | true => exact decide_eq_true rfl
  | false =>
      refine decide_eq_false fun h => ?_
      obtain ⟨n, hn⟩ := hc M.k₁ (ι false) (by rw [hstk]; simp)
      have hpos : 0 < E.enc M.k₁ (ι false) := by rw [← hn, E.enc_dec]; omega
      exact absurd (hι (enc_ofFinTM2_inj h hpos)) (by simp)

end Tableau

end Cslib.Complexity.PolyTimeCircuits
