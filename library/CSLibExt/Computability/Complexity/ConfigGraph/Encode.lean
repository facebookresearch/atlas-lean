/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.ConfigGraph.Window
public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Routines

/-!
# Fixed-width codes of window configurations

A window configuration of radius $S$ is coded as $2S + 1$ *rows*, one per window cell $j$, each
row coded by the same number `rowW k State` of bits. Row $j$ holds bit $j$ of the input head
position (least significant first), for each work tape whether its head is in cell $j$ and the
contents of cell $j$, and, for $j = 0$ only, the control state and the output class. A code
therefore has the fixed length `width k State S = rowW k State * (2S + 1)`, and the codes are
injective as soon as the input head position fits in $2S + 1$ bits (`PosFits`).

Bitstrings of a fixed width are enumerated in the order of a binary counter, least significant bit
first: `cnt w 0` is all `false`, and `nextB` increments a counter, reporting an overflow when it
wraps around (`nextB_cnt`).

## Main definitions

- `Cslib.Complexity.ConfigGraph.enc`, `Cslib.Complexity.ConfigGraph.dec`: a fixed-width code of an
  element of a finite type and its partial inverse.
- `Cslib.Complexity.ConfigGraph.code`: the code of a window configuration.
- `Cslib.Complexity.ConfigGraph.Valid`, `Cslib.Complexity.ConfigGraph.decode`: codes and their
  decoding.
- `Cslib.Complexity.ConfigGraph.cnt`, `Cslib.Complexity.ConfigGraph.nextB`: the binary counter.
-/

@[expose] public section

namespace Cslib.Complexity.ConfigGraph

open Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE (length_bin)
open scoped Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE
open Cslib.Complexity.PSPACEL.Internal.UniversalSim (bitsOfNat)

/-! ### Fixed-width numerals -/

/-- **Bits of a fixed-width numeral.** Bit $j < w$ of `bin w v` is `Nat.testBit v j`. -/
theorem getElem?_bin : ∀ (w v j : ℕ),
    (bin w v)[j]? = if j < w then some (v.testBit j) else none
  | 0, v, j => by simp [bitsOfNat]
  | w + 1, v, 0 => by
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [bitsOfNat, Nat.testBit_zero, h]
  | w + 1, v, j + 1 => by
    simp [bitsOfNat, getElem?_bin w (v / 2) j, Nat.testBit_add_one]

/-- **Fixed-width numerals are injective below the width.** If $a, b < 2^w$ and
`bin w a = bin w b`, then $a = b$. -/
theorem bin_inj {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : bin w a = bin w b) :
    a = b := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < w
  · have h1 : (bin w a)[j]? = (bin w b)[j]? := by rw [h]
    rw [getElem?_bin, getElem?_bin] at h1
    simp only [hj, ↓reduceIte, Option.some.injEq] at h1
    exact h1
  · have hw : 2 ^ w ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- **A number is below its power of two.** $m < 2^m$. -/
theorem lt_two_pow_self' : ∀ m : ℕ, m < 2 ^ m
  | 0 => by norm_num
  | m + 1 => by
    have := lt_two_pow_self' m
    rw [pow_succ]
    omega

/-- **The zero numeral.** `bin w 0` is $w$ times `false`. -/
theorem bin_zero : ∀ w : ℕ, bin w 0 = List.replicate w false
  | 0 => rfl
  | w + 1 => by simp [bitsOfNat, bin_zero w, List.replicate_succ]

/-- **Concatenations of fixed-width blocks.** If every block of $l$ has length $w$, the
concatenation of $l$ has length $w \cdot |l|$. -/
private theorem length_flatten_of_forall {w : ℕ} : ∀ (l : List (List Bool)),
    (∀ y ∈ l, y.length = w) → l.flatten.length = w * l.length
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatten_cons, List.length_append, h a (by simp),
      length_flatten_of_forall l (fun y hy => h y (by simp [hy])), List.length_cons]
    ring

/-- **Blocks of a concatenation.** If every block of $l$ has length $w$ and $j < |l|$, the bits
$wj, \dots, wj + w - 1$ of the concatenation form block $j$. -/
theorem take_drop_flatten {w : ℕ} : ∀ (l : List (List Bool)), (∀ y ∈ l, y.length = w) →
    ∀ (j : ℕ) (hj : j < l.length), ((l.flatten.drop (w * j)).take w) = l[j]
  | [], _, j, hj => by simp at hj
  | a :: l, h, 0, _ => by
    simp only [List.flatten_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by rw [h a (by simp)]), List.take_of_length_le
      (by rw [h a (by simp)])]
  | a :: l, h, j + 1, hj => by
    simp only [List.flatten_cons, List.getElem_cons_succ]
    have ha : a.length = w := h a (by simp)
    rw [show w * (j + 1) = a.length + w * j by rw [ha]; ring, ← List.drop_drop,
      List.drop_left]
    exact take_drop_flatten l (fun y hy => h y (by simp [hy])) j (by simpa using hj)

/-! ### Codes of elements of finite types -/

section Enc

variable {α : Type} [Fintype α]

/-- **Fixed-width code of an element of a finite type.** `enc a` is the binary numeral, least
significant bit first, of the index of $a$ in `Fintype.equivFin α`, padded to `Fintype.card α`
bits. -/
noncomputable def enc (a : α) : List Bool := bin (Fintype.card α) (Fintype.equivFin α a)

/-- **Width of `enc`.** `enc a` has length `Fintype.card α`. -/
@[simp] theorem length_enc (a : α) : (enc a).length = Fintype.card α := by
  simp [enc]

/-- **`enc` is injective.** -/
theorem enc_injective : Function.Injective (enc : α → List Bool) := by
  intro a b h
  have hc := lt_two_pow_self' (Fintype.card α)
  exact (Fintype.equivFin α).injective (Fin.ext (bin_inj (by omega) (by omega) h))

/-- **Decoding.** `dec l = some a` if $l$ is the code of $a$, and `none` if $l$ is not a code. -/
noncomputable def dec (l : List Bool) : Option α := by
  classical
  exact if h : ∃ a : α, enc a = l then some h.choose else none

/-- **Decoding succeeds exactly on codes.** `dec l = some a` if and only if `enc a = l`. -/
theorem dec_eq_some {l : List Bool} {a : α} : dec l = some a ↔ enc a = l := by
  unfold dec
  split_ifs with h
  · constructor
    · intro e
      exact (Option.some.inj e) ▸ h.choose_spec
    · intro e
      exact congrArg some (enc_injective (h.choose_spec.trans e.symm))
  · constructor
    · intro e
      cases e
    · intro e
      exact absurd ⟨a, e⟩ h

/-- **Decoding a code.** `dec (enc a) = some a`. -/
@[simp] theorem dec_enc (a : α) : dec (enc a) = some a :=
  dec_eq_some.mpr rfl

end Enc

/-! ### Codes of window configurations -/

variable {k : ℕ} {State : Type}

/-- **Rows.** A row: a bit of the input head position, for each work tape a head flag and a cell
content, and, in the first row only, the control state and the output class. -/
abbrev Row (k : ℕ) (State : Type) :=
  Bool × (Fin k → Bool × Option Bool) × Option (Option State × Option Bool)

/-- **Row width.** Every row is coded by `rowW k State = Fintype.card (Row k State)` bits. -/
noncomputable def rowW (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  Fintype.card (Row k State)

/-- **Code width.** A window configuration of radius $S$ is coded by
`width k State S = rowW k State * (2S + 1)` bits. -/
noncomputable def width (k : ℕ) (State : Type) [Fintype State] (S : ℕ) : ℕ :=
  rowW k State * (2 * S + 1)

/-- **Row $j$ of a window configuration.** Bit $j$ of the input head position; for each work tape,
whether its head is in cell $j$ and the contents of cell $j$; and the control state and output
class if $j = 0$, `none` otherwise. -/
def rowOf {n S : ℕ} (c : WinCfg k State n S) (j : Fin (2 * S + 1)) : Row k State :=
  (c.inputPos.val.testBit j.val, fun i => (decide (c.workPos i = j), c.workTape i j),
    if j.val = 0 then some (c.state, c.out) else none)

section Codes

variable [Fintype State] {n S : ℕ}

/-- **Code of a window configuration.** The concatenation of the codes `enc (rowOf c j)` of its
rows, $j = 0, \dots, 2S$. -/
noncomputable def code (c : WinCfg k State n S) : List Bool :=
  (List.ofFn fun j => enc (rowOf c j)).flatten

/-- **Codes have a fixed width.** `code c` has length `width k State S`. -/
@[simp] theorem length_code (c : WinCfg k State n S) : (code c).length = width k State S := by
  rw [code, length_flatten_of_forall (w := rowW k State), List.length_ofFn]
  · rfl
  · intro y hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact length_enc _

/-- **The input head position fits.** `PosFits n S` says $n + 1 < 2^{2S+1}$: every input head
position $p \le n + 1$ has a binary numeral of $2S + 1$ bits. -/
def PosFits (n S : ℕ) : Prop := n + 1 < 2 ^ (2 * S + 1)

/-- **A logarithmic radius suffices.** If $\lfloor \log_2 (n + 1) \rfloor \le 2S$, then
`PosFits n S`. -/
theorem posFits_of_log_le (h : Nat.log 2 (n + 1) ≤ 2 * S) : PosFits n S :=
  lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) (n + 1))
    (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **Codes are injective.** If `PosFits n S`, distinct window configurations have distinct
codes. -/
theorem code_injective (h : PosFits n S) :
    Function.Injective (code : WinCfg k State n S → List Bool) := by
  intro c c' e
  have hw : ∀ (d : WinCfg k State n S), ∀ y ∈ List.ofFn (fun j => enc (rowOf d j)),
      y.length = rowW k State := by
    intro d y hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact length_enc _
  have hr : ∀ j : Fin (2 * S + 1), rowOf c j = rowOf c' j := by
    intro j
    have h1 := take_drop_flatten _ (hw c) j.val (by simpa using j.isLt)
    have h2 := take_drop_flatten _ (hw c') j.val (by simpa using j.isLt)
    unfold code at e
    rw [e, h2] at h1
    simp only [List.getElem_ofFn] at h1
    exact enc_injective h1.symm
  have h0 : c.state = c'.state ∧ c.out = c'.out := by
    have := congrArg (fun r : Row k State => r.2.2) (hr ⟨0, by omega⟩)
    simpa [rowOf] using this
  obtain ⟨hs, hcl⟩ := h0
  refine (fun hp ht hh => winCfg_ext hs hcl hp hh ht) ?_ ?_ ?_
  · apply Fin.ext
    refine Nat.eq_of_testBit_eq fun j => ?_
    by_cases hj : j < 2 * S + 1
    · have := hr ⟨j, hj⟩
      simp only [rowOf, Prod.mk.injEq] at this
      exact this.1
    · have hp : 2 ^ (2 * S + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1 := c.inputPos.isLt
      have h2 := c'.inputPos.isLt
      unfold PosFits at h
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  · funext i j
    have := hr j
    simp only [rowOf, Prod.mk.injEq] at this
    exact congrArg Prod.snd (congrFun this.2.1 i)
  · funext i
    have := hr (c.workPos i)
    simp only [rowOf, Prod.mk.injEq] at this
    have h3 := congrArg Prod.fst (congrFun this.2.1 i)
    exact (of_decide_eq_true (h3.symm.trans (decide_eq_true rfl))).symm

/-- **Valid codes.** `Valid k State n S l` says that $l$ is the code of a window configuration. -/
def Valid (k : ℕ) (State : Type) [Fintype State] (n S : ℕ) (l : List Bool) :
    Prop :=
  ∃ c : WinCfg k State n S, code c = l

/-- **Deciding validity**, classically. The validity routine states its result as
`decide (Valid k State n S l)` with this instance. -/
noncomputable instance instDecidablePredValid (n S : ℕ) : DecidablePred (Valid k State n S) :=
  Classical.decPred _

/-- **Decoding window configurations.** `decode l` is a window configuration with code $l$ if $l$
is valid, and `none` otherwise. -/
noncomputable def decode (l : List Bool) : Option (WinCfg k State n S) := by
  classical
  exact if h : Valid k State n S l then some h.choose else none

/-- **Valid codes decode.** If $l$ is valid, `decode l = some c` for a window configuration $c$
with `code c = l`. -/
theorem decode_of_valid {l : List Bool} (h : Valid k State n S l) :
    ∃ c : WinCfg k State n S, decode l = some c ∧ code c = l := by
  refine ⟨h.choose, ?_, h.choose_spec⟩
  unfold decode
  split
  · rfl
  · contradiction

/-- **Decoding a code.** If `PosFits n S`, then `decode (code c) = some c`. -/
theorem decode_code (h : PosFits n S) (c : WinCfg k State n S) : decode (code c) = some c := by
  obtain ⟨c', hd, hc'⟩ := decode_of_valid (⟨c, rfl⟩ : Valid k State n S (code c))
  rw [hd, code_injective h hc']

/-- **Few window configurations.** If `PosFits n S`, there are at most $2^{w}$ window
configurations, where $w$ = `width k State S`. -/
theorem card_wcfg_le_two_pow (h : PosFits n S) :
    Fintype.card (WinCfg k State n S) ≤ 2 ^ width k State S := by
  have hinj : Function.Injective (fun c : WinCfg k State n S => fun j : Fin (width k State S) =>
      (code c)[j.val]'(by rw [length_code]; exact j.isLt)) := by
    intro c c' e
    apply code_injective h
    apply List.ext_getElem (by rw [length_code, length_code])
    intro j h1 h2
    have := congrFun e ⟨j, by rwa [length_code] at h1⟩
    exact this
  have := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this

end Codes

/-! ### Input head positions and input symbols -/

/-- **Code of an optional bit.** `optBits none = [false, false]` and
`optBits (some b) = [true, b]`. -/
def optBits : Option Bool → List Bool
  | none => [false, false]
  | some b => [true, b]

/-- **The ruler of radius $S$.** `ruler S` is $S$ times `false`, then `true`, then $S$ times
`false`: one bit per window cell, marking the middle cell. -/
def ruler (S : ℕ) : List Bool := List.replicate S false ++ true :: List.replicate S false

/-- **Length of the ruler.** `ruler S` has $2S + 1$ bits. -/
@[simp] theorem length_ruler (S : ℕ) : (ruler S).length = 2 * S + 1 := by
  simp [ruler]
  omega

/-! ### The binary counter -/

/-- **The binary counter.** `cnt w i = bin w i`: the $w$-bit numeral of $i$, least significant bit
first. -/
def cnt (w i : ℕ) : List Bool := bin w i

/-- **Incrementing the counter.** `nextB l` increments the numeral $l$ (least significant bit first)
and reports whether it overflowed: `nextB [] = ([], true)`,
`nextB (false :: l) = (true :: l, false)` and
`nextB (true :: l) = (false :: (nextB l).1, (nextB l).2)`. -/
def nextB : List Bool → List Bool × Bool
  | [] => ([], true)
  | false :: l => (true :: l, false)
  | true :: l => (false :: (nextB l).1, (nextB l).2)

/-- **The first counter value.** `cnt w 0` is $w$ times `false`. -/
theorem cnt_zero (w : ℕ) : cnt w 0 = List.replicate w false := bin_zero w

/-- **Width of the incremented counter.** `(nextB l).1` has the length of $l$. -/
@[simp] theorem length_nextB : ∀ l : List Bool, (nextB l).1.length = l.length
  | [] => rfl
  | false :: _ => rfl
  | true :: l => by simp [nextB, length_nextB l]

/-- **The counter counts.** For $i < 2^w$, incrementing `cnt w i` gives `cnt w (i + 1)` without
overflow if $i + 1 < 2^w$, and wraps to `cnt w 0` with overflow otherwise. -/
theorem nextB_cnt {w i : ℕ} (hi : i < 2 ^ w) :
    nextB (cnt w i) = if i + 1 < 2 ^ w then (cnt w (i + 1), false) else (cnt w 0, true) := by
  unfold cnt
  induction w generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst this
    simp [bitsOfNat, nextB]
  | succ w ih =>
    have hp : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have h1 : i + 1 < 2 ^ (w + 1) := by omega
      have e1 : (i + 1) / 2 = i / 2 := by omega
      have e2 : (i + 1) % 2 = 1 := by omega
      simp only [h1, ↓reduceIte]
      simp [bitsOfNat, nextB, h, e1, e2]
    · have ih' := ih (by omega : i / 2 < 2 ^ w)
      have e1 : (i + 1) / 2 = i / 2 + 1 := by omega
      have e2 : (i + 1) % 2 = 0 := by omega
      have hb : bin (w + 1) i = true :: bin w (i / 2) := by simp [bitsOfNat, h]
      rw [hb]
      simp only [nextB]
      rw [ih']
      by_cases hc : i / 2 + 1 < 2 ^ w
      · have h1 : i + 1 < 2 ^ (w + 1) := by omega
        simp only [hc, h1, ↓reduceIte]
        simp [bitsOfNat, e1, e2]
      · have h1 : ¬ i + 1 < 2 ^ (w + 1) := by omega
        simp only [hc, h1, ↓reduceIte]
        simp [bitsOfNat]

/-- **The counter enumerates every bitstring.** Every bitstring $l$ is `cnt l.length i` for some
$i < 2^{|l|}$. -/
theorem exists_cnt : ∀ l : List Bool, ∃ i < 2 ^ l.length, cnt l.length i = l
  | [] => ⟨0, by simp, rfl⟩
  | b :: l => by
    obtain ⟨i, hi, e⟩ := exists_cnt l
    refine ⟨2 * i + (if b then 1 else 0), ?_, ?_⟩
    · rw [List.length_cons, pow_succ]
      split_ifs <;> omega
    · unfold cnt at e ⊢
      rw [List.length_cons]
      simp only [bitsOfNat]
      have e1 : (2 * i + (if b then 1 else 0)) / 2 = i := by split_ifs <;> omega
      rw [e1, e]
      cases b <;> simp

end Cslib.Complexity.ConfigGraph
