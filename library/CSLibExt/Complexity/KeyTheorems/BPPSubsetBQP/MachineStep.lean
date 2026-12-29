/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.BPPSubsetBQP.LayeredCircuit
public import CSLibExt.Computability.Complexity.CookLevin.Situation

/-!
# Translating a machine transition table into a circuit layer

One-hot wires record the finite control and the symbol at each bounded stack depth. The unique
matching situation selects the next control and the source of each new stack cell.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP

section

open Turing Cslib.Complexity.CookLevin.Situation

namespace Tableau

variable {M : FinTM2} (E : Enc M)

/-- One conjunctive gate selects a row of the finite control table using one-hot state and cells. -/
def matchesSituation (i : ℕ) (state : ℕ → Bool) (cell : ℕ → ℕ → ℕ → Bool) : Bool :=
  state (E.la i) && (List.range E.KK).all fun k =>
    (List.range (depth M)).all fun j => cell k j (E.wa i k j)

/-- On a reachable-alphabet configuration, the finite control and window tests match exactly the
machine's situation index. -/
theorem matchesSituation_iff {E : Enc M} {c : M.Cfg} (hc : E.Good c) {i : ℕ} (hi : i < E.N) :
    matchesSituation E i (fun a => decide (a = E.code c))
      (fun k j b => decide (b = E.cell c k j)) = true ↔ i = E.sitIdx c := by
  simp only [matchesSituation, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨hs, ht⟩
    exact E.sit_inj c hc hi hs ht
  · rintro rfl
    exact (E.sitIdx_spec c hc).2

/-- Select a payload by disjoining the matching situation indicators. -/
def selected (state : ℕ → Bool) (cell : ℕ → ℕ → ℕ → Bool) (payload : ℕ → Bool) : Bool :=
  (List.range E.N).any fun i => matchesSituation E i state cell && payload i

/-- Disjoining the gated payloads returns the payload of the unique matching situation. -/
theorem selected_correct (c : M.Cfg) (hc : E.Good c) (f : ℕ → Bool) :
    selected E (fun a => decide (a = E.code c)) (fun k j b => decide (b = E.cell c k j)) f =
      f (E.sitIdx c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [selected, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨i, hi, he, hf⟩
    rwa [(matchesSituation_iff hc hi).mp he] at hf
  · intro hf
    have hi := (E.sitIdx_spec c hc).1
    exact ⟨_, hi, (matchesSituation_iff hc hi).mpr rfl, hf⟩

/-- Select a newly pushed symbol, a surviving old cell, or the empty-cell indicator. -/
def sourceCell (H i k j b : ℕ) (cell : ℕ → ℕ → ℕ → Bool) : Bool :=
  if j < E.pl i k then decide (b = E.pu i k j)
  else if j < H - max (E.pl i k) (E.cn i k) + E.pl i k then cell k (j - E.pl i k + E.cn i k) b
  else decide (b = 0)

/-- On one-hot input, the shifted or newly pushed source has the symbol code of the next table
row. -/
theorem sourceCell_correct (H i k j b : ℕ) (old : ℕ → ℕ → ℕ) :
    sourceCell E H i k j b (fun v w u => decide (u = old v w)) =
      decide (b = E.tabRow H i old k j) := by
  unfold sourceCell Enc.tabRow
  by_cases hp : j < E.pl i k
  · simp [hp]
  · by_cases hj : j < H - max (E.pl i k) (E.cn i k) + E.pl i k <;> simp [hp, hj]

/-- The next layer uses the control and window bits of the previous row to select each payload. -/
def layer (H : ℕ) (state : ℕ → Bool) (cell : ℕ → ℕ → ℕ → Bool) :
    (ℕ → Bool) × (ℕ → ℕ → ℕ → Bool) :=
  (fun u => selected E state cell (fun i => decide (u = E.na i)),
   fun k j b => selected E state cell (fun i => sourceCell E H i k j b cell))

/-- One Boolean layer agrees with a machine step on every stored control and cell indicator within
the height bound. -/
theorem layer_correct (H : ℕ) (s : List (M.Γ M.k₀)) (t : ℕ)
    (hh : ∀ k, ((runI M (initList M s) t).stk k).length ≤ H - depth M) :
    let c := runI M (initList M s) t
    let c' := runI M (initList M s) (t + 1)
    let out := layer E H (fun u => decide (u = E.code c)) (fun k j b => decide (b = E.cell c k j))
    (∀ u, out.1 u = decide (u = E.code c')) ∧
      ∀ k < E.KK, ∀ j < H, ∀ b, out.2 k j b = decide (b = E.cell c' k j) := by
  dsimp only
  obtain ⟨_, _, _, hn, hc⟩ := E.table_agree_run H s t hh
  have good := E.run_good s t
  constructor
  · intro u
    simp only [layer, selected_correct E _ good, hn]
  · intro k hk j hj b
    simp only [layer, selected_correct E _ good, sourceCell_correct, hc k hk j hj]

/-- Two assignments agreeing on the stored rows give identical situation tests. -/
theorem matchesSituation_congr {H : ℕ} (hd : depth M ≤ H) (i : ℕ)
    (st : ℕ → Bool) {a b : ℕ → ℕ → ℕ → Bool}
    (h : ∀ k < E.KK, ∀ j < H, ∀ u, a k j u = b k j u) :
    matchesSituation E i st a = matchesSituation E i st b := by
  apply Bool.eq_iff_iff.mpr
  simp only [matchesSituation, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine and_congr_right fun _ => ⟨fun ha k hk j hj => ?_, fun hb k hk j hj => ?_⟩
  · rw [← h k hk j (hj.trans_le hd)]
    exact ha k hk j hj
  · rw [h k hk j (hj.trans_le hd)]
    exact hb k hk j hj

/-- Boolean predicates for the control and the stack cells of a row, intended to be one-hot; the
type does not require this (see `encodeRow`). -/
abbrev Bits := (ℕ → Bool) × (ℕ → ℕ → ℕ → Bool)

/-- Two row stores coincide on all represented control bits and bounded stack cells. -/
def Agree (H : ℕ) (v w : Bits) : Prop :=
  v.1 = w.1 ∧ ∀ k < E.KK, ∀ j < H, ∀ b, v.2 k j b = w.2 k j b

/-- One-hot Boolean data for a machine configuration. -/
def encodeRow (c : M.Cfg) : Bits :=
  (fun u => decide (u = E.code c), fun k j b => decide (b = E.cell c k j))

/-- Agreement on the bounded row suffices for agreement after a layer when the height covers the
read window. -/
theorem layer_congr {H : ℕ} (hd : depth M ≤ H) {v w : Bits} (h : Agree E H v w) :
    Agree E H (layer E H v.1 v.2) (layer E H w.1 w.2) := by
  obtain ⟨h₁, h₂⟩ := h
  have hm (i : ℕ) : matchesSituation E i v.1 v.2 = matchesSituation E i w.1 w.2 := by
    rw [h₁]; exact matchesSituation_congr E hd i _ h₂
  refine ⟨?_, ?_⟩
  · funext u
    simp only [layer, selected, hm]
  · intro k hk j _ b
    have he (i : ℕ) : sourceCell E H i k j b v.2 = sourceCell E H i k j b w.2 := by
      unfold sourceCell
      split
      · rfl
      · rename_i hp
        split
        · rename_i hj
          exact h₂ k hk _ (E.tabRow_reads_lt H i k j (by omega) hj) _
        · rfl
    simp only [layer, selected, hm, he]

/-- Apply the Boolean row update for the specified number of steps. -/
def runLayers (H : ℕ) (v : Bits) : ℕ → Bits
  | 0 => v
  | n + 1 => let w := runLayers H v n; layer E H w.1 w.2

/-- Forward evaluation, not a guessed satisfying assignment: every row represents the real run. -/
theorem runLayers_correct (s : List (M.Γ M.k₀)) (T t : ℕ) (ht : t ≤ T) :
    let H := capH s.length T (depth M)
    Agree E H (runLayers E H (encodeRow E (initList M s)) t)
      (encodeRow E (runI M (initList M s) t)) := by
  dsimp only
  induction t with
  | zero => exact ⟨rfl, fun _ _ _ _ _ => rfl⟩
  | succ t ih =>
    have hb : t ≤ T := by omega
    obtain ⟨h₁, h₂⟩ := layer_congr E (depth_le_capH M s.length T) (ih hb)
    obtain ⟨hs, hc⟩ := layer_correct E _ s t (capH_height s le_rfl hb)
    exact ⟨h₁.trans (funext hs), fun k hk j hj b => (h₂ k hk j hj b).trans (hc k hk j hj b)⟩

/-- After the time bound for a one-symbol output, the top output-cell indicators encode exactly
that symbol. -/
theorem runLayers_halt (s : List (M.Γ M.k₀)) (o : M.Γ M.k₁) {p T : ℕ}
    (h : TM2OutputsInTime M s (some [o]) p) (ht : p ≤ T) (b : ℕ) :
    let H := capH s.length T (depth M)
    (runLayers E H (encodeRow E (initList M s)) T).2 (E.kc M.k₁) 0 b = decide (b =
        E.enc M.k₁ o) := by
  have hr := (runLayers_correct E s T T le_rfl).2 (E.kc M.k₁) (E.kc_lt M.k₁) 0
    (by simp [capH]) b
  rw [runI_haltList M s [o] h ht] at hr
  change _ = decide (b = E.cell (haltList M [o]) (E.kc M.k₁) 0) at hr
  rw [E.cell_kc] at hr
  simpa [haltList] using hr

/-- Two effective symbols of one stack have equal numerical codes exactly when the symbols agree.
-/
theorem enc_inj_eff {k : M.K} {a b : M.Γ k} (ha : ∃ i, E.dec k i = a)
    (hb : ∃ i, E.dec k i = b) : E.enc k a = E.enc k b ↔ a = b := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  constructor
  · simp only [E.enc_dec, Nat.add_right_cancel_iff]
    intro he
    rw [Fin.ext he]
  · exact congrArg _

end Tableau

end

section

open Nand Tableau Turing Cslib.Complexity.CookLevin.Situation

namespace Compiler

/-- Possible inputs to the fixed situation-selection formula of a verifier. -/
inductive Port (M : FinTM2) (E : Enc M) where
  | const : Bool → Port M E
  | label : Fin E.N → Port M E
  | cell : Fin E.N → Fin E.KK → Fin (depth M) → Port M E
  | payload : Fin E.N → Port M E

namespace FormulaLogic
variable {ι α : Type}

/-- Conjunction expressed with binary NAND. -/
def andF (a b : Formula ι) : Formula ι := let c := a.nand b; c.nand c
/-- Disjunction expressed with binary NAND. -/
def orF (a b : Formula ι) : Formula ι := (a.nand a).nand (b.nand b)

/-- Conjoin a finite list of formulas, using the designated true input for the empty list. -/
def allF (one : Formula ι) (f : α → Formula ι) (l : List α) : Formula ι :=
  l.foldr (fun j acc => andF (f j) acc) one

/-- Disjoin a finite list of formulas, using the designated false input for the empty list. -/
def anyF (zero : Formula ι) (f : α → Formula ι) (l : List α) : Formula ι :=
  l.foldr (fun j acc => orF (f j) acc) zero

/-- The NAND formula for conjunction evaluates to Boolean conjunction. -/
@[simp] theorem eval_andF (v : ι → Bool) (a b : Formula ι) :
    (andF a b).eval v = (a.eval v && b.eval v) := by simp [andF, Formula.eval]
/-- The NAND formula for disjunction evaluates to Boolean disjunction. -/
@[simp] theorem eval_orF (v : ι → Bool) (a b : Formula ι) :
    (orF a b).eval v = (a.eval v || b.eval v) := by simp [orF, Formula.eval]

/-- Folding conjunction with a true terminator tests every entry of the list. -/
theorem eval_allF (v : ι → Bool) {one : Formula ι} (h : one.eval v = true) (f : α → Formula ι)
    (l : List α) : (allF one f l).eval v = l.all (fun j => (f j).eval v) := by
  induction l with
  | nil => exact h
  | cons i l ih => change (andF (f i) (allF one f l)).eval v = _; simp [ih, List.all_cons]

/-- Folding disjunction with a false terminator tests whether any entry of the list holds. -/
theorem eval_anyF (v : ι → Bool) {zero : Formula ι} (h : zero.eval v = false) (f : α → Formula ι)
    (l : List α) : (anyF zero f l).eval v = l.any (fun j => (f j).eval v) := by
  induction l with
  | nil => exact h
  | cons i l ih => change (orF (f i) (anyF zero f l)).eval v = _; simp [ih, List.any_cons]

end FormulaLogic
open FormulaLogic
variable {M : FinTM2} (E : Enc M)

/-- Disjoin the payloads of matching situations; exactly one situation matches a real run. -/
def rowFormula : Formula (Port M E) :=
  anyF (.pin (.const false)) (fun i => andF
    (andF (.pin (.label i)) (allF (.pin (.const true)) (fun k =>
      allF (.pin (.const true)) (fun j => .pin (.cell i k j)) (List.finRange _)) (List.finRange _)))
    (.pin (.payload i))) (List.finRange _)

/-- Interpret the pins using an old row and one payload bit per situation. -/
def portValue (st : ℕ → Bool) (cs : ℕ → ℕ → ℕ → Bool) (f : ℕ → Bool) : Port M E → Bool
  | .const b => b
  | .label i => st (E.la i)
  | .cell i k j => cs k j (E.wa i k j)
  | .payload i => f i

/-- The fixed row formula computes the disjunction of payloads gated by their matching situations.
-/
theorem rowFormula_correct (st : ℕ → Bool) (cs : ℕ → ℕ → ℕ → Bool) (f : ℕ → Bool) :
    (rowFormula E).eval (portValue E st cs f) = selected E st cs f := by
  let V := portValue E st cs f
  have h₁ : (Formula.pin (.const true)).eval V = true := rfl
  have h₀ : (Formula.pin (.const false)).eval V = false := rfl
  change (rowFormula E).eval V = _
  unfold rowFormula selected matchesSituation
  simp only [eval_anyF V h₀, eval_andF, eval_allF V h₁, Formula.eval, V, portValue]
  conv_rhs => simp only [← List.map_coe_finRange_eq_range, List.all_map, List.any_map]
  rfl

end Compiler

end

section

open Turing Cslib.Complexity.CookLevin.Situation Nand Tableau
namespace Compiler
variable {M : FinTM2} (E : Enc M)

/-- Label fields, then one symbol indicator per stack and symbol code. Repeat for each depth. -/
def stride := E.A0 + E.KK * E.g
/-- Index of the symbol indicator for stack, depth, and symbol code. -/
def col (k j b : ℕ) := j * stride E + (E.A0 + k * E.g + b)

/-- There is at least one field per stack depth since the machine has a control code. -/
theorem stride_pos : 0 < stride E := Nat.lt_of_lt_of_le E.A0_pos (Nat.le_add_right ..)

/-- A stack and symbol field with in-range coordinates lies within one block of fields. -/
theorem slot_lt {k b : ℕ} (hk : k < E.KK) (hb : b < E.g) : E.A0 + k * E.g + b < stride E := by
  have h := Nat.mul_le_mul_right E.g (show k + 1 ≤ E.KK by omega)
  rw [Nat.succ_mul] at h
  unfold stride; omega

/-- An in-range stack, depth and symbol triple addresses a field strictly within the allocated
row. -/
theorem col_lt {k j b H : ℕ} (hk : k < E.KK) (hj : j < H) (hb : b < E.g) :
    col E k j b < H * stride E := by
  have h := Nat.mul_le_mul_right (stride E) (show j + 1 ≤ H by omega)
  rw [Nat.succ_mul] at h
  have h' := slot_lt E hk hb
  unfold col; omega

/-- Field number within the block at a given depth. -/
def roleS (z : ℕ) := z % stride E
/-- Stack number of a cell field. -/
def roleK (z : ℕ) := (roleS E z - E.A0) / E.g
/-- Symbol code of a cell field. -/
def roleB (z : ℕ) := (roleS E z - E.A0) % E.g
/-- Stack depth of a field. -/
def roleJ (z : ℕ) := z / stride E

/-- Read one control or cell bit from the one-hot row. -/
def flatten (r : Bits) (z : ℕ) :=
  if roleS E z < E.A0 then r.1 (roleS E z) else r.2 (roleK E z) (roleJ E z) (roleB E z)

/-- Reading an in-range control address retrieves the corresponding control indicator. -/
theorem flatten_ctrl (r : Bits) {u : ℕ} (hu : u < E.A0) : flatten E r u = r.1 u := by
  simp [flatten, roleS, Nat.mod_eq_of_lt (hu.trans_le (Nat.le_add_right ..) : u < stride E), hu]

/-- Flattening the row and reading a cell address retrieves that stack, depth and symbol bit. -/
theorem flatten_col (r : Bits) {k b : ℕ} (hk : k < E.KK) (hb : b < E.g) (j : ℕ) :
    flatten E r (col E k j b) = r.2 k j b := by
  have hs := slot_lt E hk hb
  have h₁ : roleS E (col E k j b) = E.A0 + k * E.g + b := by
    simp [roleS, col, Nat.mod_eq_of_lt hs]
  have quotient (a m b : ℕ) (hm : 0 < m) (hb : b < m) : (a * m + b) / m = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hb, Nat.zero_add]
  have h₂ : roleJ E (col E k j b) = j := quotient _ _ _ (stride_pos E) hs
  have h₃ : E.A0 + k * E.g + b - E.A0 = k * E.g + b := by omega
  simp [flatten, roleK, roleB, h₁, h₂, h₃, quotient k _ b E.g_pos hb,
    Nat.mod_eq_of_lt hb, show ¬ E.A0 + k * E.g + b < E.A0 by omega]

end Compiler

end

section

open Turing Nand Tableau Cslib.Complexity.CookLevin.Situation
namespace Compiler
variable {M : FinTM2} (E : Enc M)

/-- Source of one payload bit, specialized to the output coordinate and situation. -/
def payloadSrc (H z i : ℕ) : Source :=
  if roleS E z < E.A0 then .literal (decide (roleS E z = E.na i))
  else let k := roleK E z
  let b := roleB E z
  let j := roleJ E z
       if j < E.pl i k then .literal (decide (b = E.pu i k j))
       else if j < H - max (E.pl i k) (E.cn i k) + E.pl i k then
         .prev (col E k (j - E.pl i k + E.cn i k) b)
       else .literal (decide (b = 0))

/-- Resolve every formula pin into a constant or a previous-row field. -/
def rowSrc (H z : ℕ) : Port M E → Source
  | .const b => .literal b
  | .label i => .prev (E.la i)
  | .cell i k j => .prev (col E k j (E.wa i k j))
  | .payload i => payloadSrc E H z i

/-- Decoding a cell field after the control fields gives an in-range stack index. -/
theorem roleK_lt (z : ℕ) (hz : E.A0 ≤ roleS E z) : roleK E z < E.KK := by
  have hs : roleS E z < E.A0 + E.KK * E.g := Nat.mod_lt _ (stride_pos E)
  apply (Nat.div_lt_iff_lt_mul E.g_pos).2
  omega

/-- Decoding the symbol part of an address gives an in-range symbol code. -/
theorem roleB_lt (z : ℕ) : roleB E z < E.g := Nat.mod_lt _ E.g_pos

/-- Fixed-template grid realizing the verifier update at a bounded stack height. -/
def grid (H : ℕ) (hH : depth M < H) : Grid (Port M E) where
  form := rowFormula E
  width := H * stride E
  src := rowSrc E H
  fit := by
    intro z hz port z' he
    have hbase : stride E ≤ H * stride E := by
      simpa using Nat.mul_le_mul_right (stride E) (show 1 ≤ H by omega)
    cases port with
    | const b => cases he
    | label i => cases he; exact (E.la_lt _).trans_le ((Nat.le_add_right ..).trans hbase)
    | cell i k j => cases he; exact col_lt E k.isLt (j.isLt.trans hH) (E.wa_lt ..)
    | payload i =>
      simp only [rowSrc, payloadSrc] at he
      split at he
      · cases he
      · rename_i hc
        split at he
        · cases he
        · rename_i hj
          split at he
          · rename_i hh
            cases he
            exact col_lt E (roleK_lt E z (by omega)) (E.tabRow_reads_lt H i _ _ (by omega) hh)
                (roleB_lt E z)
          · cases he

/-- Evaluation of the physically routed row formula agrees with the Boolean update on the
flattened tableau. -/
theorem grid_next (H : ℕ) (hH : depth M < H) (r : Bits) (z : ℕ) :
    (grid E H hH).next (flatten E r) z = flatten E (layer E H r.1 r.2) z := by
  let payload := fun i => if roleS E z < E.A0 then decide (roleS E z = E.na i)
    else sourceCell E H i (roleK E z) (roleJ E z) (roleB E z) r.2
  have hp : (fun p => match rowSrc E H z p with | .literal c => c | .prev u => flatten E r u) =
      portValue E r.1 r.2 payload := by
    funext p; cases p with
    | const => rfl
    | label i => exact flatten_ctrl E r (E.la_lt i)
    | cell i k j => exact flatten_col E r k.isLt (E.wa_lt ..) j
    | payload i =>
      simp only [rowSrc, payloadSrc, portValue, payload, sourceCell]
      by_cases h₁ : roleS E z < E.A0
      · simp [h₁]
      · by_cases h₂ : roleJ E z < E.pl i (roleK E z)
        · simp [h₁, h₂]
        · by_cases h₃ : roleJ E z < H - max (E.pl i (roleK E z)) (E.cn i (roleK E z)) + E.pl i
            (roleK E z)
          · simp only [h₁, h₂, h₃, ite_false, ite_true]
            exact flatten_col E r (roleK_lt E z (by omega)) (roleB_lt E z) _
          · simp [h₁, h₂, h₃]
  trans (rowFormula E).eval (portValue E r.1 r.2 payload)
  · exact congrArg (fun v => (rowFormula E).eval v) hp
  rw [rowFormula_correct]
  by_cases he : roleS E z < E.A0 <;> simp [flatten, layer, payload, he]

end Compiler

end

end MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP
