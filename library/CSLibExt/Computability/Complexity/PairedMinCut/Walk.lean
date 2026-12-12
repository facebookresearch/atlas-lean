/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PairedMinCut.Row
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Walk

/-!
# Physical reverse traversal of the paired-cut adjacency stream

The Karp pair order is traversed in reverse, one contiguous row at a time. Each row retains
all static gadget parameters and updates the shared auxiliary index and encoded edge suffix.
-/

@[expose] public section

namespace CSLibExt.Complexity.NPComplete.PairedMinCut.Walk

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.SatVerifier (Sym)

/-- Pure reverse-row traversal, including its auxiliary-index result. -/
def emitPrefix (n M P : ℕ) : ℕ → List Bool → ℕ → List Bool → ℕ × List Bool
  | 0, _, c, out => (c, out)
  | i + 1, bits, c, out =>
    let d := n - (i + 1)
    let p := Row.row n M P i (i + 1) c (bits.take d) out
    emitPrefix n M P i (bits.drop d) p.1 p.2

private theorem counter_le (n M P i j c : ℕ) (bits out : List Bool) :
    (Row.row n M P i j c bits out).1 ≤ c := by
  induction bits generalizing j c out with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    let c' := if b then c - 1 else c
    let out' := if b then Row.block n M P i j c' ++ out else out
    have h := ih (j + 1) c' out'
    have hc : c' ≤ c := by cases b <;> simp [c']
    exact h.trans hc

/-- A row workspace, preserved row-length counter and copy scratch. -/
inductive K | r (k : Row.K) | d | temp
  deriving DecidableEq

instance : Fintype K where
  elems := {K.d, .temp} ∪ Finset.univ.image K.r
  complete k := by cases k <;> simp

/-- The row's heterogeneous alphabet and two unary counters. -/
@[reducible] def Γ : K → Type
  | .r k => Row.Γ k
  | .d | .temp => Sym

/-- Row initialization, its embedded calls, and the next-row reset. -/
inductive Lab | head | cpJ | restoreJ | incJ | cpD | restoreD | row (l : Row.Lab)
  | reset | incD | done
  deriving DecidableEq

instance : Fintype Lab where
  elems := {Lab.head, .cpJ, .restoreJ, .incJ, .cpD, .restoreD, .reset, .incD, .done} ∪
    Finset.univ.image Lab.row
  complete l := by
    cases l with
    | row l =>
      apply Finset.mem_union.mpr
      exact Or.inr (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)
    | head | cpJ | restoreJ | incJ | cpD | restoreD | reset | incD | done =>
      exact Finset.mem_union.mpr (Or.inl (by simp))

/-- The row operates entirely inside its own workspace. -/
def emb : SEmb Row.Γ Γ where
  e := K.r
  inj _ _ h := K.r.inj h
  ι _ := Equiv.refl _

/-- Row completion clears its column counter before the next iteration. -/
def redirect : Row.Lab → Lab
  | .done => .reset
  | l => .row l

/-- Decrement `i`, set `j=i+1`, copy `d` into the row count, process it and increment `d`. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .head => decr (.r .i) .done .cpJ
  | .cpJ => xfer (.r .i) [⟨.r .j, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .cpJ .restoreJ
  | .restoreJ => xfer .temp [⟨.r .i, EmitSS.U⟩] .restoreJ .incJ
  | .incJ => incr (.r .j) EmitSS.U .cpD
  | .cpD => xfer .d [⟨.r .left, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .cpD .restoreD
  | .restoreD => xfer .temp [⟨.d, EmitSS.U⟩] .restoreD (.row .head)
  | .row l => mapS emb redirect (Row.prog l)
  | .reset => xfer (.r .j) [] .reset .incD
  | .incD => incr .d EmitSS.U .head
  | .done => .halt

private theorem embeds : Embeds emb redirect Row.prog prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Exact physical layout at a row boundary. -/
def st (n M P : ℕ) (bits : List Bool) (i j left d c : ℕ) (out : List Bool) :
    (k : K) → List (Γ k)
  | .r k => Row.st n M P bits i j left c out k
  | .d => cnt EmitSS.U d
  | .temp => []

private theorem update_i (n M P : ℕ) (bits out : List Bool) (i i' j l d c : ℕ) :
    update (st n M P bits i j l d c out) (.r .i) (cnt EmitSS.U i') =
      st n M P bits i' j l d c out := by
  funext k
  cases k with
  | r k => cases k <;> simp [st, Row.st]
  | d | temp => rfl

private theorem update_j (n M P : ℕ) (bits out : List Bool) (i j j' l d c : ℕ) :
    update (st n M P bits i j l d c out) (.r .j) (cnt EmitSS.U j') =
      st n M P bits i j' l d c out := by
  funext k
  cases k with
  | r k => cases k <;> simp [st, Row.st]
  | d | temp => rfl

private theorem update_left (n M P : ℕ) (bits out : List Bool) (i j l l' d c : ℕ) :
    update (st n M P bits i j l d c out) (.r .left) (cnt EmitSS.U l') =
      st n M P bits i j l' d c out := by
  funext k
  cases k with
  | r k => cases k <;> simp [st, Row.st]
  | d | temp => rfl

private theorem update_d (n M P : ℕ) (bits out : List Bool) (i j l d d' c : ℕ) :
    update (st n M P bits i j l d c out) K.d (cnt EmitSS.U d') =
      st n M P bits i j l d' c out := by
  funext k
  cases k <;> simp [st]

private theorem row_full (n M P i j d c : ℕ) (bs rest out : List Bool)
    (h : bs.length = d) (v : Bool) :
    ∃ flag, RunLe prog (d * (3000 * (n + M + P + i + j + c + d) + 4404) + 1)
      ⟨some (.row .head), v, st n M P (bs ++ rest) i j d d c out⟩
      ⟨some .reset, flag, st n M P rest i (j + d) 0 d
        (Row.row n M P i j c bs out).1 (Row.row n M P i j c bs out).2⟩ := by
  subst d
  obtain ⟨flag, hr⟩ := Row.run n M P i j c bs rest out v
  obtain ⟨T, hR, hA, hF⟩ := runLe_embed redirect embeds hr
    (S' := st n M P (bs ++ rest) i j bs.length bs.length c out) (by
      intro k
      exact (List.map_id _).symm)
  have he : T = st n M P rest i (j + bs.length) 0 bs.length
      (Row.row n M P i j c bs out).1 (Row.row n M P i j c bs out).2 := by
    funext k
    cases k with
    | r k => exact (hA k).trans (List.map_id _)
    | d | temp => exact hF _ (by intro k; simp [emb])
  exact ⟨flag, he ▸ hR⟩

private theorem run_one (n M P i d c : ℕ) (bs rest out : List Bool)
    (h : bs.length = d) (v : Bool) :
    ∃ flag, RunLe prog
      (d * (3000 * (n + M + P + i + (i + 1) + c + d) + 4404) + (3 * i + 3 * d + 10))
      ⟨some .head, v, st n M P (bs ++ rest) (i + 1) 0 0 d c out⟩
      ⟨some .head, flag, st n M P rest i 0 0 (d + 1)
        (Row.row n M P i (i + 1) c bs out).1 (Row.row n M P i (i + 1) c bs out).2⟩ := by
  let x := bs ++ rest
  have r₁ : Run prog 1 ⟨some .head, v, st n M P x (i + 1) 0 0 d c out⟩
      ⟨some .cpJ, true, st n M P x i 0 0 d c out⟩ := by
    rw [← update_i n M P x out (i + 1) i 0 0 d c]
    exact decr_run_cnt (M := prog) (self := .head) rfl v rfl
  have r₂ := copy_run (M := prog) (l₁ := .cpJ) (l₂ := .restoreJ) (next := .incJ)
    rfl rfl (by decide) (by decide) (by decide) i 0 true (st n M P x i 0 0 d c out)
    rfl rfl rfl
  rw [show i + 0 = i from rfl, update_j] at r₂
  have r₃ := incr_run (M := prog) (self := .incJ) rfl false (st n M P x i i 0 d c out)
  change Run prog 1 ⟨some .incJ, false, st n M P x i i 0 d c out⟩
    ⟨some .cpD, false, update (st n M P x i i 0 d c out) (.r .j) (cnt EmitSS.U (i + 1))⟩ at r₃
  rw [update_j] at r₃
  have r₄ := copy_run (M := prog) (l₁ := .cpD) (l₂ := .restoreD) (next := .row .head)
    rfl rfl (by decide) (by decide) (by decide) d 0 false
    (st n M P x i (i + 1) 0 d c out) rfl rfl rfl
  rw [show d + 0 = d from rfl, update_left] at r₄
  obtain ⟨flag, r₅⟩ := row_full n M P i (i + 1) d c bs rest out h (Flag.tag false)
  let c' := (Row.row n M P i (i + 1) c bs out).1
  let out' := (Row.row n M P i (i + 1) c bs out).2
  have r₆ := xfer_run (M := prog) (self := .reset) rfl (by simp) (by simp)
    EmitSS.U (i + 1 + d) flag (st n M P rest i (i + 1 + d) 0 d c' out') rfl
  change Run prog (i + 1 + d + 1) _ ⟨some .incD, Flag.tag false,
    update (st n M P rest i (i + 1 + d) 0 d c' out') (.r .j) (cnt EmitSS.U 0)⟩ at r₆
  rw [update_j] at r₆
  have r₇ := incr_run (M := prog) (self := .incD) rfl false (st n M P rest i 0 0 d c' out')
  change Run prog 1 _ ⟨some .head, false,
    update (st n M P rest i 0 0 d c' out') K.d (cnt EmitSS.U (d + 1))⟩ at r₇
  rw [update_d] at r₇
  refine ⟨false, ((((r₁.trans r₂).trans r₃).trans r₄).le le_rfl |>.trans r₅
    |>.trans ((r₆.trans r₇).le le_rfl)).mono (by omega)⟩

/-- Process the entire reversed triangular pair prefix with a polynomial physical bound.
All adjacency bits are consumed, the original vertex count is recovered in `d`, and the
static parameters, exact gadget stream and remaining auxiliary index are preserved. -/
theorem run (n M P i c : ℕ) (hi : i ≤ n) (bits out : List Bool) (v : Bool)
    (hlen : bits.length = (CliqueWalk.revPairsPrefix n i).length) :
    ∃ flag, RunLe prog
      (i * (n * (3000 * (4 * n + M + P + c) + 4404) + (6 * n + 10)) + 1)
      ⟨some .head, v, st n M P bits i 0 0 (n - i) c out⟩
      ⟨some .done, flag, st n M P [] 0 0 0 n
        (emitPrefix n M P i bits c out).1 (emitPrefix n M P i bits c out).2⟩ := by
  induction i generalizing bits c out v with
  | zero =>
    have hb : bits = [] := List.eq_nil_of_length_eq_zero hlen
    subst bits
    refine ⟨Flag.tag false, ?_⟩
    simpa only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, emitPrefix] using
      (decr_run_zero (M := prog) (self := .head) rfl v (S := st n M P [] 0 0 0 n c out) rfl).le
        le_rfl
  | succ i ih =>
    let d := n - (i + 1)
    have hlength : bits.length = d + (CliqueWalk.revPairsPrefix n i).length := by
      simpa [CliqueWalk.revPairsPrefix, d] using hlen
    have htake : (bits.take d).length = d := by simp [Nat.min_eq_left (by omega : d ≤ bits.length)]
    have hdrop : (bits.drop d).length = (CliqueWalk.revPairsPrefix n i).length := by simp [hlength]
    obtain ⟨f, r₁⟩ := run_one n M P i d c (bits.take d) (bits.drop d) out htake v
    rw [List.take_append_drop, show d + 1 = n - i by dsimp [d]; omega] at r₁
    let p := Row.row n M P i (i + 1) c (bits.take d) out
    obtain ⟨flag, r₂⟩ := ih p.1 (by omega) (bits.drop d) p.2 f hdrop
    have hc : p.1 ≤ c := counter_le n M P i (i + 1) c (bits.take d) out
    let B := n * (3000 * (4 * n + M + P + c) + 4404) + (6 * n + 10)
    have hB : n * (3000 * (4 * n + M + P + p.1) + 4404) + (6 * n + 10) ≤ B := by
      dsimp [B]
      have hp : 3000 * (4 * n + M + P + p.1) + 4404 ≤
          3000 * (4 * n + M + P + c) + 4404 := by omega
      exact Nat.add_le_add_right (Nat.mul_le_mul_left n hp) (6 * n + 10)
    have last := r₂.mono (Nat.add_le_add_right (Nat.mul_le_mul_left i hB) 1)
    have hd : d ≤ n := Nat.sub_le _ _
    have hf : 3000 * (n + M + P + i + (i + 1) + c + d) + 4404 ≤
        3000 * (4 * n + M + P + c) + 4404 := by dsimp [d]; omega
    have hprod := Nat.mul_le_mul hd hf
    have hlocal := Nat.add_le_add hprod (show 3 * i + 3 * d + 10 ≤ 6 * n + 10 by omega)
    refine ⟨flag, (r₁.trans last).mono ?_⟩
    rw [Nat.succ_mul i]
    exact (Nat.add_le_add_right hlocal (i * B + 1)).trans_eq (by
      change B + (i * B + 1) = i * B + B + 1
      ac_rfl)

end CSLibExt.Complexity.NPComplete.PairedMinCut.Walk
