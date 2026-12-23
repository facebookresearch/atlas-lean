/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Emit.ItemsMachine.Rows

/-!
# The items machine: the whole run

The items machine (`ItemsMachine.prog`), started on any bit list `x`, halts with
`itemsMap g x` on its output stack within `totalB g x` steps (`ItemsMachine.total_run`). The
module `ItemsMachine` bounds `totalB g x` by a polynomial in the length of `x` and concludes that
`itemsMap g` is polynomial-time computable.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.ItemsMachine

open Turing Function MetaMathlibExt.TM2Program

variable (g : GridRule)

/-! ### Copying the input -/

-- **Stacks while the input is copied:** `X`, `T` and `P` on the input, reversal and slot stacks,
-- and every other stack empty.
def st0 (X T P : List Bool) : (k : K) → List (Γ k)
  | .X => X
  | .T => T
  | .P => P
  | _ => []

-- **Stacks during the counting pass:** `X` on the input stack, `P` on the slot stack, the numbers
-- `a`, `b` and `c` in unary on `M`, `V` and `Kc`, and every other stack empty.
def st1 (X P : List Bool) (a b c : ℕ) : (k : K) → List (Γ k)
  | .X => X
  | .P => P
  | .M => cnt true a
  | .V => cnt true b
  | .Kc => cnt true c
  | _ => []

private theorem rev_run (x : List Bool) (v : Bool) : ∃ v', Run (prog g) (x.length + 1)
    ⟨some .rev, v, st0 x [] []⟩ ⟨some .dup, v', st0 [] x.reverse []⟩ := by
  obtain ⟨v', S', r, ha, hb, hf⟩ := moveB_run (M := prog g) (a := K.X) (b := K.T) (d := some)
    (g := id) (self := .rev) (next := .dup) rfl (by decide) x x [] v (st0 x [] [])
    (by simp [st0]) rfl rfl
  refine ⟨v', run_cfg g r ?_⟩
  simp only [TM2.Cfg.mk.injEq, true_and]
  funext k
  cases k <;> first
    | exact ha
    | (rw [hb]; simp [st0])
    | exact hf _ (by decide) (by decide)

private theorem dup_run : ∀ (l X P : List Bool) (v : Bool), Run (prog g) (l.length + 1)
    ⟨some .dup, v, st0 X l P⟩ ⟨some (.p1 true), false, st0 (l.reverse ++ X) [] (l.reverse ++ P)⟩
  | [], X, P, v => Run.single (by simp [prog, TM2.stepAux, st0])
  | b :: l, X, P, v => by
    have h₁ : Run (prog g) 1 ⟨some .dup, v, st0 X (b :: l) P⟩
        ⟨some .dup, b, st0 (b :: X) l (b :: P)⟩ := by
      refine Run.single ?_
      simp only [prog, TM2.stepAux, st0, List.head?_cons, Option.isSome_some, id_eq,
        Option.getD_some, List.tail_cons, Bool.cond_true, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k <;> rfl
    have h₂ := dup_run l (b :: X) (b :: P) b
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h₂ ⊢
    exact (h₁.trans h₂).of_eq (by simp; omega)

/-! ### Counting -/

private theorem p1_end (f : Bool) (P : List Bool) (a b c : ℕ) (v : Bool) :
    Run (prog g) 1 ⟨some (.p1 f), v, st1 [] P a b c⟩ ⟨some .fin1, false, st1 [] P a b c⟩ :=
  Run.single (by simp [prog, TM2.stepAux, st1])

private theorem p1_head (f a₀ : Bool) (y P : List Bool) (a b c : ℕ) (v : Bool) :
    Run (prog g) 1 ⟨some (.p1 f), v, st1 (a₀ :: y) P a b c⟩
      ⟨some (if a₀ then .p1a f else .p1b f), a₀, st1 y P a b c⟩ := by
  refine Run.single ?_
  cases a₀ <;>
  · simp only [prog, TM2.stepAux, st1, List.head?_cons, Option.isSome_some, id_eq,
      Option.getD_some, List.tail_cons, Bool.cond_true, Bool.cond_false, TM2.Cfg.mk.injEq,
      true_and, Bool.false_eq_true, ↓reduceIte]
    funext k; cases k <;> rfl

private theorem p1a_step (f : Bool) (y P : List Bool) (a b c : ℕ) (v : Bool) :
    ∃ v', Run (prog g) 1 ⟨some (.p1a f), v, st1 y P a b c⟩
      ⟨some (.p1 f), v', st1 y.tail P a (b + if f then 1 else 0) (c + 2 + if f then 1 else 0)⟩ := by
  refine ⟨v, Run.single ?_⟩
  cases f <;>
  · simp only [prog, TM2.stepAux, st1, stepAux_pushList, Bool.false_eq_true, ↓reduceIte,
      TM2.Cfg.mk.injEq, true_and]
    funext k; cases k <;> rfl

private theorem p1b_step (f : Bool) (y P : List Bool) (a b c : ℕ) (v : Bool) :
    ∃ v', Run (prog g) 1 ⟨some (.p1b f), v, st1 y P a b c⟩
      ⟨some (if y.head?.getD false then .p1 f else .p1 false), v',
        st1 y.tail P (a + if y.head?.getD false then 0 else 1)
          (b + if f && y.head?.getD false then 1 else 0)
          (c + if f && y.head?.getD false then 1 else 0)⟩ := by
  refine ⟨y.head?.getD false, Run.single ?_⟩
  cases hb : y.head?.getD false <;> cases f <;>
  · simp only [prog, TM2.stepAux, st1, hb, id_eq, Bool.cond_true, Bool.cond_false,
      Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false, TM2.Cfg.mk.injEq,
      true_and]
    funext k; cases k <;> simp [st1, cnt_succ]

theorem pstats_le (f : Bool) (ps : List (Bool × Bool)) :
    (pstats f ps).1 ≤ ps.length ∧ (pstats f ps).2.1 ≤ ps.length ∧
      (pstats f ps).2.2 ≤ ps.length := by
  induction ps generalizing f with
  | nil => simp [pstats]
  | cons p ps ih =>
    have h₁ := ih false
    have h₂ := ih f
    unfold pstats
    split_ifs <;> simp only [List.length_cons] <;> omega

theorem pairsOf_length (x : List Bool) : (pairsOf x).length ≤ x.length := by
  match x with
  | [] => simp [pairsOf]
  | [_] => simp [pairsOf]
  | _ :: _ :: r => have := pairsOf_length r; simp [pairsOf]; omega

/- **The counting pass.** From `p1 f` with `y` left on the input, the clause, slot and literal
statistics of the pairs of `y` are added to the counters. -/
private theorem p1_run : ∀ (n : ℕ) (y : List Bool), y.length ≤ n → ∀ (f : Bool) (P : List Bool)
    (a b c : ℕ) (v : Bool), ∃ v', RunLe (prog g) (2 * y.length + 2)
      ⟨some (.p1 f), v, st1 y P a b c⟩
      ⟨some .fin1, v', st1 [] P (a + (pstats f (pairsOf y)).1) (b + (pstats f (pairsOf y)).2.1)
        (c + (pstats f (pairsOf y)).2.1 + 2 * (pstats f (pairsOf y)).2.2)⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy f P a b c v
  match y with
  | [] => exact ⟨false, runLe_cfg g ((p1_end g f P a b c v).le (by simp))
      (by simp [pstats, pairsOf])⟩
  | a₀ :: y' =>
    have h₁ := p1_head g f a₀ y' P a b c v
    have hpair : pairsOf (a₀ :: y') = (a₀, y'.head?.getD false) :: pairsOf y'.tail := by
      cases y' <;> rfl
    -- the second bit of the pair, `false` when absent
    set b₀ := y'.head?.getD false
    have hlen : y'.tail.length < n := by simp at hy; simp; omega
    have htl : y'.tail.length + 1 ≤ y'.length + 1 := by simp
    cases a₀ with
    | true =>
      obtain ⟨v₂, h₂⟩ := p1a_step g f y' P a b c true
      obtain ⟨v', h₃⟩ := ih _ hlen y'.tail le_rfl f P a (b + if f then 1 else 0)
        (c + 2 + if f then 1 else 0) v₂
      refine ⟨v', runLe_cfg g ((((h₁.trans h₂).le le_rfl).trans h₃).mono ?_) ?_⟩
      · simp; omega
      · rw [hpair, pstats]
        simp only [Prod.mk.injEq, Bool.true_eq_false, false_and, ↓reduceIte]
        simp only [TM2.Cfg.mk.injEq, true_and]
        congr 1 <;> cases f <;> simp <;> omega
    | false =>
      obtain ⟨v₂, h₂⟩ := p1b_step g f y' P a b c false
      cases hb : b₀ with
      | true =>
        simp only [b₀] at hb
        simp only [hb, ↓reduceIte] at h₂
        obtain ⟨v', h₃⟩ := ih _ hlen y'.tail le_rfl f P a _ _ v₂
        refine ⟨v', runLe_cfg g ((((h₁.trans h₂).le le_rfl).trans h₃).mono ?_) ?_⟩
        · simp; omega
        · rw [hpair, pstats]
          simp only [hb, b₀, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte]
          simp only [TM2.Cfg.mk.injEq, true_and]
          congr 1 <;> cases f <;> simp <;> omega
      | false =>
        simp only [b₀] at hb
        simp only [hb, ↓reduceIte, Bool.false_eq_true] at h₂
        obtain ⟨v', h₃⟩ := ih _ hlen y'.tail le_rfl false P _ _ _ v₂
        refine ⟨v', runLe_cfg g ((((h₁.trans h₂).le le_rfl).trans h₃).mono ?_) ?_⟩
        · simp; omega
        · rw [hpair, pstats]
          simp only [hb, b₀, ↓reduceIte]
          simp only [TM2.Cfg.mk.injEq, true_and]
          congr 1 <;> first | omega | simp

/-! ### Initialising the counters -/

-- **The configuration at the start of the rows.** For `x` with
-- `pstats true (pairsOf x) = (m, V, X)`: slot stack `x`, $m$ clauses, $V$ slots per clause,
-- ladder length $k = 2X + V + 1$, row $0$ with $m$ rows left, column $0$ with no column left,
-- ladder index $0$ with $k - 1$ indices left, and an empty buffer.
def σ0 (x : List Bool) : MS :=
  let t := pstats true (pairsOf x)
  ⟨x, t.1, t.2.1, 2 * t.2.2 + t.2.1 + 1, 0, t.1, 0, 0, 0, 2 * t.2.2 + t.2.1, []⟩

private theorem init_run (x : List Bool) (v : Bool) :
    ∃ v', RunLe (prog g) (2 * (σ0 x).m + 2 * (σ0 x).k + 6) ⟨some .fin1, v,
      st1 [] x (pstats true (pairsOf x)).1 (pstats true (pairsOf x)).2.1
        ((pstats true (pairsOf x)).2.1 + 2 * (pstats true (pairsOf x)).2.2)⟩
      ⟨some .ri1, v', (σ0 x).stk⟩ := by
  set m := (pstats true (pairsOf x)).1
  set V := (pstats true (pairsOf x)).2.1
  set L := (pstats true (pairsOf x)).2.2
  have r₁ := incr_run (M := prog g) (self := .fin1) (next := .mi1) (k := K.Kc) (u := true) rfl v
    (st1 [] x m V (V + 2 * L))
  have e₁ : update (st1 [] x m V (V + 2 * L)) K.Kc (true :: st1 [] x m V (V + 2 * L) K.Kc) =
      st1 [] x m V (V + 2 * L + 1) := by
    funext k; cases k <;> simp [st1, cnt_succ]
  rw [e₁] at r₁
  have r₂ := copy_run (M := prog g) (l₁ := .mi1) (l₂ := .mi2) (next := .mj1)
    (a := K.M) (c := K.Rr) (t := K.Tmp) (ua := true) (uc := true) (ut := true) rfl rfl
    (by decide) (by decide) (by decide) m 0 v (st1 [] x m V (V + 2 * L + 1))
    (by simp [st1]) (by simp [st1]) (by simp [st1])
  have r₃ := copy_run (M := prog g) (l₁ := .mj1) (l₂ := .mj2) (next := .mj3)
    (a := K.Kc) (c := K.Jr) (t := K.Tmp) (ua := true) (uc := true) (ut := true) rfl rfl
    (by decide) (by decide) (by decide) (V + 2 * L + 1) 0 (Flag.tag false)
    (update (st1 [] x m V (V + 2 * L + 1)) K.Rr (cnt true (m + 0)))
    (by simp [st1]) (by simp [st1]) (by simp [st1])
  have r₄ : Run (prog g) 1 ⟨some .mj3, Flag.tag false, update (update (st1 [] x m V
      (V + 2 * L + 1)) K.Rr (cnt true (m + 0))) K.Jr (cnt true (V + 2 * L + 1 + 0))⟩
      ⟨some .ri1, Flag.tag false, (σ0 x).stk⟩ := by
    refine Run.single ?_
    simp only [prog, TM2.stepAux, TM2.Cfg.mk.injEq, true_and]
    funext k
    cases k <;> simp [st1, σ0, MS.stk, m, V, L, cnt_succ] <;> omega
  refine ⟨_, ((r₁.trans (r₂.trans (r₃.trans r₄))).le le_rfl).mono ?_⟩
  simp only [σ0]
  omega

/-! ### The output -/

private theorem fin_run (σ : MS) (v : Bool) : ∃ v' S, Run (prog g) (σ.buf.length + 1)
    ⟨some .fin, v, σ.stk⟩ ⟨some .done, v', S⟩ ∧ S K.O = σ.buf.reverse := by
  obtain ⟨v', S', r, -, hb, -⟩ := moveB_run (M := prog g) (a := K.Buf) (b := K.O) (d := some)
    (g := id) (self := .fin) (next := .done) rfl (by decide) σ.buf σ.buf [] v σ.stk
    (by simp [MS.stk]) rfl rfl
  exact ⟨v', S', r, by simpa [MS.stk] using hb⟩

theorem gridItems_eq_rows (x : List Bool) (m V k : ℕ) : g.gridItems m V k (rawCode x V) =
    (List.range' 0 (m + 1)).flatMap fun r => rowItems g x m V k r (List.range (V + 1)) := by
  rw [← List.range_eq_range']
  rfl

-- **Step bound of the whole run:** $4|x| + 4 + (2m + 2k + 6) + (m + 1) b + (|y| + 1)$ with $y$ the
-- output `itemsMap g x`, and $m$, $k$ and the row bound $b$ = `rowB` taken at `σ0 x`.
def totalB (x : List Bool) : ℕ :=
  4 * x.length + 4 + (2 * (σ0 x).m + 2 * (σ0 x).k + 6) + ((σ0 x).m + 1) * rowB g (σ0 x) +
    ((itemsMap g x).length + 1)

-- **Initial stacks:** the bits of `x` on the input stack `X`, every other stack empty.
def init (x : List Bool) : (k : K) → List (Γ k) := st0 x [] []

theorem total_run (x : List Bool) : ∃ v S, RunLe (prog g) (totalB g x)
    ⟨some .rev, false, init x⟩ ⟨some .done, v, S⟩ ∧ S K.O = itemsMap g x := by
  obtain ⟨v₁, r₁⟩ := rev_run g x false
  have r₂ := dup_run g x.reverse [] [] v₁
  simp only [List.reverse_reverse, List.append_nil] at r₂
  have e₂ : st0 x [] x = st1 x x 0 0 0 := by funext k; cases k <;> rfl
  rw [e₂] at r₂
  obtain ⟨v₃, r₃⟩ := p1_run g x.length x le_rfl true x 0 0 0 false
  simp only [Nat.zero_add] at r₃
  obtain ⟨v₄, r₄⟩ := init_run g x v₃
  obtain ⟨v₅, P₅, s₅, r₅⟩ := rows_run g x (σ0 x).m (σ0 x) v₄ (by simp [σ0]) (by simp [σ0])
    (by simp [σ0]) (by simp [σ0]) (by simp [σ0]) (by simp [σ0]) (by simp [σ0, tIdx])
  set τ := σ0 x with hτ
  set σ₅ : MS := {τ with P := P₅, r := τ.r + τ.m, rr := 0, s := s₅, sr := 0, buf :=
    (itemsBits ((List.range' τ.r (τ.m + 1)).flatMap (fun r =>
      rowItems g x τ.m τ.V τ.k r (List.range (τ.V + 1))))).reverse ++ τ.buf}
  obtain ⟨v₆, S, r₆, hS⟩ := fin_run g σ₅ v₅
  have hbuf : σ₅.buf = (itemsMap g x).reverse := by
    simp only [σ₅, hτ, σ0, List.append_nil]
    rw [itemsMap, itemsOfStats, gridItems_eq_rows]
  refine ⟨v₆, S, ((((r₁.trans r₂).le le_rfl).trans (r₃.trans (r₄.trans r₅))).trans
    (r₆.le le_rfl)).mono ?_, by rw [hS, hbuf, List.reverse_reverse]⟩
  rw [hbuf]
  simp only [totalB, ← hτ, List.length_reverse]
  omega

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.ItemsMachine
