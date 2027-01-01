/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Eval.Tables
public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Defs
public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Eval.Machine

/-!
# Evaluating FO + LFP formulas with stack programs

The formula compiler `compileFormula φ d ctx renv` is a structured stack program that pushes the
truth value of `φ` on register `2`, for a graph given by its size in unary (register `1`) and its
edge table (register `0`), with variables held in unary on the registers `ctx j` and fixed points
of relation symbols held as tables. Existential quantifiers loop over the values of a fresh slot
register; least fixed points run `n ^ arity` stages, each one enumerating all tuples. All loops
run over register `1`, which the program never writes, so its step count is a polynomial in `n`.

The evaluator reads the unary layout `1^n 0 t` of its input, answers false when there is no `0`,
answers `b` when `n = 0`, and otherwise runs the compiled formula (or pushes false when the formula
is not well-formed with positive fixed points). The only public result is
`exists_isPolyTime_evaluator`: its answer is a polynomial-time function with the value that
`exists_isPolyTime_eval` asks for.
-/


namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.StackProg

open Function

/-! Registers: `0` the edge table, `1` the size `n` in unary, `2` the stack of truth values,
`3` the answer, `4` the constant `0`, `5` the parse flag, `6`–`10` scratch; for binder depth `d`,
`slot d j` holds the `j`-th bound variable and `oldR d`, `newR d` the stages of a fixed point. -/

/-- **Variable slot registers.** The register of the $j$-th variable bound at binder depth $d$:
$11 + 3 \langle d, j \rangle$, with $\langle \cdot, \cdot \rangle$ the Cantor-style pairing of
natural numbers. -/
def slot (d j : ℕ) : ℕ := 11 + 3 * Nat.pair d j

/-- **Current-stage registers.** The register holding the current stage of the fixed point
computed at binder depth $d$: $12 + 3 \langle d, 0 \rangle$. -/
def oldR (d : ℕ) : ℕ := 12 + 3 * Nat.pair d 0

/-- **Next-stage registers.** The register collecting the next stage of the fixed point computed
at binder depth $d$: $13 + 3 \langle d, 0 \rangle$. -/
def newR (d : ℕ) : ℕ := 13 + 3 * Nat.pair d 0

theorem slot_inj {d j d' j' : ℕ} : slot d j = slot d' j' ↔ d = d' ∧ j = j' := by
  rw [slot, slot, ← Nat.pair_eq_pair]; omega

theorem oldR_inj {d d' : ℕ} : oldR d = oldR d' ↔ d = d' := by
  rw [oldR, oldR]
  constructor
  · intro h; exact (Nat.pair_eq_pair.mp (by omega : Nat.pair d 0 = Nat.pair d' 0)).1
  · rintro rfl; rfl

theorem newR_inj {d d' : ℕ} : newR d = newR d' ↔ d = d' := by
  rw [newR, newR]
  constructor
  · intro h; exact (Nat.pair_eq_pair.mp (by omega : Nat.pair d 0 = Nat.pair d' 0)).1
  · rintro rfl; rfl

theorem slot_ne_oldR (d j d' : ℕ) : slot d j ≠ oldR d' := by unfold slot oldR; omega
theorem slot_ne_newR (d j d' : ℕ) : slot d j ≠ newR d' := by unfold slot newR; omega
theorem oldR_ne_newR (d d' : ℕ) : oldR d ≠ newR d' := by unfold oldR newR; omega
theorem slot_ge (d j : ℕ) : 11 ≤ slot d j := by unfold slot; omega
theorem oldR_ge (d : ℕ) : 12 ≤ oldR d := by unfold oldR; omega
theorem newR_ge (d : ℕ) : 13 ≤ newR d := by unfold newR; omega

/-- **Equality atom.** Push on register $2$ whether the counters on registers $x$ and $y$ are
equal. -/
def cAtomEq (x y : ℕ) : Program := compareCounters (eqVerdict 7 10 2) 1 x y 6 7 8 10

/-- **Order atom.** Push on register $2$ whether the counter on register $x$ is below the counter
on register $y$. -/
def cAtomLt (x y : ℕ) : Program := compareCounters (ltVerdict 7 2) 1 x y 6 7 8 10

/-- **Table lookup.** For registers holding counters $x_0, x_1, \dots, x_{k-1}$, push on register
$2$ the entry of register $t$ at position $\sum_i x_i n^i$ (false past its end). -/
def cLookup (tbl : ℕ) (regs : List ℕ) : Program :=
  .seq (addDigits 1 6 7 8 regs 0) (readEntry 1 regs.length tbl 6 9 2)

/-- **Negating the top value.** Replace the top bit $b$ of register $2$ by $\lnot b$. -/
def notTop : Program := .branch 2 .skip (.seq (.pop 2) (.push true 2))
    (.seq (.pop 2) (.push false 2))

/-- **Conjunction of the two top values.** Replace the two top bits $b_1, b_0$ of register $2$
(top first) by $b_0 \land b_1$. -/
def andTop : Program := .branch 2 .skip (.seq (.pop 2) (.seq (.pop 2) (.push false 2))) (.pop 2)

/-- **Disjunction of the two top values.** Replace the two top bits $b_1, b_0$ of register $2$
(top first) by $b_0 \lor b_1$. -/
def orTop : Program := .branch 2 .skip (.pop 2) (.seq (.pop 2) (.seq (.pop 2) (.push true 2)))

theorem exec_notTop (s : State) (b : Bool) (l : List Bool) (h : s 2 = b :: l) :
    exec notTop s = update s 2 ((!b) :: l) := by
  unfold notTop
  rw [exec_branch, h]
  cases b <;> simp [exec_seq, exec_pop, exec_push, h]

theorem exec_andTop (s : State) (b₁ b₀ : Bool) (l : List Bool) (h : s 2 = b₁ :: b₀ :: l) :
    exec andTop s = update s 2 ((b₀ && b₁) :: l) := by
  unfold andTop
  rw [exec_branch, h]
  cases b₁ <;> simp [exec_seq, exec_pop, exec_push, h]

theorem exec_orTop (s : State) (b₁ b₀ : Bool) (l : List Bool) (h : s 2 = b₁ :: b₀ :: l) :
    exec orTop s = update s 2 ((b₀ || b₁) :: l) := by
  unfold orTop
  rw [exec_branch, h]
  cases b₁ <;> simp [exec_seq, exec_pop, exec_push, h]

theorem forall₂_mem_right {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨a, ha, h⟩ := ih hb
        exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem exec_cLookup {tbl : ℕ} {regs xs : List ℕ} {s : State}
    (hregs : List.Forall₂ (fun r x => s r = List.replicate x true ∧ x < (s 1).length ∧
      r ∉ [1, 6, 7, 8]) regs xs)
    (htbl : tbl ∉ [1, 6, 9, 2]) (h6 : s 6 = []) (h7 : s 7 = []) (h8 : s 8 = [])
    (h9 : s 9 = []) :
    exec (cLookup tbl regs) s =
      update s 2 ((s tbl).getD (Nat.ofDigits (s 1).length xs) false :: s 2) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at htbl
  have hlen := hregs.length_eq
  have hlt : Nat.ofDigits (s 1).length xs < (s 1).length ^ xs.length :=
    ofDigits_lt_pow xs fun x hx => by
      obtain ⟨r, -, hr⟩ := forall₂_mem_right hregs hx
      exact hr.2.1
  rw [cLookup, exec_seq, exec_addDigits (by decide) regs xs 0 s
    (hregs.imp fun r x h => ⟨h.1, h.2.1.le, h.2.2⟩) h7 h8, pow_zero, one_mul, h6,
    List.append_nil]
  rw [exec_readEntry (by simp [htbl.1, htbl.2.1, htbl.2.2.1, htbl.2.2.2, eq_comm])
    (by rw [update_self]) (by rw [update_of_ne (by decide), hlen]; exact hlt.le)
    (by rw [update_of_ne (by decide), h9])]
  funext r
  simp only [update_apply]
  split_ifs <;> simp_all

/-- **Atoms of the order and edge symbols.** For relation symbol $0$ applied to two variables
held on registers $x$, $y$: push whether $x < y$; for symbol $1$: push the edge-table entry at
position $x n + y$; for every other symbol or number of arguments: push false. -/
def cBase : ℕ → List ℕ → Program
  | 0, [x, y] => cAtomLt x y
  | 1, [x, y] => cLookup 0 [y, x]
  | _, _ => .push false 2

/-- **Variables under an existential quantifier.** Variable $0$ is held on the slot register of
binder depth $d$, and variable $j + 1$ where variable $j$ was. -/
def exCtx (d : ℕ) (ctx : ℕ → ℕ) : ℕ → ℕ
  | 0 => slot d 0
  | j + 1 => ctx j

/-- **Variables in the body of a fixed point.** For arity $a$, variable $j < a$ is held on the
$j$-th slot register of binder depth $d$, and variable $j \ge a$ where variable $j - a$ was. -/
def lfpCtx (d a : ℕ) (ctx : ℕ → ℕ) (j : ℕ) : ℕ := if j < a then slot d j else ctx (j - a)

/-- **Existential quantification.** Push false; then for each value $v < n$ of the slot register
of depth $d$ (counted up from $0$) run the body, which pushes a truth value, and replace the two
top values by their disjunction; finally clear the slot. -/
def cEx (body : Program) (d : ℕ) : Program :=
  .seq (.push false 2) (.seq (.loop 1 (.seq body (.seq orTop (.push true (slot d 0)))))
    (clearReg 1 (slot d 0)))

/-- **Clearing slots.** Clear the slot registers $0, \dots, j - 1$ of binder depth $d$. -/
def clrSlots (d : ℕ) : ℕ → Program
  | 0 => .skip
  | j + 1 => .seq (clearReg 1 (slot d j)) (clrSlots d j)

/-- **One stage of a fixed point.** For every tuple of $a$ values, in increasing order of
$\sum_i w_i n^i$, run the body and move its truth value onto the next-stage register; then clear
the current-stage register and move the next stage onto it (which reverses it into increasing
order). -/
def stage (body : Program) (d a : ℕ) : Program :=
  .seq (enumTuples 1 (slot d) a (.seq body (moveTop 2 (newR d))))
    (.seq (nestedLoop 1 a (.pop (oldR d))) (nestedLoop 1 a (moveTop (newR d) (oldR d))))

/-- **Least fixed point.** Run $n^a$ stages from the empty stage, push the entry of the last stage
at the tuple of the argument registers, and clear the stage and slot registers. -/
def cLfp (body : Program) (d a : ℕ) (args : List ℕ) : Program :=
  .seq (nestedLoop 1 a (stage body d a)) (.seq (cLookup (oldR d) args)
    (.seq (nestedLoop 1 a (.pop (oldR d))) (clrSlots d a)))

/-- **Compiling a formula.** The stack program for a formula of first-order logic with least
fixed points at binder depth $d$, for variables held on the registers $\mathrm{ctx}(j)$ and fixed
points of relation symbols $R$ held, with their arity, as given by $\mathrm{renv}(R)$; it pushes
the truth value of the formula on register $2$. -/
def compileFormula : OGFO → ℕ → (ℕ → ℕ) → (ℕ → Option (ℕ × ℕ)) → Program
  | .eq a b, _, ctx, _ => cAtomEq (ctx a) (ctx b)
  | .rel i args, _, ctx, renv =>
      match renv i with
      | some (tbl, _) => cLookup tbl (args.map ctx)
      | none => cBase i (args.map ctx)
  | .not φ, d, ctx, renv => .seq (compileFormula φ d ctx renv) notTop
  | .and φ ψ, d, ctx, renv => .seq (compileFormula φ d ctx renv)
      (.seq (compileFormula ψ d ctx renv) andTop)
  | .or φ ψ, d, ctx, renv => .seq (compileFormula φ d ctx renv)
      (.seq (compileFormula ψ d ctx renv) orTop)
  | .exists φ, d, ctx, renv => cEx (compileFormula φ (d + 1) (exCtx d ctx) renv) d
  | .lfp R a φ args, d, ctx, renv =>
      cLfp (compileFormula φ (d + 1) (lfpCtx d a ctx) (update renv R (some (oldR d, a)))) d a
          (args.map ctx)

/-- **Evaluation invariant.** A state represents an ordered graph $G$ with $n$ vertices, an
assignment $\rho$ and an interpretation $S$ at binder depth $d$ when: register $1$ holds $n$ in
unary and register $0$ the edge table of $G$; register $4$ and the scratch registers are empty;
each variable $j$ is held in unary on its register $\mathrm{ctx}(j)$, which is register $4$ or a
slot of a smaller depth; each relation symbol $R$ with a fixed-point register $t$ of arity $a$ has
$S_R(w)$ exactly when the entry of $t$ at the value of $w$ is true, for all $a$-tuples $w$, and $t$
is the stage register of a smaller depth; every other symbol is interpreted as in $G$ (order,
edges, empty); and all registers of depth at least $d$ are empty. -/
structure EvalInv (G : OrderedGraph) (d : ℕ) (ctx : ℕ → ℕ) (renv : ℕ → Option (ℕ × ℕ))
    (ρ : ℕ → Fin G.1) (S : ℕ → List (Fin G.1) → Prop) (s : State) : Prop where
  /-- The size in unary. -/
  hN : s 1 = List.replicate G.1 true
  /-- The edge table. -/
  hT : s 0 = G.2
  /-- The zero register. -/
  hZ : s 4 = []
  /-- Scratch register 6 is empty. -/
  h6 : s 6 = []
  /-- Scratch register 7 is empty. -/
  h7 : s 7 = []
  /-- Scratch register 8 is empty. -/
  h8 : s 8 = []
  /-- Scratch register 9 is empty. -/
  h9 : s 9 = []
  /-- Scratch register 10 is empty. -/
  h10 : s 10 = []
  /-- Variables in unary. -/
  hctx : ∀ j, s (ctx j) = List.replicate (ρ j) true
  /-- Variable registers. -/
  hctxReg : ∀ j, ctx j = 4 ∨ ∃ d' j', d' < d ∧ ctx j = slot d' j'
  /-- Fixed-point tables. -/
  hrel : ∀ R tbl a, renv R = some (tbl, a) → ∀ w : List (Fin G.1), w.length = a →
    (S R w ↔ (s tbl).getD (Nat.ofDigits G.1 (w.map Fin.val)) false = true)
  /-- Table registers. -/
  hrelReg : ∀ R tbl a, renv R = some (tbl, a) → ∃ d', d' < d ∧ tbl = oldR d'
  /-- Base symbols. -/
  hbase : ∀ R, renv R = none → S R = ogBase G (fun _ _ => False) R
  /-- Deeper registers are empty. -/
  hclean : ∀ d' j, d ≤ d' → s (slot d' j) = [] ∧ s (oldR d') = [] ∧ s (newR d') = []

theorem EvalInv.ctx_ge {G : OrderedGraph} {d : ℕ} {ctx : ℕ → ℕ} {renv : ℕ → Option (ℕ × ℕ)}
    {ρ : ℕ → Fin G.1} {S : ℕ → List (Fin G.1) → Prop} {s : State}
    (h : EvalInv G d ctx renv ρ S s) (j : ℕ) : ctx j = 4 ∨ 11 ≤ ctx j := by
  rcases h.hctxReg j with e | ⟨d', j', -, e⟩
  · exact .inl e
  · exact .inr (e ▸ slot_ge d' j')

-- the invariant at depth `d` only reads registers other than `2`, `3`, `5` and those of depth `d`
theorem EvalInv.congr {G : OrderedGraph} {d : ℕ} {ctx : ℕ → ℕ} {renv : ℕ → Option (ℕ × ℕ)}
    {ρ : ℕ → Fin G.1} {S : ℕ → List (Fin G.1) → Prop} {s s' : State}
    (h : EvalInv G d ctx renv ρ S s)
    (hs : ∀ r, r ≠ 2 → r ≠ 3 → r ≠ 5 → (∀ j, r ≠ slot d j) → r ≠ oldR d → r ≠ newR d →
      s' r = s r)
    (hd : ∀ j, s' (slot d j) = [] ∧ s' (oldR d) = [] ∧ s' (newR d) = []) :
    EvalInv G d ctx renv ρ S s' := by
  have hsl : ∀ r, r < 11 → r ≠ 2 → r ≠ 3 → r ≠ 5 → s' r = s r := fun r hr h2 h3 h5 =>
    hs r h2 h3 h5 (fun j e => by have := slot_ge d j; omega) (fun e => by
      have := oldR_ge d; omega) (fun e => by have := newR_ge d; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j => ?_, h.hctxReg, fun R tbl a hR w hw => ?_,
    h.hrelReg, h.hbase, fun d' j hd' => ?_⟩
  · rw [hsl 1 (by omega) (by omega) (by omega) (by omega)]; exact h.hN
  · rw [hsl 0 (by omega) (by omega) (by omega) (by omega)]; exact h.hT
  · rw [hsl 4 (by omega) (by omega) (by omega) (by omega)]; exact h.hZ
  · rw [hsl 6 (by omega) (by omega) (by omega) (by omega)]; exact h.h6
  · rw [hsl 7 (by omega) (by omega) (by omega) (by omega)]; exact h.h7
  · rw [hsl 8 (by omega) (by omega) (by omega) (by omega)]; exact h.h8
  · rw [hsl 9 (by omega) (by omega) (by omega) (by omega)]; exact h.h9
  · rw [hsl 10 (by omega) (by omega) (by omega) (by omega)]; exact h.h10
  · rcases h.hctxReg j with e | ⟨d'', j'', hlt, e⟩
    · rw [e, hsl 4 (by omega) (by omega) (by omega) (by omega), ← e]; exact h.hctx j
    · rw [e, hs _ (by have := slot_ge d'' j''; omega) (by have := slot_ge d'' j''; omega)
        (by have := slot_ge d'' j''; omega) (fun j' e' => by
          have := slot_inj.mp e'; omega) (slot_ne_oldR _ _ _) (slot_ne_newR _ _ _), ← e]
      exact h.hctx j
  · obtain ⟨d'', hlt, rfl⟩ := h.hrelReg R tbl a hR
    rw [hs _ (by have := oldR_ge d''; omega) (by have := oldR_ge d''; omega)
      (by have := oldR_ge d''; omega) (fun j' e' => slot_ne_oldR _ _ _ e'.symm)
      (fun e' => by have := oldR_inj.mp e'; omega) (oldR_ne_newR _ _)]
    exact h.hrel R _ a hR w hw
  · rcases Nat.lt_or_ge d d' with hlt | hle
    · obtain ⟨c1, c2, c3⟩ := h.hclean d' j hd'
      refine ⟨?_, ?_, ?_⟩
      · rw [hs _ (by have := slot_ge d' j; omega) (by have := slot_ge d' j; omega)
          (by have := slot_ge d' j; omega) (fun j' e' => by have := slot_inj.mp e'; omega)
          (slot_ne_oldR _ _ _) (slot_ne_newR _ _ _)]; exact c1
      · rw [hs _ (by have := oldR_ge d'; omega) (by have := oldR_ge d'; omega)
          (by have := oldR_ge d'; omega) (fun j' e' => slot_ne_oldR _ _ _ e'.symm)
          (fun e' => by have := oldR_inj.mp e'; omega) (oldR_ne_newR _ _)]; exact c2
      · rw [hs _ (by have := newR_ge d'; omega) (by have := newR_ge d'; omega)
          (by have := newR_ge d'; omega) (fun j' e' => slot_ne_newR _ _ _ e'.symm)
          (fun e' => oldR_ne_newR _ _ e'.symm) (fun e' => by have := newR_inj.mp e'; omega)]
        exact c3
    · obtain rfl : d' = d := by omega
      exact hd j

theorem exec_cEx {body : Program} {d : ℕ} {s : State} (hsl : s (slot d 0) = []) (E : ℕ → Bool)
    (hbody : ∀ v, v < (s 1).length → ∀ l : List Bool,
      exec body (update (update s 2 l) (slot d 0) (List.replicate v true)) =
        update (update (update s 2 l) (slot d 0) (List.replicate v true)) 2 (E v :: l)) :
    exec (cEx body d) s = update s 2 ((List.range (s 1).length).any E :: s 2) := by
  have h2 : slot d 0 ≠ 2 := by have := slot_ge d 0; omega
  have h1 : slot d 0 ≠ 1 := by have := slot_ge d 0; omega
  obtain ⟨G, hG⟩ : ∃ G : ℕ → State, G = fun v => update (update s 2
      ((List.range v).any E :: s 2)) (slot d 0) (List.replicate v true) := ⟨_, rfl⟩
  have hG1 : ∀ v, G v 1 = s 1 := fun v => by
    rw [hG]; simp only [update_apply]; split_ifs <;> simp_all
  have h0 : G 0 = update s 2 (false :: s 2) := by
    rw [hG]; funext r; simp only [update_apply]; split_ifs <;> simp_all
  have step : ∀ v, v < (s 1).length → exec (.seq body (.seq orTop (.push true (slot d 0)))) (G v) =
      G (v + 1) := by
    intro v hv
    rw [exec_seq, exec_seq, hG]
    dsimp only
    rw [hbody v hv, exec_orTop _ (E v) ((List.range v).any E) (s 2) (by
      rw [update_self])]
    rw [exec_push]
    funext r
    simp only [update_apply]
    split_ifs <;> simp_all [List.range_succ, List.replicate_succ]
  rw [cEx, exec_seq, exec_push, exec_seq, exec_loop, update_of_ne (by omega : (1 : ℕ) ≠ 2), ← h0,
    iter_closed rfl _ step, exec_clearReg (by rw [hG1, hG]; simp)]
  rw [hG]
  funext r
  simp only [update_apply]
  split_ifs <;> simp_all

theorem exec_clrSlots {d : ℕ} : ∀ (j : ℕ) (σ : State),
    (∀ i, i < j → (σ (slot d i)).length ≤ (σ 1).length) →
    ∀ r, exec (clrSlots d j) σ r = if ∃ i, i < j ∧ r = slot d i then [] else σ r
  | 0, σ, _, r => by simp [clrSlots, exec_skip]
  | j + 1, σ, h, r => by
      have h1 : slot d j ≠ 1 := by have := slot_ge d j; omega
      rw [clrSlots, exec_seq, exec_clearReg (h j (by omega)),
        exec_clrSlots j _ (fun i hi => by
          rw [update_of_ne (fun e => by have := slot_inj.mp e; omega), update_of_ne h1.symm]
          exact h i (by omega))]
      by_cases hr : ∃ i, i < j ∧ r = slot d i
      · rw [ite_eq_left hr, ite_eq_left (by obtain ⟨i, hi, e⟩ := hr; exact ⟨i, by omega, e⟩)]
      · rw [ite_eq_right hr]
        by_cases hrj : r = slot d j
        · subst hrj; rw [update_self, ite_eq_left ⟨j, by omega, rfl⟩]
        · rw [update_of_ne hrj, ite_eq_right]
          rintro ⟨i, hi, e⟩
          rcases Nat.lt_or_ge i j with h' | h'
          · exact hr ⟨i, h', e⟩
          · exact hrj (by rw [e, show i = j by omega])

theorem noWrite_stage {body : Program} {d a : ℕ} (hbw : NoWrite 1 body) :
    NoWrite 1 (stage body d a) := by
  have hn : newR d ≠ 1 := by have := newR_ge d; omega
  have ho : oldR d ≠ 1 := by have := oldR_ge d; omega
  exact ⟨noWrite_enumTuples (p := .seq body (moveTop 2 (newR d)))
      (fun i => by have := slot_ge d i; omega) ⟨hbw, noWrite_moveTop (by omega) hn⟩ a,
    noWrite_nestedLoop (p := .pop (oldR d)) ho a, noWrite_nestedLoop (noWrite_moveTop hn ho) a⟩

theorem exec_cLfp {body : Program} {d a : ℕ} {args xs : List ℕ} {s : State} (n : ℕ)
    (hn : (s 1).length = n) (hbw : NoWrite 1 body)
    (hcl : ∀ j, s (slot d j) = []) (hold : s (oldR d) = []) (hnew : s (newR d) = [])
    (h6 : s 6 = []) (h7 : s 7 = []) (h8 : s 8 = []) (h9 : s 9 = [])
    (hargs : List.Forall₂ (fun r x => s r = List.replicate x true ∧ x < n ∧ r ∉ [1, 6, 7, 8] ∧
      (∀ j, r ≠ slot d j) ∧ r ≠ oldR d ∧ r ≠ newR d) args xs)
    (Ft : ℕ → List (Fin n) → Bool) (tab : ℕ → List Bool) (htab0 : tab 0 = [])
    (htabS : ∀ t, tab (t + 1) = (allTuples n a).map (Ft t))
    (hbody : ∀ t, t < n ^ a → ∀ (s' : State) (w : List (Fin n)), w.length = a →
      (∀ r, (∀ i, i < a → r ≠ slot d i) → r ≠ oldR d → r ≠ newR d → s' r = s r) →
      s' (oldR d) = tab t →
      (∀ i (h : i < w.length), s' (slot d i) = List.replicate w[i].val true) →
      exec body s' = update s' 2 (Ft t w :: s' 2)) :
    exec (cLfp body d a args) s = update s 2 ((tab (n ^ a)).getD
        (Nat.ofDigits n xs) false :: s 2) := by
  have hn1 : newR d ≠ 1 := by have := newR_ge d; omega
  have ho1 : oldR d ≠ 1 := by have := oldR_ge d; omega
  have hn2 : newR d ≠ 2 := by have := newR_ge d; omega
  have ho2 : oldR d ≠ 2 := by have := oldR_ge d; omega
  have hon : oldR d ≠ newR d := oldR_ne_newR d d
  have htl : ∀ t, (tab t).length ≤ n ^ a := by
    intro t; cases t with
    | zero => simp [htab0]
    | succ t => simp [htabS, length_allTuples]
  -- the stage invariant
  let SI : ℕ → State → Prop := fun t σ =>
    (∀ r, (∀ i, i < a → r ≠ slot d i) → r ≠ oldR d → r ≠ newR d → σ r = s r) ∧
      σ (oldR d) = tab t ∧ σ (newR d) = [] ∧ ∀ i, i < a → (σ (slot d i)).length ≤ n
  have hσ1 : ∀ t σ, SI t σ → σ 1 = s 1 := fun t σ h =>
    h.1 1 (fun i _ => by have := slot_ge d i; omega) ho1.symm hn1.symm
  have step : ∀ t, t < n ^ a → ∀ σ, SI t σ → SI (t + 1) (exec (stage body d a) σ) := by
    intro t ht σ hσ
    obtain ⟨hfr, hold', hnew', hsl'⟩ := hσ
    have hσn : (σ 1).length = n := by rw [hσ1 t σ ⟨hfr, hold', hnew', hsl'⟩, hn]
    obtain ⟨e1, e2, e3⟩ := exec_enumTuples (rn := 1) (new := newR d) (sl := slot d)
      (body := .seq body (moveTop 2 (newR d))) (fun i j e => (slot_inj.mp e).2)
      (fun i => by have := slot_ge d i; omega) (fun i => slot_ne_newR d i d) hn1.symm n a σ
      (Ft t) hσn hsl' (fun s' w hw hfr' hsl'' => by
        have hb := hbody t ht s' w hw (fun r hr ho hn' => by
          rw [hfr' r hr hn', hfr r hr ho hn'])
          (by rw [hfr' _ (fun i _ => (slot_ne_oldR d i d).symm) hon, hold']) hsl''
        rw [exec_seq, hb, exec_moveTop hn2.symm, update_self]
        dsimp only
        rw [update_of_ne hn2, update_idem, update_eq_self])
    set σ₁ := exec (enumTuples 1 (slot d) a (.seq body (moveTop 2 (newR d)))) σ with hσ₁
    have hσ₁1 : (σ₁ 1).length = n := by
      rw [e3 1 (fun i _ => by have := slot_ge d i; omega) hn1.symm, hσn]
    have hσ₁o : σ₁ (oldR d) = tab t := by
      rw [e3 _ (fun i _ => (slot_ne_oldR d i d).symm) hon, hold']
    rw [hnew', List.append_nil] at e1
    have hlenN : ((allTuples n a).map (Ft t)).reverse.length = n ^ a := by
      simp [length_allTuples]
    simp only [stage, exec_seq]
    rw [← hσ₁, exec_nestedLoop (p := .pop (oldR d)) ho1 a, iter_pop, hσ₁1, hσ₁o,
      List.drop_eq_nil_of_le (htl t)]
    rw [exec_nestedLoop (noWrite_moveTop hn1 ho1) a, iter_moveTop hon.symm,
      update_of_ne (Ne.symm ho1), hσ₁1, update_of_ne (Ne.symm hon), e1,
      List.drop_eq_nil_of_le (by rw [hlenN]), List.take_of_length_le (by rw [hlenN]),
      List.reverse_reverse, update_self, List.append_nil]
    refine ⟨fun r hr ho hn' => ?_, ?_, ?_, fun i hi => ?_⟩
    · rw [update_of_ne ho, update_of_ne hn', update_of_ne ho, e3 r hr hn', hfr r hr ho hn']
    · rw [update_self, htabS]
    · rw [update_of_ne (Ne.symm hon), update_self]
    · rw [update_of_ne (slot_ne_oldR d i d), update_of_ne (slot_ne_newR d i d),
        update_of_ne (slot_ne_oldR d i d)]
      exact e2 i hi
  have allSt : ∀ t, t ≤ n ^ a → SI t ((exec (stage body d a))^[t] s) := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨fun _ _ _ _ => rfl, by rw [htab0]; exact hold, hnew,
          fun i _ => by
            change (s (slot d i)).length ≤ n
            rw [hcl]; simp⟩
    | succ t ih =>
        intro ht
        rw [iterate_succ_apply']
        exact step t (by omega) _ (ih (by omega))
  obtain ⟨f1, f2, f3, f4⟩ := allSt (n ^ a) le_rfl
  set σ := (exec (stage body d a))^[n ^ a] s with hσ
  have hσn : (σ 1).length = n := by rw [hσ1 _ σ ⟨f1, f2, f3, f4⟩, hn]
  have hscr : ∀ r, r < 11 → r ≠ 2 → σ r = s r := fun r hr _ =>
    f1 r (fun i _ => by have := slot_ge d i; omega) (by have := oldR_ge d; omega)
      (by have := newR_ge d; omega)
  rw [cLfp, exec_seq, exec_nestedLoop (noWrite_stage hbw) a, hn, ← hσ, exec_seq]
  rw [exec_cLookup (hargs.imp fun r x ⟨q1, q2, q3, q4, q5, q6⟩ => ⟨by
      rw [f1 r (fun i _ => q4 i) q5 q6]; exact q1, by rw [hσn]; exact q2, q3⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        have := oldR_ge d; omega)
    (by rw [hscr 6 (by omega) (by omega), h6]) (by rw [hscr 7 (by omega) (by omega), h7])
    (by rw [hscr 8 (by omega) (by omega), h8]) (by rw [hscr 9 (by omega) (by omega), h9])]
  rw [exec_seq, exec_nestedLoop (p := .pop (oldR d)) ho1 a, iter_pop, update_of_ne ho2,
    update_of_ne (by omega : (1 : ℕ) ≠ 2), hσn, f2, List.drop_eq_nil_of_le (htl _)]
  funext r
  rw [exec_clrSlots a _ (fun i hi => by
    rw [update_of_ne (slot_ne_oldR d i d), update_of_ne (by have := slot_ge d i; omega),
      update_of_ne (by omega : (1 : ℕ) ≠ oldR d), update_of_ne (by omega : (1 : ℕ) ≠ 2), hσn]
    exact f4 i hi)]
  by_cases hr : ∃ i, i < a ∧ r = slot d i
  · obtain ⟨i, hi, rfl⟩ := hr
    rw [ite_eq_left ⟨i, hi, rfl⟩, update_of_ne (by have := slot_ge d i; omega), hcl]
  · rw [ite_eq_right hr]
    simp only [not_exists, not_and] at hr
    by_cases ho : r = oldR d
    · subst ho; rw [update_self, update_of_ne ho2, hold]
    · rw [update_of_ne ho]
      by_cases h2 : r = 2
      · subst h2
        rw [update_self, update_self,
          f1 2 (fun i _ e => by have := slot_ge d i; omega) ho2.symm hn2.symm]
      · rw [update_of_ne h2, update_of_ne h2]
        by_cases hn' : r = newR d
        · subst hn'; rw [f3, hnew]
        · exact f1 r (fun i hi => hr i hi) ho hn'

/-! ### Frame facts: the loops of a compiled formula run over register `1`, which it never
writes -/

theorem noWrite_pushUnits {r : ℕ} : ∀ {ts : List ℕ}, (∀ t ∈ ts, t ≠ r) → NoWrite r (pushUnits ts)
  | [], _ => trivial
  | t :: ts, h => ⟨h t (by simp), noWrite_pushUnits fun t' ht' => h t' (by simp [ht'])⟩

theorem loopsOver_pushUnits {r : ℕ} : ∀ {ts : List ℕ}, LoopsOver r (pushUnits ts)
  | [] => trivial
  | _ :: _ => ⟨trivial, loopsOver_pushUnits⟩

theorem noWrite_copyCounter {rn a b c r : ℕ} (ha : a ≠ r) (hb : b ≠ r) (hc : c ≠ r) :
    NoWrite r (copyCounter rn a b c) := by
  simp [copyCounter, unitTransfer, NoWrite, ha, hc, noWrite_pushUnits, hb]

theorem loopsOver_copyCounter {rn a b c : ℕ} : LoopsOver rn (copyCounter rn a b c) := by
  simp [copyCounter, unitTransfer, LoopsOver, loopsOver_pushUnits]

theorem noWrite_addScaled {rn a i ra rc re r : ℕ} (ha : a ≠ r) (h1 : ra ≠ r) (h2 : rc ≠ r)
    (h3 : re ≠ r) : NoWrite r (addScaled rn a i ra rc re) := by
  simp [addScaled, NoWrite, noWrite_copyCounter ha h2 h3, h2,
    noWrite_nestedLoop (p := .push true ra) h1 i]

theorem loopsOver_addScaled {rn a i ra rc re : ℕ} : LoopsOver rn (addScaled rn a i ra rc re) := by
  simp [addScaled, LoopsOver, loopsOver_copyCounter, loopsOver_nestedLoop (p :=
      .push true ra) trivial i]

theorem noWrite_addDigits {rn ra rc re r : ℕ} (h1 : ra ≠ r) (h2 : rc ≠ r) (h3 : re ≠ r) :
    ∀ {regs : List ℕ} (i : ℕ), (∀ x ∈ regs, x ≠ r) → NoWrite r (addDigits rn ra rc re regs i)
  | [], _, _ => trivial
  | x :: xs, i, h => ⟨noWrite_addScaled (h x (by simp)) h1 h2 h3,
      noWrite_addDigits h1 h2 h3 (i + 1) fun y hy => h y (by simp [hy])⟩

theorem loopsOver_addDigits {rn ra rc re : ℕ} :
    ∀ {regs : List ℕ} (i : ℕ), LoopsOver rn (addDigits rn ra rc re regs i)
  | [], _ => trivial
  | _ :: _, i => ⟨loopsOver_addScaled, loopsOver_addDigits (i + 1)⟩

theorem noWrite_cLookup {tbl r : ℕ} {regs : List ℕ} (htbl : tbl ≠ r) (h6 : 6 ≠ r) (h7 : 7 ≠ r)
    (h8 : 8 ≠ r) (h9 : 9 ≠ r) (h2 : 2 ≠ r) (hregs : ∀ x ∈ regs, x ≠ r) :
    NoWrite r (cLookup tbl regs) := by
  simp [cLookup, readEntry, readTop, NoWrite, noWrite_addDigits h6 h7 h8 0 hregs,
    noWrite_nestedLoop (noWrite_walkStep h6 htbl h9), noWrite_nestedLoop
        (noWrite_moveTop h9 htbl), h2]

theorem loopsOver_cLookup {tbl : ℕ} {regs : List ℕ} : LoopsOver 1 (cLookup tbl regs) := by
  have h1 : LoopsOver 1 (walkStep tbl 6 9) := by simp [walkStep, moveTop, LoopsOver]
  have h2 : LoopsOver 1 (moveTop 9 tbl) := by simp [moveTop, LoopsOver]
  simp [cLookup, readEntry, readTop, LoopsOver, loopsOver_addDigits, loopsOver_nestedLoop h1,
    loopsOver_nestedLoop h2]

theorem noWrite_compareCounters {res : Program} {x y : ℕ} (hres : NoWrite 1 res) (hx : x ≠ 1)
    (hy : y ≠ 1) :
    NoWrite 1 (compareCounters res 1 x y 6 7 8 10) := by
  simp [compareCounters, compareLoop, clearReg, NoWrite,
      noWrite_copyCounter hx (by omega : (6 : ℕ) ≠ 1)
    (by omega : (8 : ℕ) ≠ 1), noWrite_copyCounter hy (by omega : (7 : ℕ) ≠ 1)
        (by omega : (8 : ℕ) ≠ 1),
    hres]

theorem loopsOver_compareCounters {res : Program} {x y : ℕ} (hres : LoopsOver 1 res) :
    LoopsOver 1 (compareCounters res 1 x y 6 7 8 10) := by
  simp [compareCounters, compareLoop, clearReg, LoopsOver, loopsOver_copyCounter, hres]

theorem noWrite_cBase (i : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x ≠ 1) : NoWrite 1 (cBase i l) := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> rcases i with _ | _ | i <;>
    first
    | (simp [cBase, NoWrite]; done)
    | exact noWrite_compareCounters (by simp [ltVerdict, NoWrite]) (hl x (by simp)) (hl y (by simp))
    | exact noWrite_cLookup (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro w (rfl | rfl)
            · exact hl _ (by simp)
            · exact hl _ (by simp))

theorem loopsOver_cBase (i : ℕ) (l : List ℕ) : LoopsOver 1 (cBase i l) := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> rcases i with _ | _ | i <;>
    first
    | (simp [cBase, LoopsOver]; done)
    | exact loopsOver_compareCounters (by simp [ltVerdict, LoopsOver])
    | exact loopsOver_cLookup

theorem noWrite_compileFormula : ∀ (φ : OGFO) (d : ℕ) (ctx : ℕ → ℕ) (renv : ℕ → Option (ℕ × ℕ)),
    (∀ j, ctx j ≠ 1) → (∀ R tbl a, renv R = some (tbl, a) → tbl ≠ 1) →
    NoWrite 1 (compileFormula φ d ctx renv)
  | .eq a b, d, ctx, renv, hc, _ =>
      noWrite_compareCounters (by simp [eqVerdict, NoWrite]) (hc a) (hc b)
  | .rel i args, d, ctx, renv, hc, hr => by
      simp only [compileFormula]
      rcases h : renv i with _ | ⟨tbl, a⟩
      · exact noWrite_cBase i _ (by simpa using fun j _ => hc j)
      · exact noWrite_cLookup (hr i tbl a h) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by simpa using fun j _ => hc j)
  | .not φ, d, ctx, renv, hc, hr => by
      simp [compileFormula, notTop, NoWrite, noWrite_compileFormula φ d ctx renv hc hr]
  | .and φ ψ, d, ctx, renv, hc, hr => by
      simp [compileFormula, andTop, NoWrite, noWrite_compileFormula φ d ctx renv hc hr,
          noWrite_compileFormula ψ d ctx renv hc hr]
  | .or φ ψ, d, ctx, renv, hc, hr => by
      simp [compileFormula, orTop, NoWrite, noWrite_compileFormula φ d ctx renv hc hr,
          noWrite_compileFormula ψ d ctx renv hc hr]
  | .exists φ, d, ctx, renv, hc, hr => by
      have hs : slot d 0 ≠ 1 := by have := slot_ge d 0; omega
      have hb := noWrite_compileFormula φ (d + 1) (exCtx d ctx) renv
        (fun j => by cases j <;> simp [exCtx, hs, hc]) hr
      simp [compileFormula, cEx, orTop, clearReg, NoWrite, hs, hb]
  | .lfp R a φ args, d, ctx, renv, hc, hr => by
      have hs : ∀ j, slot d j ≠ 1 := fun j => by have := slot_ge d j; omega
      have ho : oldR d ≠ 1 := by have := oldR_ge d; omega
      have hb := noWrite_compileFormula φ (d + 1) (lfpCtx d a ctx)
          (update renv R (some (oldR d, a)))
        (fun j => by unfold lfpCtx; split_ifs <;> simp [hs, hc])
        (fun R' tbl a' h => by
          by_cases e : R' = R
          · subst e
            rw [update_self] at h
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
            exact ho
          · rw [update_of_ne e] at h; exact hr R' tbl a' h)
      have hcs : ∀ k, NoWrite 1 (clrSlots d k) := by
        intro k
        induction k with
        | zero => trivial
        | succ k ih => exact ⟨hs k, ih⟩
      simp only [compileFormula, cLfp, NoWrite]
      exact ⟨noWrite_nestedLoop (noWrite_stage hb) a, noWrite_cLookup ho (by omega) (by omega)
        (by omega) (by omega) (by omega) (by simpa using fun j _ => hc j),
        noWrite_nestedLoop (p := .pop (oldR d)) ho a, hcs a⟩

theorem loopsOver_compileFormula : ∀ (φ : OGFO) (d : ℕ) (ctx : ℕ → ℕ) (renv : ℕ → Option (ℕ × ℕ)),
    LoopsOver 1 (compileFormula φ d ctx renv)
  | .eq a b, d, ctx, renv => loopsOver_compareCounters (by simp [eqVerdict, LoopsOver])
  | .rel i args, d, ctx, renv => by
      simp only [compileFormula]
      rcases renv i with _ | ⟨tbl, a⟩
      · exact loopsOver_cBase i _
      · exact loopsOver_cLookup
  | .not φ, d, ctx, renv => by simp [compileFormula, notTop, LoopsOver,
      loopsOver_compileFormula φ d ctx renv]
  | .and φ ψ, d, ctx, renv => by
      simp [compileFormula, andTop, LoopsOver, loopsOver_compileFormula φ d ctx renv,
          loopsOver_compileFormula ψ d ctx renv]
  | .or φ ψ, d, ctx, renv => by
      simp [compileFormula, orTop, LoopsOver, loopsOver_compileFormula φ d ctx renv,
          loopsOver_compileFormula ψ d ctx renv]
  | .exists φ, d, ctx, renv => by
      simp [compileFormula, cEx, orTop, clearReg, LoopsOver,
          loopsOver_compileFormula φ (d + 1) (exCtx d ctx) renv]
  | .lfp R a φ args, d, ctx, renv => by
      have hb := loopsOver_compileFormula φ (d + 1) (lfpCtx d a ctx)
          (update renv R (some (oldR d, a)))
      have hcs : ∀ k, LoopsOver 1 (clrSlots d k) := by
        intro k
        induction k with
        | zero => trivial
        | succ k ih => exact ⟨⟨rfl, trivial⟩, ih⟩
      have hst : LoopsOver 1 (stage (compileFormula φ (d + 1) (lfpCtx d a ctx)
          (update renv R (some (oldR d, a)))) d a) := by
        refine ⟨loopsOver_enumTuples (by simp [LoopsOver, moveTop, hb]) a,
          loopsOver_nestedLoop (p := .pop (oldR d)) trivial a,
          loopsOver_nestedLoop (p := moveTop (newR d) (oldR d)) (by simp [LoopsOver, moveTop]) a⟩
      simp only [compileFormula, cLfp, LoopsOver]
      exact ⟨loopsOver_nestedLoop hst a, loopsOver_cLookup,
        loopsOver_nestedLoop (p := .pop (oldR d)) trivial a, hcs a⟩

/-- **Stages as tables.** The tables of the stages of a fixed point of arity $a$ over numbers
below $n$: the empty table for stage $0$ and, for stage $t + 1$, the list of the values $F_t(w)$
over all $a$-tuples $w$, in order. -/
def tabOf (n a : ℕ) (F : ℕ → List (Fin n) → Bool) : ℕ → List Bool
  | 0 => []
  | t + 1 => (allTuples n a).map (F t)

/-- **Assignment under an existential quantifier.** The assignment sending variable $0$ to $a$
and variable $j + 1$ to $\rho(j)$. -/
def exAsg {n : ℕ} (ρ : ℕ → Fin n) (a : Fin n) : ℕ → Fin n
  | 0 => a
  | j + 1 => ρ j

theorem ogEval_exists (G : OrderedGraph) (ρ : ℕ → Fin G.1) (S : ℕ → List (Fin G.1) → Prop)
    (φ : OGFO) : ogEval G ρ S (.exists φ) ↔ ∃ a, ogEval G (exAsg ρ a) S φ := by
  rw [ogEval]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, (congrArg (fun f => ogEval G f S φ) ?_).mp ha⟩
    funext j
    cases j <;> rfl
  · rintro ⟨a, ha⟩
    refine ⟨a, (congrArg (fun f => ogEval G f S φ) ?_).mp ha⟩
    funext j
    cases j <;> rfl

theorem forall₂_map_map {α β γ : Type*} {R : β → γ → Prop} {f : α → β} {g : α → γ} :
    ∀ {l : List α}, (∀ x ∈ l, R (f x) (g x)) → List.Forall₂ R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: l, h => .cons (h x (by simp)) (forall₂_map_map fun y hy => h y (by simp [hy]))

section EvalInv

variable {G : OrderedGraph} {d : ℕ} {ctx : ℕ → ℕ} {renv : ℕ → Option (ℕ × ℕ)}
  {ρ : ℕ → Fin G.1} {S : ℕ → List (Fin G.1) → Prop} {s : State}

theorem EvalInv.len (h : EvalInv G d ctx renv ρ S s) : (s 1).length = G.1 := by
  rw [h.hN, List.length_replicate]

theorem EvalInv.upd2 (h : EvalInv G d ctx renv ρ S s) (l : List Bool) :
    EvalInv G d ctx renv ρ S (update s 2 l) :=
  h.congr (fun r h2 _ _ _ _ _ => update_of_ne h2 _ _) fun j => by
    obtain ⟨c1, c2, c3⟩ := h.hclean d j le_rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [update_of_ne (by have := slot_ge d j; omega), c1]
    · rw [update_of_ne (by have := oldR_ge d; omega), c2]
    · rw [update_of_ne (by have := newR_ge d; omega), c3]

theorem EvalInv.ctx_far (h : EvalInv G d ctx renv ρ S s) (j : ℕ) :
    ctx j ∉ [1, 6, 7, 8, 10, 2] ∧ (∀ i, ctx j ≠ slot d i) ∧ ctx j ≠ oldR d ∧ ctx j ≠ newR d := by
  rcases h.hctxReg j with e | ⟨d', j', hd', e⟩
  · rw [e]
    refine ⟨by decide, fun i e' => ?_, fun e' => ?_, fun e' => ?_⟩
    · have := slot_ge d i; omega
    · have := oldR_ge d; omega
    · have := newR_ge d; omega
  · rw [e]
    refine ⟨by simp; have := slot_ge d' j'; omega, fun i e' => ?_, slot_ne_oldR _ _ _,
      slot_ne_newR _ _ _⟩
    have := slot_inj.mp e'; omega

theorem EvalInv.ex (h : EvalInv G d ctx renv ρ S s) (v : Fin G.1) (l : List Bool) :
    EvalInv G (d + 1) (exCtx d ctx) renv (exAsg ρ v) S
      (update (update s 2 l) (slot d 0) (List.replicate v true)) := by
  have hs2 : slot d 0 ≠ 2 := by have := slot_ge d 0; omega
  have hfix : ∀ r, r < 11 → r ≠ 2 →
      update (update s 2 l) (slot d 0) (List.replicate v true) r = s r := fun r hr h2 => by
    rw [update_of_ne (by have := slot_ge d 0; omega), update_of_ne h2]
  have hfar : ∀ r, r ≠ 2 → r ≠ slot d 0 →
      update (update s 2 l) (slot d 0) (List.replicate v true) r = s r := fun r h2 h0 => by
    rw [update_of_ne h0, update_of_ne h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j => ?_, fun j => ?_, fun R tbl a hR w hw => ?_,
    fun R tbl a hR => ?_, h.hbase, fun d' j hd' => ?_⟩
  · rw [hfix 1 (by omega) (by omega)]; exact h.hN
  · rw [hfix 0 (by omega) (by omega)]; exact h.hT
  · rw [hfix 4 (by omega) (by omega)]; exact h.hZ
  · rw [hfix 6 (by omega) (by omega)]; exact h.h6
  · rw [hfix 7 (by omega) (by omega)]; exact h.h7
  · rw [hfix 8 (by omega) (by omega)]; exact h.h8
  · rw [hfix 9 (by omega) (by omega)]; exact h.h9
  · rw [hfix 10 (by omega) (by omega)]; exact h.h10
  · cases j with
    | zero => simp [exCtx, exAsg]
    | succ j =>
        obtain ⟨f1, f2, -, -⟩ := h.ctx_far j
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at f1
        rw [exCtx, hfar _ f1.2.2.2.2.2 (f2 0)]
        exact h.hctx j
  · cases j with
    | zero => exact .inr ⟨d, 0, by omega, rfl⟩
    | succ j =>
        rcases h.hctxReg j with e | ⟨d', j', hd', e⟩
        · exact .inl e
        · exact .inr ⟨d', j', by omega, e⟩
  · obtain ⟨d', hd', rfl⟩ := h.hrelReg R tbl a hR
    rw [hfar _ (by have := oldR_ge d'; omega) (slot_ne_oldR d 0 d').symm]
    exact h.hrel R _ a hR w hw
  · obtain ⟨d', hd', rfl⟩ := h.hrelReg R tbl a hR
    exact ⟨d', by omega, rfl⟩
  · obtain ⟨c1, c2, c3⟩ := h.hclean d' j (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hfar _ (by have := slot_ge d' j; omega) (fun e => by have := slot_inj.mp e; omega), c1]
    · rw [hfar _ (by have := oldR_ge d'; omega) (slot_ne_oldR d 0 d').symm, c2]
    · rw [hfar _ (by have := newR_ge d'; omega) (slot_ne_newR d 0 d').symm, c3]

theorem EvalInv.lfp (h : EvalInv G d ctx renv ρ S s) (R a : ℕ) (X : List (Fin G.1) → Prop)
    (tbl : List Bool)
    (hX : ∀ w : List (Fin G.1), w.length = a →
      (X w ↔ tbl.getD (Nat.ofDigits G.1 (w.map Fin.val)) false = true))
    (w : List (Fin G.1)) (hw : w.length = a) (s' : State)
    (hfr : ∀ r, (∀ i, i < a → r ≠ slot d i) → r ≠ oldR d → r ≠ newR d → s' r = s r)
    (hold : s' (oldR d) = tbl)
    (hsl : ∀ i (hi : i < w.length), s' (slot d i) = List.replicate w[i].val true) :
    EvalInv G (d + 1) (lfpCtx d a ctx) (update renv R (some (oldR d, a)))
      (fun j => if j < a then w.getD j (ρ 0) else ρ (j - a)) (update S R X) s' := by
  have hfix : ∀ r, r < 11 → s' r = s r := fun r hr =>
    hfr r (fun i _ e => by have := slot_ge d i; omega) (by have := oldR_ge d; omega)
      (by have := newR_ge d; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j => ?_, fun j => ?_, fun R' tbl' a' hR w' hw' => ?_,
    fun R' tbl' a' hR => ?_, fun R' hR => ?_, fun d' j hd' => ?_⟩
  · rw [hfix 1 (by omega)]; exact h.hN
  · rw [hfix 0 (by omega)]; exact h.hT
  · rw [hfix 4 (by omega)]; exact h.hZ
  · rw [hfix 6 (by omega)]; exact h.h6
  · rw [hfix 7 (by omega)]; exact h.h7
  · rw [hfix 8 (by omega)]; exact h.h8
  · rw [hfix 9 (by omega)]; exact h.h9
  · rw [hfix 10 (by omega)]; exact h.h10
  · unfold lfpCtx
    split_ifs with hj
    · rw [hsl j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some]
    · obtain ⟨-, f2, f3, f4⟩ := h.ctx_far (j - a)
      rw [hfr _ (fun i _ => f2 i) f3 f4]
      exact h.hctx (j - a)
  · unfold lfpCtx
    split_ifs with hj
    · exact .inr ⟨d, j, by omega, rfl⟩
    · rcases h.hctxReg (j - a) with e | ⟨d', j', hd', e⟩
      · exact .inl e
      · exact .inr ⟨d', j', by omega, e⟩
  · by_cases e : R' = R
    · subst e
      rw [update_self] at hR
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hR)
      rw [update_self, hold]
      exact hX w' hw'
    · rw [update_of_ne e] at hR
      rw [update_of_ne e]
      obtain ⟨d', hd', rfl⟩ := h.hrelReg R' tbl' a' hR
      rw [hfr _ (fun i _ e' => slot_ne_oldR d i d' e'.symm)
        (fun e' => by have := oldR_inj.mp e'; omega) (oldR_ne_newR d' d)]
      exact h.hrel R' _ a' hR w' hw'
  · by_cases e : R' = R
    · subst e
      rw [update_self] at hR
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hR)
      exact ⟨d, by omega, rfl⟩
    · rw [update_of_ne e] at hR
      obtain ⟨d', hd', rfl⟩ := h.hrelReg R' tbl' a' hR
      exact ⟨d', by omega, rfl⟩
  · have e : R' ≠ R := by rintro rfl; simp at hR
    rw [update_of_ne e] at hR ⊢
    exact h.hbase R' hR
  · obtain ⟨c1, c2, c3⟩ := h.hclean d' j (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hfr _ (fun i _ e => by have := slot_inj.mp e; omega) (slot_ne_oldR _ _ _)
        (slot_ne_newR _ _ _), c1]
    · rw [hfr _ (fun i _ e => slot_ne_oldR d i d' e.symm)
        (fun e => by have := oldR_inj.mp e; omega) (oldR_ne_newR _ _), c2]
    · rw [hfr _ (fun i _ e => slot_ne_newR d i d' e.symm) (fun e => oldR_ne_newR d d' e.symm)
        (fun e => by have := newR_inj.mp e; omega), c3]

end EvalInv

theorem upd_dec {s : State} {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P) :
    update s 2 (b :: s 2) = update s 2 (decide P :: s 2) := by
  rw [show b = decide P from by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact h]

open Classical in
theorem exec_compileFormula (G : OrderedGraph) : ∀ (φ : OGFO) (d : ℕ) (ctx : ℕ → ℕ)
    (renv : ℕ → Option (ℕ × ℕ)) (ρ : ℕ → Fin G.1) (S : ℕ → List (Fin G.1) → Prop) (s : State),
    OGWellFormed (fun R => (renv R).map Prod.snd) φ → EvalInv G d ctx renv ρ S s →
    exec (compileFormula φ d ctx renv) s = update s 2 (decide (ogEval G ρ S φ) :: s 2)
  | .eq a b, d, ctx, renv, ρ, S, s, _, h => by
      obtain ⟨fa, -, -, -⟩ := h.ctx_far a
      obtain ⟨fb, -, -, -⟩ := h.ctx_far b
      rw [compileFormula, cAtomEq, exec_eqCounters (by decide) fa fb (h.hctx a) (h.hctx b)
        (by rw [h.len]; exact (ρ a).isLt.le) (by rw [h.len]; exact (ρ b).isLt.le) h.h6 h.h7 h.h8
        h.h10]
      refine upd_dec ?_
      rw [ogEval, decide_eq_true_iff]
      exact Fin.val_inj
  | .rel i args, d, ctx, renv, ρ, S, s, hwf, h => by
      have hargs : ∀ j ∈ args, s (ctx j) = List.replicate (ρ j).val true ∧ (ρ j).val < (s 1).length
          ∧ ctx j ∉ [1, 6, 7, 8] := fun j _ => by
        obtain ⟨f1, -, -, -⟩ := h.ctx_far j
        refine ⟨h.hctx j, by rw [h.len]; exact (ρ j).isLt, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at f1 ⊢
        exact ⟨f1.1, f1.2.1, f1.2.2.1, f1.2.2.2.1⟩
      rcases hr : renv i with _ | ⟨tbl, a⟩
      · have hb := h.hbase i hr
        simp only [OGWellFormed, hr, Option.map_none] at hwf
        simp only [compileFormula, hr]
        rcases i with _ | _ | i
        · obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (by simpa using hwf)
          obtain ⟨fx, -, -, -⟩ := h.ctx_far x
          obtain ⟨fy, -, -, -⟩ := h.ctx_far y
          simp only [List.map_cons, List.map_nil]
          rw [cBase, cAtomLt, exec_ltCounters (by decide) fx fy (h.hctx x) (h.hctx y)
            (by rw [h.len]; exact (ρ x).isLt.le) (by rw [h.len]; exact (ρ y).isLt.le) h.h6 h.h7
            h.h8 h.h10]
          refine upd_dec ?_
          rw [ogEval, hb, decide_eq_true_iff]
          simp [ogBase]
        · obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (by simpa using hwf)
          simp only [List.map_cons, List.map_nil]
          rw [cBase, exec_cLookup (xs := [(ρ y).val, (ρ x).val])
            (.cons (hargs y (by simp)) (.cons (hargs x (by simp)) .nil)) (by decide) h.h6 h.h7 h.h8
            h.h9, h.hT, h.len]
          refine upd_dec ?_
          rw [ogEval, hb]
          simp only [ogBase, ogEdge, Nat.ofDigits_cons, Nat.ofDigits_nil, List.map_cons,
              List.map_nil]
          rw [show (ρ y).val + G.1 * ((ρ x).val + G.1 * 0) = (ρ x).val * G.1 + (ρ y).val by
            ring]
        · have hc : cBase (i + 2) (args.map ctx) = .push false 2 := by
            rcases args.map ctx with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl
          rw [hc, exec_push]
          refine upd_dec ?_
          rw [ogEval, hb]
          simp [ogBase]
      · have hlen : args.length = a := by simpa [OGWellFormed, hr] using hwf
        simp only [compileFormula, hr]
        rw [exec_cLookup (xs := args.map fun j => (ρ j).val) (forall₂_map_map hargs)
          (by obtain ⟨d', -, rfl⟩ := h.hrelReg i tbl a hr
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              have := oldR_ge d'; omega) h.h6 h.h7 h.h8 h.h9, h.len]
        refine upd_dec ?_
        rw [ogEval, show (args.map fun j => (ρ j).val) = (args.map ρ).map Fin.val by simp]
        exact (h.hrel i tbl a hr (args.map ρ) (by simp [hlen])).symm
  | .not φ, d, ctx, renv, ρ, S, s, hwf, h => by
      rw [OGWellFormed] at hwf
      rw [compileFormula, exec_seq, exec_compileFormula G φ d ctx renv ρ S s hwf h,
          exec_notTop _ _ _ (update_self _ _ _),
        update_idem]
      refine upd_dec ?_
      rw [ogEval]
      simp
  | .and φ ψ, d, ctx, renv, ρ, S, s, hwf, h => by
      rw [OGWellFormed] at hwf
      rw [compileFormula, exec_seq, exec_compileFormula G φ d ctx renv ρ S s hwf.1 h, exec_seq,
        exec_compileFormula G ψ d ctx renv ρ S _ hwf.2 (h.upd2 _),
        exec_andTop _ _ _ _ (by rw [update_self, update_self]), update_idem, update_idem]
      refine upd_dec ?_
      rw [ogEval]
      simp
  | .or φ ψ, d, ctx, renv, ρ, S, s, hwf, h => by
      rw [OGWellFormed] at hwf
      rw [compileFormula, exec_seq, exec_compileFormula G φ d ctx renv ρ S s hwf.1 h, exec_seq,
        exec_compileFormula G ψ d ctx renv ρ S _ hwf.2 (h.upd2 _),
        exec_orTop _ _ _ _ (by rw [update_self, update_self]), update_idem, update_idem]
      refine upd_dec ?_
      rw [ogEval]
      simp
  | .exists φ, d, ctx, renv, ρ, S, s, hwf, h => by
      rw [OGWellFormed] at hwf
      have hs2 : slot d 0 ≠ 2 := by have := slot_ge d 0; omega
      rw [compileFormula, exec_cEx (h.hclean d 0 le_rfl).1 (fun v => if hv : v < G.1 then
          decide (ogEval G (exAsg ρ ⟨v, hv⟩) S φ) else false)
          (fun v hv l => by
            have hv' : v < G.1 := by rw [← h.len]; exact hv
            rw [exec_compileFormula G φ (d + 1) (exCtx d ctx) renv _ S _ hwf (h.ex ⟨v, hv'⟩ l),
                dite_eq_left hv',
              update_of_ne hs2.symm, update_self]), h.len]
      refine upd_dec ?_
      rw [ogEval_exists, List.any_eq_true]
      constructor
      · rintro ⟨v, hv, hE⟩
        have hv' : v < G.1 := List.mem_range.mp hv
        rw [dite_eq_left hv', decide_eq_true_iff] at hE
        exact ⟨⟨v, hv'⟩, hE⟩
      · rintro ⟨a, ha⟩
        exact ⟨a.val, List.mem_range.mpr a.isLt, by rw [dite_eq_left a.isLt]; simpa using ha⟩
  | .lfp R a φ args, d, ctx, renv, ρ, S, s, hwf, h => by
      rw [OGWellFormed] at hwf
      obtain ⟨-, hlen, hwfφ⟩ := hwf
      have hwf' : OGWellFormed (fun R' => (update renv R (some (oldR d, a)) R').map Prod.snd)
          φ := by
        convert hwfφ using 1
        funext R'
        by_cases e : R' = R
        · subst e; simp
        · simp [update_of_ne e]
      have hpos : 0 < G.1 := Fin.pos (ρ 0)
      obtain ⟨Ft, hFt⟩ : ∃ Ft : ℕ → List (Fin G.1) → Bool, Ft = fun t w =>
          decide (ogEval G (fun j => if j < a then w.getD j (ρ 0) else ρ (j - a))
            (update S R (ogEval.ogLFPIter G ρ S R a φ t)) φ) := ⟨_, rfl⟩
      have hX : ∀ t (w : List (Fin G.1)), w.length = a →
          (ogEval.ogLFPIter G ρ S R a φ t w ↔
            (tabOf G.1 a Ft t).getD (Nat.ofDigits G.1 (w.map Fin.val)) false = true) := by
        intro t w hw
        cases t with
        | zero => rw [ogEval.ogLFPIter]; simp [tabOf]
        | succ t =>
            rw [tabOf, ← hw, getD_allTuples, hFt, ogEval.ogLFPIter, hw]
            simp
      have hb1 := noWrite_compileFormula φ (d + 1) (lfpCtx d a ctx)
          (update renv R (some (oldR d, a)))
        (fun j => by
          unfold lfpCtx
          split_ifs
          · have := slot_ge d j; omega
          · obtain ⟨f1, -, -, -⟩ := h.ctx_far (j - a)
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at f1
            exact f1.1)
        (fun R' tbl a' hR' => by
          by_cases e : R' = R
          · subst e
            rw [update_self] at hR'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hR')
            have := oldR_ge d; omega
          · rw [update_of_ne e] at hR'
            obtain ⟨d', -, rfl⟩ := h.hrelReg R' tbl a' hR'
            have := oldR_ge d'; omega)
      rw [compileFormula, exec_cLfp G.1 h.len hb1 (fun j => (h.hclean d j le_rfl).1)
        (h.hclean d 0 le_rfl).2.1 (h.hclean d 0 le_rfl).2.2 h.h6 h.h7 h.h8 h.h9
        (xs := args.map fun j => (ρ j).val)
        (forall₂_map_map fun j _ => by
          obtain ⟨f1, f2, f3, f4⟩ := h.ctx_far j
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at f1 ⊢
          exact ⟨h.hctx j, (ρ j).isLt, ⟨f1.1, f1.2.1, f1.2.2.1, f1.2.2.2.1⟩, f2, f3, f4⟩)
        Ft (tabOf G.1 a Ft) rfl (fun t => rfl)
        (fun t _ s' w hw hfr hold hsl => by
          rw [exec_compileFormula G φ (d + 1) (lfpCtx d a ctx)
            (update renv R (some (oldR d, a))) _ _ s' hwf'
            (h.lfp R a _ _ (hX t) w hw s' hfr hold hsl), hFt])]
      refine upd_dec ?_
      rw [ogEval, show (args.map fun j => (ρ j).val) = (args.map ρ).map Fin.val by simp]
      exact (hX (G.1 ^ a) (args.map ρ) (by simp [hlen])).symm


/-- **Largest register of a program.** The largest register named by a push, pop, branch or loop
of a program ($0$ if there is none). -/
def maxReg : Program → ℕ
  | .skip => 0
  | .push _ r => r
  | .pop r => r
  | .branch r p₀ p₁ p₂ => max r (max (maxReg p₀) (max (maxReg p₁) (maxReg p₂)))
  | .seq p q => max (maxReg p) (maxReg q)
  | .loop r p => max r (maxReg p)

theorem regsBelow_of_maxReg_lt : ∀ (p : Program) {m : ℕ}, maxReg p < m → RegsBelow m p
  | .skip, _, _ => trivial
  | .push _ _, _, h => h
  | .pop _, _, h => h
  | .branch _ p₀ p₁ p₂, _, h => by
      simp only [maxReg, max_lt_iff] at h
      exact ⟨h.1, regsBelow_of_maxReg_lt p₀ h.2.1, regsBelow_of_maxReg_lt p₁ h.2.2.1,
        regsBelow_of_maxReg_lt p₂ h.2.2.2⟩
  | .seq p q, _, h => by
      simp only [maxReg, max_lt_iff] at h
      exact ⟨regsBelow_of_maxReg_lt p h.1, regsBelow_of_maxReg_lt q h.2⟩
  | .loop _ p, _, h => by
      simp only [maxReg, max_lt_iff] at h
      exact ⟨h.1, regsBelow_of_maxReg_lt p h.2⟩

theorem stepBound_mono : ∀ (p : Program) {a b : ℕ}, a ≤ b → stepBound p a ≤ stepBound p b
  | .skip, _, _, _ => le_rfl
  | .push _ _, _, _, _ => le_rfl
  | .pop _, _, _, _ => le_rfl
  | .branch _ p₀ p₁ p₂, _, _, h => by
      have := stepBound_mono p₀ h; have := stepBound_mono p₁ h; have := stepBound_mono p₂ h
      simp only [stepBound]; omega
  | .seq p q, _, _, h => by
      have := stepBound_mono p h; have := stepBound_mono q h
      simp only [stepBound]; omega
  | .loop _ p, a, b, h => by
      have := stepBound_mono p h
      simp only [stepBound]
      have := Nat.mul_le_mul h (Nat.add_le_add_right this 1)
      omega

/-- **One parsing step.** While the flag register $5$ is empty: pop the top bit of register $0$;
if it is true, add a unit to register $1$; if it is false, set the flag. -/
def parseStep : Program :=
  .branch 5 (.branch 0 .skip (.seq (.pop 0) (.push true 5)) (.seq (.pop 0) (.push true 1)))
    .skip .skip

/-- **The evaluator.** Read the unary layout $1^n 0 t$ from register $0$ (leaving $n$ in unary on
register $1$ and $t$ on register $0$); if no $0$ was found answer false; if $n = 0$ answer $b$;
otherwise run the body (which pushes a truth value on register $2$) and move its value to the
answer register $3$. -/
def evaluator (body : Program) (b : Bool) : Program :=
  .seq (.loop 0 parseStep) (.branch 5 (.push false 3) (.push false 3)
    (.branch 1 (.push b 3) (.push b 3) (.seq body (moveTop 2 3))))

theorem steps_parseStep (s : State) : steps parseStep s ≤ 4 := by
  simp only [parseStep, steps]
  split <;> (try split) <;> simp

theorem leading_trues : ∀ x : List Bool,
    ∃ k, x = List.replicate k true ∨ ∃ t, x = List.replicate k true ++ false :: t
  | [] => ⟨0, .inl rfl⟩
  | false :: t => ⟨0, .inr ⟨t, rfl⟩⟩
  | true :: x => by
      obtain ⟨k, h | ⟨t, h⟩⟩ := leading_trues x
      · exact ⟨k + 1, .inl (by rw [h]; rfl)⟩
      · exact ⟨k + 1, .inr ⟨t, by rw [h]; rfl⟩⟩

theorem iter_parse_prefix (k : ℕ) (rest : List Bool) (s : State) (h1 : s 1 = []) (h5 : s 5 = [])
    (h0 : s 0 = List.replicate k true ++ rest) :
    ∀ j, j ≤ k → (exec parseStep)^[j] s =
      update (update s 0 (List.replicate (k - j) true ++ rest)) 1 (List.replicate j true) := by
  intro j hj
  refine iter_closed (g := fun i => update (update s 0 (List.replicate (k - i) true ++ rest)) 1
    (List.replicate i true)) (by funext r; simp only [update_apply]; split_ifs <;> simp_all) j
    (fun i hi => ?_)
  obtain ⟨y, hy⟩ : ∃ y, k - i = y + 1 := ⟨k - i - 1, by omega⟩
  unfold parseStep
  rw [exec_branch]
  simp only [update_of_ne (by omega : (5 : ℕ) ≠ 1), update_of_ne (by omega : (5 : ℕ) ≠ 0), h5,
    List.head?_nil]
  rw [exec_branch]
  simp only [update_of_ne (by omega : (0 : ℕ) ≠ 1), update_self, hy, List.replicate_succ,
    List.cons_append, List.head?_cons, exec_seq, exec_pop, exec_push, List.tail_cons]
  funext r
  simp only [update_apply]
  split_ifs <;> simp_all
  omega

/-- **The state after parsing a layout.** For a number $k$ and a list $t$: register $0$ holds $t$,
register $1$ holds $k$ in unary, the flag register $5$ is set and every other register is empty. -/
def parsed (k : ℕ) (t : List Bool) : State :=
  update (update (update (fun _ => []) 0 t) 1 (List.replicate k true)) 5 [true]

theorem exec_parse_none (k : ℕ) :
    exec (.loop 0 parseStep) (update (fun _ => []) 0 (List.replicate k true)) =
      update (update (fun _ => []) 0 []) 1 (List.replicate k true) := by
  rw [exec_loop, update_self, List.length_replicate,
    iter_parse_prefix k [] _ (by simp) (by simp) (by simp) k le_rfl]
  funext r
  simp only [update_apply]
  split_ifs <;> simp_all

theorem exec_parse_some (k : ℕ) (t : List Bool) :
    exec (.loop 0 parseStep) (update (fun _ => []) 0 (List.replicate k true ++ false :: t)) =
      parsed k t := by
  rw [exec_loop, update_self]
  have hlen : (List.replicate k true ++ false :: t).length = t.length + (k + 1) := by simp; omega
  rw [hlen, iterate_add_apply, iterate_succ_apply',
    iter_parse_prefix k (false :: t) _ (by simp) (by simp) (by simp) k le_rfl]
  have hstep : exec parseStep (update (update (update (fun _ => []) 0
      (List.replicate k true ++ false :: t)) 0 (List.replicate (k - k) true ++ false :: t)) 1
      (List.replicate k true)) = parsed k t := by
    unfold parseStep
    rw [exec_branch]
    simp only [update_apply, show (5 : ℕ) ≠ 1 by omega, show (5 : ℕ) ≠ 0 by omega, ite_false,
      List.head?_nil]
    rw [exec_branch]
    simp only [update_apply, show (0 : ℕ) ≠ 1 by omega, ite_true, ite_false, Nat.sub_self,
      List.replicate_zero, List.nil_append, List.head?_cons, exec_seq, exec_pop, exec_push]
    funext r
    simp only [parsed, update_apply]
    split_ifs <;> simp_all
  have hfix : exec parseStep (parsed k t) = parsed k t := by
    unfold parseStep
    rw [exec_branch]
    simp [parsed, exec_skip]
  rw [hstep, iterate_fixed hfix]

theorem exec_evaluator_none (body : Program) (b : Bool) (k : ℕ) :
    exec (evaluator body b) (update (fun _ => []) 0 (List.replicate k true)) 3 = [false] := by
  rw [evaluator, exec_seq, exec_parse_none, exec_branch]
  simp [exec_push]

theorem exec_evaluator_zero (body : Program) (b : Bool) (t : List Bool) :
    exec (evaluator body b) (update (fun _ => []) 0 (List.replicate 0 true ++ false :: t)) 3 =
      [b] := by
  rw [evaluator, exec_seq, exec_parse_some, exec_branch]
  simp only [parsed, update_self, List.head?_cons]
  rw [exec_branch]
  simp [exec_push]

theorem exec_evaluator_pos (body : Program) (b : Bool) (k : ℕ) (hk : 0 < k) (t : List Bool)
    (e : Bool)
    (hbody : exec body (parsed k t) = update (parsed k t) 2 (e :: parsed k t 2)) :
    exec (evaluator body b) (update (fun _ => []) 0 (List.replicate k true ++ false :: t)) 3 =
      [e] := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [evaluator, exec_seq, exec_parse_some, exec_branch]
  simp only [parsed, update_self, List.head?_cons]
  rw [exec_branch]
  simp only [update_apply, show (1 : ℕ) ≠ 5 by omega, ite_false, ite_true, List.replicate_succ,
    List.head?_cons]
  rw [exec_seq]
  rw [show (update (update (update (fun _ => []) 0 t) 1 (true :: List.replicate k' true)) 5
    [true]) = parsed (k' + 1) t by rw [parsed, List.replicate_succ], hbody,
    exec_moveTop (by omega)]
  simp [parsed]

open Classical in
/-- **Body of the evaluator for a formula.** The program that the evaluator runs after parsing:
when the formula is well-formed with positive fixed points, the compiled formula at binder depth
$0$, with every variable on the zero register $4$ and no fixed-point symbol, which pushes the
truth value of the formula on register $2$; otherwise the program that pushes false on
register $2$. -/
noncomputable def formulaBody (φ : OGFO) : Program :=
  if OGWellFormed (fun _ => none) φ ∧ AllLFPPositive φ then compileFormula φ 0 (fun _ => 4)
      (fun _ => none)
  else .push false 2

theorem inv_parsed (k : ℕ) (hk : 0 < k) (t : List Bool) :
    EvalInv (k, t) 0 (fun _ => 4) (fun _ => none) (fun _ => ⟨0, hk⟩)
      (ogBase (k, t) (fun _ _ => False)) (parsed k t) := by
  have hreg : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 5 → parsed k t r = [] := fun r h0 h1 h5 => by
    simp [parsed, h0, h1, h5]
  refine ⟨by simp [parsed], by simp [parsed], hreg 4 (by omega)
    (by omega) (by omega), hreg 6 (by omega) (by omega) (by omega), hreg 7 (by omega) (by omega)
    (by omega), hreg 8 (by omega) (by omega) (by omega), hreg 9 (by omega) (by omega) (by omega),
    hreg 10 (by omega) (by omega) (by omega), fun j => hreg 4 (by omega) (by omega) (by omega),
    fun j => .inl rfl, fun R tbl a h => by simp at h, fun R tbl a h => by simp at h,
    fun R _ => rfl, fun d' j _ => ⟨?_, ?_, ?_⟩⟩
  · have := slot_ge d' j; exact hreg _ (by omega) (by omega) (by omega)
  · have := oldR_ge d'; exact hreg _ (by omega) (by omega) (by omega)
  · have := newR_ge d'; exact hreg _ (by omega) (by omega) (by omega)

open Classical in
theorem exec_formulaBody (φ : OGFO) (k : ℕ) (hk : 0 < k) (t : List Bool) :
    exec (formulaBody φ) (parsed k t) = update (parsed k t) 2
      (decide (ogLFPSat (k, t) hk φ) :: parsed k t 2) := by
  unfold formulaBody ogLFPSat
  split_ifs with h
  · rw [exec_compileFormula (k, t) φ 0 (fun _ => 4) (fun _ => none) _ _ _ h.1 (inv_parsed k hk t)]
    refine congrArg (fun c => update (parsed k t) 2 (c :: parsed k t 2)) ?_
    exact decide_eq_decide.mpr ⟨fun h' => ⟨h.1, h.2, h'⟩, fun h' => h'.2.2⟩
  · rw [exec_push]
    refine congrArg (fun c => update (parsed k t) 2 (c :: parsed k t 2)) ?_
    rw [eq_comm, decide_eq_false_iff_not]
    exact fun h' => h ⟨h'.1, h'.2.1⟩

/-- **The answer of the evaluator.** The bit that the evaluator program for a formula and a
boolean leaves on top of the answer register, run on a bit list (false if there is none). -/
noncomputable def evalAnswer (φ : OGFO) (b : Bool) (x : List Bool) : Bool :=
  (exec (evaluator (formulaBody φ) b) (update (fun _ => []) 0 x) 3).headD false

theorem exec_evaluator_single (φ : OGFO) (b : Bool) (x : List Bool) :
    exec (evaluator (formulaBody φ) b) (update (fun _ => []) 0 x) 3 = [evalAnswer φ b x] := by
  suffices h : ∃ c, exec (evaluator (formulaBody φ) b) (update (fun _ => []) 0 x) 3 = [c] by
    obtain ⟨c, hc⟩ := h
    rw [evalAnswer, hc]; rfl
  obtain ⟨k, rfl | ⟨t, rfl⟩⟩ := leading_trues x
  · exact ⟨false, exec_evaluator_none _ b k⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨b, exec_evaluator_zero _ b t⟩
    · classical
      exact ⟨_, exec_evaluator_pos _ b k hk t _ (exec_formulaBody φ k hk t)⟩

theorem evalAnswer_nil (φ : OGFO) (b : Bool) : evalAnswer φ b [] = false := by
  have h : exec (evaluator (formulaBody φ) b) (update (fun _ => []) 0 []) 3 = [false] :=
    exec_evaluator_none _ b 0
  rw [evalAnswer, h]; rfl

open Classical in
theorem evalAnswer_layout (φ : OGFO) (b : Bool) (n : ℕ) (t : List Bool) :
    evalAnswer φ b (layout n t) = if h : 0 < n then decide (ogLFPSat (n, t) h φ) else b := by
  rw [evalAnswer, layout]
  split_ifs with h
  · rw [exec_evaluator_pos _ b n h t _ (exec_formulaBody φ n h t)]; rfl
  · obtain rfl : n = 0 := by omega
    rw [exec_evaluator_zero]; rfl

/-- **The evaluator after parsing.** For a body program and a boolean $b$: if the flag register
$5$ is empty, push false on the answer register $3$; otherwise, if register $1$ is empty push $b$
on register $3$, and if it is not, run the body and move the top bit of register $2$ onto
register $3$. -/
def afterParse (body : Program) (b : Bool) : Program :=
  .branch 5 (.push false 3) (.push false 3)
    (.branch 1 (.push b 3) (.push b 3) (.seq body (moveTop 2 3)))

theorem loopsOver_formulaBody (φ : OGFO) : LoopsOver 1 (formulaBody φ) := by
  unfold formulaBody; split_ifs
  · exact loopsOver_compileFormula _ _ _ _
  · trivial

theorem noWrite_formulaBody (φ : OGFO) : NoWrite 1 (formulaBody φ) := by
  unfold formulaBody; split_ifs
  · exact noWrite_compileFormula _ _ _ _ (fun _ => by omega) (fun _ _ _ h => by simp at h)
  · exact (by omega : (2 : ℕ) ≠ 1)

theorem steps_evaluator (φ : OGFO) (b : Bool) (x : List Bool) :
    steps (evaluator (formulaBody φ) b) (update (fun _ => []) 0 x) ≤
      7 * x.length + 3 + stepBound (afterParse (formulaBody φ) b) x.length := by
  have hloop : LoopsOver 1 (afterParse (formulaBody φ) b) := by
    simp [afterParse, LoopsOver, moveTop, loopsOver_formulaBody φ]
  have hnw : NoWrite 1 (afterParse (formulaBody φ) b) := by
    simp [afterParse, NoWrite, moveTop, noWrite_formulaBody φ]
  have hp : steps (.loop 0 parseStep) (update (fun _ => []) 0 x) ≤ 7 * x.length + 3 := by
    simp only [steps, update_self]
    have := iterSteps_le_of (r := 3) (B := 4) (f := exec parseStep) (c := steps parseStep)
      (s := update (fun _ => []) 0 x)
      (fun s' => exec_noWrite (p := parseStep) (by simp [parseStep, NoWrite]) s')
      (fun s' _ => steps_parseStep s') x.length _ rfl
    omega
  have hN : (exec (.loop 0 parseStep) (update (fun _ => []) 0 x) 1).length ≤ x.length := by
    obtain ⟨k, rfl | ⟨t, rfl⟩⟩ := leading_trues x
    · rw [exec_parse_none]; simp
    · rw [exec_parse_some]; simp [parsed]
  have hr := steps_le hloop hnw (exec (.loop 0 parseStep) (update (fun _ => []) 0 x))
  have hm := stepBound_mono (afterParse (formulaBody φ) b) hN
  change steps (.loop 0 parseStep) _ + steps (afterParse (formulaBody φ) b) _ ≤ _
  omega

open Classical in
public theorem exists_isPolyTime_evaluator (φ : OGFO) (b : Bool) :
    ∃ g : List Bool → Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime g ∧ g [] = false ∧
      ∀ (n : ℕ) (t : List Bool), t.length = n * n →
        g (layout n t) = if h : 0 < n then decide (ogLFPSat (n, t) h φ) else b := by
  refine ⟨evalAnswer φ b, ?_, evalAnswer_nil φ b, fun n t _ => evalAnswer_layout φ b n t⟩
  exact isPolyTime_of_prog (evaluator (formulaBody φ) b)
    (max (maxReg (evaluator (formulaBody φ) b)) 3 + 1) (regsBelow_of_maxReg_lt _ (by omega)) 0 3
    (by omega) (by omega) (evalAnswer φ b)
    (7 * Polynomial.X + 3 + stepPoly (afterParse (formulaBody φ) b))
    (exec_evaluator_single φ b)
    (fun x => by
      have := steps_evaluator φ b x
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, eval_stepPoly]
      norm_num
      omega)

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.StackProg
