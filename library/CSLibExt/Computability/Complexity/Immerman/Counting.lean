/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Immerman.Reach
public import CSLibExt.Computability.Complexity.ConfigGraph.Encode

/-!
# The inductive-counting register program

A nondeterministic register program that accepts exactly when no accepting node of a graph is
reachable from its start node, for a graph on the nodes $\{0, \dots, 2^w - 1\}$ presented by
register-program routines (`PresentedGraph`): a setup routine, a routine writing the code of the
start node, and routines testing an edge and testing acceptance on codes (`bin w x` for node $x$).

The program follows the inductive counting method of N. Immerman, "Nondeterministic space is
closed under complementation", SIAM Journal on Computing 17 (1988), 935-938, and R. Szelepcsényi,
"The method of forced enumeration for nondeterministic automata", Acta Informatica 26 (1988),
279-284: it computes the sizes $c_m$ of the layers $R_m$ (`reachLayer`) for $m = 0, \dots, 2^w$ and
then checks, with the exact count $c_{2^w}$, that no node of $R_{2^w}$ is accepting. Membership
in $R_m$ is certified by a guessed path; the count $c_m$ forces the program to certify every
node of $R_m$.

## Main definitions

- `Cslib.Complexity.Immerman.PresentedGraph`: a graph presented by register-program routines.
- `Cslib.Complexity.Immerman.PresentedGraph.prog`: the inductive-counting program.

## Main results

- `Cslib.Complexity.Immerman.PresentedGraph.exec_prog_iff`: the program has a run from the empty
  state exactly when no node of the last layer is accepting, and then it ends in a determined
  state whose result register holds `[true]`.
- `Cslib.Complexity.Immerman.PresentedGraph.accepts_iff`: the program has a run ending with
  `true` on top of the result register exactly when no accepting node is reachable from the
  start node.
-/

@[expose] public section

namespace Cslib.Complexity.Immerman

open Function Finset Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE
open Cslib.Complexity.ConfigGraph (bin_zero)

/-! ### Generic helpers -/

section helpers

variable {R J P : Type} [DecidableEq R] {body : P → Cmd R J P}
  {Ret : J → List Bool → List Bool → Prop} {B : ℕ}

-- **Sequencing a deterministic step.** If the runs of $c$ from $s$ end exactly in $X$, the runs
-- of `c ;; d` from $s$ are the runs of $d$ from $X$.
theorem exec_seq_of_det {n : ℕ} {c d : Cmd R J P} {s X s' : Regs R}
    (h : ∀ t, Exec body Ret B (n + 1) c s t ↔ t = X) :
    Exec body Ret B n (c ;; d) s s' ↔ Exec body Ret B n d X s' := by
  rw [exec_seq_iff]; simp only [h, exists_eq_left]

-- **Sequencing a conditional step.** If the runs of $c$ from $s$ end exactly in $X$ when $C$
-- holds and do not exist otherwise, the runs of `c ;; d` from $s$ are the runs of $d$ from $X$
-- when $C$ holds.
private theorem exec_seq_of_cond {n : ℕ} {c d : Cmd R J P} {s X s' : Regs R} {C : Prop}
    (h : ∀ t, Exec body Ret B (n + 1) c s t ↔ t = X ∧ C) :
    Exec body Ret B n (c ;; d) s s' ↔ C ∧ Exec body Ret B n d X s' := by
  rw [exec_seq_iff]; simp only [h, and_assoc, exists_eq_left]

-- **Sequencing an assertion.**
private theorem exec_seq_assertT {n : ℕ} {f : R} {d : Cmd R J P} {s s' : Regs R}
    (hfit : Fits B (n + 1) s) :
    Exec body Ret B n (assertT f ;; d) s s' ↔
      (s f).head? = some true ∧ Exec body Ret B n d (update s f (s f).tail) s' := by
  rw [exec_seq_iff]
  simp only [exec_assertT_iff, hfit, true_and]
  constructor
  · rintro ⟨t, ⟨h, rfl⟩, h2⟩; exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩; exact ⟨_, ⟨h, rfl⟩, h2⟩

end helpers

-- **Bitstrings of a given length are numerals.**
private theorem exists_bin' {l : List Bool} {w : ℕ}
    (hl : l.length = w) : ∃ y < 2 ^ w, bin w y = l := by
  subst hl; exact exists_bin l

/-- Closes an equation between two register states of `CountReg ⊕ S` register by register. -/
macro "st_eq" : tactic =>
  `(tactic| (funext q; rcases q with q | q <;> (try cases q) <;>
    first | rfl | simp [Function.update_apply, *]))

variable {S J P : Type} [DecidableEq S] {body : P → Cmd (CountReg ⊕ S) J P}
  {Ret : J → List Bool → List Bool → Prop} {B : ℕ}

/-- **Moving a register.** `mvR a b` moves $a$ in front of $b$ and empties $a$. -/
def mvR (a b : CountReg) : Cmd (CountReg ⊕ S) J P := mvo (.inl a) (.inl b) (.inl .y)

-- **Runs of `mvR`.** If $a \ne b$, neither is `y`, $s$ is framed, $b$ is empty, $n + 4 \le B$
-- and $L \le B$, then the runs of `mvR a b` from $s$ end exactly in
-- $s[a \mapsto [\,], b \mapsto s(a)]$.
private theorem exec_mvR_iff {n L : ℕ} {s s' : Regs (CountReg ⊕ S)} {a b : CountReg} (hab : a ≠ b)
    (hay : a ≠ .y)
    (hby : b ≠ .y) (hs : Framed L s) (hb : s (.inl b) = []) (hn : n + 4 ≤ B) (hL : L ≤ B) :
    Exec body Ret B n (mvR a b) s s' ↔
      s' = update (update s (.inl a) []) (.inl b) (s (.inl a)) := by
  have h := exec_mvo (body := body) (Ret := Ret) (n := n) (s := s) (a := .inl a) (b := .inl b)
    (y := .inl .y) (Sum.inl_injective.ne hab) (Sum.inl_injective.ne hay)
    (Sum.inl_injective.ne hby) (hs.scr .y rfl) hn (hs.bdB hL)
    (by
      rw [hb, List.append_nil]
      exact ((hs.bdB hL).update _ (by simp)).update _ (le_trans (hs.bd _) hL))
  rw [hb, List.append_nil] at h
  exact exec_iff_of_noOracle rfl h

/-! ### Presented graphs -/

/-- **Constant registers.** `CountReg.cst r = true` exactly for `W`, `one`, `zero1`, `top`, `oneW`,
`zW`. -/
def CountReg.cst : CountReg → Bool
  | .W | .one | .zero1 | .top | .oneW | .zW => true
  | _ => false

/-- **Admissible states.** `Admissible w L ctx s` says that $s$ is framed with bound $L$, the client
registers hold `ctx`, and the constant registers hold their values: $W$ holds $w$ true bits,
`one`, `zero1`, `top` hold `bin (w + 1)` of $1$, $0$, $2^w$, and `oneW`, `zW` hold `bin w` of
$1$, $0$. -/
structure Admissible (w L : ℕ) (ctx : S → List Bool) (s : Regs (CountReg ⊕ S)) : Prop where
  /-- The frame. -/
  frm : Framed L s
  /-- The client registers. -/
  cx : ∀ q, s (.inr q) = ctx q
  /-- The width in unary. -/
  cW : s (.inl .W) = List.replicate w true
  /-- The numeral one. -/
  cone : s (.inl .one) = bin (w + 1) 1
  /-- The numeral zero. -/
  czero : s (.inl .zero1) = bin (w + 1) 0
  /-- The numeral $2^w$. -/
  ctop : s (.inl .top) = bin (w + 1) (2 ^ w)
  /-- The numeral one of width $w$. -/
  coneW : s (.inl .oneW) = bin w 1
  /-- The numeral zero of width $w$. -/
  czW : s (.inl .zW) = bin w 0

-- **Updating a work register keeps a state admissible.**
theorem Admissible.update {w L : ℕ} {ctx : S → List Bool} {s : Regs (CountReg ⊕ S)}
    (h : Admissible w L ctx s)
    (r : CountReg) (l : List Bool) (hr : r.scr = false) (hc : r.cst = false) (hl : l.length ≤ L) :
    Admissible w L ctx (update s (.inl r) l) := by
  have hne : ∀ c₀ : CountReg, c₀.cst = true → (Sum.inl c₀ : CountReg ⊕ S) ≠ .inl r := fun c₀ hc' =>
    Sum.inl_injective.ne (by rintro rfl; rw [hc] at hc'; exact absurd hc' (by decide))
  exact ⟨h.frm.update hr hl, fun q => by rw [update_of_ne (by simp)]; exact h.cx q,
    by rw [update_of_ne (hne .W rfl)]; exact h.cW,
    by rw [update_of_ne (hne .one rfl)]; exact h.cone,
    by rw [update_of_ne (hne .zero1 rfl)]; exact h.czero,
    by rw [update_of_ne (hne .top rfl)]; exact h.ctop,
    by rw [update_of_ne (hne .oneW rfl)]; exact h.coneW,
    by rw [update_of_ne (hne .zW rfl)]; exact h.czW⟩

/-- **The state after setup.** $W$ holds $w$ true bits, the client registers hold `ctx`, and
every other register is empty. -/
def setupState (w : ℕ) (ctx : S → List Bool) : Regs (CountReg ⊕ S)
  | .inl .W => List.replicate w true
  | .inl _ => []
  | .inr q => ctx q

/-- **A graph presented by register-program routines.** The nodes are $0, \dots, 2^w - 1$, node $x$
having the code `bin w x`; $G$ is the edge test, $k_0$ the start node and $A$ the acceptance test.
The routines run in the bounded semantics with oracle relation `Ret` and bound $B$, at every depth
up to $40$, from admissible states (`Admissible w L ctx`): `setupC` from the empty state to
`setupState w ctx`; `initC` writes `bin w k0` into the empty register `a1`; `stepC` pushes onto the
empty flag `g` the bit $G(x, y)$ for the codes of $x$ and $y$ in `a1` and `a2`; `accC` pushes onto
`g` the bit $A(x)$ for the code of $x$ in `a1`. The oracle `jg` answers any one bit. -/
structure PresentedGraph (body : P → Cmd (CountReg ⊕ S) J P)
    (Ret : J → List Bool → List Bool → Prop)
    (B : ℕ) where
  /-- The guessing oracle. -/
  jg : J
  /-- The code width. -/
  w : ℕ
  /-- The register bound. -/
  L : ℕ
  /-- The contents of the client registers. -/
  ctx : S → List Bool
  /-- The edge test. -/
  G : ℕ → ℕ → Bool
  /-- The start node. -/
  k0 : ℕ
  /-- The acceptance test. -/
  A : ℕ → Bool
  /-- The setup routine. -/
  setupC : Cmd (CountReg ⊕ S) J P
  /-- The routine writing the start node. -/
  initC : Cmd (CountReg ⊕ S) J P
  /-- The edge-test routine. -/
  stepC : Cmd (CountReg ⊕ S) J P
  /-- The acceptance-test routine. -/
  accC : Cmd (CountReg ⊕ S) J P
  /-- The guessing oracle answers exactly the one-bit lists. -/
  hg : ∀ q o, Ret jg q o ↔ ∃ b, o = [b]
  /-- The width is positive. -/
  hw : 1 ≤ w
  /-- Numerals of width $w + 1$ fit the register bound. -/
  hwL : w + 1 ≤ L
  /-- The register bound leaves room. -/
  hLB : L + 4 ≤ B
  /-- The bound leaves room for the nesting of the program. -/
  hB : 64 ≤ B
  /-- The client registers fit the register bound. -/
  hctx : ∀ q, (ctx q).length ≤ L
  /-- The start node is a node. -/
  hk0 : k0 < 2 ^ w
  /-- The setup routine. -/
  hsetup : ∀ s', Exec body Ret B 1 setupC (fun _ => []) s' ↔ s' = setupState w ctx
  /-- The start-node routine. -/
  hinit : ∀ n ≤ 40, ∀ s, Admissible w L ctx s → s (.inl .a1) = [] → ∀ s',
    Exec body Ret B n initC s s' ↔ s' = update s (.inl .a1) (bin w k0)
  /-- The edge-test routine. -/
  hstep : ∀ n ≤ 40, ∀ s x y, Admissible w L ctx s → x < 2 ^ w → y < 2 ^ w →
    s (.inl .a1) = bin w x → s (.inl .a2) = bin w y → s (.inl .g) = [] → ∀ s',
    Exec body Ret B n stepC s s' ↔ s' = update s (.inl .g) [G x y]
  /-- The acceptance-test routine. -/
  hacc : ∀ n ≤ 40, ∀ s x, Admissible w L ctx s → x < 2 ^ w → s (.inl .a1) = bin w x →
    s (.inl .g) = [] → ∀ s', Exec body Ret B n accC s s' ↔ s' = update s (.inl .g) [A x]

namespace PresentedGraph

variable (H : PresentedGraph body Ret B)

/-- Admissible states of `H`. -/
abbrev Adm (s : Regs (CountReg ⊕ S)) : Prop := Admissible H.w H.L H.ctx s

/-- The layers of `H`: `reachLayer` for the nodes below $2^w$, the edge test and the start node. -/
abbrev lay (m : ℕ) : Finset ℕ := reachLayer (2 ^ H.w) (fun a b => H.G a b = true) H.k0 m

/-! ### The program -/

/-- Pushes onto `g` whether the nodes coded in `a1` and `a2` are equal or joined by an edge. -/
def edgeQ : Cmd (CountReg ⊕ S) J P :=
  H.stepC ;; .ifh (.inl .g) .skip (.pop (.inl .g) ;; eqT .a1 .a2 .g) .skip

/-- Continues only if the nodes coded in `a1` and `a2` are equal or joined by an edge. -/
def edgeChk : Cmd (CountReg ⊕ S) J P := H.edgeQ ;; assertT (.inl .g)

/-- One step of a guessed path: guesses a node, checks the step from `a1`, and moves to it. -/
def pstep : Cmd (CountReg ⊕ S) J P := guessW H.jg .a2 ;; H.edgeChk ;; clrR .a1 ;; mvR .a2 .a1

/-- Certifies that the node in `u` is in the layer whose index is in `i`, by a guessed path. -/
def pathC : Cmd (CountReg ⊕ S) J P :=
  H.initC ;; cpR .zero1 .j ;; countLoop .j .i .gp H.pstep ;; clrR .j ;; eqT .a1 .u .g ;;
    assertT (.inl .g) ;; clrR .a1

/-- Sets the flag `fl` if the top bit of `g` is true, and pops `g`. -/
def setFl : Cmd (CountReg ⊕ S) J P :=
  .ifh (.inl .g) .skip (.pop (.inl .g)) (.pop (.inl .g) ;; .pop (.inl .fl) ;; .push (.inl .fl) true)

/-- Pushes onto `g` whether the node in `u` equals the node in `v` or has an edge to it. -/
def edgeT : Cmd (CountReg ⊕ S) J P := cpR .u .a1 ;; cpR .v .a2 ;; H.edgeQ ;; clrR .a1 ;; clrR .a2

/-- Pushes onto `g` whether the node in `u` is accepting. -/
def accT : Cmd (CountReg ⊕ S) J P := cpR .u .a1 ;; H.accC ;; clrR .a1

/-- The body of the guessing loop: guesses whether the node in `u` is in the current layer; if
so, certifies it, counts it and records the test `test` in `fl`; then moves to the next node. -/
def ubody (test : Cmd (CountReg ⊕ S) J P) : Cmd (CountReg ⊕ S) J P :=
  .call H.jg (.inl .g) (.inl .g) ;;
    .ifh (.inl .g) .skip (.pop (.inl .g))
      (.pop (.inl .g) ;; H.pathC ;; incT .k .one ;; test ;; setFl) ;;
    incT .u .oneW

/-- A guessing phase: runs the guessing loop over all nodes, checks that it counted as many
nodes as the register `c` says, and leaves in `fl` whether `test` held for one of them. -/
def phase (test : Cmd (CountReg ⊕ S) J P) : Cmd (CountReg ⊕ S) J P :=
  cpR .zero1 .k ;; .push (.inl .fl) false ;; cpR .zero1 .mu ;; cpR .zW .u ;;
    countLoop .mu .top .gu (H.ubody test) ;; clrR .mu ;; clrR .u ;; eqT .k .c .g ;;
    assertT (.inl .g) ;; clrR .k

/-- For the node in `v`: adds $1$ to `c2` if it is in the next layer, and moves to the next
node. -/
def vbody : Cmd (CountReg ⊕ S) J P :=
  H.phase H.edgeT ;; .ifh (.inl .fl) .skip (.pop (.inl .fl)) (.pop (.inl .fl) ;; incT .c2 .one) ;;
    incT .v .oneW

/-- One stage: replaces the size of the current layer in `c` by the size of the next one. -/
def stage : Cmd (CountReg ⊕ S) J P :=
  cpR .zero1 .c2 ;; cpR .zero1 .mv ;; cpR .zW .v ;; countLoop .mv .top .gv H.vbody ;;
    clrR .mv ;; clrR .v ;; clrR .c ;; mvR .c2 .c

/-- The final check: rejects if a node of the last layer is accepting. -/
def finalC : Cmd (CountReg ⊕ S) J P :=
  H.phase H.accT ;; .ifh (.inl .fl) .skip (.pop (.inl .fl)) (rejectCmd (.inl .fl))

/-- The constants: `one`, `zero1`, `top`, `oneW`, `zW` from the width in `W`. -/
def mkC : Cmd (CountReg ⊕ S) J P :=
  fill false (.inl .W) (.inl .one) (.inl .y) ;; .push (.inl .one) true ;;
    fill false (.inl .W) (.inl .zero1) (.inl .y) ;; .push (.inl .zero1) false ;;
    .push (.inl .top) true ;; fill false (.inl .W) (.inl .top) (.inl .y) ;;
    fill false (.inl .W) (.inl .oneW) (.inl .y) ;; .pop (.inl .oneW) ;; .push (.inl .oneW) true ;;
    fill false (.inl .W) (.inl .zW) (.inl .y)

/-- The main loop and the final check. -/
def mainC : Cmd (CountReg ⊕ S) J P :=
  cpR .one .c ;; cpR .zero1 .i ;; countLoop .i .top .gi H.stage ;; H.finalC ;;
    .push (.inl .res) true

/-- **The inductive-counting program.** Setup, constants, the main loop over the layers and the
final check; it ends by pushing `true` onto `res`. -/
def prog : Cmd (CountReg ⊕ S) J P := H.setupC ;; mkC ;; H.mainC

/-! ### Correctness of the blocks -/

-- **Admissible states fit.**
private theorem fits_of_ok {s : Regs (CountReg ⊕ S)} (hs : H.Adm s) {n : ℕ}
    (hn : n ≤ 40) : Fits B n s := by
  have := H.hB; have := H.hLB
  exact hs.frm.fits (by omega) (by omega)

private theorem exec_edgeQ_iff {n : ℕ} (hn : n + 1 ≤ 40) {s s' : Regs (CountReg ⊕ S)} {x y : ℕ}
    (hs : H.Adm s) (hx : x < 2 ^ H.w) (hy : y < 2 ^ H.w) (ha1 : s (.inl .a1) = bin H.w x)
    (ha2 : s (.inl .a2) = bin H.w y) (hg : s (.inl .g) = []) :
    Exec body Ret B n H.edgeQ s s' ↔ s' = update s (.inl .g) [decide (x = y) || H.G x y] := by
  have := H.hB; have := H.hLB; have := H.hwL
  rw [edgeQ, exec_seq_of_det (H.hstep (n + 1) hn s x y hs hx hy ha1 ha2 hg), exec_ifh_iff,
    update_self]
  cases hG : H.G x y
  · simp only [List.head?_cons, pick, Bool.or_false]
    rw [exec_seq_of_det (X := s) (fun t => by
      rw [exec_pop_iff, update_self, update_idem, List.tail_cons, update_eq_self_of hg]
      exact ⟨fun h => h.2, fun h => ⟨H.fits_of_ok (hs.update .g _ rfl rfl (by simp; omega))
        (by omega), h⟩⟩)]
    rw [exec_eqT_iff (by decide) (by decide) (by decide) rfl rfl rfl hs.frm hg (by omega)
      (by omega) (by omega)]
    simp only [ha1, ha2, bin_inj H.w x y hx hy]
  · simp only [List.head?_cons, pick, Bool.or_true]
    rw [exec_skip_iff]
    exact ⟨fun h => h.2, fun h =>
      ⟨H.fits_of_ok (hs.update .g _ rfl rfl (by simp; omega)) (by omega), h⟩⟩

private theorem exec_edgeChk_iff {n : ℕ} (hn : n + 2 ≤ 40) {s s' : Regs (CountReg ⊕ S)} {x y : ℕ}
    (hs : H.Adm s) (hx : x < 2 ^ H.w) (hy : y < 2 ^ H.w) (ha1 : s (.inl .a1) = bin H.w x)
    (ha2 : s (.inl .a2) = bin H.w y) (hg : s (.inl .g) = []) :
    Exec body Ret B n H.edgeChk s s' ↔ s' = s ∧ (x = y ∨ H.G x y = true) := by
  have := H.hB; have := H.hLB; have := H.hwL
  rw [edgeChk, exec_seq_of_det (fun t => H.exec_edgeQ_iff (by omega) hs hx hy ha1 ha2 hg),
    exec_assertT_iff, update_self, update_idem, List.tail_cons, update_eq_self_of hg]
  simp only [List.head?_cons, Option.some.injEq, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, _, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨h, H.fits_of_ok (hs.update .g _ rfl rfl (by simp; omega)) (by omega), rfl⟩

private theorem exec_pstep_iff {n : ℕ} (hn : n + 3 ≤ 40) {s s' : Regs (CountReg ⊕ S)} {x : ℕ}
    (hs : H.Adm s) (hx : x < 2 ^ H.w) (ha1 : s (.inl .a1) = bin H.w x)
    (ha2 : s (.inl .a2) = []) (hg : s (.inl .g) = []) :
    Exec body Ret B n H.pstep s s' ↔
      ∃ y < 2 ^ H.w, s' = update s (.inl .a1) (bin H.w y) ∧ (x = y ∨ H.G x y = true) := by
  have := H.hB; have := H.hLB; have := H.hwL
  have hrest : ∀ y < 2 ^ H.w,
      (Exec body Ret B n (H.edgeChk ;; clrR .a1 ;; mvR .a2 .a1)
        (update s (.inl .a2) (bin H.w y)) s' ↔
        s' = update s (.inl .a1) (bin H.w y) ∧ (x = y ∨ H.G x y = true)) := by
    intro y hy
    have hs1 : H.Adm (update s (.inl .a2) (bin H.w y)) :=
      hs.update .a2 _ rfl rfl (by simp; omega)
    rw [exec_seq_of_cond (fun t => H.exec_edgeChk_iff (by omega) hs1 hx hy
      (by rw [update_of_ne (by simp)]; exact ha1) (by rw [update_self])
      (by rw [update_of_ne (by simp)]; exact hg))]
    rw [exec_seq_of_det (fun t => exec_clrR_iff (by omega) (hs1.frm.bdB (by omega)))]
    have hs2 : H.Adm (update (update s (.inl .a2) (bin H.w y)) (.inl .a1) []) :=
      hs1.update .a1 _ rfl rfl (by simp)
    rw [exec_mvR_iff (by decide) (by decide) (by decide) hs2.frm (by rw [update_self]) (by omega)
      (by omega)]
    have e : update (update (update (update s (.inl .a2) (bin H.w y)) (.inl .a1) []) (.inl .a2) [])
        (.inl .a1) (update (update s (.inl .a2) (bin H.w y)) (.inl .a1) [] (.inl .a2)) =
        update s (.inl .a1) (bin H.w y) := by st_eq
    rw [e, and_comm]
  rw [pstep, exec_seq_iff]
  constructor
  · rintro ⟨t, h1, h2⟩
    obtain ⟨l, hl, rfl⟩ := (exec_guessW_iff H.hg rfl hs.cW hs.frm (by rw [ha2]; simp; omega)
      (by omega) (by omega)).1 h1
    obtain ⟨y, hy, rfl⟩ := exists_bin' hl
    rw [ha2, List.append_nil] at h2
    exact ⟨y, hy, (hrest y hy).1 h2⟩
  · rintro ⟨y, hy, rfl, hc⟩
    refine ⟨_, (exec_guessW_iff H.hg rfl hs.cW hs.frm (by rw [ha2]; simp; omega) (by omega)
      (by omega)).2 ⟨bin H.w y, length_bin _ _, rfl⟩, ?_⟩
    rw [ha2, List.append_nil]
    exact (hrest y hy).2 ⟨rfl, hc⟩

private theorem exec_pathC_iff {n : ℕ} (hn : n + 7 ≤ 40) {s s' : Regs (CountReg ⊕ S)} {ku ki : ℕ}
    (hs : H.Adm s) (hku : ku < 2 ^ H.w) (hki : ki ≤ 2 ^ H.w) (hu : s (.inl .u) = bin H.w ku)
    (hi : s (.inl .i) = bin (H.w + 1) ki)
    (hc : ∀ r ∈ [CountReg.a1, .a2, .j, .g, .gp], s (.inl r) = []) :
    Exec body Ret B n H.pathC s s' ↔ s' = s ∧ ku ∈ H.lay ki := by
  have := H.hB; have := H.hLB; have := H.hwL
  have h1N : 1 ≤ 2 ^ H.w := Nat.one_le_two_pow
  have ha1 := hc .a1 (by simp)
  have ha2 := hc .a2 (by simp)
  have hj := hc .j (by simp)
  have hg := hc .g (by simp)
  have hgp := hc .gp (by simp)
  have hOk : ∀ m x, H.Adm (update (update s (.inl .a1) (bin H.w x)) (.inl .j) (bin (H.w + 1) m)) :=
    fun m x => (hs.update .a1 _ rfl rfl (by simp; omega)).update .j _ rfl rfl (by simp; omega)
  have hloop : ∀ t, Exec body Ret B (n + 1) (countLoop .j .i .gp H.pstep)
      (update (update s (.inl .a1) (bin H.w H.k0)) (.inl .j) (bin (H.w + 1) 0)) t ↔
      ∃ x', iterRel (fun _ x y => y < 2 ^ H.w ∧ (x = y ∨ H.G x y = true)) 0 ki H.k0 x' ∧
        t = update (update s (.inl .a1) (bin H.w x')) (.inl .j) (bin (H.w + 1) ki) := fun t =>
    exec_countLoop_iff (w := H.w) (L := H.L) (b := ki)
      (st := fun m x => update (update s (.inl .a1) (bin H.w x)) (.inl .j) (bin (H.w + 1) m))
      (mid := fun m x => update (update s (.inl .a1) (bin H.w x)) (.inl .j) (bin (H.w + 1) m))
      (Q := fun _ x => x < 2 ^ H.w) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by rw [pow_succ]; omega) H.hLB (by omega)
      (fun m _ x _ => ⟨(hOk m x).frm, by simp, by simp [hi], by simp [hs.cone], by simp [hgp]⟩)
      (fun m _ x _ => ⟨(hOk m x).frm, by simp, by simp [hi], by simp [hs.cone], by simp [hgp]⟩)
      (fun m _ x => by simp only [update_idem])
      (fun m _ x hx t => by
        rw [H.exec_pstep_iff (by omega) (hOk m x) hx (by simp) (by simp [ha2]) (by simp [hg])]
        constructor
        · rintro ⟨y, hy, rfl, h⟩; exact ⟨y, ⟨hy, h⟩, by st_eq⟩
        · rintro ⟨y, ⟨hy, h⟩, rfl⟩; exact ⟨y, hy, by st_eq, h⟩)
      (fun _ _ _ _ _ h => h.1) H.hk0 t
  have hrest : ∀ x' < 2 ^ H.w, (Exec body Ret B n
      (clrR .j ;; eqT .a1 .u .g ;; assertT (.inl .g) ;; clrR .a1)
      (update (update s (.inl .a1) (bin H.w x')) (.inl .j) (bin (H.w + 1) ki)) s' ↔
      s' = s ∧ x' = ku) := by
    intro x' hx'
    have hs1 : H.Adm (update s (.inl .a1) (bin H.w x')) := hs.update .a1 _ rfl rfl (by simp; omega)
    have e1 : update (update (update s (.inl .a1) (bin H.w x')) (.inl .j) (bin (H.w + 1) ki))
        (.inl .j) [] = update s (.inl .a1) (bin H.w x') := by st_eq
    rw [exec_seq_of_det (fun t => exec_clrR_iff (by omega) ((hOk ki x').frm.bdB (by omega))), e1]
    have hd : decide (update s (.inl .a1) (bin H.w x') (.inl .a1) =
        update s (.inl .a1) (bin H.w x') (.inl .u)) = decide (x' = ku) := by
      simp [hu, bin_inj H.w x' ku hx' hku]
    rw [exec_seq_of_det (fun t => exec_eqT_iff (by decide) (by decide) (by decide) rfl rfl rfl
      hs1.frm (by simp [hg]) (by omega) (by omega) (by omega)), hd]
    have hs2 : H.Adm (update (update s (.inl .a1) (bin H.w x')) (.inl .g) [decide (x' = ku)]) :=
      hs1.update .g _ rfl rfl (by simp; omega)
    rw [exec_seq_assertT (H.fits_of_ok hs2 (by omega))]
    simp only [update_self, List.head?_cons, Option.some.injEq, decide_eq_true_eq,
      List.tail_cons, update_idem]
    have hs3 : H.Adm (update (update s (.inl .a1) (bin H.w x')) (.inl .g) []) :=
      hs1.update .g _ rfl rfl (by simp)
    rw [exec_clrR_iff (by omega) (hs3.frm.bdB (by omega))]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨by st_eq, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by st_eq⟩
  have hS0 : H.Adm (update s (.inl .a1) (bin H.w H.k0)) := hs.update .a1 _ rfl rfl (by simp; omega)
  have hz : update s (.inl .a1) (bin H.w H.k0) (.inl .zero1) = bin (H.w + 1) 0 := by
    simp [hs.czero]
  rw [pathC, exec_seq_of_det (fun t => H.hinit (n + 1) (by omega) s hs ha1 t),
    exec_seq_of_det (fun t => exec_cpR_iff (by decide) (by decide) (by decide) hS0.frm
      (by simp [hj]) (by omega) (by omega)), hz, exec_seq_iff]
  simp only [hloop]
  constructor
  · rintro ⟨_, ⟨x', hx', rfl⟩, h2⟩
    have hmem := (iterRel_path _ _ _ ki x').1 hx'
    have hx'N : x' < 2 ^ H.w := by simpa using reachLayer_subset_range H.hk0 ki hmem
    obtain ⟨rfl, rfl⟩ := (hrest x' hx'N).1 h2
    exact ⟨rfl, hmem⟩
  · rintro ⟨rfl, hmem⟩
    exact ⟨_, ⟨ku, (iterRel_path _ _ _ ki ku).2 hmem, rfl⟩, (hrest ku hku).2 ⟨rfl, rfl⟩⟩

private theorem exec_edgeT_iff {n : ℕ} (hn : n + 2 ≤ 40) {s s' : Regs (CountReg ⊕ S)} {x y : ℕ}
    (hs : H.Adm s) (hx : x < 2 ^ H.w) (hy : y < 2 ^ H.w) (hu : s (.inl .u) = bin H.w x)
    (hv : s (.inl .v) = bin H.w y) (ha1 : s (.inl .a1) = []) (ha2 : s (.inl .a2) = [])
    (hg : s (.inl .g) = []) :
    Exec body Ret B n H.edgeT s s' ↔ s' = update s (.inl .g) [decide (x = y) || H.G x y] := by
  have := H.hB; have := H.hLB; have := H.hwL
  have hS1 : H.Adm (update s (.inl .a1) (bin H.w x)) := hs.update .a1 _ rfl rfl (by simp; omega)
  have hS2 : H.Adm (update (update s (.inl .a1) (bin H.w x)) (.inl .a2) (bin H.w y)) :=
    hS1.update .a2 _ rfl rfl (by simp; omega)
  have hS3 := hS2.update .g [decide (x = y) || H.G x y] rfl rfl (by simp; omega)
  have hv1 : update s (.inl .a1) (bin H.w x) (.inl .v) = bin H.w y := by simp [hv]
  rw [edgeT, exec_seq_of_det (fun t => exec_cpR_iff (by decide) (by decide) (by decide) hs.frm ha1
    (by omega) (by omega)), hu]
  rw [exec_seq_of_det (fun t => exec_cpR_iff (by decide) (by decide) (by decide) hS1.frm
    (by simp [ha2]) (by omega) (by omega)), hv1]
  rw [exec_seq_of_det (fun t => H.exec_edgeQ_iff (by omega) hS2 hx hy (by simp) (by simp)
    (by simp [hg]))]
  rw [exec_seq_of_det (fun t => exec_clrR_iff (by omega) (hS3.frm.bdB (by omega)))]
  rw [exec_clrR_iff (by omega) ((hS3.update .a1 [] rfl rfl (by simp)).frm.bdB (by omega))]
  constructor <;> rintro rfl <;> st_eq

private theorem exec_accT_iff {n : ℕ} (hn : n + 1 ≤ 40) {s s' : Regs (CountReg ⊕ S)} {x : ℕ}
    (hs : H.Adm s) (hx : x < 2 ^ H.w) (hu : s (.inl .u) = bin H.w x)
    (ha1 : s (.inl .a1) = []) (hg : s (.inl .g) = []) :
    Exec body Ret B n H.accT s s' ↔ s' = update s (.inl .g) [H.A x] := by
  have := H.hB; have := H.hLB; have := H.hwL
  have hS1 : H.Adm (update s (.inl .a1) (bin H.w x)) := hs.update .a1 _ rfl rfl (by simp; omega)
  have hS2 := hS1.update .g [H.A x] rfl rfl (by simp; omega)
  rw [accT, exec_seq_of_det (fun t => exec_cpR_iff (by decide) (by decide) (by decide) hs.frm ha1
    (by omega) (by omega)), hu]
  rw [exec_seq_of_det (fun t => H.hacc (n + 1) hn _ x hS1 hx (by simp) (by simp [hg]) t)]
  rw [exec_clrR_iff (by omega) (hS2.frm.bdB (by omega))]
  constructor <;> rintro rfl <;> st_eq

private theorem exec_setFl_iff {n : ℕ} (hn : n ≤ 39) {s s' : Regs (CountReg ⊕ S)} {bb f : Bool}
    (hs : H.Adm s) (hg : s (.inl .g) = [bb]) (hfl : s (.inl .fl) = [f]) :
    Exec body Ret B n setFl s s' ↔ s' = update (update s (.inl .g) []) (.inl .fl) [f || bb] := by
  have := H.hB; have := H.hLB; have := H.hwL
  have hs1 : H.Adm (update s (.inl .g) []) := hs.update .g [] rfl rfl (by simp)
  have hpop : ∀ m, m ≤ 40 → ∀ t, Exec body Ret B m (.pop (.inl .g)) s t ↔
      t = update s (.inl .g) [] := fun m hm t => by
    rw [exec_pop_iff, hg, List.tail_cons]
    exact ⟨fun h => h.2, fun h => ⟨H.fits_of_ok hs hm, h⟩⟩
  rw [setFl, exec_ifh_iff, hg]
  cases bb
  · simp only [List.head?_cons, pick, Bool.or_false]
    rw [hpop n (by omega), update_eq_self_of (f := update s (.inl .g) []) (by simp [hfl])]
  · simp only [List.head?_cons, pick, Bool.or_true]
    rw [exec_seq_of_det (hpop (n + 1) (by omega))]
    have hfl1 : update s (.inl .g) [] (.inl .fl) = [f] := by simp [hfl]
    rw [exec_seq_of_det (X := update (update s (.inl .g) []) (.inl .fl) []) (fun t => by
      rw [exec_pop_iff, hfl1, List.tail_cons]
      exact ⟨fun h => h.2, fun h => ⟨H.fits_of_ok hs1 (by omega), h⟩⟩)]
    rw [exec_push_iff, update_self, update_idem]
    exact ⟨fun h => h.2, fun h => ⟨H.fits_of_ok (hs1.update .fl [true] rfl rfl (by simp; omega))
      (by omega), h⟩⟩

private theorem exec_ubody_iff {n : ℕ} (hn : n + 9 ≤ 40) {test : Cmd (CountReg ⊕ S) J P}
    {p : ℕ → Bool}
    {s s' : Regs (CountReg ⊕ S)} {m ki kc : ℕ} {f : Bool}
    (hs : H.Adm s) (hm : m < 2 ^ H.w) (hki : ki ≤ 2 ^ H.w) (hu : s (.inl .u) = bin H.w m)
    (hi : s (.inl .i) = bin (H.w + 1) ki) (hk : s (.inl .k) = bin (H.w + 1) kc)
    (hfl : s (.inl .fl) = [f]) (hc : ∀ r ∈ [CountReg.a1, .a2, .j, .g, .gp], s (.inl r) = [])
    (htest : ∀ t, Exec body Ret B (n + 2) test (update s (.inl .k) (bin (H.w + 1) (kc + 1))) t ↔
      t = update (update s (.inl .k) (bin (H.w + 1) (kc + 1))) (.inl .g) [p m]) :
    Exec body Ret B n (H.ubody test) s s' ↔
      ∃ b', flagStep (H.lay ki) p m (kc, f) b' ∧
        s' = update (update (update s (.inl .k) (bin (H.w + 1) b'.1)) (.inl .fl) [b'.2]) (.inl .u)
          (bin H.w (m + 1)) := by
  have := H.hB; have := H.hLB; have := H.hwL
  have hg := hc .g (by simp)
  have hcall : ∀ t, Exec body Ret B (n + 1) (.call H.jg (.inl .g) (.inl .g)) s t ↔
      ∃ b : Bool, t = update s (.inl .g) [b] := by
    intro t
    rw [exec_call_iff]
    simp only [H.hg, hg, List.append_nil]
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, _, rfl⟩; exact ⟨b, by simp⟩
    · rintro ⟨b, rfl⟩
      exact ⟨[b], ⟨b, rfl⟩, H.fits_of_ok (hs.update .g _ rfl rfl (by simp; omega)) (by omega),
        by simp⟩
  have hY : H.Adm (update (update s (.inl .k) (bin (H.w + 1) (kc + 1))) (.inl .fl) [f || p m]) :=
    (hs.update .k _ rfl rfl (by simp; omega)).update .fl _ rfl rfl (by simp; omega)
  have hinc : ∀ Z : Regs (CountReg ⊕ S), H.Adm Z → Z (.inl .u) = bin H.w m → ∀ t,
      Exec body Ret B n (incT .u .oneW) Z t ↔ t = update Z (.inl .u) (bin H.w (m + 1)) := by
    intro Z hZ hZu t
    rw [exec_incT_iff (by decide) rfl rfl hZ.frm (by rw [hZu, hZ.coneW]; simp) (by omega)
      (by omega) (by omega), hZu, hZ.coneW, addAux_bin_one]
  have hpop : ∀ t, Exec body Ret B (n + 1 + 1) (.pop (.inl .g)) (update s (.inl .g) [true]) t ↔
      t = s := fun t => by
    rw [exec_pop_iff, update_self, update_idem, List.tail_cons, update_eq_self_of hg]
    exact ⟨fun h => h.2, fun h => ⟨H.fits_of_ok (hs.update .g _ rfl rfl (by simp; omega))
      (by omega), h⟩⟩
  have hK : H.Adm (update s (.inl .k) (bin (H.w + 1) (kc + 1))) :=
    hs.update .k _ rfl rfl (by simp; omega)
  have htrue : ∀ t, Exec body Ret B (n + 1)
      (.pop (.inl .g) ;; H.pathC ;; incT .k .one ;; test ;; setFl) (update s (.inl .g) [true]) t ↔
      m ∈ H.lay ki ∧
        t = update (update s (.inl .k) (bin (H.w + 1) (kc + 1))) (.inl .fl) [f || p m] := by
    intro t
    rw [exec_seq_of_det hpop]
    rw [exec_seq_of_cond (fun t => H.exec_pathC_iff (by omega) hs hm hki hu hi hc)]
    rw [exec_seq_of_det (fun t => exec_incT_iff (by decide) rfl rfl hs.frm
      (by rw [hk, hs.cone]; simp) (by omega) (by omega) (by omega))]
    rw [hk, hs.cone, addAux_bin_one, exec_seq_of_det htest]
    rw [H.exec_setFl_iff (bb := p m) (f := f) (by omega)
      (hK.update .g _ rfl rfl (by simp; omega)) (by simp)
      (by simp [hfl])]
    have e : update (update (update (update s (.inl .k) (bin (H.w + 1) (kc + 1))) (.inl .g) [p m])
        (.inl .g) []) (.inl .fl) [f || p m] =
        update (update s (.inl .k) (bin (H.w + 1) (kc + 1))) (.inl .fl) [f || p m] := by st_eq
    rw [e]
  have hif : ∀ (b : Bool) t, Exec body Ret B (n + 1)
      (.ifh (.inl .g) .skip (.pop (.inl .g))
        (.pop (.inl .g) ;; H.pathC ;; incT .k .one ;; test ;; setFl)) (update s (.inl .g) [b]) t ↔
      (b = false ∧ t = s) ∨ (b = true ∧ m ∈ H.lay ki ∧
        t = update (update s (.inl .k) (bin (H.w + 1) (kc + 1))) (.inl .fl) [f || p m]) := by
    intro b t
    rw [exec_ifh_iff, update_self]
    cases b
    · simp only [List.head?_cons, pick, true_and, Bool.false_eq_true, false_and, or_false]
      rw [exec_pop_iff, update_self, update_idem, List.tail_cons, update_eq_self_of hg]
      exact ⟨fun h => h.2, fun h => ⟨H.fits_of_ok (hs.update .g _ rfl rfl (by simp; omega))
        (by omega), h⟩⟩
    · simp only [List.head?_cons, pick, Bool.true_eq_false, false_and, true_and, false_or]
      exact htrue t
  rw [ubody, exec_seq_iff]
  simp only [hcall, exec_seq_iff]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, t, h1, h2⟩
    rcases (hif b t).1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, hmem, rfl⟩
    · refine ⟨(kc, f), Or.inl rfl, ?_⟩
      rw [(hinc _ hs hu s').1 h2]; st_eq
    · refine ⟨(kc + 1, f || p m), Or.inr ⟨hmem, rfl⟩, ?_⟩
      rw [(hinc _ hY (by simp [hu]) s').1 h2]
  · rintro ⟨b', h | ⟨hmem, rfl⟩, rfl⟩
    · subst h
      refine ⟨_, ⟨false, rfl⟩, s, (hif false s).2 (Or.inl ⟨rfl, rfl⟩), (hinc _ hs hu _).2 ?_⟩
      st_eq
    · exact ⟨_, ⟨true, rfl⟩, _, (hif true _).2 (Or.inr ⟨rfl, hmem, rfl⟩),
        (hinc _ hY (by simp [hu]) _).2 rfl⟩

private theorem exec_phase_iff {n : ℕ} (hn : n + 13 ≤ 40) {test : Cmd (CountReg ⊕ S) J P}
    {p : ℕ → Bool}
    {s s' : Regs (CountReg ⊕ S)} {ki : ℕ} (hs : H.Adm s) (hki : ki ≤ 2 ^ H.w)
    (hi : s (.inl .i) = bin (H.w + 1) ki) (hcnt : s (.inl .c) = bin (H.w + 1) (H.lay ki).card)
    (hc : ∀ r ∈ [CountReg.k, .fl, .mu, .u, .a1, .a2, .j, .g, .gp, .gu], s (.inl r) = [])
    (htest : ∀ m < 2 ^ H.w, ∀ σ, H.Adm σ → σ (.inl .u) = bin H.w m → σ (.inl .a1) = [] →
      σ (.inl .a2) = [] → σ (.inl .g) = [] → σ (.inl .v) = s (.inl .v) → ∀ t,
      (Exec body Ret B (n + 6) test σ t ↔ t = update σ (.inl .g) [p m])) :
    Exec body Ret B n (H.phase test) s s' ↔
      s' = update s (.inl .fl) [decide (∃ u ∈ H.lay ki, p u = true)] := by
  have := H.hB; have := H.hLB; have := H.hwL
  have h1N : 1 ≤ 2 ^ H.w := Nat.one_le_two_pow
  have hk := hc .k (by simp)
  have hfl := hc .fl (by simp)
  have hmu := hc .mu (by simp)
  have hu := hc .u (by simp)
  have ha1 := hc .a1 (by simp)
  have ha2 := hc .a2 (by simp)
  have hj := hc .j (by simp)
  have hg := hc .g (by simp)
  have hgp := hc .gp (by simp)
  have hgu := hc .gu (by simp)
  have hlay : ∀ m, H.lay m ⊆ range (2 ^ H.w) := reachLayer_subset_range H.hk0
  have hcardN : (H.lay ki).card ≤ 2 ^ H.w := by simpa using card_le_card (hlay ki)
  -- the states of the guessing loop
  have hOk : ∀ m (a : ℕ × Bool) z, H.Adm (update (update (update (update s (.inl .mu)
      (bin (H.w + 1) m)) (.inl .u) (bin H.w z)) (.inl .k) (bin (H.w + 1) a.1)) (.inl .fl) [a.2]) :=
    fun m a z => (((hs.update .mu _ rfl rfl (by simp; omega)).update .u _ rfl rfl
      (by simp; omega)).update .k _ rfl rfl (by simp; omega)).update .fl _ rfl rfl
      (by simp; omega)
  have hloop : ∀ t, Exec body Ret B (n + 1) (countLoop .mu .top .gu (H.ubody test))
      (update (update (update (update s (.inl .mu) (bin (H.w + 1) 0)) (.inl .u) (bin H.w 0))
        (.inl .k) (bin (H.w + 1) (0, false).1)) (.inl .fl) [(0, false).2]) t ↔
      ∃ b', iterRel (flagStep (H.lay ki) p) 0 (2 ^ H.w) (0, false) b' ∧
        t = update (update (update (update s (.inl .mu) (bin (H.w + 1) (2 ^ H.w))) (.inl .u)
          (bin H.w (2 ^ H.w))) (.inl .k) (bin (H.w + 1) b'.1)) (.inl .fl) [b'.2] := fun t =>
    exec_countLoop_iff (w := H.w) (L := H.L) (b := 2 ^ H.w)
      (st := fun m a => update (update (update (update s (.inl .mu) (bin (H.w + 1) m)) (.inl .u)
        (bin H.w m)) (.inl .k) (bin (H.w + 1) a.1)) (.inl .fl) [a.2])
      (mid := fun m a => update (update (update (update s (.inl .mu) (bin (H.w + 1) m)) (.inl .u)
        (bin H.w (m + 1))) (.inl .k) (bin (H.w + 1) a.1)) (.inl .fl) [a.2])
      (Q := fun _ _ => True) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by rw [pow_succ]; omega) H.hLB (by omega)
      (fun m _ a _ => ⟨(hOk m a m).frm, by simp, by simp [hs.ctop], by simp [hs.cone],
        by simp [hgu]⟩)
      (fun m _ a _ => ⟨(hOk m a (m + 1)).frm, by simp, by simp [hs.ctop], by simp [hs.cone],
        by simp [hgu]⟩)
      (fun m _ a => by st_eq)
      (fun m hm a _ t => by
        rw [H.exec_ubody_iff (kc := a.1) (f := a.2) (by omega) (hOk m a m) hm hki (by simp)
          (by simp [hi]) (by simp)
          (by simp) (by
            intro r hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [ha1, ha2, hj, hg, hgp])
          (fun t => htest m hm _ ((hOk m a m).update .k _ rfl rfl (by simp; omega)) (by simp)
            (by simp [ha1]) (by simp [ha2]) (by simp [hg]) (by simp) t)]
        constructor
        · rintro ⟨b', hb', rfl⟩; exact ⟨b', hb', by st_eq⟩
        · rintro ⟨b', hb', rfl⟩; exact ⟨b', hb', by st_eq⟩)
      (fun _ _ _ _ _ _ => trivial) trivial t
  have hrest : ∀ T ⊆ (range (2 ^ H.w)).filter (· ∈ H.lay ki), (Exec body Ret B n
      (clrR .mu ;; clrR .u ;; eqT .k .c .g ;; assertT (.inl .g) ;; clrR .k)
      (update (update (update (update s (.inl .mu) (bin (H.w + 1) (2 ^ H.w))) (.inl .u)
        (bin H.w (2 ^ H.w))) (.inl .k) (bin (H.w + 1) T.card)) (.inl .fl)
        [decide (∃ u ∈ T, p u = true)]) s' ↔
      T.card = (H.lay ki).card ∧
        s' = update s (.inl .fl) [decide (∃ u ∈ T, p u = true)]) := by
    intro T hT
    have hTN : T.card ≤ 2 ^ H.w := by
      have := card_le_card hT; have := card_le_card (filter_subset (· ∈ H.lay ki) (range (2 ^ H.w)))
      simp at *; omega
    have hS := hOk (2 ^ H.w) (T.card, decide (∃ u ∈ T, p u = true)) (2 ^ H.w)
    rw [exec_seq_of_det (fun t => exec_clrR_iff (by omega) (hS.frm.bdB (by omega)))]
    have hS1 := hS.update .mu [] rfl rfl (by simp)
    rw [exec_seq_of_det (fun t => exec_clrR_iff (by omega) (hS1.frm.bdB (by omega)))]
    have e1 : update (update (update (update (update (update s (.inl .mu)
        (bin (H.w + 1) (2 ^ H.w))) (.inl .u) (bin H.w (2 ^ H.w))) (.inl .k) (bin (H.w + 1) T.card))
        (.inl .fl) [decide (∃ u ∈ T, p u = true)]) (.inl .mu) []) (.inl .u) [] =
        update (update s (.inl .k) (bin (H.w + 1) T.card)) (.inl .fl)
          [decide (∃ u ∈ T, p u = true)] := by st_eq
    rw [e1]
    have hS2 : H.Adm (update (update s (.inl .k) (bin (H.w + 1) T.card)) (.inl .fl)
        [decide (∃ u ∈ T, p u = true)]) :=
      (hs.update .k _ rfl rfl (by simp; omega)).update .fl _ rfl rfl (by simp; omega)
    have hd : decide (update (update s (.inl .k) (bin (H.w + 1) T.card)) (.inl .fl)
        [decide (∃ u ∈ T, p u = true)] (.inl .k) =
        update (update s (.inl .k) (bin (H.w + 1) T.card)) (.inl .fl)
        [decide (∃ u ∈ T, p u = true)] (.inl .c)) = decide (T.card = (H.lay ki).card) := by
      simp [hcnt, bin_inj (H.w + 1) T.card (H.lay ki).card (by rw [pow_succ]; omega)
        (by rw [pow_succ]; omega)]
    rw [exec_seq_of_det (fun t => exec_eqT_iff (by decide) (by decide) (by decide) rfl rfl rfl
      hS2.frm (by simp [hg]) (by omega) (by omega) (by omega)), hd]
    rw [exec_seq_assertT (H.fits_of_ok (hS2.update .g _ rfl rfl (by simp; omega)) (by omega))]
    simp only [update_self, List.head?_cons, Option.some.injEq, decide_eq_true_eq,
      List.tail_cons, update_idem]
    rw [exec_clrR_iff (by omega) ((hS2.update .g [] rfl rfl (by simp)).frm.bdB (by omega))]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨h, by st_eq⟩
    · rintro ⟨h, rfl⟩; exact ⟨h, by st_eq⟩
  -- the first four commands
  have hS1 : H.Adm (update s (.inl .k) (bin (H.w + 1) 0)) := hs.update .k _ rfl rfl (by simp; omega)
  have hS2 := hS1.update .fl [false] rfl rfl (by simp; omega)
  have hS3 := hS2.update .mu (bin (H.w + 1) 0) rfl rfl (by simp; omega)
  rw [phase, exec_seq_of_det (fun t => exec_cpR_iff (by decide) (by decide) (by decide) hs.frm hk
    (by omega) (by omega)), hs.czero]
  rw [exec_seq_of_det (X := update (update s (.inl .k) (bin (H.w + 1) 0)) (.inl .fl) [false])
    (fun t => by
      rw [exec_push_iff, show update s (.inl .k) (bin (H.w + 1) 0) (.inl .fl) = [] by simp [hfl]]
      exact ⟨fun h => h.2, fun h => ⟨H.fits_of_ok hS2 (by omega), h⟩⟩)]
  rw [exec_seq_of_det (fun t => exec_cpR_iff (by decide) (by decide) (by decide) hS2.frm
    (by simp [hmu]) (by omega) (by omega))]
  rw [show update (update s (.inl .k) (bin (H.w + 1) 0)) (.inl .fl) [false] (.inl .zero1) =
    bin (H.w + 1) 0 by simp [hs.czero]]
  rw [exec_seq_of_det (fun t => exec_cpR_iff (by decide) (by decide) (by decide) hS3.frm
    (by simp [hu]) (by omega) (by omega))]
  rw [show update (update (update s (.inl .k) (bin (H.w + 1) 0)) (.inl .fl) [false]) (.inl .mu)
    (bin (H.w + 1) 0) (.inl .zW) = bin H.w 0 by simp [hs.czW]]
  have e0 : update (update (update (update s (.inl .k) (bin (H.w + 1) 0)) (.inl .fl) [false])
      (.inl .mu) (bin (H.w + 1) 0)) (.inl .u) (bin H.w 0) =
      update (update (update (update s (.inl .mu) (bin (H.w + 1) 0)) (.inl .u) (bin H.w 0))
        (.inl .k) (bin (H.w + 1) (0, false).1)) (.inl .fl) [(0, false).2] := by st_eq
  rw [e0, exec_seq_iff]
  simp only [hloop]
  constructor
  · rintro ⟨_, ⟨b', hb', rfl⟩, h2⟩
    obtain ⟨T, hT, rfl⟩ := (iterRel_flag _ _ _ _).1 hb'
    obtain ⟨hcard, rfl⟩ := (hrest T hT).1 h2
    rw [eq_of_subset_filter hT hcard]
  · rintro rfl
    have hT : H.lay ki ⊆ (range (2 ^ H.w)).filter (· ∈ H.lay ki) := fun u hu' => by
      simp only [mem_filter]; exact ⟨hlay ki hu', hu'⟩
    exact ⟨_, ⟨_, (iterRel_flag _ _ _ _).2 ⟨H.lay ki, hT, rfl⟩, rfl⟩,
      (hrest (H.lay ki) hT).2 ⟨rfl, rfl⟩⟩

private theorem exec_vbody_iff {n : ℕ} (hn : n + 14 ≤ 40) {s s' : Regs (CountReg ⊕ S)}
    {ki cc vv : ℕ}
    (hs : H.Adm s) (hki : ki ≤ 2 ^ H.w) (hvv : vv < 2 ^ H.w)
    (hi : s (.inl .i) = bin (H.w + 1) ki) (hcnt : s (.inl .c) = bin (H.w + 1) (H.lay ki).card)
    (hc2 : s (.inl .c2) = bin (H.w + 1) cc) (hv : s (.inl .v) = bin H.w vv)
    (hc : ∀ r ∈ [CountReg.k, .fl, .mu, .u, .a1, .a2, .j, .g, .gp, .gu], s (.inl r) = []) :
    Exec body Ret B n H.vbody s s' ↔
      s' = update (update s (.inl .c2) (bin (H.w + 1) (cc + if vv ∈ H.lay (ki + 1) then 1 else 0)))
        (.inl .v) (bin H.w (vv + 1)) := by
  have := H.hB; have := H.hLB; have := H.hwL
  have hfl := hc .fl (by simp)
  have hphase := fun t => H.exec_phase_iff (n := n + 1) (by omega) (test := H.edgeT)
    (p := fun u => decide (u = vv) || H.G u vv) (s' := t) hs hki hi hcnt hc
    (fun m hm σ hσ hσu hσa1 hσa2 hσg hσv t => H.exec_edgeT_iff (by omega) hσ hm hvv hσu
      (by rw [hσv, hv]) hσa1 hσa2 hσg)
  have hd : decide (∃ u ∈ H.lay ki, (decide (u = vv) || H.G u vv) = true) =
      decide (vv ∈ H.lay (ki + 1)) := by
    congr 1
    simp only [Bool.or_eq_true, decide_eq_true_eq, lay, mem_reachLayer_succ, hvv, true_and]
  rw [vbody, exec_seq_of_det hphase, hd]
  have hS1 := hs.update .fl [decide (vv ∈ H.lay (ki + 1))] rfl rfl (by simp; omega)
  have hinc : ∀ Z : Regs (CountReg ⊕ S), H.Adm Z → Z (.inl .v) = bin H.w vv → ∀ t,
      Exec body Ret B n (incT .v .oneW) Z t ↔ t = update Z (.inl .v) (bin H.w (vv + 1)) := by
    intro Z hZ hZv t
    rw [exec_incT_iff (by decide) rfl rfl hZ.frm (by rw [hZv, hZ.coneW]; simp) (by omega)
      (by omega) (by omega), hZv, hZ.coneW, addAux_bin_one]
  rw [exec_seq_iff]
  simp only [exec_ifh_iff, update_self, List.head?_cons]
  by_cases hmem : vv ∈ H.lay (ki + 1)
  · simp only [hmem, decide_true, pick, ↓reduceIte]
    have hpop : ∀ t, Exec body Ret B (n + 1 + 1) (.pop (.inl .fl))
        (update s (.inl .fl) [true]) t ↔ t = s := fun t => by
      rw [exec_pop_iff, update_self, update_idem, List.tail_cons, update_eq_self_of hfl]
      exact ⟨fun h => h.2, fun h => ⟨H.fits_of_ok (hs.update .fl _ rfl rfl (by simp; omega))
        (by omega), h⟩⟩
    have hinc2 : ∀ t, Exec body Ret B (n + 1) (incT .c2 .one) s t ↔
        t = update s (.inl .c2) (bin (H.w + 1) (cc + 1)) := fun t => by
      rw [exec_incT_iff (by decide) rfl rfl hs.frm (by rw [hc2, hs.cone]; simp) (by omega)
        (by omega) (by omega), hc2, hs.cone, addAux_bin_one]
    simp only [exec_seq_of_det hpop, hinc2, exists_eq_left]
    have hc2' := hs.update .c2 (bin (H.w + 1) (cc + 1)) rfl rfl (by simp; omega)
    rw [hinc _ hc2' (by simp [hv])]
  · simp only [hmem, decide_false, pick, ↓reduceIte, Nat.add_zero]
    have hpop : ∀ t, Exec body Ret B (n + 1) (.pop (.inl .fl))
        (update s (.inl .fl) [false]) t ↔ t = s := fun t => by
      rw [exec_pop_iff, update_self, update_idem, List.tail_cons, update_eq_self_of hfl]
      exact ⟨fun h => h.2, fun h => ⟨H.fits_of_ok (hs.update .fl _ rfl rfl (by simp; omega))
        (by omega), h⟩⟩
    simp only [hpop, exists_eq_left]
    rw [hinc _ hs hv, update_eq_self_of (f := s) (a := .inl .c2) hc2]

private theorem exec_stage_iff {n : ℕ} (hn : n + 18 ≤ 40) {s s' : Regs (CountReg ⊕ S)} {ki : ℕ}
    (hs : H.Adm s) (hki : ki < 2 ^ H.w) (hi : s (.inl .i) = bin (H.w + 1) ki)
    (hcnt : s (.inl .c) = bin (H.w + 1) (H.lay ki).card)
    (hc : ∀ r ∈ [CountReg.c2, .mv, .v, .k, .fl, .mu, .u, .a1, .a2, .j, .g, .gp, .gu, .gv],
      s (.inl r) = []) :
    Exec body Ret B n H.stage s s' ↔
      s' = update s (.inl .c) (bin (H.w + 1) (H.lay (ki + 1)).card) := by
  have := H.hB; have := H.hLB; have := H.hwL
  have h1N : 1 ≤ 2 ^ H.w := Nat.one_le_two_pow
  have hc2 := hc .c2 (by simp)
  have hmv := hc .mv (by simp)
  have hv := hc .v (by simp)
  have hgv := hc .gv (by simp)
  have hlay : ∀ m, H.lay m ⊆ range (2 ^ H.w) := reachLayer_subset_range H.hk0
  have hOk : ∀ m z cc, H.Adm (update (update (update s (.inl .mv) (bin (H.w + 1) m)) (.inl .v)
      (bin H.w z)) (.inl .c2) (bin (H.w + 1) cc)) := fun m z cc =>
    ((hs.update .mv _ rfl rfl (by simp; omega)).update .v _ rfl rfl (by simp; omega)).update .c2 _
      rfl rfl (by simp; omega)
  have hloop : ∀ t, Exec body Ret B (n + 1) (countLoop .mv .top .gv H.vbody)
      (update (update (update s (.inl .mv) (bin (H.w + 1) 0)) (.inl .v) (bin H.w 0)) (.inl .c2)
        (bin (H.w + 1) 0)) t ↔
      ∃ cc', iterRel (fun m x y => y = x + if m ∈ H.lay (ki + 1) then 1 else 0) 0 (2 ^ H.w) 0 cc' ∧
        t = update (update (update s (.inl .mv) (bin (H.w + 1) (2 ^ H.w))) (.inl .v)
          (bin H.w (2 ^ H.w))) (.inl .c2) (bin (H.w + 1) cc') := fun t =>
    exec_countLoop_iff (w := H.w) (L := H.L) (b := 2 ^ H.w)
      (st := fun m cc => update (update (update s (.inl .mv) (bin (H.w + 1) m)) (.inl .v)
        (bin H.w m)) (.inl .c2) (bin (H.w + 1) cc))
      (mid := fun m cc => update (update (update s (.inl .mv) (bin (H.w + 1) m)) (.inl .v)
        (bin H.w (m + 1))) (.inl .c2) (bin (H.w + 1) cc))
      (Q := fun _ _ => True) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by rw [pow_succ]; omega) H.hLB (by omega)
      (fun m _ cc _ => ⟨(hOk m m cc).frm, by simp, by simp [hs.ctop], by simp [hs.cone],
        by simp [hgv]⟩)
      (fun m _ cc _ => ⟨(hOk m (m + 1) cc).frm, by simp, by simp [hs.ctop], by simp [hs.cone],
        by simp [hgv]⟩)
      (fun m _ cc => by st_eq)
      (fun m hm cc _ t => by
        rw [H.exec_vbody_iff (cc := cc) (vv := m) (by omega) (hOk m m cc) hki.le hm (by simp [hi])
          (by simp [hcnt])
          (by simp) (by simp) (by
            intro r hr
            have := hc r (by simp only [List.mem_cons] at hr ⊢; tauto)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [this])]
        constructor
        · rintro rfl; exact ⟨_, rfl, by st_eq⟩
        · rintro ⟨_, rfl, rfl⟩; st_eq)
      (fun _ _ _ _ _ _ => trivial) trivial t
  have hS1 := hs.update .c2 (bin (H.w + 1) 0) rfl rfl (by simp; omega)
  have hS2 := hS1.update .mv (bin (H.w + 1) 0) rfl rfl (by simp; omega)
  rw [stage, exec_seq_of_det (fun t => exec_cpR_iff (by decide) (by decide) (by decide) hs.frm hc2
    (by omega) (by omega)), hs.czero]
  rw [exec_seq_of_det (fun t => exec_cpR_iff (by decide) (by decide) (by decide) hS1.frm
    (by simp [hmv]) (by omega) (by omega))]
  rw [show update s (.inl .c2) (bin (H.w + 1) 0) (.inl .zero1) = bin (H.w + 1) 0 by
    simp [hs.czero]]
  rw [exec_seq_of_det (fun t => exec_cpR_iff (by decide) (by decide) (by decide) hS2.frm
    (by simp [hv]) (by omega) (by omega))]
  rw [show update (update s (.inl .c2) (bin (H.w + 1) 0)) (.inl .mv) (bin (H.w + 1) 0) (.inl .zW) =
    bin H.w 0 by simp [hs.czW]]
  have e0 : update (update (update s (.inl .c2) (bin (H.w + 1) 0)) (.inl .mv) (bin (H.w + 1) 0))
      (.inl .v) (bin H.w 0) = update (update (update s (.inl .mv) (bin (H.w + 1) 0)) (.inl .v)
        (bin H.w 0)) (.inl .c2) (bin (H.w + 1) 0) := by st_eq
  rw [e0, exec_seq_iff]
  simp only [hloop]
  have hrest : ∀ cc', cc' ≤ 2 ^ H.w → (Exec body Ret B n
      (clrR .mv ;; clrR .v ;; clrR .c ;; mvR .c2 .c)
      (update (update (update s (.inl .mv) (bin (H.w + 1) (2 ^ H.w))) (.inl .v)
        (bin H.w (2 ^ H.w))) (.inl .c2) (bin (H.w + 1) cc')) s' ↔
      s' = update s (.inl .c) (bin (H.w + 1) cc')) := by
    intro cc' _
    have hT := hOk (2 ^ H.w) (2 ^ H.w) cc'
    rw [exec_seq_of_det (fun t => exec_clrR_iff (by omega) (hT.frm.bdB (by omega)))]
    have hT1 := hT.update .mv [] rfl rfl (by simp)
    rw [exec_seq_of_det (fun t => exec_clrR_iff (by omega) (hT1.frm.bdB (by omega)))]
    have hT2 := hT1.update .v [] rfl rfl (by simp)
    rw [exec_seq_of_det (fun t => exec_clrR_iff (by omega) (hT2.frm.bdB (by omega)))]
    have hT3 := hT2.update .c [] rfl rfl (by simp)
    rw [exec_mvR_iff (by decide) (by decide) (by decide) hT3.frm (by simp) (by omega) (by omega)]
    constructor <;> rintro rfl <;> st_eq
  constructor
  · rintro ⟨_, ⟨cc', hcc, rfl⟩, h2⟩
    rw [iterRel_count, zero_add, filter_mem_eq_inter, inter_eq_right.2 (hlay _)] at hcc
    subst hcc
    exact (hrest _ (by simpa using card_le_card (hlay (ki + 1)))).1 h2
  · rintro rfl
    refine ⟨_, ⟨(H.lay (ki + 1)).card, ?_, rfl⟩,
      (hrest _ (by simpa using card_le_card (hlay (ki + 1)))).2 rfl⟩
    rw [iterRel_count, zero_add, filter_mem_eq_inter, inter_eq_right.2 (hlay _)]

private theorem exec_finalC_iff {n : ℕ} (hn : n + 14 ≤ 40) {s s' : Regs (CountReg ⊕ S)}
    (hs : H.Adm s)
    (hi : s (.inl .i) = bin (H.w + 1) (2 ^ H.w))
    (hcnt : s (.inl .c) = bin (H.w + 1) (H.lay (2 ^ H.w)).card)
    (hc : ∀ r ∈ [CountReg.k, .fl, .mu, .u, .a1, .a2, .j, .g, .gp, .gu], s (.inl r) = []) :
    Exec body Ret B n H.finalC s s' ↔ s' = s ∧ ∀ u ∈ H.lay (2 ^ H.w), H.A u = false := by
  have := H.hB; have := H.hLB; have := H.hwL
  have hfl := hc .fl (by simp)
  have hphase := fun t => H.exec_phase_iff (n := n + 1) (by omega) (test := H.accT) (p := H.A)
    (s' := t) hs le_rfl hi hcnt hc
    (fun m hm σ hσ hσu hσa1 _ hσg _ t => H.exec_accT_iff (by omega) hσ hm hσu hσa1 hσg)
  rw [finalC, exec_seq_of_det hphase, exec_ifh_iff, update_self]
  by_cases h : ∃ u ∈ H.lay (2 ^ H.w), H.A u = true
  · simp only [h, decide_true, List.head?_cons, pick]
    refine iff_of_false not_exec_rejectCmd ?_
    rintro ⟨_, hall⟩
    obtain ⟨u, hu, hA⟩ := h
    rw [hall u hu] at hA
    exact absurd hA (by decide)
  · simp only [h, decide_false, List.head?_cons, pick]
    simp only [not_exists, not_and, Bool.not_eq_true] at h
    rw [exec_pop_iff, update_self, update_idem, List.tail_cons, update_eq_self_of hfl]
    exact ⟨fun h' => ⟨h'.2, h⟩, fun h' => ⟨H.fits_of_ok (hs.update .fl _ rfl rfl
      (by simp; omega)) (by omega), h'.1⟩⟩

private theorem exec_mainC_iff {n : ℕ} (hn : n + 22 ≤ 40) {s s' : Regs (CountReg ⊕ S)}
    (hs : H.Adm s)
    (hc : ∀ r ∈
        [CountReg.c, .i, .c2, .mv, .v, .k, .fl, .mu, .u, .a1, .a2, .j, .g, .gp, .gu, .gv, .gi,
      .res], s (.inl r) = []) :
    Exec body Ret B n H.mainC s s' ↔ (∀ u ∈ H.lay (2 ^ H.w), H.A u = false) ∧
      s' = update (update (update s (.inl .c) (bin (H.w + 1) (H.lay (2 ^ H.w)).card)) (.inl .i)
        (bin (H.w + 1) (2 ^ H.w))) (.inl .res) [true] := by
  have := H.hB; have := H.hLB; have := H.hwL
  have h1N : 1 ≤ 2 ^ H.w := Nat.one_le_two_pow
  have hcc := hc .c (by simp)
  have hii := hc .i (by simp)
  have hgi := hc .gi (by simp)
  have hres := hc .res (by simp)
  have hlay : ∀ m, H.lay m ⊆ range (2 ^ H.w) := reachLayer_subset_range H.hk0
  have hcard : ∀ m, (H.lay m).card ≤ 2 ^ H.w := fun m => by simpa using card_le_card (hlay m)
  have h0 : (H.lay 0).card = 1 := by simp [lay, reachLayer]
  have hOk : ∀ m x, x ≤ 2 ^ H.w → H.Adm (update (update s (.inl .c) (bin (H.w + 1) x)) (.inl .i)
      (bin (H.w + 1) m)) := fun m x _ =>
    (hs.update .c _ rfl rfl (by simp; omega)).update .i _ rfl rfl (by simp; omega)
  have hloop : ∀ t, Exec body Ret B (n + 1) (countLoop .i .top .gi H.stage)
      (update (update s (.inl .c) (bin (H.w + 1) 1)) (.inl .i) (bin (H.w + 1) 0)) t ↔
      ∃ x', iterRel (fun m _ y => y = (H.lay (m + 1)).card) 0 (2 ^ H.w) 1 x' ∧
        t = update (update s (.inl .c) (bin (H.w + 1) x')) (.inl .i)
          (bin (H.w + 1) (2 ^ H.w)) := fun t =>
    exec_countLoop_iff (w := H.w) (L := H.L) (b := 2 ^ H.w)
      (st := fun m x => update (update s (.inl .c) (bin (H.w + 1) x)) (.inl .i) (bin (H.w + 1) m))
      (mid := fun m x => update (update s (.inl .c) (bin (H.w + 1) x)) (.inl .i)
        (bin (H.w + 1) m))
      (Q := fun m x => x = (H.lay m).card) rfl rfl rfl (by decide) (by decide) (by decide)
      (by decide) (by rw [pow_succ]; omega) H.hLB (by omega)
      (fun m _ x hx => ⟨(hOk m x (by rw [hx]; exact hcard m)).frm, by simp, by simp [hs.ctop],
        by simp [hs.cone], by simp [hgi]⟩)
      (fun m _ x hx => ⟨(hOk m x (by rw [hx]; exact hcard _)).frm, by simp, by simp [hs.ctop],
        by simp [hs.cone], by simp [hgi]⟩)
      (fun m _ x => by simp only [update_idem])
      (fun m hm x hx t => by
        rw [H.exec_stage_iff (by omega) (hOk m x (by rw [hx]; exact hcard m)) hm (by simp)
          (by simp [hx]) (by
            intro r hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl <;> simp [hc])]
        constructor
        · rintro rfl; exact ⟨_, rfl, by st_eq⟩
        · rintro ⟨_, rfl, rfl⟩; st_eq)
      (fun _ _ _ _ _ h => h) h0.symm t
  have hS1 := hs.update .c (bin (H.w + 1) 1) rfl rfl (by simp; omega)
  rw [mainC, exec_seq_of_det (fun t => exec_cpR_iff (by decide) (by decide) (by decide) hs.frm hcc
    (by omega) (by omega)), hs.cone]
  rw [exec_seq_of_det (fun t => exec_cpR_iff (by decide) (by decide) (by decide) hS1.frm
    (by simp [hii]) (by omega) (by omega))]
  rw [show update s (.inl .c) (bin (H.w + 1) 1) (.inl .zero1) = bin (H.w + 1) 0 by
    simp [hs.czero], exec_seq_iff]
  simp only [hloop]
  have hc0 := iterRel_const (fun m => (H.lay m).card) (2 ^ H.w)
  beta_reduce at hc0
  simp only [h0] at hc0
  have hfin : ∀ s', (Exec body Ret B n (H.finalC ;; .push (.inl .res) true)
      (update (update s (.inl .c) (bin (H.w + 1) (H.lay (2 ^ H.w)).card)) (.inl .i)
        (bin (H.w + 1) (2 ^ H.w))) s' ↔ (∀ u ∈ H.lay (2 ^ H.w), H.A u = false) ∧
      s' = update (update (update s (.inl .c) (bin (H.w + 1) (H.lay (2 ^ H.w)).card)) (.inl .i)
        (bin (H.w + 1) (2 ^ H.w))) (.inl .res) [true]) := by
    intro s'
    have hT := hOk (2 ^ H.w) _ (hcard (2 ^ H.w))
    rw [exec_seq_of_cond (fun t => H.exec_finalC_iff (by omega) hT (by simp) (by simp) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hc]))]
    rw [exec_push_iff, show update (update s (.inl .c) (bin (H.w + 1) (H.lay (2 ^ H.w)).card))
      (.inl .i) (bin (H.w + 1) (2 ^ H.w)) (.inl .res) = [] by simp [hres]]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, H.fits_of_ok (hT.update .res _ rfl rfl
      (by simp; omega)) (by omega), h.2⟩⟩
  constructor
  · rintro ⟨_, ⟨x', hx', rfl⟩, h2⟩
    rw [hc0] at hx'
    subst hx'
    exact (hfin s').1 h2
  · intro h
    exact ⟨_, ⟨_, (hc0 _).2 rfl, rfl⟩, (hfin s').2 h⟩

/-! ### Setup -/

-- **The numeral $2^w$ of width $w + 1$.**
private theorem bin_two_pow : ∀ w, bin (w + 1) (2 ^ w) = List.replicate w false ++ [true]
  | 0 => rfl
  | w + 1 => by
    rw [bitsOfNat, show 2 ^ (w + 1) / 2 = 2 ^ w by rw [pow_succ]; omega, bin_two_pow w]
    simp [pow_succ, List.replicate_succ]

/-- **The state after the constants.** `setupState w ctx` with `one`, `zero1`, `top` holding
`bin (w + 1)` of $1$, $0$, $2^w$ and `oneW`, `zW` holding `bin w` of $1$, $0$. -/
def constState (w : ℕ) (ctx : S → List Bool) : Regs (CountReg ⊕ S) :=
  update (update (update (update (update (setupState w ctx) (.inl .one) (bin (w + 1) 1))
      (.inl .zero1)
    (bin (w + 1) 0)) (.inl .top) (bin (w + 1) (2 ^ w))) (.inl .oneW) (bin w 1)) (.inl .zW)
    (bin w 0)

private theorem adm_constState : H.Adm (constState H.w H.ctx) := by
  have := H.hwL
  have hlen : ∀ r, (constState H.w H.ctx r).length ≤ H.L := by
    intro r
    rcases r with r | q
    · cases r <;> simp [constState, setupState] <;> omega
    · simpa [constState, setupState] using H.hctx q
  exact ⟨⟨hlen, fun r hr => by cases r <;> simp_all [CountReg.scr, constState, setupState]⟩,
    fun q => by simp [constState, setupState], by simp [constState, setupState], by simp
        [constState], by simp [constState],
    by simp [constState], by simp [constState], by simp [constState]⟩

private theorem exec_mkC_iff {n : ℕ} (hn : n ≤ 40) {s' : Regs (CountReg ⊕ S)} :
    Exec body Ret B n mkC (setupState H.w H.ctx) s' ↔ s' = constState H.w H.ctx := by
  have := H.hB; have := H.hLB; have := H.hwL; have := H.hw
  have hbd0 : Bd H.L (setupState H.w H.ctx) := fun r => by
    rcases r with r | q
    · cases r <;> simp only [setupState, List.length_replicate, List.length_nil] <;> omega
    · simpa [setupState] using H.hctx q
  have hBL : ∀ σ : Regs (CountReg ⊕ S), Bd H.L σ → Bd B σ := fun σ h r => le_trans (h r) (by omega)
  have hW : ∀ σ : Regs (CountReg ⊕ S), σ (.inl .W) = List.replicate H.w true →
      (σ (.inl .W)).length = H.w := fun σ h => by rw [h]; simp
  refine exec_iff_of_noOracle rfl ?_
  -- the states along the run
  set σ0 := setupState H.w H.ctx with hσ0
  have hW0 : σ0 (.inl .W) = List.replicate H.w true := by simp [hσ0, setupState]
  have b1 : Bd H.L (update σ0 (.inl .one) (List.replicate H.w false)) :=
    hbd0.update _ (by simp; omega)
  have b2 : Bd H.L (update σ0 (.inl .one) (bin (H.w + 1) 1)) := hbd0.update _ (by simp; omega)
  set σ2 := update σ0 (.inl .one) (bin (H.w + 1) 1) with hσ2
  have b3 : Bd H.L (update σ2 (.inl .zero1) (List.replicate H.w false)) :=
    b2.update _ (by simp; omega)
  have b4 : Bd H.L (update σ2 (.inl .zero1) (bin (H.w + 1) 0)) := b2.update _ (by simp; omega)
  set σ4 := update σ2 (.inl .zero1) (bin (H.w + 1) 0) with hσ4
  have b5 : Bd H.L (update σ4 (.inl .top) [true]) := b4.update _ (by simp; omega)
  have b6 : Bd H.L (update σ4 (.inl .top) (bin (H.w + 1) (2 ^ H.w))) := b4.update _ (by simp; omega)
  set σ6 := update σ4 (.inl .top) (bin (H.w + 1) (2 ^ H.w)) with hσ6
  have b7 : Bd H.L (update σ6 (.inl .oneW) (List.replicate H.w false)) :=
    b6.update _ (by simp; omega)
  have b8 : Bd H.L (update σ6 (.inl .oneW) (List.replicate (H.w - 1) false)) :=
    b6.update _ (by simp; omega)
  have b9 : Bd H.L (update σ6 (.inl .oneW) (bin H.w 1)) := b6.update _ (by simp; omega)
  set σ9 := update σ6 (.inl .oneW) (bin H.w 1) with hσ9
  have b10 : Bd H.L (update σ9 (.inl .zW) (bin H.w 0)) := b9.update _ (by simp; omega)
  have hy : ∀ σ : Regs (CountReg ⊕ S), σ = σ0 ∨ σ = σ2 ∨ σ = σ4 ∨ σ = σ6 ∨ σ = σ9 →
      σ (.inl .y) = [] := by
    rintro σ (rfl | rfl | rfl | rfl | rfl) <;> simp [hσ0, hσ2, hσ4, hσ6, hσ9, setupState]
  have hWs : ∀ σ : Regs (CountReg ⊕ S), σ = σ0 ∨ σ = σ2 ∨ σ = σ4 ∨ σ = σ6 ∨ σ = σ9 →
      σ (.inl .W) = List.replicate H.w true := by
    rintro σ (rfl | rfl | rfl | rfl | rfl) <;> simp [hσ0, hσ2, hσ4, hσ6, hσ9, setupState]
  -- one
  have e1 := exec_fill (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := σ0) false
    (wid := .inl .W) (z := .inl .one) (y := .inl .y) (by simp) (by simp) (by simp)
    (hy σ0 (by simp)) (by omega) (hBL _ hbd0)
    (by rw [hW _ hW0, show σ0 (.inl .one) = [] by simp [hσ0, setupState], List.append_nil]
        exact hBL _ b1)
  rw [hW _ hW0, show σ0 (.inl .one) = [] by simp [hσ0, setupState], List.append_nil] at e1
  have e2 : Exec body Ret B (n + 1) (.push (.inl .one) true)
      (update σ0 (.inl .one) (List.replicate H.w false)) σ2 := by
    have := exec_push (body := body) (Ret := Ret) (B := B) (n := n + 1)
      (s := update σ0 (.inl .one) (List.replicate H.w false)) (.inl .one) true (by omega)
      (by rw [update_self, update_idem]; exact hBL _ (hbd0.update _ (by simp; omega)))
    rw [update_self, update_idem] at this
    rwa [hσ2, show bin (H.w + 1) 1 = true :: List.replicate H.w false by
      simp [bitsOfNat, bin_zero]]
  -- zero1
  have e3 := exec_fill (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := σ2) false
    (wid := .inl .W) (z := .inl .zero1) (y := .inl .y) (by simp) (by simp) (by simp)
    (hy σ2 (by simp)) (by omega) (hBL _ b2)
    (by rw [hW _ (hWs σ2 (by simp)), show σ2 (.inl .zero1) = [] by simp [hσ2, hσ0, setupState],
          List.append_nil]
        exact hBL _ b3)
  rw [hW _ (hWs σ2 (by simp)), show σ2 (.inl .zero1) = [] by simp [hσ2, hσ0, setupState],
    List.append_nil] at e3
  have e4 : Exec body Ret B (n + 1) (.push (.inl .zero1) false)
      (update σ2 (.inl .zero1) (List.replicate H.w false)) σ4 := by
    have := exec_push (body := body) (Ret := Ret) (B := B) (n := n + 1)
      (s := update σ2 (.inl .zero1) (List.replicate H.w false)) (.inl .zero1) false (by omega)
      (by rw [update_self, update_idem]; exact hBL _ (b2.update _ (by simp; omega)))
    rw [update_self, update_idem] at this
    rwa [hσ4, show bin (H.w + 1) 0 = false :: List.replicate H.w false by
      simp [bin_zero, List.replicate_succ]]
  -- top
  have e5 : Exec body Ret B (n + 1) (.push (.inl .top) true) σ4 (update σ4 (.inl .top) [true]) := by
    have := exec_push (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := σ4) (.inl .top) true
      (by omega) (by rw [show σ4 (.inl .top) = [] by simp
          [hσ4, hσ2, hσ0, setupState]]; exact hBL _ b5)
    rwa [show σ4 (.inl .top) = [] by simp [hσ4, hσ2, hσ0, setupState]] at this
  have e6 := exec_fill (body := body) (Ret := Ret) (B := B) (n := n + 1)
    (s := update σ4 (.inl .top) [true]) false (wid := .inl .W) (z := .inl .top) (y := .inl .y)
    (by simp) (by simp) (by simp) (by simp [hy σ4 (by simp)]) (by omega) (hBL _ b5)
    (by rw [update_self, update_idem, show update σ4 (.inl .top) [true] (.inl .W) =
          List.replicate H.w true by simp [hWs σ4 (by simp)]]
        simp only [List.length_replicate]
        exact hBL _ (b4.update _ (by simp; omega)))
  rw [update_self, update_idem, show update σ4 (.inl .top) [true] (.inl .W) =
    List.replicate H.w true by simp [hWs σ4 (by simp)], List.length_replicate,
    ← bin_two_pow] at e6
  -- oneW
  have e7 := exec_fill (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := σ6) false
    (wid := .inl .W) (z := .inl .oneW) (y := .inl .y) (by simp) (by simp) (by simp)
    (hy σ6 (by simp)) (by omega) (hBL _ b6)
    (by rw [hW _ (hWs σ6 (by simp)), show σ6 (.inl .oneW) = [] by
          simp [hσ6, hσ4, hσ2, hσ0, setupState], List.append_nil]
        exact hBL _ b7)
  rw [hW _ (hWs σ6 (by simp)), show σ6 (.inl .oneW) = [] by simp [hσ6, hσ4, hσ2, hσ0, setupState],
    List.append_nil] at e7
  have e8 := exec_pop (body := body) (Ret := Ret) (B := B) (n := n + 1)
    (s := update σ6 (.inl .oneW) (List.replicate H.w false)) (.inl .oneW) (by omega) (hBL _ b7)
  rw [update_self, update_idem, List.tail_replicate] at e8
  have e9 : Exec body Ret B (n + 1) (.push (.inl .oneW) true)
      (update σ6 (.inl .oneW) (List.replicate (H.w - 1) false)) σ9 := by
    have := exec_push (body := body) (Ret := Ret) (B := B) (n := n + 1)
      (s := update σ6 (.inl .oneW) (List.replicate (H.w - 1) false)) (.inl .oneW) true (by omega)
      (by rw [update_self, update_idem]; exact hBL _ (b6.update _ (by simp; omega)))
    rw [update_self, update_idem] at this
    rwa [hσ9, show bin H.w 1 = true :: List.replicate (H.w - 1) false by
      obtain ⟨w', hw'⟩ : ∃ w', H.w = w' + 1 := ⟨H.w - 1, by omega⟩
      rw [hw']; simp [bitsOfNat, bin_zero]]
  -- zW
  have e10 := exec_fill (body := body) (Ret := Ret) (B := B) (n := n) (s := σ9) false
    (wid := .inl .W) (z := .inl .zW) (y := .inl .y) (by simp) (by simp) (by simp)
    (hy σ9 (by simp)) (by omega) (hBL _ b9)
    (by rw [hW _ (hWs σ9 (by simp)), show σ9 (.inl .zW) = [] by
          simp [hσ9, hσ6, hσ4, hσ2, hσ0, setupState], List.append_nil, ← bin_zero]
        exact hBL _ b10)
  rw [hW _ (hWs σ9 (by simp)), show σ9 (.inl .zW) = [] by simp
      [hσ9, hσ6, hσ4, hσ2, hσ0, setupState],
    List.append_nil, ← bin_zero] at e10
  exact .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (.seq e7 (.seq e8 (.seq e9 e10))))))))

/-! ### The program -/

/-- **Runs of the inductive-counting program.** From the empty state, at depth $0$, the program
has a run exactly when no node of the last layer is accepting, and then it ends in a determined
state whose result register holds `[true]`. -/
theorem exec_prog_iff {s' : Regs (CountReg ⊕ S)} :
    Exec body Ret B 0 H.prog (fun _ => []) s' ↔ (∀ u ∈ H.lay (2 ^ H.w), H.A u = false) ∧
      s' = update (update (update (constState H.w H.ctx) (.inl .c)
        (bin (H.w + 1) (H.lay (2 ^ H.w)).card)) (.inl .i) (bin (H.w + 1) (2 ^ H.w))) (.inl .res)
        [true] := by
  rw [prog, exec_seq_of_det H.hsetup, exec_seq_of_det (fun t => H.exec_mkC_iff (by omega))]
  exact H.exec_mainC_iff (by omega) H.adm_constState (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> simp [constState, setupState])

/-- **Correctness of the inductive-counting program.** The program has a run from the empty
state, at depth $0$, ending with `true` on top of the result register exactly when no accepting
node is reachable from the start node by edges $G(a, b)$ with $b < 2^w$. -/
theorem accepts_iff :
    (∃ s', Exec body Ret B 0 H.prog (fun _ => []) s' ∧ (s' (.inl .res)).head? = some true) ↔
      ¬ ∃ u, Relation.ReflTransGen (fun a b => b < 2 ^ H.w ∧ H.G a b = true) H.k0 u ∧
        H.A u = true := by
  simp only [H.exec_prog_iff]
  constructor
  · rintro ⟨_, ⟨hall, rfl⟩, _⟩ ⟨u, hu, hA⟩
    rw [hall u ((mem_reachLayer_iff H.hk0).2 hu)] at hA
    exact absurd hA (by decide)
  · intro h
    refine ⟨_, ⟨fun u hu => ?_, rfl⟩, by simp⟩
    by_contra hA
    exact h ⟨u, (mem_reachLayer_iff H.hk0).1 hu, by simpa using hA⟩

end PresentedGraph

end Cslib.Complexity.Immerman
