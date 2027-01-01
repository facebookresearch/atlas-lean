/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Immerman.Spec

/-!
# Building blocks of the inductive-counting program

Fixed-width numerals, a fixed set of named registers (`CountReg`) next to an arbitrary set of client
registers, and the blocks the inductive-counting program is assembled from, each with the exact
set of its runs: copying, comparing and incrementing registers, guessing a bitstring, and a loop
running a body once for each value of a binary counter (`countLoop`).
-/

@[expose] public section

namespace Cslib.Complexity.Immerman

open Function Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

/-! ### Fixed-width numerals -/

-- **Fixed-width numerals are injective.** If $a, b < 2^w$, then `bin w a = bin w b ↔ a = b`.
theorem bin_inj : ∀ (w a b : ℕ), a < 2 ^ w → b < 2 ^ w → (bin w a = bin w b ↔ a = b)
  | 0, a, b, ha, hb => by
    have : a = 0 := by simpa using ha
    have : b = 0 := by simpa using hb
    subst_vars; simp
  | w + 1, a, b, ha, hb => by
    have ha' : a / 2 < 2 ^ w := by rw [pow_succ] at ha; omega
    have hb' : b / 2 < 2 ^ w := by rw [pow_succ] at hb; omega
    simp only [bitsOfNat, List.cons.injEq, bin_inj w _ _ ha' hb']
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> simp [h, h'] at h1 <;> omega
    · rintro rfl; simp

-- **Every bitstring is a numeral.** A bitstring $l$ of length $w$ is `bin w x` for some $x < 2^w$.
theorem exists_bin : ∀ (l : List Bool), ∃ x < 2 ^ l.length, bin l.length x = l
  | [] => ⟨0, by simp, rfl⟩
  | b :: l => by
    obtain ⟨x, hx, e⟩ := exists_bin l
    refine ⟨b.toNat + 2 * x, by
      simp only [List.length_cons, pow_succ]
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega,
      ?_⟩
    simp only [List.length_cons, bitsOfNat]
    have h1 : (b.toNat + 2 * x) / 2 = x := by
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    rw [h1, e]
    cases b <;> simp

-- **Incrementing a numeral.** `addAux false (bin w a) (bin w 1) = bin w (a + 1)`.
theorem addAux_bin_one (w a : ℕ) : addAux false (bin w a) (bin w 1) = bin w (a + 1) := by
  simpa using addAux_bin w a 1 false

/-! ### Iterated relations -/

/-- **Iterated relation.** `iterRel F m k s s'` says that $s'$ is reached from $s$ by $k$ steps
of the relations $F(m), F(m + 1), \dots, F(m + k - 1)$, in this order. -/
def iterRel {α : Type} (F : ℕ → α → α → Prop) : ℕ → ℕ → α → α → Prop
  | _, 0, s, s' => s' = s
  | m, k + 1, s, s' => ∃ t, F m s t ∧ iterRel F (m + 1) k t s'

/-! ### Registers -/

/-- **Named registers of the inductive-counting program.** Constants (`W`: the width in unary;
`one`, `zero1`, `top`: the numerals $1$, $0$, $2^w$ of width $w + 1$; `oneW`, `zW`: the
numerals $1$, $0$ of width $w$), program variables (`c`, `i`, `c2`, `v`, `mv`, `u`, `mu`, `k`,
`fl`, `j`, `res`), the two registers through which the graph is queried (`a1`, `a2`), flags
(`g`, `gi`, `gv`, `gu`, `gp`) and scratch registers (`x1`, `x2`, `y`, `t1`, `t2`, `t3`). -/
inductive CountReg where
  | W | one | zero1 | top | oneW | zW
  | c | i | c2 | v | mv | u | mu | k | fl | j | res
  | a1 | a2
  | g | gi | gv | gu | gp
  | x1 | x2 | y | t1 | t2 | t3
  deriving DecidableEq

/-- **Scratch registers.** `CountReg.scr r = true` exactly for `x1`, `x2`, `y`, `t1`, `t2`, `t3`. -/
def CountReg.scr : CountReg → Bool
  | .x1 | .x2 | .y | .t1 | .t2 | .t3 => true
  | _ => false

-- **Scratch and non-scratch registers differ.**
private theorem CountReg.ne_of_scr {a r : CountReg} (ha : a.scr = false)
    (hr : r.scr = true) : a ≠ r := by
  rintro rfl; rw [ha] at hr; exact absurd hr (by decide)

-- **Updating a register with its own value.** If $f(a) = b$, then $f[a \mapsto b] = f$.
theorem update_eq_self_of {α β : Type} [DecidableEq α] {f : α → β} {a : α} {b : β}
    (h : f a = b) : update f a b = f := by
  rw [← h]; exact update_eq_self a f

variable {S J P : Type} [DecidableEq S] {body : P → Cmd (CountReg ⊕ S) J P}
  {Ret : J → List Bool → List Bool → Prop} {B : ℕ}

/-- **Framed states.** `Framed L s` says that every register of $s$ has length at most $L$ and
every scratch register of $s$ is empty. -/
structure Framed (L : ℕ) (s : Regs (CountReg ⊕ S)) : Prop where
  /-- Every register has length at most `L`. -/
  bd : ∀ r, (s r).length ≤ L
  /-- Every scratch register is empty. -/
  scr : ∀ r : CountReg, r.scr = true → s (.inl r) = []

-- **Updating a non-scratch register keeps the frame.**
theorem Framed.update {L : ℕ} {s : Regs (CountReg ⊕ S)} (h : Framed L s) {r : CountReg}
    (hr : r.scr = false)
    {l : List Bool} (hl : l.length ≤ L) : Framed L (update s (.inl r) l) :=
  ⟨fun q => by
    by_cases hq : q = .inl r
    · subst hq; simpa using hl
    · rw [update_of_ne hq]; exact h.bd q,
   fun q hq => by
    rw [update_of_ne (Sum.inl_injective.ne (CountReg.ne_of_scr hr hq).symm)]
    exact h.scr q hq⟩

omit [DecidableEq S] in
-- **A framed state is bounded.**
theorem Framed.bdB {L : ℕ} {s : Regs (CountReg ⊕ S)} (h : Framed L s) (hL : L ≤ B) : Bd B s :=
  fun r => le_trans (h.bd r) hL

omit [DecidableEq S] in
-- **A framed state fits.**
theorem Framed.fits {L n : ℕ} {s : Regs (CountReg ⊕ S)} (h : Framed L s) (hL : L ≤ B) (hn : n ≤ B) :
    Fits B n s :=
  ⟨hn, h.bdB hL⟩

/-! ### Copying, comparing and incrementing -/

/-- **Copying a register.** `cpR a b` puts a copy of $a$ in front of $b$. -/
def cpR (a b : CountReg) : Cmd (CountReg ⊕ S) J P := cp (.inl a) (.inl b) (.inl .y)

/-- **Comparing two registers.** `eqT a b r` pushes onto $r$ the bit `decide (a = b)`. -/
def eqT (a b r : CountReg) : Cmd (CountReg ⊕ S) J P :=
  cpR a .x1 ;; cpR b .x2 ;; eqR (.inl .x1) (.inl .x2) (.inl r)

/-- **Adding a register.** `incT a o` replaces $a$ by `addAux false a o`. -/
def incT (a o : CountReg) : Cmd (CountReg ⊕ S) J P :=
  addB (.inl a) (.inl o) (.inl .t1) (.inl .t2) (.inl .t3)

/-- **Clearing a register.** -/
def clrR (a : CountReg) : Cmd (CountReg ⊕ S) J P := clr (.inl a)

-- **Runs of `cpR`.** If $a \ne b$, neither is `y`, $s$ is framed, $b$ is empty, $n + 4 \le B$
-- and $L \le B$, then the runs of `cpR a b` from $s$ end exactly in $s[b \mapsto s(a)]$.
theorem exec_cpR_iff {n L : ℕ} {s s' : Regs (CountReg ⊕ S)} {a b : CountReg} (hab : a ≠ b)
    (hay : a ≠ .y)
    (hby : b ≠ .y) (hs : Framed L s) (hb : s (.inl b) = []) (hn : n + 4 ≤ B) (hL : L ≤ B) :
    Exec body Ret B n (cpR a b) s s' ↔ s' = update s (.inl b) (s (.inl a)) := by
  have h := exec_cp (body := body) (Ret := Ret) (n := n) (s := s) (a := .inl a) (b := .inl b)
    (y := .inl .y) (Sum.inl_injective.ne hab) (Sum.inl_injective.ne hay)
    (Sum.inl_injective.ne hby) (hs.scr .y rfl) hn (hs.bdB hL)
    (by rw [hb, List.append_nil]; exact (hs.bdB hL).update _ (le_trans (hs.bd _) hL))
  rw [hb, List.append_nil] at h
  exact exec_iff_of_noOracle rfl h

-- **Effect of `eqT`.** If $a, b, r$ are distinct non-scratch registers, $s$ is framed, $r$ is
-- empty, $n + 6 \le B$, $L + 3 \le B$ and $1 \le L$, then `eqT a b r` runs from $s$ to
-- $s[r \mapsto [s(a) = s(b)]]$.
private theorem exec_eqT {n L : ℕ} {s : Regs (CountReg ⊕ S)} {a b r : CountReg} (_hab : a ≠ b)
    (_har : a ≠ r)
    (_hbr : b ≠ r) (ha : a.scr = false) (hb : b.scr = false) (hr : r.scr = false) (hs : Framed L s)
    (hsr : s (.inl r) = []) (hn : n + 6 ≤ B) (hL : L + 3 ≤ B) (h1 : 1 ≤ L) :
    Exec body Ret B n (eqT a b r) s (update s (.inl r) [decide (s (.inl a) = s (.inl b))]) := by
  have hx1 := hs.scr .x1 rfl
  have hx2 := hs.scr .x2 rfl
  have hy := hs.scr .y rfl
  have hax1 := CountReg.ne_of_scr ha (r := .x1) rfl
  have hax2 := CountReg.ne_of_scr ha (r := .x2) rfl
  have hay := CountReg.ne_of_scr ha (r := .y) rfl
  have hbx1 := CountReg.ne_of_scr hb (r := .x1) rfl
  have hbx2 := CountReg.ne_of_scr hb (r := .x2) rfl
  have hby := CountReg.ne_of_scr hb (r := .y) rfl
  have hrx1 := CountReg.ne_of_scr hr (r := .x1) rfl
  have hrx2 := CountReg.ne_of_scr hr (r := .x2) rfl
  set s₁ := update s (.inl .x1) (s (.inl a)) with hs₁
  have hb₁ : Bd L s₁ := Bd.update hs.bd _ (hs.bd _)
  have e1 : (s (.inl a) ++ s (.inl .x1)) = s (.inl a) := by rw [hx1, List.append_nil]
  have hc1 : Exec body Ret B (n + 1) (cpR a .x1) s s₁ := by
    have := exec_cp (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := s) (a := .inl a)
      (b := .inl .x1) (y := .inl .y) (Sum.inl_injective.ne hax1) (Sum.inl_injective.ne hay)
      (by simp) hy (by omega) (hs.bdB (by omega))
      (by rw [e1]; exact fun q => le_trans (hb₁ q) (by omega))
    rwa [e1] at this
  have hs₁b : s₁ (.inl b) = s (.inl b) := by rw [hs₁, update_of_ne (Sum.inl_injective.ne hbx1)]
  have hs₁x2 : s₁ (.inl .x2) = [] := by rw [hs₁, update_of_ne (by simp), hx2]
  have hs₁y : s₁ (.inl .y) = [] := by rw [hs₁, update_of_ne (by simp), hy]
  set s₂ := update s₁ (.inl .x2) (s (.inl b)) with hs₂
  have hb₂ : Bd L s₂ := Bd.update hb₁ _ (hs.bd _)
  have e2 : (s₁ (.inl b) ++ s₁ (.inl .x2)) = s (.inl b) := by rw [hs₁x2, List.append_nil, hs₁b]
  have hc2 : Exec body Ret B (n + 1) (cpR b .x2) s₁ s₂ := by
    have := exec_cp (body := body) (Ret := Ret) (B := B) (n := n + 1) (s := s₁) (a := .inl b)
      (b := .inl .x2) (y := .inl .y) (Sum.inl_injective.ne hbx2) (Sum.inl_injective.ne hby)
      (by simp) hs₁y (by omega) (fun q => le_trans (hb₁ q) (by omega))
      (by rw [e2]; exact fun q => le_trans (hb₂ q) (by omega))
    rwa [e2] at this
  have hs₂r : s₂ (.inl r) = [] := by
    rw [hs₂, update_of_ne (Sum.inl_injective.ne hrx2), hs₁,
      update_of_ne (Sum.inl_injective.ne hrx1), hsr]
  have hc3 := exec_eqR (body := body) (Ret := Ret) (B := B) (n := n) (L := L) (s := s₂)
    (a := .inl .x1) (b := .inl .x2) (r := .inl r) (by simp)
    (Sum.inl_injective.ne hrx1.symm) (Sum.inl_injective.ne hrx2.symm) hs₂r hn hL h1 hb₂
  have hs₂x1 : s₂ (.inl .x1) = s (.inl a) := by rw [hs₂, update_of_ne (by simp), hs₁, update_self]
  have hs₂x2 : s₂ (.inl .x2) = s (.inl b) := by rw [hs₂, update_self]
  rw [hs₂x1, hs₂x2] at hc3
  refine .seq hc1 (.seq hc2 (hc3.cast ?_))
  rw [hs₂, hs₁]
  funext q
  by_cases hq : q = .inl r
  · subst hq; simp
  · rw [update_of_ne hq, update_of_ne hq]
    by_cases hq2 : q = .inl .x2
    · subst hq2; simp [hx2]
    · by_cases hq1 : q = .inl .x1
      · subst hq1; simp [hx1]
      · simp [update_of_ne hq2, update_of_ne hq1]

-- **Runs of `eqT`.** Under the hypotheses of `exec_eqT`, the runs of `eqT a b r` from $s$ end
-- exactly in $s[r \mapsto [s(a) = s(b)]]$.
theorem exec_eqT_iff {n L : ℕ} {s s' : Regs (CountReg ⊕ S)} {a b r : CountReg} (hab : a ≠ b)
    (har : a ≠ r)
    (hbr : b ≠ r) (ha : a.scr = false) (hb : b.scr = false) (hr : r.scr = false) (hs : Framed L s)
    (hsr : s (.inl r) = []) (hn : n + 6 ≤ B) (hL : L + 3 ≤ B) (h1 : 1 ≤ L) :
    Exec body Ret B n (eqT a b r) s s' ↔
      s' = update s (.inl r) [decide (s (.inl a) = s (.inl b))] :=
  exec_iff_of_noOracle rfl (exec_eqT hab har hbr ha hb hr hs hsr hn hL h1)

-- **Runs of `incT`.** If $a \ne o$ are non-scratch registers of the same length, $s$ is framed,
-- $n + 8 \le B$, $L + 4 \le B$ and $1 \le L$, then the runs of `incT a o` from $s$ end exactly
-- in $s[a \mapsto \mathrm{addAux}(\mathrm{false}, s(a), s(o))]$.
theorem exec_incT_iff {n L : ℕ} {s s' : Regs (CountReg ⊕ S)} {a o : CountReg} (_hao : a ≠ o)
    (ha : a.scr = false) (ho : o.scr = false) (hs : Framed L s)
    (hlen : (s (.inl a)).length = (s (.inl o)).length) (hn : n + 8 ≤ B) (hL : L + 4 ≤ B)
    (h1 : 1 ≤ L) :
    Exec body Ret B n (incT a o) s s' ↔
      s' = update s (.inl a) (addAux false (s (.inl a)) (s (.inl o))) := by
  refine exec_iff_of_noOracle rfl (exec_addB (body := body) (Ret := Ret) (B := B) (n := n) (L := L)
    (Sum.inl_injective.ne (CountReg.ne_of_scr ha rfl)) (Sum.inl_injective.ne
        (CountReg.ne_of_scr ha rfl))
    (Sum.inl_injective.ne (CountReg.ne_of_scr ha rfl)) (Sum.inl_injective.ne
        (CountReg.ne_of_scr ho rfl))
    (Sum.inl_injective.ne (CountReg.ne_of_scr ho rfl)) (by simp) (by simp) (by simp)
    (hs.scr .t1 rfl) (hs.scr .t2 rfl) (hs.scr .t3 rfl) hlen hn hL h1 hs.bd)

-- **Runs of `clrR`.** If $n + 3 \le B$ and $s$ is bounded by $B$, the runs of `clrR a` from $s$
-- end exactly in $s[a \mapsto [\,]]$.
theorem exec_clrR_iff {n : ℕ} {s s' : Regs (CountReg ⊕ S)} {a : CountReg} (hn : n + 3 ≤ B)
    (hs : Bd B s) :
    Exec body Ret B n (clrR a) s s' ↔ s' = update s (.inl a) [] :=
  exec_iff_of_noOracle rfl (exec_clr _ hn hs)

/-! ### Guessing a bitstring -/

/-- **Guessing a bitstring.** `guessW jg z` pushes onto $z$ as many bits as $W$ has, each one an
answer of the oracle $j_g$. -/
def guessW (jg : J) (z : CountReg) : Cmd (CountReg ⊕ S) J P :=
  cpR .W .t1 ;; .whl (.inl .t1) true true (.pop (.inl .t1) ;; .call jg (.inl .t1) (.inl z))

private theorem exec_guessLoop_iff {jg : J} (hg : ∀ q o, Ret jg q o ↔ ∃ b, o = [b]) {z : CountReg}
    (hz : z ≠ .t1) {n L : ℕ} (hn : n + 2 ≤ B) (hL : L ≤ B) {s₀ : Regs (CountReg ⊕ S)}
    (hbd : ∀ r, (s₀ r).length ≤ L) :
    ∀ (m : ℕ) (acc : List Bool) (s' : Regs (CountReg ⊕ S)), acc.length + (s₀
        (.inl z)).length + m ≤ L →
      m ≤ L →
      (Exec body Ret B n
          (.whl (.inl .t1) true true (.pop (.inl .t1) ;; .call jg (.inl .t1) (.inl z)))
          (update (update s₀ (.inl .t1) (List.replicate m true)) (.inl z) (acc ++ s₀ (.inl z)))
          s' ↔
        ∃ l : List Bool, l.length = m ∧
          s' = update (update s₀ (.inl .t1) []) (.inl z) (l.reverse ++ acc ++ s₀ (.inl z))) := by
  have hzt : (Sum.inl z : CountReg ⊕ S) ≠ .inl .t1 := Sum.inl_injective.ne hz
  have hbdU : ∀ (m : ℕ) (acc : List Bool), acc.length + (s₀ (.inl z)).length ≤ L → m ≤ L →
      Bd B (update (update s₀ (.inl .t1) (List.replicate m true)) (.inl z)
        (acc ++ s₀ (.inl z))) := fun m acc h1 h2 r => by
    by_cases hr : r = .inl z
    · subst hr; rw [update_self]; simp only [List.length_append]; omega
    · rw [update_of_ne hr]
      by_cases hr' : r = .inl .t1
      · subst hr'; rw [update_self]; simp only [List.length_replicate]; omega
      · rw [update_of_ne hr']; exact le_trans (hbd r) hL
  have hv : ∀ (m : ℕ) (acc : List Bool),
      update (update s₀ (.inl .t1) (List.replicate m true)) (.inl z) (acc ++ s₀ (.inl z))
        (.inl .t1) = List.replicate m true := fun m acc => by
    rw [update_of_ne hzt.symm, update_self]
  intro m
  induction m with
  | zero =>
    intro acc s' hacc _
    rw [exec_whl_iff, hv]
    simp only [List.replicate_zero, List.head?_nil, loopOn, pick, true_and, Bool.false_eq_true,
      false_and, or_false, List.length_eq_zero_iff, exists_eq_left, List.reverse_nil,
      List.nil_append]
    exact ⟨fun h => h.2, fun h => ⟨⟨by omega, hbdU 0 acc (by omega) (by omega)⟩, h⟩⟩
  | succ m ih =>
    intro acc s' hacc hmL
    rw [exec_whl_iff, hv]
    simp only [List.replicate_succ, List.head?_cons, loopOn, pick, Bool.true_eq_false,
      false_and, false_or, true_and]
    have hpop : ∀ t, Exec body Ret B (n + 1 + 1) (.pop (.inl .t1))
        (update (update s₀ (.inl .t1) (true :: List.replicate m true)) (.inl z)
          (acc ++ s₀ (.inl z))) t ↔
        t = update (update s₀ (.inl .t1) (List.replicate m true)) (.inl z)
          (acc ++ s₀ (.inl z)) := by
      intro t
      rw [exec_pop_iff, update_of_ne hzt.symm, update_self, List.tail_cons,
        Function.update_comm hzt, update_idem]
      have := hbdU (m + 1) acc (by omega) hmL
      simp only [List.replicate_succ] at this
      exact ⟨fun h => h.2, fun h => ⟨⟨by omega, this⟩, h⟩⟩
    have hcall : ∀ t, Exec body Ret B (n + 1) (.call jg (.inl .t1) (.inl z))
        (update (update s₀ (.inl .t1) (List.replicate m true)) (.inl z)
          (acc ++ s₀ (.inl z))) t ↔
        ∃ b, t = update (update s₀ (.inl .t1) (List.replicate m true)) (.inl z)
          ((b :: acc) ++ s₀ (.inl z)) := by
      intro t
      rw [exec_call_iff]
      simp only [hg, update_idem, update_self]
      constructor
      · rintro ⟨_, ⟨b, rfl⟩, _, rfl⟩; exact ⟨b, by simp⟩
      · rintro ⟨b, rfl⟩
        refine ⟨[b], ⟨b, rfl⟩, ⟨by omega, ?_⟩, by simp⟩
        have := hbdU m (b :: acc) (by simp only [List.length_cons]; omega) (by omega)
        exact this
    simp only [exec_seq_iff, hpop, exists_eq_left, hcall]
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, h2⟩
      obtain ⟨l, hl, rfl⟩ := (ih (b :: acc) s' (by simp only [List.length_cons]; omega)
        (by omega)).1 h2
      exact ⟨b :: l, by simp [hl], by simp⟩
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨b, l, rfl⟩ : ∃ b l', l = b :: l' := by
        cases l with
        | nil => simp at hl
        | cons b l' => exact ⟨b, l', rfl⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      exact ⟨_, ⟨b, rfl⟩, (ih (b :: acc) _ (by simp only [List.length_cons]; omega)
        (by omega)).2 ⟨l, hl, by simp⟩⟩

-- **Runs of `guessW`.** If $W$ holds $w$ true bits, $z$ is a non-scratch register, $s$ is
-- framed, $|s(z)| + w \le L$, $n + 5 \le B$, $L \le B$ and the oracle $j_g$ answers exactly the
-- one-bit lists, then the runs of `guessW jg z` from $s$ end exactly in the states
-- $s[z \mapsto l \mathbin{+\!\!+} s(z)]$ with $|l| = w$.
theorem exec_guessW_iff {jg : J} (hg : ∀ q o, Ret jg q o ↔ ∃ b, o = [b]) {z : CountReg}
    (hzs : z.scr = false) {n L w : ℕ} {s s' : Regs (CountReg ⊕ S)}
    (hW : s (.inl .W) = List.replicate w true) (hs : Framed L s) (hzL : (s (.inl z)).length + w ≤ L)
    (hn : n + 5 ≤ B) (hL : L ≤ B) :
    Exec body Ret B n (guessW jg z) s s' ↔
      ∃ l : List Bool, l.length = w ∧ s' = update s (.inl z) (l ++ s (.inl z)) := by
  have hzt : z ≠ .t1 := CountReg.ne_of_scr hzs rfl
  have ht1 := hs.scr .t1 rfl
  rw [guessW, exec_seq_iff]
  have hc : ∀ t, Exec body Ret B (n + 1) (cpR .W .t1) s t ↔
      t = update (update s (.inl .t1) (List.replicate w true)) (.inl z) ([] ++ s (.inl z)) := by
    intro t
    rw [exec_cpR_iff (by decide) (by decide) (by decide) hs ht1 (by omega) hL, hW,
      List.nil_append, update_eq_self_of (f := update s (.inl .t1) (List.replicate w true))
      (a := .inl z) (b := s (.inl z)) (by rw [update_of_ne (Sum.inl_injective.ne hzt)])]
  simp only [hc, exists_eq_left]
  rw [exec_guessLoop_iff hg hzt (by omega) hL hs.bd w [] s' (by simpa using hzL) (by omega)]
  rw [update_eq_self_of ht1]
  constructor
  · rintro ⟨l, hl, rfl⟩; exact ⟨l.reverse, by simp [hl], by simp⟩
  · rintro ⟨l, hl, rfl⟩; exact ⟨l.reverse, by simp [hl], by simp⟩

/-! ### Counting loops -/

/-- **Body of a counting loop.** Pops the flag `gr`, runs `body`, increments the counter `jr` and
sets `gr` to whether `jr` has reached the bound in `br`. -/
def loopBody (jr br gr : CountReg) (body : Cmd (CountReg ⊕ S) J P) : Cmd (CountReg ⊕ S) J P :=
  .pop (.inl gr) ;; body ;; incT jr .one ;; eqT jr br gr

/-- **Counting loop.** `countLoop jr br gr body` runs `body` once for each value of the counter
`jr`, from its initial value up to (excluding) the value in `br`, incrementing `jr` by the
register `one` after each run. -/
def countLoop (jr br gr : CountReg) (body : Cmd (CountReg ⊕ S) J P) : Cmd (CountReg ⊕ S) J P :=
  eqT jr br gr ;; .whl (.inl gr) true false (loopBody jr br gr body) ;; .pop (.inl gr)

/-- **States of a counting loop.** `LoopState w L b jr br gr m s` says that $s$ is framed with bound
$L$, the counter `jr` holds `bin (w + 1) m`, the bound register holds `bin (w + 1) b`, `one`
holds `bin (w + 1) 1` and the flag `gr` is empty. -/
structure LoopState (w L b : ℕ) (jr br gr : CountReg) (m : ℕ) (s : Regs (CountReg ⊕ S)) : Prop where
  /-- The frame. -/
  frm : Framed L s
  /-- The counter. -/
  cj : s (.inl jr) = bin (w + 1) m
  /-- The bound. -/
  cb : s (.inl br) = bin (w + 1) b
  /-- The increment. -/
  co : s (.inl .one) = bin (w + 1) 1
  /-- The flag. -/
  cg : s (.inl gr) = []

-- **Invariants along an iterated relation.** If `Q (m + 1)` holds after every step of
-- `Rl m` from a state satisfying `Q m`, for $m < b$, then `Q (m + k)` holds after $k$ steps from
-- a state satisfying `Q m`, when $m + k \le b$.
private theorem iterRel_inv {β : Type} {Rl : ℕ → β → β → Prop} {Q : ℕ → β → Prop} {b : ℕ}
    (hQ : ∀ m < b, ∀ x x', Q m x → Rl m x x' → Q (m + 1) x') :
    ∀ k m x x', m + k ≤ b → Q m x → iterRel Rl m k x x' → Q (m + k) x'
  | 0, m, x, x', _, hx, h => by simp only [iterRel] at h; subst h; simpa using hx
  | k + 1, m, x, x', hk, hx, ⟨y, hy, h⟩ => by
    have := iterRel_inv hQ k (m + 1) y x' (by omega) (hQ m (by omega) x y hx hy) h
    rwa [show m + 1 + k = m + (k + 1) by omega] at this

section countLoop

variable {w L b n : ℕ} {jr br gr : CountReg} {cbody : Cmd (CountReg ⊕ S) J P} {β : Type}
  {st mid : ℕ → β → Regs (CountReg ⊕ S)} {Rl : ℕ → β → β → Prop} {Q : ℕ → β → Prop}

private theorem exec_loopBody_iff (hj : jr.scr = false) (hbs : br.scr = false)
    (hgs : gr.scr = false)
    (hjb : jr ≠ br) (hjg : jr ≠ gr) (hbg : br ≠ gr) (hjo : jr ≠ .one)
    (hb : b < 2 ^ (w + 1)) (hL : L + 4 ≤ B) (hn : n + 11 ≤ B)
    (hshp : ∀ m ≤ b, ∀ x, Q m x → LoopState w L b jr br gr m (st m x))
    (hmid : ∀ m < b, ∀ x, Q (m + 1) x → LoopState w L b jr br gr m (mid m x))
    (hst : ∀ m < b, ∀ x, st (m + 1) x = update (mid m x) (.inl jr) (bin (w + 1) (m + 1)))
    (hbody : ∀ m < b, ∀ x, Q m x → ∀ t,
      (Exec body Ret B (n + 3) cbody (st m x) t ↔ ∃ x', Rl m x x' ∧ t = mid m x'))
    (hQ : ∀ m < b, ∀ x x', Q m x → Rl m x x' → Q (m + 1) x')
    {m : ℕ} (hm : m < b) {x : β} (hx : Q m x) (t : Regs (CountReg ⊕ S)) :
    Exec body Ret B (n + 2) (loopBody jr br gr cbody) (update (st m x) (.inl gr) [false]) t ↔
      ∃ x', Rl m x x' ∧ t = update (st (m + 1) x') (.inl gr) [decide (m + 1 = b)] := by
  have hgj : (Sum.inl gr : CountReg ⊕ S) ≠ .inl jr := Sum.inl_injective.ne hjg.symm
  have hs := hshp m hm.le x hx
  have h1L : 1 ≤ L := by have := hs.frm.bd (.inl jr); rw [hs.cj, length_bin] at this; omega
  have hbd : Bd B (update (st m x) (.inl gr) [false]) :=
    (hs.frm.bdB (by omega)).update _ (by simp; omega)
  have hpop : ∀ t₁, Exec body Ret B (n + 2 + 1) (.pop (.inl gr))
      (update (st m x) (.inl gr) [false]) t₁ ↔ t₁ = st m x := by
    intro t₁
    rw [exec_pop_iff, update_self, update_idem, List.tail_cons, update_eq_self_of hs.cg]
    exact ⟨fun h => h.2, fun h => ⟨⟨by omega, hbd⟩, h⟩⟩
  have hrest : ∀ x', Q (m + 1) x' → ∀ t,
      (∃ t₁, Exec body Ret B (n + 2 + 1) (incT jr .one) (mid m x') t₁ ∧
        Exec body Ret B (n + 2) (eqT jr br gr) t₁ t) ↔
        t = update (st (m + 1) x') (.inl gr) [decide (m + 1 = b)] := by
    intro x' hx' t
    have hu := hmid m hm x' hx'
    have hinc : ∀ t₁, Exec body Ret B (n + 2 + 1) (incT jr .one) (mid m x') t₁ ↔
        t₁ = st (m + 1) x' := by
      intro t₁
      rw [exec_incT_iff hjo hj rfl hu.frm (by rw [hu.cj, hu.co]; simp) (by omega) hL (by omega),
        hu.cj, hu.co, addAux_bin_one, hst m hm]
    simp only [hinc, exists_eq_left]
    have hs' := hshp (m + 1) hm x' hx'
    rw [exec_eqT_iff hjb hjg hbg hj hbs hgs hs'.frm hs'.cg (by omega) (by omega) (by omega)]
    simp only [hs'.cj, hs'.cb, bin_inj (w + 1) (m + 1) b (by omega) hb]
  have hb' : ∀ t, Exec body Ret B (n + 2 + 1) cbody (st m x) t ↔ ∃ x', Rl m x x' ∧ t = mid m x' :=
    hbody m hm x hx
  rw [loopBody, exec_seq_iff]
  simp only [hpop, exists_eq_left, exec_seq_iff, hb']
  constructor
  · rintro ⟨_, ⟨x', hx', rfl⟩, h2⟩
    exact ⟨x', hx', (hrest x' (hQ m hm x x' hx hx') t).1 h2⟩
  · rintro ⟨x', hx', rfl⟩
    exact ⟨_, ⟨x', hx', rfl⟩, (hrest x' (hQ m hm x x' hx hx') _).2 rfl⟩

private theorem exec_countWhl_iff (hj : jr.scr = false) (hbs : br.scr = false)
    (hgs : gr.scr = false)
    (hjb : jr ≠ br) (hjg : jr ≠ gr) (hbg : br ≠ gr) (hjo : jr ≠ .one)
    (hb : b < 2 ^ (w + 1)) (hL : L + 4 ≤ B) (hn : n + 11 ≤ B)
    (hshp : ∀ m ≤ b, ∀ x, Q m x → LoopState w L b jr br gr m (st m x))
    (hmid : ∀ m < b, ∀ x, Q (m + 1) x → LoopState w L b jr br gr m (mid m x))
    (hst : ∀ m < b, ∀ x, st (m + 1) x = update (mid m x) (.inl jr) (bin (w + 1) (m + 1)))
    (hbody : ∀ m < b, ∀ x, Q m x → ∀ t,
      (Exec body Ret B (n + 3) cbody (st m x) t ↔ ∃ x', Rl m x x' ∧ t = mid m x'))
    (hQ : ∀ m < b, ∀ x x', Q m x → Rl m x x' → Q (m + 1) x') :
    ∀ k m, m + k = b → ∀ x, Q m x → ∀ s',
      (Exec body Ret B (n + 1) (.whl (.inl gr) true false (loopBody jr br gr cbody))
          (update (st m x) (.inl gr) [decide (m = b)]) s' ↔
        ∃ x', iterRel Rl m k x x' ∧ s' = update (st b x') (.inl gr) [true]) := by
  intro k
  induction k with
  | zero =>
    intro m hm x hx s'
    simp only [Nat.add_zero] at hm
    subst hm
    have hs := hshp m le_rfl x hx
    have h1L : 1 ≤ L := by have := hs.frm.bd (.inl jr); rw [hs.cj, length_bin] at this; omega
    have hbd : Bd B (update (st m x) (.inl gr) [decide (m = m)]) :=
      (hs.frm.bdB (by omega)).update _ (by simp; omega)
    rw [exec_whl_iff, update_self]
    simp only [decide_true, List.head?_cons, loopOn, pick, true_and, Bool.false_eq_true,
      false_and, or_false, iterRel, exists_eq_left]
    simp only [decide_true] at hbd
    exact ⟨fun h => h.2, fun h => ⟨⟨by omega, hbd⟩, h⟩⟩
  | succ k ih =>
    intro m hm x hx s'
    have hmb : m < b := by omega
    rw [decide_eq_false (by omega), exec_whl_iff, update_self]
    simp only [List.head?_cons, loopOn, pick, Bool.true_eq_false, false_and, false_or, true_and,
      iterRel]
    have hlb : ∀ t, Exec body Ret B (n + 1 + 1) (loopBody jr br gr cbody)
        (update (st m x) (.inl gr) [false]) t ↔
        ∃ x', Rl m x x' ∧ t = update (st (m + 1) x') (.inl gr) [decide (m + 1 = b)] := fun t =>
      exec_loopBody_iff hj hbs hgs hjb hjg hbg hjo hb hL hn hshp hmid hst hbody hQ hmb hx t
    simp only [hlb]
    constructor
    · rintro ⟨_, ⟨x', hx', rfl⟩, h2⟩
      obtain ⟨x'', h, rfl⟩ := (ih (m + 1) (by omega) x' (hQ m hmb x x' hx hx') s').1 h2
      exact ⟨x'', ⟨x', hx', h⟩, rfl⟩
    · rintro ⟨x'', ⟨x', hx', h⟩, rfl⟩
      exact ⟨_, ⟨x', hx', rfl⟩,
        (ih (m + 1) (by omega) x' (hQ m hmb x x' hx hx') _).2 ⟨x'', h, rfl⟩⟩

/-- **Runs of a counting loop.** Let `jr`, `br`, `gr` be distinct non-scratch registers, with `jr`
different from `one`, let $b < 2^{w+1}$, $L + 4 \le B$ and $n + 11 \le B$. Let `st m x` and
`mid m x` be states of iteration $m$ (`LoopState`) indexed by parameters $x$ satisfying an invariant
`Q m x` (for `st`) or `Q (m + 1) x` (for `mid`), with `st (m + 1) x` equal to `mid m x` with the
counter set to $m + 1$. Suppose that for $m < b$ the runs of `body` at depth $n + 3$ from
`st m x` end exactly in the states `mid m x'` with `Rl m x x'`, and that `Rl m` leads from
`Q m` to `Q (m + 1)`. Then from `st 0 x` with `Q 0 x` the runs of `countLoop jr br gr body` end
exactly in the states `st b x'` with $x'$ reached from $x$ by $b$ steps of `Rl`. -/
theorem exec_countLoop_iff (hj : jr.scr = false) (hbs : br.scr = false) (hgs : gr.scr = false)
    (hjb : jr ≠ br) (hjg : jr ≠ gr) (hbg : br ≠ gr) (hjo : jr ≠ .one)
    (hb : b < 2 ^ (w + 1)) (hL : L + 4 ≤ B) (hn : n + 11 ≤ B)
    (hshp : ∀ m ≤ b, ∀ x, Q m x → LoopState w L b jr br gr m (st m x))
    (hmid : ∀ m < b, ∀ x, Q (m + 1) x → LoopState w L b jr br gr m (mid m x))
    (hst : ∀ m < b, ∀ x, st (m + 1) x = update (mid m x) (.inl jr) (bin (w + 1) (m + 1)))
    (hbody : ∀ m < b, ∀ x, Q m x → ∀ t,
      (Exec body Ret B (n + 3) cbody (st m x) t ↔ ∃ x', Rl m x x' ∧ t = mid m x'))
    (hQ : ∀ m < b, ∀ x x', Q m x → Rl m x x' → Q (m + 1) x')
    {x : β} (hx : Q 0 x) (s' : Regs (CountReg ⊕ S)) :
    Exec body Ret B n (countLoop jr br gr cbody) (st 0 x) s' ↔
      ∃ x', iterRel Rl 0 b x x' ∧ s' = st b x' := by
  have hs := hshp 0 (Nat.zero_le _) x hx
  have h1L : 1 ≤ L := by have := hs.frm.bd (.inl jr); rw [hs.cj, length_bin] at this; omega
  rw [countLoop, exec_seq_iff]
  have heq : ∀ t, Exec body Ret B (n + 1) (eqT jr br gr) (st 0 x) t ↔
      t = update (st 0 x) (.inl gr) [decide (0 = b)] := by
    intro t
    rw [exec_eqT_iff hjb hjg hbg hj hbs hgs hs.frm hs.cg (by omega) (by omega) (by omega)]
    simp only [hs.cj, hs.cb, bin_inj (w + 1) 0 b (by positivity) hb]
  simp only [heq, exists_eq_left, exec_seq_iff,
    exec_countWhl_iff hj hbs hgs hjb hjg hbg hjo hb hL hn hshp hmid hst hbody hQ b 0 (by omega) x
      hx]
  have hfin : ∀ x', iterRel Rl 0 b x x' → LoopState w L b jr br gr b (st b x') := fun x' h =>
    hshp b le_rfl x' (by simpa using iterRel_inv hQ b 0 x x' (by omega) hx h)
  constructor
  · rintro ⟨_, ⟨x', hx', rfl⟩, h2⟩
    obtain ⟨_, rfl⟩ := exec_pop_iff.1 h2
    rw [update_self, update_idem, List.tail_cons, update_eq_self_of (hfin x' hx').cg]
    exact ⟨x', hx', rfl⟩
  · rintro ⟨x', hx', rfl⟩
    have hsb := hfin x' hx'
    refine ⟨_, ⟨x', hx', rfl⟩, ?_⟩
    have := exec_pop (body := body) (Ret := Ret) (B := B) (n := n)
      (s := update (st b x') (.inl gr) [true]) (.inl gr) (by omega)
      ((hsb.frm.update hgs (by simp; omega)).bdB (by omega))
    rwa [update_self, update_idem, List.tail_cons, update_eq_self_of hsb.cg] at this

end countLoop

end Cslib.Complexity.Immerman
