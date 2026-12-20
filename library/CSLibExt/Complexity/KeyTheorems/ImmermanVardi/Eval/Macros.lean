/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Eval.Prog
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Tactic.Linarith

/-!
# Basic stack-program macros

Small structured stack programs and their exact semantics: moving top bits, nested loops over
the size register, unary counter transfers, copies and clears, adding a scaled counter, reading a
table entry by walking, and comparing two counters.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.StackProg

open Function

theorem exec_skip (s : State) : exec .skip s = s := rfl

theorem exec_push (b : Bool) (r : ℕ) (s : State) : exec (.push b r) s = update s r (b :: s r) := rfl

theorem exec_pop (r : ℕ) (s : State) : exec (.pop r) s = update s r (s r).tail := rfl

theorem iter_closed {α : Type*} {f : α → α} {g : ℕ → α} {x : α} (h0 : g 0 = x) :
    ∀ j, (∀ i, i < j → f (g i) = g (i + 1)) → f^[j] x = g j
  | 0, _ => h0.symm
  | j + 1, h => by
      rw [iterate_succ_apply', iter_closed h0 j (fun i hi => h i (by omega)), h j (by omega)]

/-- **Moving the top bit.** The program that, if register $a$ is nonempty, pops its top bit and
pushes it on register $b$, and otherwise does nothing. -/
def moveTop (a b : ℕ) : Program :=
  .branch a .skip (.seq (.pop a) (.push false b)) (.seq (.pop a) (.push true b))

theorem exec_moveTop {a b : ℕ} (hab : a ≠ b) (s : State) :
    exec (moveTop a b) s =
      match s a with
      | [] => s
      | x :: xs => update (update s a xs) b (x :: s b) := by
  unfold moveTop
  rw [exec_branch]
  rcases h : s a with _ | ⟨_ | _, xs⟩ <;> simp [exec, h, update_of_ne hab.symm]

theorem iter_moveTop {a b : ℕ} (hab : a ≠ b) (s : State) (j : ℕ) :
    (exec (moveTop a b))^[j] s =
      update (update s a ((s a).drop j)) b (((s a).take j).reverse ++ s b) := by
  refine iter_closed (g := fun i => update (update s a ((s a).drop i)) b
    (((s a).take i).reverse ++ s b)) (by funext r; simp only [update_apply]; split_ifs <;>
      simp_all) j (fun i _ => ?_)
  rw [exec_moveTop hab]
  simp only [update_of_ne hab, update_self]
  rcases hd : (s a).drop i with _ | ⟨x, xs⟩
  · have hl : (s a).length ≤ i := List.drop_eq_nil_iff.mp hd
    have h1 : (s a).drop (i + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
    have h2 : (s a).take (i + 1) = (s a).take i := by
      rw [List.take_of_length_le hl, List.take_of_length_le (by omega)]
    dsimp only
    rw [h1, h2]
  · have h1 : (s a).drop (i + 1) = xs := by rw [← List.tail_drop, hd]; rfl
    have h2 : (s a).take (i + 1) = (s a).take i ++ [x] := by
      rw [List.take_add_one, ← List.head?_drop, hd]; rfl
    dsimp only
    rw [h1, h2]
    funext r
    simp only [update_apply]
    split_ifs <;> simp_all

/-- **Nested loops.** The program that runs a body $n^k$ times by $k$ nested loops over
register $r$ (whose length is $n$). -/
def nestedLoop (rn : ℕ) : ℕ → Program → Program
  | 0, p => p
  | k + 1, p => .loop rn (nestedLoop rn k p)

theorem noWrite_nestedLoop {rn r : ℕ} {p : Program} (h : NoWrite r p) :
    ∀ k, NoWrite r (nestedLoop rn k p)
  | 0 => h
  | k + 1 => noWrite_nestedLoop h k

theorem loopsOver_nestedLoop {rn : ℕ} {p : Program} (h : LoopsOver rn p) :
    ∀ k, LoopsOver rn (nestedLoop rn k p)
  | 0 => h
  | k + 1 => ⟨rfl, loopsOver_nestedLoop h k⟩

theorem regsBelow_nestedLoop {rn m : ℕ} {p : Program} (hr : rn < m) (h : RegsBelow m p) :
    ∀ k, RegsBelow m (nestedLoop rn k p)
  | 0 => h
  | k + 1 => ⟨hr, regsBelow_nestedLoop hr h k⟩

theorem iterate_noWrite {r : ℕ} {f : State → State} (hf : ∀ s, f s r = s r) :
    ∀ (j : ℕ) (s : State), f^[j] s r = s r
  | 0, _ => rfl
  | j + 1, s => by rw [iterate_succ_apply, iterate_noWrite hf j, hf]

theorem exec_nestedLoop {rn : ℕ} {p : Program} (h : NoWrite rn p) :
    ∀ (k : ℕ) (s : State), exec (nestedLoop rn k p) s = (exec p)^[(s rn).length ^ k] s
  | 0, s => by simp [nestedLoop]
  | k + 1, s => by
      rw [nestedLoop, exec_loop, pow_succ, iterate_mul]
      have key : ∀ j (s' : State), s' rn = s rn →
          (exec (nestedLoop rn k p))^[j] s' = ((exec p)^[(s rn).length ^ k])^[j] s' := by
        intro j
        induction j with
        | zero => intro _ _; rfl
        | succ j ih =>
            intro s' hs'
            rw [iterate_succ_apply, iterate_succ_apply, exec_nestedLoop h k, hs']
            exact ih _ (by rw [iterate_noWrite (fun s => exec_noWrite h s), hs'])
      exact key _ s rfl

/-- **Pushing units.** The program that pushes the bit true once on each register of a list. -/
def pushUnits : List ℕ → Program
  | [] => .skip
  | t :: ts => .seq (.push true t) (pushUnits ts)

/-- **Adding units to registers.** The state obtained from $s$ by putting $c$ extra copies of
true on top of every register of the list $ts$. -/
def addUnits (ts : List ℕ) (c : ℕ) (s : State) : State :=
  fun r => if r ∈ ts then List.replicate c true ++ s r else s r

theorem addUnits_zero (ts : List ℕ) (s : State) : addUnits ts 0 s = s := by
  funext r; simp [addUnits]

theorem exec_pushUnits : ∀ {ts : List ℕ}, ts.Nodup → ∀ s, exec (pushUnits ts) s = addUnits ts 1 s
  | [], _, s => by funext r; simp [pushUnits, exec, addUnits]
  | t :: ts, h, s => by
      rw [List.nodup_cons] at h
      simp only [pushUnits, exec_seq, exec_pushUnits h.2]
      funext r
      simp only [addUnits, exec, update_apply, List.mem_cons]
      by_cases hr : r = t
      · subst hr; simp [h.1]
      · simp [hr]

/-- **Counter transfer step.** The program that, if register $a$ has top bit true, pops it and
pushes true once on each register of the list $ts$, and otherwise does nothing. -/
def unitTransfer (a : ℕ) (ts : List ℕ) : Program :=
  .branch a .skip .skip (.seq (.pop a) (pushUnits ts))

theorem iter_unitTransfer {a : ℕ} {ts : List ℕ} (hts : ts.Nodup) (ha : a ∉ ts) {s : State} {x : ℕ}
    (hs : s a = List.replicate x true) (j : ℕ) :
    (exec (unitTransfer a ts))^[j] s = update (addUnits ts (min j x) s) a
        (List.replicate (x - j) true) := by
  refine iter_closed (g := fun i => update (addUnits ts (min i x) s) a
    (List.replicate (x - i) true)) (by
      funext r; simp only [update_apply, addUnits_zero, Nat.zero_min, Nat.sub_zero]
      split_ifs with h <;> simp [h, hs]) j (fun i _ => ?_)
  unfold unitTransfer
  rw [exec_branch]
  simp only [update_self]
  rcases Nat.lt_or_ge i x with hi | hi
  · obtain ⟨y, hy⟩ : ∃ y, x - i = y + 1 := ⟨x - i - 1, by omega⟩
    rw [hy, List.replicate_succ]
    simp only [List.head?_cons, exec_pushUnits hts, exec, update_self, List.tail_cons, update_idem]
    funext r
    simp only [addUnits, update_apply]
    by_cases hr : r = a
    · subst hr; simp [ha]; omega
    · simp only [hr, ite_false]
      split_ifs
      · rw [show min (i + 1) x = 1 + min i x by omega, List.replicate_add]; simp
      · rfl
  · rw [show x - i = 0 by omega, show x - (i + 1) = 0 by omega, show min (i + 1) x = min i x by
      omega]
    rfl

theorem iter_pop {a : ℕ} (s : State) (j : ℕ) :
    (exec (.pop a))^[j] s = update s a ((s a).drop j) := by
  refine iter_closed (g := fun i => update s a ((s a).drop i)) (by simp) j (fun i _ => ?_)
  simp only [exec, update_self, update_idem, List.tail_drop]

theorem iter_push {b : Bool} {a : ℕ} (s : State) (j : ℕ) :
    (exec (.push b a))^[j] s = update s a (List.replicate j b ++ s a) := by
  refine iter_closed (g := fun i => update s a (List.replicate i b ++ s a)) (by simp) j
    (fun i _ => ?_)
  simp only [exec, update_self, update_idem, List.replicate_succ, List.cons_append]

/-- **Clearing a register.** The loop over register $r_n$ that pops register $a$ once per round;
it empties $a$ when $a$ is no longer than $r_n$. -/
def clearReg (rn a : ℕ) : Program := .loop rn (.pop a)

theorem exec_clearReg {rn a : ℕ} {s : State} (h : (s a).length ≤ (s rn).length) :
    exec (clearReg rn a) s = update s a [] := by
  rw [clearReg, exec_loop, iter_pop, List.drop_eq_nil_of_le h]

/-- **Copying a counter.** With scratch register $c$: move the units of register $a$ onto $b$ and
$c$, then move the units of $c$ back onto $a$, each by a loop over register $r_n$. -/
def copyCounter (rn a b c : ℕ) : Program :=
  .seq (.loop rn (unitTransfer a [b, c])) (.loop rn (unitTransfer c [a]))

theorem exec_copyCounter {rn a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hna : rn ≠ a)
    (hnb : rn ≠ b) (hnc : rn ≠ c) {s : State} {x : ℕ} (hs : s a = List.replicate x true)
    (hx : x ≤ (s rn).length) (hc : s c = []) :
    exec (copyCounter rn a b c) s = update s b (List.replicate x true ++ s b) := by
  have h1 : exec (.loop rn (unitTransfer a [b, c])) s = update (addUnits [b, c] x s) a [] := by
    rw [exec_loop, iter_unitTransfer (by simp [hbc]) (by simp [hab, hac]) hs, Nat.min_eq_right hx,
      Nat.sub_eq_zero_of_le hx, List.replicate_zero]
  rw [copyCounter, exec_seq, h1, exec_loop,
    iter_unitTransfer (by simp) (by simp [hac.symm]) (x := x)]
  · rw [show (update (addUnits [b, c] x s) a [] rn).length = (s rn).length by
      simp [addUnits, hna, hnb, hnc], Nat.min_eq_right hx]
    funext r
    simp only [update_apply, addUnits, List.mem_cons, List.not_mem_nil, or_false]
    by_cases q1 : r = a
    · subst q1; simp [hab, hac, hs]
    · by_cases q2 : r = c
      · subst q2; simp [hbc.symm, hc]; omega
      · by_cases q3 : r = b
        · subst q3; simp [q1, q2]
        · simp [q1, q2, q3]
  · simp [addUnits, hac.symm, hc]

theorem exec_moveTop_update {a b r : ℕ} (hab : a ≠ b) (hra : r ≠ a) (hrb : r ≠ b) (s : State)
    (l : List Bool) :
    exec (moveTop a b) (update s r l) = update (exec (moveTop a b) s) r l := by
  rw [exec_moveTop hab, exec_moveTop hab, update_of_ne hra.symm]
  rcases s a with _ | ⟨x, xs⟩
  · rfl
  · dsimp only
    rw [update_of_ne hrb.symm]
    funext q
    simp only [update_apply]
    split_ifs <;> simp_all

/-- **Adding a scaled counter.** With scratch registers $c$ and $e$: copy the counter $a$ onto
$c$, then for each unit of $c$ (removing it) push $n^i$ units on register $r_a$, by $i$ nested
loops over register $r_n$ (of length $n$). -/
def addScaled (rn a i ra rc re : ℕ) : Program :=
  .seq (copyCounter rn a rc re) (.loop rn (.branch rc .skip .skip (.seq (.pop rc)
    (nestedLoop rn i (.push true ra)))))

theorem exec_addScaled {rn a i ra rc re : ℕ} (hd : [rn, a, ra, rc, re].Nodup) {s : State} {x : ℕ}
    (hs : s a = List.replicate x true) (hx : x ≤ (s rn).length) (hc : s rc = [])
    (he : s re = []) :
    exec (addScaled rn a i ra rc re) s =
      update s ra (List.replicate (x * (s rn).length ^ i) true ++ s ra) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10, -⟩ := hd
  rw [addScaled, exec_seq, exec_copyCounter h6 h7 h10 h1 h3 h4 hs hx he, hc, List.append_nil,
    exec_loop, update_of_ne h3]
  have hin : ∀ s' : State, s' rn = s rn →
      exec (nestedLoop rn i (.push true ra)) s' =
        update s' ra (List.replicate ((s rn).length ^ i) true ++ s' ra) := by
    intro s' hs'
    rw [exec_nestedLoop (p := .push true ra) (Ne.symm h2) i s', iter_push, hs']
  obtain ⟨G, hG⟩ : ∃ G : ℕ → State, G = fun k => update (update s rc
      (List.replicate (x - k) true)) ra
      (List.replicate (min k x * (s rn).length ^ i) true ++ s ra) := ⟨_, rfl⟩
  have h0 : G 0 = update s rc (List.replicate x true) := by
    rw [hG]; funext r; simp only [update_apply]; split_ifs <;> simp_all
  have step : ∀ k, k < (s rn).length → exec (.branch rc .skip .skip (.seq (.pop rc)
      (nestedLoop rn i (.push true ra)))) (G k) = G (k + 1) := by
    intro k _
    rw [exec_branch, hG]
    simp only [update_of_ne (Ne.symm h8), update_self]
    rcases Nat.lt_or_ge k x with hk | hk
    · obtain ⟨y, hy⟩ : ∃ y, x - k = y + 1 := ⟨x - k - 1, by omega⟩
      rw [hy, List.replicate_succ]
      simp only [List.head?_cons, exec]
      rw [hin _ (by simp [update_apply, h3, h2])]
      funext r
      simp only [update_apply]
      by_cases q1 : r = ra
      · subst q1
        simp only [h8, ite_true, ite_false]
        rw [← List.append_assoc, ← List.replicate_add]
        congr 2
        rw [show min (k + 1) x = min k x + 1 by omega]
        ring
      · by_cases q2 : r = rc
        · subst q2; simp [q1]; omega
        · simp [q1, q2]
    · rw [show x - k = 0 by omega, show x - (k + 1) = 0 by omega,
        show min (k + 1) x = min k x by omega]
      rfl
  rw [iter_closed h0 _ step, hG]
  funext r
  simp only [update_apply]
  split_ifs <;> simp_all

/-- **Adding a value given by its digits.** For registers $r_0, r_1, \dots$ holding counters
$x_0, x_1, \dots$, the program adding $n^i \sum_k x_k n^k$ units to register $r_a$, one scaled
counter at a time. -/
def addDigits (rn ra rc re : ℕ) : List ℕ → ℕ → Program
  | [], _ => .skip
  | r :: rs, i => .seq (addScaled rn r i ra rc re) (addDigits rn ra rc re rs (i + 1))

theorem exec_addDigits {rn ra rc re : ℕ} (hd : [rn, ra, rc, re].Nodup) :
    ∀ (regs : List ℕ) (xs : List ℕ) (i : ℕ) (s : State),
      List.Forall₂ (fun r x => s r = List.replicate x true ∧ x ≤ (s rn).length ∧
        r ∉ [rn, ra, rc, re])
        regs xs → s rc = [] → s re = [] →
      exec (addDigits rn ra rc re regs i) s =
        update s ra (List.replicate ((s rn).length ^ i * Nat.ofDigits
            (s rn).length xs) true ++ s ra)
  | [], xs, i, s, h, _, _ => by
      cases h
      simp [addDigits, exec]
  | r :: rs, xs, i, s, h, hc, he => by
      obtain ⟨x, xs, ⟨hr, hx, hrn⟩, h', rfl⟩ : ∃ x xs', (s r = List.replicate x true ∧
          x ≤ (s rn).length ∧ r ∉ [rn, ra, rc, re]) ∧ List.Forall₂ _ rs xs' ∧ xs = x :: xs' := by
        cases h with
        | cons h₁ h₂ => exact ⟨_, _, h₁, h₂, rfl⟩
      have hrn' := hrn
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrn'
      have hd' := hd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hd'
      have hd5 : [rn, r, ra, rc, re].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true]
        exact ⟨⟨Ne.symm hrn'.1, hd'.1.1, hd'.1.2.1, hd'.1.2.2⟩, ⟨hrn'.2.1, hrn'.2.2.1, hrn'.2.2.2⟩,
          ⟨hd'.2.1.1, hd'.2.1.2⟩, hd'.2.2⟩
      have hra : ra ≠ rn := fun e => hd'.1.1 e.symm
      rw [addDigits, exec_seq, exec_addScaled hd5 hr hx hc he]
      have ih := exec_addDigits hd rs xs (i + 1)
        (update s ra (List.replicate (x * (s rn).length ^ i) true ++ s ra))
        (h'.imp fun r' x' ⟨q1, q2, q3⟩ => by
          have q3' := q3
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at q3'
          refine ⟨?_, ?_, q3⟩
          · rw [update_of_ne q3'.2.1]; exact q1
          · rw [update_of_ne (Ne.symm hra)]; exact q2)
        (by rw [update_of_ne (fun e => hd'.2.1.1 e.symm)]; exact hc)
        (by rw [update_of_ne (fun e => hd'.2.1.2 e.symm)]; exact he)
      rw [ih, update_of_ne (Ne.symm hra), update_idem, update_self, ← List.append_assoc,
        ← List.replicate_add]
      congr 3
      simp only [Nat.ofDigits_cons]
      ring

/-- **One step of a walk.** If register $r_a$ has top bit true, pop it and move the top bit of
register $t$ onto register $r_p$; otherwise do nothing. -/
def walkStep (tbl ra rp : ℕ) : Program := .branch ra .skip .skip (.seq (.pop ra) (moveTop tbl rp))

/-- **Reading a top bit.** Push on register $r_b$ the top bit of register $t$, or false if $t$ is
empty. -/
def readTop (tbl rb : ℕ) : Program := .branch tbl (.push false rb) (.push false rb) (.push true rb)

/-- **Reading a table entry.** For the counter $i$ on register $r_a$: walk $i$ bits of register $t$
onto the park register $r_p$ (by $d$ nested loops over $r_n$), push the bit now on top of $t$ (the
entry at position $i$, or false) on $r_b$, and move the parked bits back. -/
def readEntry (rn depth tbl ra rp rb : ℕ) : Program :=
  .seq (nestedLoop rn depth (walkStep tbl ra rp))
    (.seq (readTop tbl rb) (nestedLoop rn depth (moveTop rp tbl)))

theorem exec_readTop (tbl rb : ℕ) (s : State) :
    exec (readTop tbl rb) s = update s rb ((s tbl).head?.getD false :: s rb) := by
  unfold readTop
  rw [exec_branch]
  rcases (s tbl).head? with _ | _ | _ <;> rfl

theorem iter_walkStep {tbl ra rp : ℕ} (h1 : tbl ≠ ra) (h2 : tbl ≠ rp) (h3 : ra ≠ rp)
    {s : State} {idx : ℕ} (hs : s ra = List.replicate idx true) (j : ℕ) :
    (exec (walkStep tbl ra rp))^[j] s =
      update ((exec (moveTop tbl rp))^[min j idx] s) ra (List.replicate (idx - j) true) := by
  have hnw : ∀ i (s' : State), (exec (moveTop tbl rp))^[i] s' ra = s' ra := by
    intro i s'
    rw [iter_moveTop h2, update_of_ne h3, update_of_ne h1.symm]
  refine iter_closed (g := fun k => update ((exec (moveTop tbl rp))^[min k idx] s) ra
    (List.replicate (idx - k) true)) (by simp [← hs]) j (fun k _ => ?_)
  unfold walkStep
  rw [exec_branch]
  simp only [update_self]
  rcases Nat.lt_or_ge k idx with hk | hk
  · obtain ⟨y, hy⟩ : ∃ y, idx - k = y + 1 := ⟨idx - k - 1, by omega⟩
    rw [hy, List.replicate_succ]
    simp only [List.head?_cons, exec, update_self, List.tail_cons, update_idem]
    rw [exec_moveTop_update h2 h1.symm h3, ← iterate_succ_apply' (exec (moveTop tbl rp)),
      show min (k + 1) idx = min k idx + 1 by omega, show idx - (k + 1) = y by omega]
  · rw [show idx - k = 0 by omega, show idx - (k + 1) = 0 by omega,
      show min (k + 1) idx = min k idx by omega]
    rfl

theorem noWrite_moveTop {a b r : ℕ} (h1 : a ≠ r) (h2 : b ≠ r) : NoWrite r (moveTop a b) :=
  ⟨trivial, ⟨h1, h2⟩, h1, h2⟩

theorem noWrite_walkStep {tbl ra rp r : ℕ} (h1 : ra ≠ r) (h2 : tbl ≠ r) (h3 : rp ≠ r) :
    NoWrite r (walkStep tbl ra rp) :=
  ⟨trivial, trivial, h1, noWrite_moveTop h2 h3⟩

theorem exec_readEntry {rn depth tbl ra rp rb : ℕ} (hd : [rn, tbl, ra, rp, rb].Nodup)
    {s : State} {idx : ℕ} (hs : s ra = List.replicate idx true)
    (hidx : idx ≤ (s rn).length ^ depth) (hp : s rp = []) :
    exec (readEntry rn depth tbl ra rp rb) s =
      update (update s ra []) rb ((s tbl).getD idx false :: s rb) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10, -⟩ := hd
  rw [readEntry, exec_seq, exec_nestedLoop (noWrite_walkStep (Ne.symm h2) (Ne.symm h1)
      (Ne.symm h3)),
    iter_walkStep h5 h6 h8 hs, Nat.min_eq_right hidx, Nat.sub_eq_zero_of_le hidx,
    iter_moveTop h6, exec_seq, exec_readTop,
    exec_nestedLoop (noWrite_moveTop (Ne.symm h3) (Ne.symm h1)), iter_moveTop (Ne.symm h6)]
  have hl : ((s tbl).take idx).length ≤ (s rn).length ^ depth := by
    rw [List.length_take]; omega
  simp only [update_apply, ite_eq_right (Ne.symm h7), ite_eq_right (Ne.symm h8),
    ite_eq_right (Ne.symm h6), ite_eq_right h10, hp, List.append_nil, ite_true]
  have hread : ((s tbl).drop idx).head?.getD false = (s tbl).getD idx false := by
    rw [List.head?_drop, List.getD_eq_getElem?_getD]
  funext r
  simp only [update_apply]
  split_ifs <;> simp_all [List.length_reverse, List.drop_eq_nil_of_le, List.take_of_length_le]

/-- **Comparison loop.** For counters $x$ on $r_a$ and $y$ on $r_c$: in each round of a loop
over $r_n$, if $r_a$ is nonempty, pop it, and then pop $r_c$ if it is nonempty and otherwise push a
unit on $r_d$. Afterwards $r_c$ holds $y - x$ and $r_d$ holds $x - y$ (truncated). -/
def compareLoop (rn ra rc rd : ℕ) : Program :=
  .loop rn (.branch ra .skip .skip (.seq (.pop ra)
    (.branch rc (.push true rd) (.push true rd) (.pop rc))))

theorem exec_compareLoop {rn ra rc rd : ℕ} (hd : [rn, ra, rc, rd].Nodup) {s : State} {x y : ℕ}
    (ha : s ra = List.replicate x true) (hc : s rc = List.replicate y true) (hdd : s rd = [])
    (hx : x ≤ (s rn).length) :
    exec (compareLoop rn ra rc rd) s = update (update (update s ra []) rc
      (List.replicate (y - x) true)) rd (List.replicate (x - y) true) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩ := hd
  rw [compareLoop, exec_loop]
  obtain ⟨G, hG⟩ : ∃ G : ℕ → State, G = fun k => update (update (update s ra
      (List.replicate (x - k) true)) rc (List.replicate (y - min k x) true)) rd
      (List.replicate (min k x - y) true) := ⟨_, rfl⟩
  have h0 : G 0 = s := by
    rw [hG]; funext r; simp only [update_apply]; split_ifs <;> simp_all
  have step : ∀ k, k < (s rn).length → exec (.branch ra .skip .skip (.seq (.pop ra)
      (.branch rc (.push true rd) (.push true rd) (.pop rc)))) (G k) = G (k + 1) := by
    intro k _
    rw [exec_branch, hG]
    simp only [update_of_ne h5, update_of_ne h4, update_self]
    rcases Nat.lt_or_ge k x with hk | hk
    · obtain ⟨z, hz⟩ : ∃ z, x - k = z + 1 := ⟨x - k - 1, by omega⟩
      rw [hz, List.replicate_succ, show min (k + 1) x = k + 1 by omega,
        show min k x = k by omega, show x - (k + 1) = z by omega]
      simp only [List.head?_cons, exec_seq, exec_pop]
      rw [exec_branch]
      simp only [update_of_ne (Ne.symm h4), update_of_ne h6, update_self]
      rcases Nat.lt_or_ge k y with hky | hky
      · obtain ⟨w, hw⟩ : ∃ w, y - k = w + 1 := ⟨y - k - 1, by omega⟩
        rw [hw, List.replicate_succ, show y - (k + 1) = w by omega,
          show k - y = 0 by omega, show k + 1 - y = 0 by omega]
        simp only [List.head?_cons, exec_pop]
        funext r
        simp only [update_apply]
        split_ifs <;> simp_all
      · rw [show y - k = 0 by omega, show y - (k + 1) = 0 by omega,
          show k + 1 - y = (k - y) + 1 by omega]
        simp only [List.replicate_zero, List.head?_nil, exec_push]
        funext r
        simp only [update_apply]
        split_ifs <;> simp_all [List.replicate_succ]
    · rw [show x - k = 0 by omega, show x - (k + 1) = 0 by omega,
        show min (k + 1) x = min k x by omega]
      rfl
  have key := iter_closed h0 _ step
  rw [key, hG]
  funext r
  simp only [update_apply]
  split_ifs <;> simp_all

/-- **Equality verdict.** Push true on $r_b$ if both registers $r_c$ and $r_d$ are empty, and
false otherwise. -/
def eqVerdict (rc rd rb : ℕ) : Program :=
  .branch rc (.branch rd (.push true rb) (.push false rb) (.push false rb)) (.push false rb)
    (.push false rb)

/-- **Order verdict.** Push true on $r_b$ if register $r_c$ is nonempty, and false otherwise. -/
def ltVerdict (rc rb : ℕ) : Program := .branch rc (.push false rb) (.push true rb) (.push true rb)

/-- **Comparing two counters.** For a verdict program: copy the counters $x$ and $y$ onto the
scratch registers $r_a$ and $r_c$ (through $r_e$), compare them leaving $y - x$ on $r_c$ and
$x - y$ on $r_d$, run the verdict program and clear $r_c$ and $r_d$. -/
def compareCounters (res : Program) (rn x y ra rc re rd : ℕ) : Program :=
  .seq (copyCounter rn x ra re) (.seq (copyCounter rn y rc re) (.seq (compareLoop rn ra rc rd)
    (.seq res (.seq (clearReg rn rc) (clearReg rn rd)))))

theorem exec_compareCounters {res : Program} {rn x y ra rc re rd rb : ℕ}
    (hd : [rn, ra, rc, re, rd, rb].Nodup)
    (hx : x ∉ [rn, ra, rc, re, rd, rb]) (hy : y ∉ [rn, ra, rc, re, rd, rb]) {s : State} {u v : ℕ}
    (hsx : s x = List.replicate u true) (hsy : s y = List.replicate v true)
    (hu : u ≤ (s rn).length) (hv : v ≤ (s rn).length) (ha : s ra = []) (hc : s rc = [])
    (he : s re = []) (hdd : s rd = []) (b : Bool)
    (hres : ∀ s' : State, s' rc = List.replicate (v - u) true →
      s' rd = List.replicate (u - v) true → exec res s' = update s' rb (b :: s' rb)) :
    exec (compareCounters res rn x y ra rc re rd) s = update s rb (b :: s rb) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd hx hy
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15, -⟩ := hd
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hy
  rw [compareCounters, exec_seq, exec_copyCounter x2 x4 h7 (Ne.symm x1) h1 h3 hsx hu he, ha,
      List.append_nil,
    exec_seq, exec_copyCounter y3 y4 h10 (Ne.symm y1) h2 h3
      (by rw [update_of_ne y2]; exact hsy) (by rw [update_of_ne h1]; exact hv)
      (by rw [update_of_ne (Ne.symm h7)]; exact he),
    update_of_ne (Ne.symm h6), hc, List.append_nil, exec_seq,
    exec_compareLoop (by simp [h1, h2, h4, h6, h8, h11])
      (by rw [update_of_ne h6, update_self]) (by rw [update_self])
      (by rw [update_of_ne (Ne.symm h11), update_of_ne (Ne.symm h8), hdd])
      (by rw [update_of_ne h2, update_of_ne h1]; exact hu),
    exec_seq, hres _ (by rw [update_of_ne h11, update_self]) (by rw [update_self]), exec_seq,
    exec_clearReg (a := rc) (by simp only [update_apply]; split_ifs; simp_all; omega),
    exec_clearReg (a := rd) (by simp only [update_apply]; split_ifs <;> simp_all; omega)]
  funext r
  simp only [update_apply]
  split_ifs <;> simp_all

theorem exec_eqCounters {rn x y ra rc re rd rb : ℕ} (hd : [rn, ra, rc, re, rd, rb].Nodup)
    (hx : x ∉ [rn, ra, rc, re, rd, rb]) (hy : y ∉ [rn, ra, rc, re, rd, rb]) {s : State} {u v : ℕ}
    (hsx : s x = List.replicate u true) (hsy : s y = List.replicate v true)
    (hu : u ≤ (s rn).length) (hv : v ≤ (s rn).length) (ha : s ra = []) (hc : s rc = [])
    (he : s re = []) (hdd : s rd = []) :
    exec (compareCounters (eqVerdict rc rd rb) rn x y ra rc re rd) s = update s rb
        (decide (u = v) :: s rb) := by
  refine exec_compareCounters hd hx hy hsx hsy hu hv ha hc he hdd _ fun s' h1 h2 => ?_
  unfold eqVerdict
  rw [exec_branch, h1]
  rcases Nat.lt_or_ge u v with h | h
  · obtain ⟨w, hw⟩ : ∃ w, v - u = w + 1 := ⟨v - u - 1, by omega⟩
    rw [hw, List.replicate_succ]
    simp [exec, show u ≠ v by omega]
  · rw [show v - u = 0 by omega, exec_branch, h2]
    rcases Nat.lt_or_ge v u with h' | h'
    · obtain ⟨w, hw⟩ : ∃ w, u - v = w + 1 := ⟨u - v - 1, by omega⟩
      rw [hw, List.replicate_succ]
      simp [exec, show u ≠ v by omega]
    · rw [show u - v = 0 by omega]
      simp [exec, show u = v by omega]

theorem exec_ltCounters {rn x y ra rc re rd rb : ℕ} (hd : [rn, ra, rc, re, rd, rb].Nodup)
    (hx : x ∉ [rn, ra, rc, re, rd, rb]) (hy : y ∉ [rn, ra, rc, re, rd, rb]) {s : State} {u v : ℕ}
    (hsx : s x = List.replicate u true) (hsy : s y = List.replicate v true)
    (hu : u ≤ (s rn).length) (hv : v ≤ (s rn).length) (ha : s ra = []) (hc : s rc = [])
    (he : s re = []) (hdd : s rd = []) :
    exec (compareCounters (ltVerdict rc rb) rn x y ra rc re rd) s = update s rb
        (decide (u < v) :: s rb) := by
  refine exec_compareCounters hd hx hy hsx hsy hu hv ha hc he hdd _ fun s' h1 _ => ?_
  unfold ltVerdict
  rw [exec_branch, h1]
  rcases Nat.lt_or_ge u v with h | h
  · obtain ⟨w, hw⟩ : ∃ w, v - u = w + 1 := ⟨v - u - 1, by omega⟩
    rw [hw, List.replicate_succ]
    simp [exec, h]
  · rw [show v - u = 0 by omega]
    simp [exec, show ¬ u < v by omega]

theorem ofDigits_lt_pow {n : ℕ} : ∀ xs : List ℕ, (∀ x ∈ xs, x < n) →
    Nat.ofDigits n xs < n ^ xs.length
  | [], _ => by simp
  | x :: xs, h => by
      have h1 := ofDigits_lt_pow xs (fun y hy => h y (by simp [hy]))
      have h2 := h x (by simp)
      simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
      nlinarith

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.StackProg
