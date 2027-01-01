/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Routines
import Mathlib.Tactic.Ring

/-!
# Reading an input symbol at a binary address

A register-program routine that reads the input symbol at a position given in binary, with its
exact effect under the bounded semantics `Exec`. The input $x$ is stored reversed in a register,
and the position $\mathit{pos}$ is stored as `bin w pos` (least significant bit first). Position
$0$ and position $|x| + 1$ are blank boundary cells, as in the input tape of a multi-tape Turing
machine; position $i \in [1, |x|]$ holds the symbol $x_{i-1}$.

The routine converts the address to unary by Horner's rule on its bits, most significant first,
copies the input in order, drops $\mathit{pos} - 1$ symbols and reads the next one, and leaves
every scratch register empty.

## Main definitions

- `Cslib.Complexity.Savitch.rdOut`: the two-bit code of the symbol at a position.
- `Cslib.Complexity.Savitch.readC`: the routine.

## Main results

- `Cslib.Complexity.Savitch.exec_readC`: the effect of `readC`.
-/

@[expose] public section

namespace Cslib.Complexity.Savitch

open Function Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

variable {R J P : Type} [DecidableEq R] {body : P → Cmd R J P}
  {Ret : J → List Bool → List Bool → Prop} {B : ℕ}

/-- **Code of an input symbol.** `rdOut x pos` is `[false, false]` (blank) if $\mathit{pos} = 0$
or $\mathit{pos} > |x|$, and `[true, b]` if $b = x_{\mathit{pos} - 1}$ otherwise. -/
def rdOut (x : List Bool) (pos : ℕ) : List Bool :=
  if pos = 0 then [false, false] else
    match x[pos - 1]? with
    | none => [false, false]
    | some b => [true, b]

/-- **Reading an input symbol.** `readC inp adr a p t1 t2 y` pushes onto `a` the code
`rdOut x pos` of the symbol at the position `pos` written in `adr` as `bin w pos`, where `inp`
holds the input $x$ reversed; `p`, `t1`, `t2` and `y` are scratch registers. It copies `adr`
reversed into `t1`, converts it to $1^{\mathit{pos}}$ in `p` by doubling and adding each bit, copies
the input in order into `t2`, drops $\mathit{pos} - 1$ symbols of `t2` and reads the next one. -/
def readC (inp adr a p t1 t2 y : R) : Cmd R J P :=
  cp adr t2 y ;; mv t2 t1 ;;
    .whl t1 true true (.ifh t1 .skip (.pop t1 ;; (cp p t2 y ;; mvo t2 p y))
      (.pop t1 ;; (cp p t2 y ;; mvo t2 p y) ;; .push p true)) ;;
    cp inp t1 y ;; mv t1 t2 ;;
    .ifh p (.push a false ;; .push a false) .skip
      (.pop p ;; .whl p true true (.pop p ;; .pop t2) ;;
        .ifh t2 (.push a false ;; .push a false) (.push a false ;; .push a true)
          (.push a true ;; .push a true)) ;;
    clr t2

/-! ### Numerals -/

/-- One step of Horner's rule in base two: `dstep v b = 2 * v + b`. -/
private def dstep (v : ℕ) (b : Bool) : ℕ := 2 * v + b.toNat

private theorem le_foldl : ∀ (l : List Bool) (v : ℕ), v ≤ l.foldl dstep v
  | [], _ => le_rfl
  | b :: l, v => le_trans (by simp only [dstep]; omega) (le_foldl l (dstep v b))

private theorem foldl_bin_reverse : ∀ (w pos v : ℕ),
    (bin w pos).reverse.foldl dstep v = v * 2 ^ w + pos % 2 ^ w
  | 0, _, _ => by
    rw [bitsOfNat, List.reverse_nil, List.foldl_nil, pow_zero, Nat.mul_one, Nat.mod_one,
      Nat.add_zero]
  | w + 1, pos, v => by
    have hb : (pos % 2 == 1).toNat = pos % 2 := by
      rcases Nat.mod_two_eq_zero_or_one pos with h | h <;> rw [h] <;> rfl
    rw [bitsOfNat, List.reverse_cons, List.foldl_append, foldl_bin_reverse w, List.foldl_cons,
      List.foldl_nil, dstep, hb, pow_succ', Nat.mod_mul]
    ring

private theorem length_rdOut (x : List Bool) (pos : ℕ) : (rdOut x pos).length = 2 := by
  unfold rdOut
  split_ifs
  · rfl
  · cases x[pos - 1]? <;> rfl

private theorem drop_tail_eq (l : List Bool) (k : ℕ) : l.tail.drop k = l.drop (k + 1) := by
  cases l <;> simp

/-! ### Basic commands with explicit final states -/

private theorem exec_ifh_none {n : ℕ} {r : R} {cn cf ct : Cmd R J P} {s s' : Regs R}
    (hr : (s r).head? = none) (h : Exec body Ret B n cn s s') :
    Exec body Ret B n (.ifh r cn cf ct) s s' :=
  .ifh (by rw [hr]; exact h)

private theorem exec_ifh_some {n : ℕ} {r : R} {cn cf ct : Cmd R J P} {s s' : Regs R}
    {b : Bool} (hr : (s r).head? = some b) (h : Exec body Ret B n (pick cn cf ct (some b)) s s') :
    Exec body Ret B n (.ifh r cn cf ct) s s' :=
  .ifh (by rw [hr]; exact h)

private theorem exec_cpT {n : ℕ} {s u : Regs R} {a b y : R} (hab : a ≠ b) (hay : a ≠ y)
    (hby : b ≠ y) (hy : s y = []) (hn : n + 4 ≤ B) (hs : Bd B s)
    (e : update s b (s a ++ s b) = u) (hu : Bd B u) : Exec body Ret B n (cp a b y) s u :=
  (exec_cp hab hay hby hy hn hs (by rw [e]; exact hu)).cast e

private theorem exec_mvT {n : ℕ} {s u : Regs R} {a b : R} (hab : a ≠ b) (hn : n + 3 ≤ B)
    (hs : Bd B s) (e : update (update s a []) b ((s a).reverse ++ s b) = u) (hu : Bd B u) :
    Exec body Ret B n (mv a b) s u :=
  (exec_mv hab hn hs (by rw [e]; exact hu)).cast e

private theorem exec_clrT {n : ℕ} {s u : Regs R} (a : R) (hn : n + 3 ≤ B) (hs : Bd B s)
    (e : update s a [] = u) : Exec body Ret B n (clr a) s u :=
  (exec_clr a hn hs).cast e

private theorem exec_push2 {n : ℕ} {s : Regs R} {a : R} (b1 b2 : Bool) (hn : n + 1 ≤ B)
    (hs : Bd B s) (ha : s a = []) (hB2 : 2 ≤ B) :
    Exec body Ret B n (.push a b1 ;; .push a b2) s (update s a [b2, b1]) := by
  have h1 := exec_push (body := body) (Ret := Ret) (n := n + 1) (s := s) a b1 hn
    (Bd.update hs a (by rw [ha]; simp only [List.length_cons, List.length_nil]; omega))
  rw [ha] at h1
  have h2 := exec_push (body := body) (Ret := Ret) (n := n) (s := update s a [b1]) a b2
    (by omega) (Bd.update h1.fits_end.2 a
      (by rw [update_self]; simp only [List.length_cons, List.length_nil]; omega))
  rw [update_self, update_idem] at h2
  exact .seq h1 h2

/-! ### Conversion to unary -/

-- Doubling a unary register: `cp p t y ;; mvo t p y` turns $1^k$ in `p` into $1^{2k}$.
private theorem exec_dbl {n k : ℕ} {s : Regs R} {p t y : R} (hpt : p ≠ t) (hpy : p ≠ y)
    (hty : t ≠ y) (hp : s p = List.replicate k true) (ht : s t = []) (hy : s y = [])
    (hn : n + 5 ≤ B) (hs : Bd B s) (hk : 2 * k ≤ B) :
    Exec body Ret B n (cp p t y ;; mvo t p y) s (update s p (List.replicate (2 * k) true)) := by
  have hkB : (List.replicate k true).length ≤ B := by rw [List.length_replicate]; omega
  refine .seq (exec_cpT (u := update s t (List.replicate k true)) hpt hpy hty hy (by omega) hs
    (by rw [hp, ht, List.append_nil]) (Bd.update hs t hkB)) ?_
  have e : update (update (update s t (List.replicate k true)) t []) p
      (update s t (List.replicate k true) t ++ update s t (List.replicate k true) p) =
      update s p (List.replicate (2 * k) true) := by
    rw [update_self, update_of_ne hpt, hp, update_idem, ← ht, update_eq_self,
      List.replicate_append_replicate, Nat.two_mul]
  exact (exec_mvo hpt.symm hty hpy (by rw [update_of_ne hty.symm, hy]) (by omega)
    (Bd.update hs t hkB)
    (by rw [e]; exact Bd.update hs p (by rw [List.length_replicate]; exact hk))).cast e

-- One round of the conversion loop: pop the top bit $b$ of `q` and replace $1^v$ in `p` by
-- $1^{2v + b}$.
private theorem exec_ustep {n v : ℕ} {s : Regs R} {p q t y : R} (hpq : p ≠ q) (hpt : p ≠ t)
    (hpy : p ≠ y) (hqt : q ≠ t) (hqy : q ≠ y) (hty : t ≠ y) {b : Bool} {l : List Bool}
    (hq : s q = b :: l) (hp : s p = List.replicate v true) (ht : s t = []) (hy : s y = [])
    (hn : n + 7 ≤ B) (hs : Bd B s) (hv : dstep v b ≤ B) :
    Exec body Ret B n (.ifh q .skip (.pop q ;; (cp p t y ;; mvo t p y))
        (.pop q ;; (cp p t y ;; mvo t p y) ;; .push p true)) s
      (update (update s q l) p (List.replicate (dstep v b) true)) := by
  have hpop := exec_pop (body := body) (Ret := Ret) (n := n + 1) q (by omega) hs
  rw [hq, List.tail_cons] at hpop
  have hs₁ : Bd B (update s q l) := hpop.fits_end.2
  have hp₁ : update s q l p = List.replicate v true := by rw [update_of_ne hpq, hp]
  have ht₁ : update s q l t = [] := by rw [update_of_ne hqt.symm, ht]
  have hy₁ : update s q l y = [] := by rw [update_of_ne hqy.symm, hy]
  cases b with
  | false =>
    have h2v : 2 * v ≤ B := by simp only [dstep, Bool.toNat_false] at hv; omega
    have hd := exec_dbl (body := body) (Ret := Ret) (n := n) hpt hpy hty hp₁ ht₁ hy₁
      (by omega) hs₁ h2v
    exact exec_ifh_some (b := false) (by rw [hq, List.head?_cons])
      (.seq hpop (hd.cast (by simp only [dstep, Bool.toNat_false, Nat.add_zero])))
  | true =>
    have h2v : 2 * v + 1 ≤ B := by simp only [dstep, Bool.toNat_true] at hv; exact hv
    have hd := exec_dbl (body := body) (Ret := Ret) (n := n + 1) hpt hpy hty hp₁ ht₁ hy₁
      (by omega) hs₁ (by omega)
    have hpush := exec_push (body := body) (Ret := Ret) (n := n)
      (s := update (update s q l) p (List.replicate (2 * v) true)) p true (by omega)
      (Bd.update hd.fits_end.2 p (by
        rw [update_self]; simp only [List.length_cons, List.length_replicate]; omega))
    rw [update_self, update_idem, ← List.replicate_succ] at hpush
    exact exec_ifh_some (b := true) (by rw [hq, List.head?_cons])
      (.seq hpop (.seq hd (hpush.cast (by simp only [dstep, Bool.toNat_true]))))

-- The conversion loop: consuming the bits $l$ of `q` turns $1^v$ in `p` into
-- $1^{\mathrm{foldl}\ \mathrm{dstep}\ v\ l}$.
private theorem exec_uloop {n : ℕ} {p q t y : R} (hpq : p ≠ q) (hpt : p ≠ t) (hpy : p ≠ y)
    (hqt : q ≠ t) (hqy : q ≠ y) (hty : t ≠ y) (hn : n + 8 ≤ B) :
    ∀ (l : List Bool) (v : ℕ) (s : Regs R), s q = l → s p = List.replicate v true →
      s t = [] → s y = [] → Bd B s → l.foldl dstep v ≤ B →
      Exec body Ret B n (.whl q true true (.ifh q .skip (.pop q ;; (cp p t y ;; mvo t p y))
          (.pop q ;; (cp p t y ;; mvo t p y) ;; .push p true))) s
        (update (update s q []) p (List.replicate (l.foldl dstep v) true)) := by
  intro l
  induction l with
  | nil =>
    intro v s hq hp _ _ hs _
    refine (Exec.whlF (by rw [hq]; rfl) ⟨by omega, hs⟩).cast ?_
    regs_eq
  | cons b l ih =>
    intro v s hq hp ht hy hs hb
    have hv : dstep v b ≤ B := le_trans (le_foldl l (dstep v b)) hb
    have h1 := exec_ustep (body := body) (Ret := Ret) (n := n + 1) hpq hpt hpy hqt hqy hty
      hq hp ht hy (by omega) hs hv
    have h2 := ih (dstep v b) (update (update s q l) p (List.replicate (dstep v b) true))
      (by rw [update_of_ne hpq.symm, update_self]) (by rw [update_self])
      (by rw [update_of_ne hpt.symm, update_of_ne hqt.symm, ht])
      (by rw [update_of_ne hpy.symm, update_of_ne hqy.symm, hy]) h1.fits_end.2 hb
    refine .whlT (by rw [hq]; cases b <;> rfl) h1 (h2.cast ?_)
    clear h1 h2 ih
    regs_eq

/-! ### Selecting a symbol -/

-- Popping `t2` once per unit of `p`.
private theorem exec_popLoop {n : ℕ} {p u : R} (hpu : p ≠ u) (hn : n + 3 ≤ B) :
    ∀ (k : ℕ) (s : Regs R), s p = List.replicate k true → Bd B s →
      Exec body Ret B n (.whl p true true (.pop p ;; .pop u)) s
        (update (update s p []) u ((s u).drop k))
  | 0, s, hp, hs => (Exec.whlF (by rw [hp]; rfl) ⟨by omega, hs⟩).cast (by regs_eq)
  | k + 1, s, hp, hs => by
    have h1 := exec_pop (body := body) (Ret := Ret) (n := n + 2) p (by omega) hs
    rw [hp, List.replicate_succ, List.tail_cons] at h1
    have h2 := exec_pop (body := body) (Ret := Ret) (n := n + 1) u (by omega) h1.fits_end.2
    rw [update_of_ne hpu.symm] at h2
    have ih := exec_popLoop hpu hn k
      (update (update s p (List.replicate k true)) u (s u).tail)
      (by rw [update_of_ne hpu, update_self]) h2.fits_end.2
    refine .whlT (by rw [hp]; rfl) (.seq h1 h2) (ih.cast ?_)
    rw [update_self, drop_tail_eq]
    clear h1 h2 ih
    regs_eq

-- The selection: with $1^{\mathit{pos}}$ in `p` and $x$ in `t2`, push `rdOut x pos` onto `a`.
private theorem exec_sel {n : ℕ} {s : Regs R} {x : List Bool} {pos : ℕ} {p t2 a : R}
    (hpt : p ≠ t2) (hpa : p ≠ a) (hta : t2 ≠ a) (hp : s p = List.replicate pos true)
    (ht : s t2 = x) (ha : s a = []) (hn : n + 6 ≤ B) (hs : Bd B s) (hB2 : 2 ≤ B) :
    Exec body Ret B n (.ifh p (.push a false ;; .push a false) .skip
      (.pop p ;; .whl p true true (.pop p ;; .pop t2) ;;
        .ifh t2 (.push a false ;; .push a false) (.push a false ;; .push a true)
          (.push a true ;; .push a true)))
      s (update (update (update s p []) t2 (x.drop (pos - 1))) a (rdOut x pos)) := by
  rcases pos with _ | k
  · have hr : rdOut x 0 = [false, false] := by simp [rdOut]
    refine exec_ifh_none (by rw [hp, List.replicate_zero, List.head?_nil])
      ((exec_push2 false false (by omega) hs ha hB2).cast ?_)
    regs_eq
  · have h1 := exec_pop (body := body) (Ret := Ret) (n := n + 1) p (by omega) hs
    rw [hp, List.replicate_succ, List.tail_cons] at h1
    have h2 := exec_popLoop (body := body) (Ret := Ret) (n := n + 1) hpt (by omega) k
      (update s p (List.replicate k true)) (by rw [update_self]) h1.fits_end.2
    rw [update_of_ne hpt.symm, ht, update_idem] at h2
    have hU : update (update s p []) t2 (x.drop k) a = [] := by
      rw [update_of_ne hta.symm, update_of_ne hpa.symm, ha]
    have hb : Bd B (update (update s p []) t2 (x.drop k)) := h2.fits_end.2
    refine exec_ifh_some (b := true) (by rw [hp, List.replicate_succ, List.head?_cons])
      (.seq h1 (.seq h2 (Exec.cast
        (s' := update (update (update s p []) t2 (x.drop k)) a (rdOut x (k + 1))) ?_
        (by rw [Nat.add_sub_cancel]))))
    rcases hk : x[k]? with _ | b
    · have hr : rdOut x (k + 1) = [false, false] := by simp [rdOut, hk]
      rw [hr]
      exact exec_ifh_none (by rw [update_self, List.head?_drop, hk])
        (exec_push2 false false (by omega) hb hU hB2)
    · have hr : rdOut x (k + 1) = [true, b] := by simp [rdOut, hk]
      rw [hr]
      cases b
      · exact exec_ifh_some (b := false) (by rw [update_self, List.head?_drop, hk])
          (exec_push2 false true (by omega) hb hU hB2)
      · exact exec_ifh_some (b := true) (by rw [update_self, List.head?_drop, hk])
          (exec_push2 true true (by omega) hb hU hB2)

/-! ### The routine -/

/-- **Effect of `readC`.** If the registers `inp adr a p t1 t2 y` are distinct, `inp` holds
$x$ reversed, `adr` holds `bin w pos` with $\mathit{pos} \le |x| + 1$ and
$\mathit{pos} < 2^w$, the registers `a p t1 t2 y` are empty, $n + 30 \le B$,
$2|x| + 2w + 10 \le B$ and every register of $s$ has length at most $B$, then `readC` runs from
$s$ to $s[a \mapsto \mathrm{rdOut}(x, \mathit{pos})]$ at depth $n$. -/
theorem exec_readC {n : ℕ} {s : Regs R} {x : List Bool} {w pos : ℕ} {inp adr a p t1 t2 y : R}
    (hd : [inp, adr, a, p, t1, t2, y].Nodup) (hinp : s inp = x.reverse)
    (hadr : s adr = bin w pos) (hpos : pos ≤ x.length + 1) (hw : pos < 2 ^ w)
    (ha : s a = []) (hp : s p = []) (ht1 : s t1 = []) (ht2 : s t2 = []) (hy : s y = [])
    (hn : n + 30 ≤ B) (hs : Bd B s) (hB : 2 * x.length + 2 * w + 10 ≤ B) :
    Exec body Ret B n (readC inp adr a p t1 t2 y) s (update s a (rdOut x pos)) := by
  have h14 : inp ≠ p := by rintro rfl; simp at hd
  have h15 : inp ≠ t1 := by rintro rfl; simp at hd
  have h17 : inp ≠ y := by rintro rfl; simp at hd
  have h26 : adr ≠ t2 := by rintro rfl; simp at hd
  have h27 : adr ≠ y := by rintro rfl; simp at hd
  have h34 : a ≠ p := by rintro rfl; simp at hd
  have h36 : a ≠ t2 := by rintro rfl; simp at hd
  have h45 : p ≠ t1 := by rintro rfl; simp at hd
  have h46 : p ≠ t2 := by rintro rfl; simp at hd
  have h47 : p ≠ y := by rintro rfl; simp at hd
  have h56 : t1 ≠ t2 := by rintro rfl; simp at hd
  have h57 : t1 ≠ y := by rintro rfl; simp at hd
  have h67 : t2 ≠ y := by rintro rfl; simp at hd
  clear hd
  have hfold : (bin w pos).reverse.foldl dstep 0 = pos := by
    rw [foldl_bin_reverse, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hw]
  have hbin : (bin w pos).length ≤ B := by rw [length_bin]; omega
  have hrev : (bin w pos).reverse.length ≤ B := by rw [List.length_reverse]; exact hbin
  unfold readC
  -- copy the address, reversed, into `t1`
  refine .seq (exec_cpT (u := update s t2 (bin w pos)) h26 h27 h67 hy (by omega) hs
    (by rw [hadr, ht2, List.append_nil]) (Bd.update hs t2 hbin)) ?_
  refine .seq (exec_mvT (u := update s t1 (bin w pos).reverse) h56.symm (by omega)
    (Bd.update hs t2 hbin) (by regs_eq) (Bd.update hs t1 hrev)) ?_
  -- convert it to unary in `p`
  have c3 := exec_uloop (body := body) (Ret := Ret) (n := n + 1) h45 h46 h47 h56 h57 h67
    (by omega) (bin w pos).reverse 0 (update s t1 (bin w pos).reverse) (by rw [update_self])
    (by rw [update_of_ne h45, hp, List.replicate_zero]) (by rw [update_of_ne h56.symm, ht2])
    (by rw [update_of_ne h57.symm, hy]) (Bd.update hs t1 hrev) (by rw [hfold]; omega)
  rw [hfold] at c3
  refine .seq (c3.cast (t := update s p (List.replicate pos true)) ?_) ?_
  · clear c3
    regs_eq
  clear c3
  -- copy the input, in order, into `t2`
  have hS3 : Bd B (update s p (List.replicate pos true)) :=
    Bd.update hs p (by rw [List.length_replicate]; omega)
  have hxr : x.reverse.length ≤ B := by rw [List.length_reverse]; omega
  refine .seq (exec_cpT (u := update (update s p (List.replicate pos true)) t1 x.reverse)
    h15 h17 h57 (by rw [update_of_ne h47.symm, hy]) (by omega) hS3 (by regs_eq)
    (Bd.update hS3 t1 hxr)) ?_
  have hS5 : Bd B (update (update s p (List.replicate pos true)) t2 x) :=
    Bd.update hS3 t2 (by omega)
  refine .seq (exec_mvT (u := update (update s p (List.replicate pos true)) t2 x) h56
    (by omega) (Bd.update hS3 t1 hxr) (by regs_eq) hS5) ?_
  -- select the symbol and clear the scratch register
  have c6 := exec_sel (body := body) (Ret := Ret) (n := n + 1) h46 h34.symm h36.symm
    (by rw [update_of_ne h46, update_self]) (by rw [update_self])
    (by rw [update_of_ne h36, update_of_ne h34, ha]) (by omega) hS5 (by omega)
  refine .seq c6 (exec_clrT t2 (by omega) c6.fits_end.2 ?_)
  clear c6
  regs_eq

end Cslib.Complexity.Savitch
