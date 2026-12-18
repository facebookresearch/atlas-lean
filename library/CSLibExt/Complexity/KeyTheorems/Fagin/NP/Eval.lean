/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.NP.Machine

/-!
# Runs of the formula evaluator

Correctness and step bounds for the code of `CSLibExt.Complexity.KeyTheorems.Fagin.NP.Machine`:
equation atoms (`eq_run`), table lookups (`look_run`), Horner steps (`hstep_run`,
`horner_run`), relation atoms (`rel_run`), quantifier loops (`ex_run`), and the whole formula
(`eval_run`). The whole formula's code restores every stack when started in the evaluator's
invariant (`eval_run`); each component run states the scratch stacks it needs empty and the stacks
it leaves changed, such as the position counter that a lookup empties.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.Complexity.KeyTheorems.Fagin

variable {D : ℕ} {L : Type}

theorem addU_nil' (i : ℕ) (S : Stk D) : addU ([] : List (Σ _ : K D, Bool)) i S = S := by
  funext k; simp [addU]

theorem addU_single_eq (k : K D) (x : Bool) (i : ℕ) (S : Stk D) :
    addU [⟨k, x⟩] i S = update S k (cnt x i ++ S k) := by
  funext k'
  by_cases h : k' = k
  · subst h; rw [addU_single_self, update_self]
  · rw [addU_single_ne _ _ _ h, update_of_ne h]

/-! ### Equation atoms -/

/-- **Running an equation atom.** From its entry, with the counters of $x_a$ and $x_b$ holding $a$
and $b$ in unary and the scratch stacks $T_A$, $T_B$ empty, the code of $x_a = x_b$ reaches $T$ if
$a = b$ and $F$ otherwise within $3 \min(a, b) + 4$ steps, restoring every stack. -/
theorem eq_run {M : L → Stmt D L} {ι : EqL → L} {Tl Fl : L} {sa sb : K D}
    (hM : ∀ l, M (ι l) = eqProg sa sb ι Tl Fl l) (ha : IsVar sa) (hb : IsVar sb)
    (a b : ℕ) (v : Bool) (S : Stk D) (hSa : S sa = cnt true a) (hSb : S sb = cnt true b)
    (hTA : S .TA = []) (hTB : S .TB = []) :
    ∃ v', RunLe M (3 * min a b + 4) ⟨some (ι .go), v, S⟩
      ⟨some (if a = b then Tl else Fl), v', S⟩ := by
  by_cases hs : sa = sb
  · subst hs
    have hab : a = b := cnt_injective true (hSa.symm.trans hSb)
    subst hab
    refine ⟨v, (Run.single ?_).le (by omega)⟩
    simp [hM, eqProg, TM2.stepAux]
  · obtain h := cmp_run (M := M) (self := ι .go) (r := fun o => ι (.rA o))
      (rB := fun o => ι (.rB o)) (out := fun o => if o = .eq then Tl else Fl) (ua := true)
      (ub := true) (uta := true) (utb := true)
      (by rw [hM]; simp [eqProg, hs]) (fun o => hM (.rA o)) (fun o => hM (.rB o)) hs ha.ne_TA
      ha.ne_TB hb.ne_TA hb.ne_TB (by simp) a b v S hSa hSb hTA hTB
    have hl : (if compare a b = .eq then Tl else Fl) = if a = b then Tl else Fl :=
      if_congr compare_eq_iff_eq rfl rfl
    rw [hl] at h
    refine ⟨_, h.le ?_⟩
    split_ifs <;> omega

/-! ### Table lookups -/

section Look

variable {M : L → Stmt D L} {ι : LkL → L} {Tl Fl : L} {Sx : K D}

theorem walk_run (hM : ∀ l, M (ι l) = lookProg Sx ι Tl Fl l) (hxP : Sx ≠ .P) (hxH : Sx ≠ .H) :
    ∀ (j : ℕ) (v : Bool) (S : Stk D), S .P = cnt true j →
      ∃ (v' : Bool) (S' : Stk D), Run M (j + 1) ⟨some (ι .walk), v, S⟩ ⟨some (ι .read), v', S'⟩ ∧
        S' .P = [] ∧ S' Sx = (S Sx).drop j ∧ S' .H = ((S Sx).take j).reverse ++ S .H ∧
        ∀ k, k ≠ .P → k ≠ Sx → k ≠ .H → S' k = S k
  | 0, v, S, hP => ⟨false, S, Run.single (by simp [hM, lookProg, TM2.stepAux, hP]), hP, by simp,
      by simp, fun _ _ _ _ => rfl⟩
  | j + 1, v, S, hP => by
      cases hs : S Sx with
      | nil =>
          set S₁ := update S .P (cnt true j) with hS₁
          have hstep : TM2.step M ⟨some (ι .walk), v, S⟩ = some ⟨some (ι .walk), false, S₁⟩ := by
            simp [TM2.step, hM, lookProg, TM2.stepAux, hP, hs, hS₁, update_of_ne hxP]
          obtain ⟨v', S', hr, h1, h2, h3, h4⟩ := walk_run hM hxP hxH j false S₁ (by simp [hS₁])
          refine ⟨v', S', Run.head hstep hr, h1, ?_, ?_, fun k hk1 hk2 hk3 => ?_⟩
          · rw [h2, hS₁, update_of_ne hxP, hs]; simp
          · rw [h3, hS₁, update_of_ne hxP, hs, update_of_ne (by simp)]; simp
          · rw [h4 k hk1 hk2 hk3, hS₁, update_of_ne hk1]
      | cons x xs =>
          set S₁ := update (update (update S .P (cnt true j)) Sx xs) .H (x :: S .H) with hS₁
          have hstep : TM2.step M ⟨some (ι .walk), v, S⟩ = some ⟨some (ι .walk), x, S₁⟩ := by
            simp [TM2.step, hM, lookProg, TM2.stepAux, hP, hs, hS₁, update_of_ne hxP,
              update_of_ne hxH.symm]
          obtain ⟨v', S', hr, h1, h2, h3, h4⟩ := walk_run hM hxP hxH j x S₁
            (by rw [hS₁, update_of_ne (by simp), update_of_ne hxP.symm, update_self])
          have e1 : S₁ Sx = xs := by rw [hS₁, update_of_ne hxH, update_self]
          have e2 : S₁ .H = x :: S .H := by rw [hS₁, update_self]
          refine ⟨v', S', Run.head hstep hr, h1, ?_, ?_, fun k hk1 hk2 hk3 => ?_⟩
          · rw [h2, e1]; simp
          · rw [h3, e1, e2]; simp
          · rw [h4 k hk1 hk2 hk3, hS₁, update_of_ne hk3, update_of_ne hk2, update_of_ne hk1]

/-- **Running a table lookup.** For a table stack $S_x$ other than $P$ and $H$, with the position
$j$ in unary on $P$ and $H$ empty, the lookup reaches $T$ if bit $j$ of the table is true (false
past its end) and $F$ otherwise within $2j + 4$ steps, leaving $P$ empty and every other stack, the
table included, as it was. -/
theorem look_run (hM : ∀ l, M (ι l) = lookProg Sx ι Tl Fl l) (hxP : Sx ≠ .P) (hxH : Sx ≠ .H)
    (j : ℕ) (v : Bool) (S : Stk D) (hP : S .P = cnt true j) (hH : S .H = []) :
    ∃ v', RunLe M (2 * j + 4) ⟨some (ι .walk), v, S⟩
      ⟨some (if (S Sx).getD j false then Tl else Fl), v', update S .P []⟩ := by
  obtain ⟨v₁, S₁, r₁, h1, h2, h3, h4⟩ := walk_run hM hxP hxH j v S hP
  set b := (S Sx).getD j false with hb
  have hb' : ((S₁ Sx).head?).getD false = b := by
    rw [h2, List.head?_drop, hb, List.getD_eq_getElem?_getD]
  have r₂ : Run M 1 ⟨some (ι .read), v₁, S₁⟩ ⟨some (ι (.back b)), b, S₁⟩ := by
    refine Run.single ?_
    rw [hM]
    simp only [lookProg, TM2.stepAux, hb']
    clear_value b
    cases b <;> rfl
  set p := ((S Sx).take j).reverse with hp
  obtain ⟨v₃, S₃, r₃, h31, h32, h33⟩ := moveB_run (M := M) (hM (.back b)) hxH.symm p p []
    b S₁ (by simp [h3, hH]) (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  have hS₃ : S₃ = update S .P [] := by
    funext k
    by_cases hkP : k = .P
    · subst hkP; rw [h33 _ (by simp) hxP.symm, h1, update_self]
    rw [update_of_ne hkP]
    by_cases hkx : k = Sx
    · subst hkx; rw [h32, h2, hp]; simp
    by_cases hkH : k = .H
    · subst hkH; rw [h31, hH]
    rw [h33 k hkH hkx, h4 k hkP hkx hkH]
  rw [hS₃] at r₃
  refine ⟨v₃, ((r₁.trans r₂).trans r₃).le ?_⟩
  have : p.length ≤ j := by simp [hp]
  omega

end Look

/-! ### Horner steps and relation atoms -/

theorem le_horner {m : ℕ} (hm : 0 < m) : ∀ (c : ℕ) (ds : List ℕ), c ≤ horner m c ds
  | _, [] => le_rfl
  | c, d :: ds => by
      rw [horner_cons]
      have := le_horner hm (c * m + d) ds
      nlinarith

/-- **Running one Horner step.** From $p$ on $P$, $m$ on $N$ and the digit $d$ on its counter, in
unary, with the scratch stacks $Q$, $A_D$, $T_T$ empty, one Horner step replaces $p$ on $P$ by
$p m + d$ and leaves every other stack as it was. -/
theorem hstep_run {M : L → Stmt D L} {here : HPh → L} {next : L} {d : K D}
    (hM : ∀ p, M (here p) = stepProg d here next p) (hd : IsVar d)
    (m p dv : ℕ) (v : Bool) (S : Stk D) (hN : S .N = cnt true m) (hP : S .P = cnt true p)
    (hdv : S d = cnt true dv) (hQ : S .Q = []) (hAD : S .AD = []) (hTT : S .TT = []) :
    Run M (p * (2 * m + 3) + p + 2 + (p + 1) + (2 * dv + 2) + (dv + (p * m + 0) + 1))
      ⟨some (here .head), v, S⟩ ⟨some next, false, update S .P (cnt true (p * m + dv))⟩ := by
  have r₁ := mul_run (M := M) (a := .P) (ad := .AD) (b := .N) (c := .Q) (t := .TT)
    (ua := true) (uad := true) (ub := true) (uc := true) (ut := true)
    (hM .head) (hM .body) (hM .l2) (hM .rest) (by simp) p m 0 v S hP hAD hN hQ hTT
  have r₂ := xfer_run (M := M) (hM .drain) (by simp) (by simp) true p false
    (update S .Q (cnt true (p * m + 0))) (by rw [update_of_ne (by simp), hP])
  rw [addU_nil'] at r₂
  have r₃ := copy_run (M := M) (hM .cp1) (hM .cp2) hd.ne_Q hd.ne_TT (by simp) dv (p * m + 0)
    false (update (update S .Q (cnt true (p * m + 0))) .P [])
    (by rw [update_of_ne hd.ne_P, update_of_ne hd.ne_Q, hdv])
    (by rw [update_of_ne (by simp), update_self])
    (by rw [update_of_ne (by simp), update_of_ne (by simp), hTT])
  have r₄ := xfer_run (M := M) (hM .mv) (single_nodupKeys _) (by simp) true (dv + (p * m + 0))
    false (update (update (update S .Q (cnt true (p * m + 0))) .P []) .Q
      (cnt true (dv + (p * m + 0)))) (by rw [update_self])
  have hfin : addU [⟨.P, true⟩] (dv + (p * m + 0)) (update (update (update (update S .Q
      (cnt true (p * m + 0))) .P []) .Q (cnt true (dv + (p * m + 0)))) .Q []) =
      update S .P (cnt true (p * m + dv)) := by
    rw [addU_single_eq]
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all [cnt, add_comm]
  rw [hfin] at r₄
  exact ((r₁.trans r₂).trans r₃).trans r₄

section Rel

variable {M : L → Stmt D L} {R : ℕ} {ι : RelL R → L} {Tl Fl : L} {Sx : K D} {c : ℕ}
  {ds : List (K D)}

/-- **Running the Horner steps of an atom.** For an atom with at most $R$ digit stacks (so that
every digit gets a step), digits below $m$ in unary on their counters, $m > 0$ on $N$ and the
scratch stacks $Q$, $A_D$, $T_T$ empty: from Horner step $j$ with the accumulator $a$ on $P$, the
remaining steps replace $a$ on $P$ by the Horner value in base $m$ of $a$ and the remaining
digits, within $V_b (3m + 5) + 3m + 6$ steps per digit when that value is at most $V_b$, and
leave every other stack as it was. -/
theorem horner_run (hM : ∀ l, M (ι l) = relProg R ι Tl Fl (some (Sx, c, ds)) l)
    (hds : ∀ d ∈ ds, IsVar d) (hR : ds.length ≤ R) (m : ℕ) (hm : 0 < m) (S : Stk D)
    (hN : S .N = cnt true m) (hQ : S .Q = []) (hAD : S .AD = []) (hTT : S .TT = [])
    (hdig : ∀ d ∈ ds, S d = cnt true (S d).length ∧ (S d).length < m) (Vb : ℕ) :
    ∀ i j, j + i = ds.length → ∀ (acc : ℕ) (v : Bool),
      horner m acc ((ds.map fun s => (S s).length).drop j) ≤ Vb →
      ∃ v', RunLe M (i * (Vb * (3 * m + 5) + 3 * m + 6))
        ⟨some (ι (stepEntry R ds.length j)), v, update S .P (cnt true acc)⟩
        ⟨some (ι (.look .walk)), v', update S .P
          (cnt true (horner m acc ((ds.map fun s => (S s).length).drop j)))⟩ := by
  intro i
  induction i with
  | zero =>
      intro j hj acc v _
      refine ⟨v, ?_⟩
      have hd : (ds.map fun s => (S s).length).drop j = [] := by simp; omega
      rw [hd, horner_nil, stepEntry, dite_eq_right (by omega)]
      exact RunLe.refl _ _
  | succ i ih =>
      intro j hj acc v hb
      have hjn : j < ds.length := by omega
      have hjR : j < R := by omega
      have hstepE : stepEntry R ds.length j = .step ⟨j, hjR⟩ .head := by
        rw [stepEntry, dite_eq_left ⟨hjn, hjR⟩]
      set d := ds.getD j .Z with hdd
      have hdmem : d ∈ ds := by rw [hdd, List.getD_eq_getElem _ _ hjn]; exact List.getElem_mem _
      have hdrop : (ds.map fun s => (S s).length).drop j =
          (S d).length :: (ds.map fun s => (S s).length).drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hjn), List.getElem_map, hdd,
          List.getD_eq_getElem _ _ hjn]
      rw [hdrop, horner_cons] at hb ⊢
      have r₁ := hstep_run (M := M) (here := fun p => ι (.step ⟨j, hjR⟩ p))
        (next := ι (stepEntry R ds.length (j + 1))) (d := d) (fun p => hM _) (hds d hdmem)
        m acc (S d).length v (update S .P (cnt true acc)) (by rw [update_of_ne (by simp), hN])
        (by rw [update_self]) (by rw [update_of_ne (hds d hdmem).ne_P]; exact (hdig d hdmem).1)
        (by rw [update_of_ne (by simp), hQ]) (by rw [update_of_ne (by simp), hAD])
        (by rw [update_of_ne (by simp), hTT])
      rw [update_idem] at r₁
      obtain ⟨v', r₂⟩ := ih (j + 1) (by omega) (acc * m + (S d).length) false hb
      refine ⟨v', ?_⟩
      rw [hstepE]
      refine ((r₁.le le_rfl).trans r₂).mono ?_
      have h1 : acc ≤ Vb := by
        have := le_horner hm (acc * m + (S d).length)
          ((ds.map fun s => (S s).length).drop (j + 1))
        nlinarith
      have h2 := (hdig d hdmem).2
      have h3 : acc * (2 * m + 3) + acc + 2 + (acc + 1) + (2 * (S d).length + 2) +
          ((S d).length + (acc * m + 0) + 1) ≤ Vb * (3 * m + 5) + 3 * m + 6 := by nlinarith
      have h4 : (i + 1) * (Vb * (3 * m + 5) + 3 * m + 6) =
          i * (Vb * (3 * m + 5) + 3 * m + 6) + (Vb * (3 * m + 5) + 3 * m + 6) := by ring
      omega

/-- **Running a relation atom.** For atom data $(S_x, c, ds)$ with a table stack $S_x$ other than
$P$ and $H$ and at most $R$ digit stacks, digits below $m$ in unary on their counters, $m > 0$ on
$N$ and the scratch stacks $P$, $Q$, $A_D$, $T_T$, $H$ empty: from its entry, the code of the atom
reaches $T$ if the bit of $S_x$ at the Horner value in base $m$ of $c$ and the digits is true and
$F$ otherwise, restoring every stack. -/
theorem rel_run (hM : ∀ l, M (ι l) = relProg R ι Tl Fl (some (Sx, c, ds)) l)
    (hds : ∀ d ∈ ds, IsVar d) (hR : ds.length ≤ R) (hxP : Sx ≠ .P) (hxH : Sx ≠ .H)
    (m : ℕ) (hm : 0 < m) (S : Stk D) (hN : S .N = cnt true m) (hP : S .P = [])
    (hQ : S .Q = []) (hAD : S .AD = []) (hTT : S .TT = []) (hH : S .H = [])
    (hdig : ∀ d ∈ ds, S d = cnt true (S d).length ∧ (S d).length < m) (Vb : ℕ)
    (hVb : horner m c (ds.map fun s => (S s).length) ≤ Vb) (v : Bool) :
    ∃ v', RunLe M (1 + ds.length * (Vb * (3 * m + 5) + 3 * m + 6) + (2 * Vb + 4))
      ⟨some (ι .init), v, S⟩
      ⟨some (if (S Sx).getD (horner m c (ds.map fun s => (S s).length)) false then Tl else Fl),
        v', S⟩ := by
  have r₁ := emit_run (M := M) (hM .init) v S
  rw [hP, List.append_nil, List.reverse_replicate] at r₁
  obtain ⟨v₂, r₂⟩ := horner_run hM hds hR m hm S hN hQ hAD hTT hdig Vb ds.length 0
    (by simp) c v (by simpa using hVb)
  simp only [List.drop_zero] at r₂
  set pos := horner m c (ds.map fun s => (S s).length)
  obtain ⟨v₃, r₃⟩ := look_run (M := M) (ι := fun l => ι (.look l)) (Tl := Tl) (Fl := Fl)
    (fun l => hM _) hxP hxH pos v₂ (update S .P (cnt true pos)) (by rw [update_self])
    (by rw [update_of_ne (by simp), hH])
  rw [update_idem, update_of_ne hxP, show update S .P [] = S by rw [← hP, update_eq_self]] at r₃
  refine ⟨v₃, (((r₁.le le_rfl).trans r₂).trans r₃).mono ?_⟩
  omega

end Rel

/-! ### Quantifier loops -/

/-- **Running a quantifier loop.** For a level $\ell < D$, with $m$ on $N$, the scratch stacks
$T_A$, $T_B$ empty and the counter of level $\ell$ initially empty: if the body, started with that
counter at $a < m$, reaches $d_T$ when $P(a)$ holds and $\mathit{inc}$ otherwise within $B$
steps, restoring the stacks, then the loop reaches $T$ if $P(a)$ holds for some $a < m$ and $F$
otherwise within $(m + 1)(B + 4m + 5)$ steps, restoring every stack. -/
theorem ex_run {M : L → Stmt D L} {ℓ : ℕ} {ι : ExL → L} {body Tl Fl : L} (hℓ : ℓ < D)
    (hM : ∀ l, M (ι l) = exProg D ℓ ι body Tl Fl l) (m B : ℕ) (Pr : ℕ → Prop) [DecidablePred Pr]
    (S : Stk D) (hN : S .N = cnt true m) (hTA : S .TA = []) (hTB : S .TB = [])
    (hV : S (.V ⟨ℓ, hℓ⟩) = [])
    (hbody : ∀ a < m, ∀ v, ∃ v', RunLe M B ⟨some body, v, update S (.V ⟨ℓ, hℓ⟩) (cnt true a)⟩
      ⟨some (if Pr a then ι .dT else ι .inc), v', update S (.V ⟨ℓ, hℓ⟩) (cnt true a)⟩)
    (v : Bool) :
    ∃ v', RunLe M ((m + 1) * (B + 4 * m + 5)) ⟨some (ι .chk), v, S⟩
      ⟨some (if ∃ a < m, Pr a then Tl else Fl), v', S⟩ := by
  classical
  set Vl : K D := .V ⟨ℓ, hℓ⟩ with hVl
  have hM' : ∀ l, M (ι l) = (match l with
      | .chk => cmpStep Vl .N .TA .TB true true (ι .chk) (ι (.rA .lt)) (ι (.rA .eq))
          (ι (.rA .gt))
      | .rA o => xfer .TA [⟨Vl, true⟩] (ι (.rA o)) (ι (.rB o))
      | .rB o => xfer .TB [⟨.N, true⟩] (ι (.rB o)) (if o = .lt then body else ι .dF)
      | .inc => incr Vl true (ι .chk)
      | .dT => xfer Vl [] (ι .dT) Tl
      | .dF => xfer Vl [] (ι .dF) Fl : Stmt D L) := by
    intro l; rw [hM, exProg, dite_eq_left hℓ]; cases l <;> rfl
  have hVN : Vl ≠ .N := by simp [hVl]
  have hdrain : ∀ a (lab : ExL) (out : L) (v : Bool), M (ι lab) = xfer Vl [] (ι lab) out →
      Run M (a + 1) ⟨some (ι lab), v, update S Vl (cnt true a)⟩ ⟨some out, false, S⟩ := by
    intro a lab out v h
    have r := xfer_run (M := M) h (by simp) (by simp) true a v (update S Vl (cnt true a))
      (update_self _ _ _)
    rwa [addU_nil', update_idem, ← hV, update_eq_self] at r
  have key : ∀ j a, a + j = m → ∀ v, ∃ v', RunLe M ((j + 1) * (B + 4 * m + 5))
      ⟨some (ι .chk), v, update S Vl (cnt true a)⟩
      ⟨some (if ∃ b, a ≤ b ∧ b < m ∧ Pr b then Tl else Fl), v', S⟩ := by
    intro j
    induction j with
    | zero =>
        intro a ha v
        have hc := cmp_run (M := M) (self := ι .chk) (r := fun o => ι (.rA o))
          (rB := fun o => ι (.rB o)) (out := fun o => if o = .lt then body else ι .dF)
          (ua := true) (ub := true) (uta := true) (utb := true)
          (hM' .chk) (fun o => hM' (.rA o)) (fun o => hM' (.rB o)) hVN (by simp [hVl])
          (by simp [hVl]) (by simp) (by simp) (by simp) a m v (update S Vl (cnt true a))
          (update_self _ _ _) (by rw [update_of_ne hVN.symm, hN])
          (by rw [update_of_ne (by simp [hVl]), hTA]) (by rw [update_of_ne (by simp [hVl]), hTB])
        have ham : a = m := by omega
        subst ham
        rw [(compare_eq_iff_eq).2 rfl] at hc
        have hd := hdrain a .dF Fl (Flag.tag false) (hM' .dF)
        have hno : ¬ ∃ b, a ≤ b ∧ b < a ∧ Pr b := fun ⟨b, h1, h2, _⟩ => by omega
        rw [ite_eq_right hno]
        refine ⟨false, (hc.trans (by simpa using hd)).le ?_⟩
        simp; omega
    | succ j ih =>
        intro a ha v
        have hlt : a < m := by omega
        have hc := cmp_run (M := M) (self := ι .chk) (r := fun o => ι (.rA o))
          (rB := fun o => ι (.rB o)) (out := fun o => if o = .lt then body else ι .dF)
          (ua := true) (ub := true) (uta := true) (utb := true)
          (hM' .chk) (fun o => hM' (.rA o)) (fun o => hM' (.rB o)) hVN (by simp [hVl])
          (by simp [hVl]) (by simp) (by simp) (by simp) a m v (update S Vl (cnt true a))
          (update_self _ _ _) (by rw [update_of_ne hVN.symm, hN])
          (by rw [update_of_ne (by simp [hVl]), hTA]) (by rw [update_of_ne (by simp [hVl]), hTB])
        rw [(compare_lt_iff_lt).2 hlt] at hc
        simp only [ite_true] at hc
        obtain ⟨v₁, hb⟩ := hbody a hlt (Flag.tag false)
        have hmin : min a m = a := min_eq_left hlt.le
        rw [hmin] at hc
        by_cases hp : Pr a
        · rw [ite_eq_left hp] at hb
          have hd := hdrain a .dT Tl v₁ (hM' .dT)
          have hyes : ∃ b, a ≤ b ∧ b < m ∧ Pr b := ⟨a, le_rfl, hlt, hp⟩
          rw [ite_eq_left hyes]
          refine ⟨false, (((hc.le le_rfl).trans hb).trans (hd.le le_rfl)).mono ?_⟩
          · have h4 : (j + 1 + 1) * (B + 4 * m + 5) = (j + 1) * (B + 4 * m + 5) +
                (B + 4 * m + 5) := by ring
            have h5 : 0 ≤ (j + 1) * (B + 4 * m + 5) := Nat.zero_le _
            split_ifs <;> omega
        · rw [ite_eq_right hp] at hb
          have hi := incr_run_cnt (M := M) (hM' .inc) v₁ (update_self Vl (cnt true a) S)
          rw [update_idem] at hi
          obtain ⟨v₂, hr⟩ := ih (a + 1) (by omega) v₁
          have hcond : (∃ b, a + 1 ≤ b ∧ b < m ∧ Pr b) ↔ ∃ b, a ≤ b ∧ b < m ∧ Pr b := by
            constructor
            · rintro ⟨b, h1, h2, h3⟩; exact ⟨b, by omega, h2, h3⟩
            · rintro ⟨b, h1, h2, h3⟩
              refine ⟨b, ?_, h2, h3⟩
              rcases Nat.lt_or_eq_of_le h1 with h | h
              · omega
              · subst h; exact absurd h3 hp
          rw [if_congr hcond rfl rfl] at hr
          refine ⟨v₂, ((((hc.le le_rfl).trans hb).trans (hi.le le_rfl)).trans hr).mono ?_⟩
          have h4 : (j + 1 + 1) * (B + 4 * m + 5) = (j + 1) * (B + 4 * m + 5) +
              (B + 4 * m + 5) := by ring
          split_ifs <;> omega
  obtain ⟨v', h⟩ := key m 0 (by omega) v
  rw [cnt_zero, ← hV, update_eq_self] at h
  have hcond : (∃ b, 0 ≤ b ∧ b < m ∧ Pr b) ↔ ∃ a < m, Pr a :=
    ⟨fun ⟨b, _, h2, h3⟩ => ⟨b, h2, h3⟩, fun ⟨b, h2, h3⟩ => ⟨b, Nat.zero_le _, h2, h3⟩⟩
  rw [if_congr hcond rfl rfl] at h
  exact ⟨v', h⟩

/-! ### The whole formula -/

open Polynomial in
/-- **Bound on table positions.** $(k (A + 1) + A + 1) (X + 1)^{A + 2}$, which bounds, at $m$
vertices, every position that a relation atom of arity at most $A$ reads. -/
noncomputable def vbP (A k : ℕ) : Polynomial ℕ := C (k * (A + 1) + A + 1) * (X + 1) ^ (A + 2)

open Polynomial in
-- Step bound of a relation atom.
noncomputable def atomP (A k : ℕ) : Polynomial ℕ :=
  1 + C (A + 2) * (vbP A k * (C 3 * X + C 5) + C 3 * X + C 6) + (C 2 * vbP A k + C 4)

open Polynomial in
/-- **Step bound of the code of a formula.** A polynomial in the number $m$ of vertices
bounding the steps from the entry label of the code of $\psi$ to its exit. -/
noncomputable def bndP (A k : ℕ) : FaginFO → Polynomial ℕ
  | .eq _ _ => C 3 * X + C 4
  | .rel _ _ => atomP A k
  | .not φ => bndP A k φ
  | .and φ ψ => bndP A k φ + bndP A k ψ
  | .or φ ψ => bndP A k φ + bndP A k ψ
  | .exists φ => (X + 1) * (bndP A k φ + C 4 * X + C 5)

theorem vbP_eval (A k m : ℕ) : (vbP A k).eval m = (k * (A + 1) + A + 1) * (m + 1) ^ (A + 2) := by
  simp [vbP]

theorem atomP_eval (A k m : ℕ) : (atomP A k).eval m = 1 + (A + 2) * ((vbP A k).eval m *
    (3 * m + 5) + 3 * m + 6) + (2 * (vbP A k).eval m + 4) := by
  simp [atomP]

/-- **Invariant of the evaluator.** The stacks hold $m$ in unary on $N$, the edge table $t$ on
$T$, the relation table $w$ on $W$, and nothing on $Z$ and the evaluator's scratch stacks. -/
structure Inv (m : ℕ) (t w : List Bool) (S : Stk D) : Prop where
  hN : S .N = cnt true m
  hT : S .T = t
  hW : S .W = w
  hZ : S .Z = []
  hTA : S .TA = []
  hTB : S .TB = []
  hP : S .P = []
  hQ : S .Q = []
  hAD : S .AD = []
  hTT : S .TT = []
  hH : S .H = []

theorem Inv.update_V {m : ℕ} {t w : List Bool} {S : Stk D} (h : Inv m t w S) (i : Fin D)
    (l : List Bool) : Inv m t w (update S (.V i) l) where
  hN := by rw [update_of_ne (by simp)]; exact h.hN
  hT := by rw [update_of_ne (by simp)]; exact h.hT
  hW := by rw [update_of_ne (by simp)]; exact h.hW
  hZ := by rw [update_of_ne (by simp)]; exact h.hZ
  hTA := by rw [update_of_ne (by simp)]; exact h.hTA
  hTB := by rw [update_of_ne (by simp)]; exact h.hTB
  hP := by rw [update_of_ne (by simp)]; exact h.hP
  hQ := by rw [update_of_ne (by simp)]; exact h.hQ
  hAD := by rw [update_of_ne (by simp)]; exact h.hAD
  hTT := by rw [update_of_ne (by simp)]; exact h.hTT
  hH := by rw [update_of_ne (by simp)]; exact h.hH

theorem vs_succ_zero {ℓ : ℕ} (h : ℓ < D) : vs D (ℓ + 1) 0 = .V ⟨ℓ, h⟩ := by
  unfold vs; rw [dite_eq_left ⟨by omega, by omega⟩]; simp

theorem vs_succ_succ {ℓ : ℕ} (h : ℓ < D) (j : ℕ) : vs D (ℓ + 1) (j + 1) = vs D ℓ j := by
  unfold vs
  by_cases hj : j < ℓ
  · rw [dite_eq_left ⟨by omega, by omega⟩, dite_eq_left ⟨hj, by omega⟩]
    congr 2
    omega
  · rw [dite_eq_right (by omega), dite_eq_right (by omega)]

theorem vs_ne_V {ℓ : ℕ} (j : ℕ) (i : Fin D) (hi : ℓ ≤ i.val) : vs D ℓ j ≠ .V i := by
  unfold vs; split
  · intro h; injection h with h; rw [Fin.ext_iff] at h; simp at h; omega
  · simp

theorem faginBase_zero_of_length (G : FaginGraph) (e : ℕ → List (Fin G.1) → Prop)
    (l : List (Fin G.1)) (hl : l.length ≠ 2) : ¬ faginBase G e 0 l := by
  unfold faginBase
  rw [ite_eq_left rfl]
  match l, hl with
  | [], _ => exact id
  | [_], _ => exact id
  | [_, _], hl => exact absurd rfl hl
  | _ :: _ :: _ :: _, _ => exact id

open Classical in
/-- **Running the code of a formula.** Let $(m, t)$ be a graph with $m > 0$, $w$ a relation table,
$\psi$ a formula such that $\ell$ plus the quantifier depth of $\psi$ is at most $D$ and every
relation atom of arity at most $A$, and let the stacks satisfy the evaluator's invariant, hold
$\rho(j)$ in unary on the counter $V_{\ell - 1 - j}$ for each $j < \ell$ (variables $j \ge \ell$
read the empty stack $Z$, so $\rho(j) = 0$ for them), and have the counters $V_i$ with $i \ge \ell$
empty. Then the code of $\psi$ at depth $\ell$ reaches its true exit if $\psi$ holds in $(m, t)$
under $\rho$ with the relations read from $w$, and its false exit otherwise, within the step bound
of $\psi$ evaluated at $m$ steps, leaving every stack as it was. -/
theorem eval_run (A k m : ℕ) (hm : 0 < m) (t w : List Bool) :
    ∀ (ψ : FaginFO) (ℓ : ℕ) {L : Type} (M : L → Stmt D L) (ι : FL (A + 2) ψ → L) (Tl Fl : L),
    (∀ l, M (ι l) = cprog D A k ψ ℓ ι Tl Fl l) → ℓ + qdepth ψ ≤ D → maxArity ψ ≤ A →
    ∀ (ρ : ℕ → Fin m) (S : Stk D) (v : Bool), Inv m t w S →
      (∀ j, S (vs D ℓ j) = cnt true (ρ j).val) → (∀ i : Fin D, ℓ ≤ i.val → S (.V i) = []) →
      ∃ v', RunLe M ((bndP A k ψ).eval m) ⟨some (ι (entry _ ψ)), v, S⟩
        ⟨some (if faginEval ((m, t) : FaginGraph) ρ (faginBase (m, t) (tableRel (m, t) A k w)) ψ
          then Tl else Fl), v', S⟩ := by
  intro ψ
  induction ψ with
  | eq a b =>
      intro ℓ L M ι Tl Fl hM _ _ ρ S v hI hρ _
      obtain ⟨v', h⟩ := eq_run (M := M) hM (vs_isVar D ℓ a) (vs_isVar D ℓ b) (ρ a).val (ρ b).val v
        S (hρ a) (hρ b) hI.hTA hI.hTB
      have hb : 3 * min (ρ a).val (ρ b).val + 4 ≤ (bndP A k (.eq a b)).eval m := by
        have := (ρ a).isLt
        simp only [bndP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        omega
      refine ⟨v', ?_⟩
      by_cases hab : (ρ a).val = (ρ b).val
      · rw [ite_eq_left hab] at h
        rw [ite_eq_left (show faginEval ((m, t) : FaginGraph) ρ _ (.eq a b) from Fin.ext hab)]
        exact h.mono hb
      · rw [ite_eq_right hab] at h
        rw [ite_eq_right (show ¬ faginEval ((m, t) : FaginGraph) ρ _ (.eq a b) from
          fun h' => hab (congrArg Fin.val h'))]
        exact h.mono hb
  | rel i args =>
      intro ℓ L M ι Tl Fl hM _ hA ρ S v hI hρ _
      simp only [maxArity] at hA
      set Sem := faginBase ((m, t) : FaginGraph) (tableRel (m, t) A k w) with hSem
      have hev : faginEval ((m, t) : FaginGraph) ρ Sem (.rel i args) ↔ Sem i (args.map ρ) :=
        Iff.rfl
      have hVbe := vbP_eval A k m
      set Vb := (vbP A k).eval m with hVbd
      have hbound : ∀ n, n ≤ A + 2 → 1 + n * (Vb * (3 * m + 5) + 3 * m + 6) + (2 * Vb + 4) ≤
          (bndP A k (.rel i args)).eval m := by
        intro n hn
        simp only [bndP, atomP_eval, ← hVbd]
        have := Nat.mul_le_mul_right (Vb * (3 * m + 5) + 3 * m + 6) hn
        omega
      cases hdat : atomData D A k ℓ i args with
      | none =>
          have hfalse : ¬ Sem i (args.map ρ) := by
            unfold atomData at hdat
            by_cases hi : i = 0
            · subst hi
              rw [ite_eq_left rfl] at hdat
              have hl : args.length ≠ 2 := fun h => by simp [h] at hdat
              exact faginBase_zero_of_length _ _ _ (by simpa using hl)
            · rw [ite_eq_right hi] at hdat
              have hk : ¬ i - 1 < k := fun h => by simp [h, hA] at hdat
              rw [hSem]; unfold faginBase; rw [ite_eq_right hi]; exact fun h => hk h.1
          rw [ite_eq_right (fun h => hfalse (hev.1 h))]
          have h1 := hM RelL.init
          change M (ι .init) = relProg (A + 2) ι Tl Fl (atomData D A k ℓ i args) .init at h1
          rw [hdat] at h1
          refine ⟨v, (Run.single (by
            change TM2.stepAux (M (ι RelL.init)) v S = _
            rw [h1]; rfl)).le ?_⟩
          have := hbound 0 (by omega)
          omega
      | some data =>
          obtain ⟨Sx, c, ds⟩ := data
          have hM' : ∀ l, M (ι l) = relProg (A + 2) ι Tl Fl (some (Sx, c, ds)) l :=
            fun l => by rw [← hdat]; exact hM l
          have hvar : ∀ a, (S (vs D ℓ a)).length = (ρ a).val := fun a => by rw [hρ a, cnt_length]
          have hmap : (args.map (vs D ℓ)).map (fun s => (S s).length) =
              args.map (fun a => (ρ a).val) := by
            simp only [List.map_map]
            exact List.map_congr_left fun a _ => hvar a
          have hdigv : ∀ d ∈ args.map (vs D ℓ), S d = cnt true (S d).length ∧ (S d).length < m := by
            intro d hd
            obtain ⟨a, -, rfl⟩ := List.mem_map.1 hd
            exact ⟨by rw [hvar a, hρ a], by rw [hvar a]; exact (ρ a).isLt⟩
          unfold atomData at hdat
          split_ifs at hdat with h0 h2 h1
          · simp only [Option.some.injEq, Prod.mk.injEq] at hdat
            obtain ⟨rfl, rfl, rfl⟩ := hdat
            subst h0
            obtain ⟨a, b, rfl⟩ : ∃ a b, args = [a, b] := by
              match args, h2 with
              | [a, b], _ => exact ⟨a, b, rfl⟩
            have hdl : ([a, b].map (vs D ℓ)).map (fun s => (S s).length) =
                [(ρ a).val, (ρ b).val] := hmap
            have hhor : horner m 0 [(ρ a).val, (ρ b).val] < Vb := by
              have h := horner_lt (m := m) (c := 0) (ds := [(ρ a).val, (ρ b).val])
                (by simp [(ρ a).isLt, (ρ b).isLt])
              have h' : m ^ 2 ≤ (m + 1) ^ (A + 2) :=
                (Nat.pow_le_pow_left (by omega) 2).trans
                  (Nat.pow_le_pow_right (by omega) (by omega))
              have e : (0 + 1) * m ^ [(ρ a).val, (ρ b).val].length = m ^ 2 := by simp
              rw [e] at h
              rw [hVbe]
              calc horner m 0 [(ρ a).val, (ρ b).val] < m ^ 2 := h
                _ ≤ (m + 1) ^ (A + 2) := h'
                _ ≤ (k * (A + 1) + A + 1) * (m + 1) ^ (A + 2) :=
                  Nat.le_mul_of_pos_left _ (by omega)
            obtain ⟨v', h⟩ := rel_run hM' (fun d hd => by
                obtain ⟨a, -, rfl⟩ := List.mem_map.1 hd; exact vs_isVar D ℓ a)
              (by simp) (by simp) (by simp) m hm S hI.hN hI.hP hI.hQ hI.hAD hI.hTT hI.hH hdigv Vb
              (by rw [hdl]; exact hhor.le) v
            rw [hdl, hI.hT] at h
            have key : faginEval ((m, t) : FaginGraph) ρ Sem (.rel 0 [a, b]) ↔
                t.getD (horner m 0 [(ρ a).val, (ρ b).val]) false = true := by
              rw [hev, hSem]
              simp [faginBase, faginEdge, horner]
            refine ⟨v', ?_⟩
            rw [if_congr key rfl rfl]
            exact h.mono (hbound 2 (by omega))
          · simp only [Option.some.injEq, Prod.mk.injEq] at hdat
            obtain ⟨rfl, rfl, rfl⟩ := hdat
            have hdl : (List.replicate (A - args.length) K.Z ++ args.map (vs D ℓ)).map
                (fun s => (S s).length) =
                List.replicate (A - args.length) 0 ++ args.map (fun a => (ρ a).val) := by
              rw [List.map_append, hmap, List.map_replicate, hI.hZ, List.length_nil]
            have hpos : horner m (tableCode A (i - 1) args.length)
                (List.replicate (A - args.length) 0 ++ args.map (fun a => (ρ a).val)) =
                tablePos m A (i - 1) ((args.map ρ).map Fin.val) := by
              simp [tablePos, List.map_map, Function.comp_def]
            have hhor : tablePos m A (i - 1) ((args.map ρ).map Fin.val) < Vb := by
              have hds : ∀ d ∈ List.replicate (A - args.length) 0 ++ args.map (fun a => (ρ a).val),
                  d < m := by
                intro d hd
                rcases List.mem_append.1 hd with h | h
                · rw [(List.mem_replicate.1 h).2]; exact hm
                · obtain ⟨a, -, rfl⟩ := List.mem_map.1 h; exact (ρ a).isLt
              have h := horner_lt (m := m) (c := tableCode A (i - 1) args.length) hds
              rw [hpos] at h
              have hlen : (List.replicate (A - args.length) 0 ++
                  args.map (fun a => (ρ a).val)).length = A := by simp; omega
              rw [hlen] at h
              have h' : m ^ A ≤ (m + 1) ^ (A + 2) :=
                (Nat.pow_le_pow_left (by omega) A).trans
                  (Nat.pow_le_pow_right (by omega) (by omega))
              have hc : tableCode A (i - 1) args.length + 1 ≤ k * (A + 1) + A + 1 := by
                unfold tableCode
                have : (i - 1) * (A + 1) ≤ k * (A + 1) := Nat.mul_le_mul_right _ h1.1.le
                omega
              rw [hVbe]
              calc tablePos m A (i - 1) ((args.map ρ).map Fin.val)
                  < (tableCode A (i - 1) args.length + 1) * m ^ A := h
                _ ≤ (k * (A + 1) + A + 1) * (m + 1) ^ (A + 2) := Nat.mul_le_mul hc h'
            obtain ⟨v', h⟩ := rel_run hM' (fun d hd => by
                rcases List.mem_append.1 hd with h | h
                · rw [(List.mem_replicate.1 h).2]; exact Or.inl rfl
                · obtain ⟨a, -, rfl⟩ := List.mem_map.1 h; exact vs_isVar D ℓ a)
              (by simp; omega) (by simp) (by simp) m hm S hI.hN hI.hP hI.hQ hI.hAD hI.hTT hI.hH
              (fun d hd => by
                rcases List.mem_append.1 hd with h | h
                · rw [(List.mem_replicate.1 h).2, hI.hZ]; exact ⟨rfl, hm⟩
                · exact hdigv d h) Vb
              (by rw [hdl, hpos]; exact hhor.le) v
            rw [hdl, hpos, hI.hW] at h
            have key : faginEval ((m, t) : FaginGraph) ρ Sem (.rel i args) ↔
                w.getD (tablePos m A (i - 1) ((args.map ρ).map Fin.val)) false = true := by
              rw [hev, hSem]
              unfold faginBase
              rw [ite_eq_right h0]
              exact and_iff_right h1.1
            refine ⟨v', ?_⟩
            rw [if_congr key rfl rfl]
            exact h.mono (hbound _ (by simp; omega))
  | not φ ih =>
      intro ℓ L M ι Tl Fl hM hd hA ρ S v hI hρ hup
      obtain ⟨v', h⟩ := ih ℓ M ι Fl Tl hM hd hA ρ S v hI hρ hup
      refine ⟨v', ?_⟩
      by_cases hφ : faginEval ((m, t) : FaginGraph) ρ (faginBase (m, t) (tableRel (m, t) A k w)) φ
      · rw [ite_eq_left hφ] at h
        rw [ite_eq_right (show ¬ faginEval ((m, t) : FaginGraph) ρ _ (.not φ) from
          fun h' => h' hφ)]
        exact h
      · rw [ite_eq_right hφ] at h
        rw [ite_eq_left (show faginEval ((m, t) : FaginGraph) ρ _ (.not φ) from hφ)]
        exact h
  | and φ ψ ihφ ihψ =>
      intro ℓ L M ι Tl Fl hM hd hA ρ S v hI hρ hup
      simp only [qdepth, maxArity, max_le_iff] at hd hA
      obtain ⟨v₁, h₁⟩ := ihφ ℓ M (ι ∘ Sum.inl) (ι (.inr (entry _ ψ))) Fl (fun l => hM (.inl l))
        (by omega) hA.1 ρ S v hI hρ hup
      by_cases hφ : faginEval ((m, t) : FaginGraph) ρ (faginBase (m, t) (tableRel (m, t) A k w)) φ
      · rw [ite_eq_left hφ] at h₁
        obtain ⟨v₂, h₂⟩ := ihψ ℓ M (ι ∘ Sum.inr) Tl Fl (fun l => hM (.inr l))
          (by omega) hA.2 ρ S v₁ hI hρ hup
        refine ⟨v₂, ?_⟩
        by_cases hψ : faginEval ((m, t) : FaginGraph) ρ (faginBase (m, t) (tableRel (m, t) A k w)) ψ
        · rw [ite_eq_left hψ] at h₂
          rw [ite_eq_left (show faginEval ((m, t) : FaginGraph) ρ _ (.and φ ψ) from ⟨hφ, hψ⟩)]
          exact (h₁.trans h₂).mono (by simp [bndP])
        · rw [ite_eq_right hψ] at h₂
          rw [ite_eq_right (show ¬ faginEval ((m, t) : FaginGraph) ρ _ (.and φ ψ) from
            fun h' => hψ h'.2)]
          exact (h₁.trans h₂).mono (by simp [bndP])
      · rw [ite_eq_right hφ] at h₁
        refine ⟨v₁, ?_⟩
        rw [ite_eq_right (show ¬ faginEval ((m, t) : FaginGraph) ρ _ (.and φ ψ) from
          fun h' => hφ h'.1)]
        exact h₁.mono (by simp [bndP])
  | or φ ψ ihφ ihψ =>
      intro ℓ L M ι Tl Fl hM hd hA ρ S v hI hρ hup
      simp only [qdepth, maxArity, max_le_iff] at hd hA
      obtain ⟨v₁, h₁⟩ := ihφ ℓ M (ι ∘ Sum.inl) Tl (ι (.inr (entry _ ψ))) (fun l => hM (.inl l))
        (by omega) hA.1 ρ S v hI hρ hup
      by_cases hφ : faginEval ((m, t) : FaginGraph) ρ (faginBase (m, t) (tableRel (m, t) A k w)) φ
      · rw [ite_eq_left hφ] at h₁
        refine ⟨v₁, ?_⟩
        rw [ite_eq_left (show faginEval ((m, t) : FaginGraph) ρ _ (.or φ ψ) from Or.inl hφ)]
        exact h₁.mono (by simp [bndP])
      · rw [ite_eq_right hφ] at h₁
        obtain ⟨v₂, h₂⟩ := ihψ ℓ M (ι ∘ Sum.inr) Tl Fl (fun l => hM (.inr l))
          (by omega) hA.2 ρ S v₁ hI hρ hup
        refine ⟨v₂, ?_⟩
        by_cases hψ : faginEval ((m, t) : FaginGraph) ρ (faginBase (m, t) (tableRel (m, t) A k w)) ψ
        · rw [ite_eq_left hψ] at h₂
          rw [ite_eq_left (show faginEval ((m, t) : FaginGraph) ρ _ (.or φ ψ) from Or.inr hψ)]
          exact (h₁.trans h₂).mono (by simp [bndP])
        · rw [ite_eq_right hψ] at h₂
          rw [ite_eq_right (show ¬ faginEval ((m, t) : FaginGraph) ρ _ (.or φ ψ) from
            fun h' => h'.elim hφ hψ)]
          exact (h₁.trans h₂).mono (by simp [bndP])
  | «exists» φ ih =>
      intro ℓ L M ι Tl Fl hM hd hA ρ S v hI hρ hup
      simp only [qdepth, maxArity] at hd hA
      have hℓ : ℓ < D := by omega
      set Sem := faginBase ((m, t) : FaginGraph) (tableRel (m, t) A k w)
      let Pr : ℕ → Prop := fun a => ∃ h : a < m, faginEval ((m, t) : FaginGraph)
        (fun j => match j with | 0 => ⟨a, h⟩ | j + 1 => ρ j) Sem φ
      obtain ⟨v', h⟩ := ex_run (M := M) (ι := ι ∘ Sum.inl) hℓ (fun l => hM (.inl l)) m
        ((bndP A k φ).eval m) Pr S hI.hN hI.hTA hI.hTB (hup ⟨ℓ, hℓ⟩ le_rfl) (fun a ha v => by
          obtain ⟨v', h⟩ := ih (ℓ + 1) M (ι ∘ Sum.inr) (ι (.inl .dT)) (ι (.inl .inc))
            (fun l => hM (.inr l)) (by omega) hA
            (fun j => match j with | 0 => ⟨a, ha⟩ | j + 1 => ρ j)
            (update S (.V ⟨ℓ, hℓ⟩) (cnt true a)) v (hI.update_V _ _) (fun j => by
              cases j with
              | zero => rw [vs_succ_zero hℓ, update_self]
              | succ j =>
                  rw [vs_succ_succ hℓ, update_of_ne (vs_ne_V j ⟨ℓ, hℓ⟩ le_rfl)]
                  exact hρ j)
            (fun i hi => by
              rw [update_of_ne (by intro h; injection h with h; subst h; simp at hi)]
              exact hup i (by omega))
          refine ⟨v', ?_⟩
          by_cases hp : Pr a
          · rw [ite_eq_left hp.2] at h
            rw [ite_eq_left hp]
            exact h
          · rw [ite_eq_right (fun h' => hp ⟨ha, h'⟩)] at h
            rw [ite_eq_right hp]
            exact h) v
      refine ⟨v', ?_⟩
      by_cases hex : ∃ a < m, Pr a
      · rw [ite_eq_left hex] at h
        obtain ⟨a, ha, _, hpa⟩ := hex
        rw [ite_eq_left (show faginEval ((m, t) : FaginGraph) ρ Sem (.exists φ) from
          ⟨⟨a, ha⟩, hpa⟩)]
        exact h.mono (by simp [bndP])
      · rw [ite_eq_right hex] at h
        rw [ite_eq_right (show ¬ faginEval ((m, t) : FaginGraph) ρ Sem (.exists φ) from
          fun ⟨a, ha⟩ => hex ⟨a.val, a.isLt, a.isLt, ha⟩)]
        exact h.mono (by simp [bndP])

end MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP
