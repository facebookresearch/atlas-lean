/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Routines
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Setup routine of the Savitch register program

A register-program routine that, from the reversed input `x.reverse` in a register `inp`,
computes with $n = |x|$ the unary numbers $1^{n+1}$, $1^S$ with $S = e (n + 1)^{d + 1}$
(`setupS`) and $1^{rw (2 S + 1)}$, the ruler $0^S 1 0^S$, and the fixed-width binary numeral of
$n + 1$ on $n + 1$ bits, restoring `inp` and leaving its scratch registers empty.

## Main results

- `Cslib.Complexity.Savitch.setupC`: the routine.
- `Cslib.Complexity.Savitch.exec_setupC`: its exact effect under `Exec`.
-/

@[expose] public section

namespace Cslib.Complexity.Savitch

open Function Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

variable {R J P : Type} [DecidableEq R] {body : P → Cmd R J P}
  {Ret : J → List Bool → List Bool → Prop} {B : ℕ}

/-- **Space parameter of the setup.** `setupS e d x = e * (|x| + 1) ^ (d + 1)`. -/
def setupS (e d : ℕ) (x : List Bool) : ℕ := e * (x.length + 1) ^ (d + 1)

/-- **The setup routine.** From the reversed input in `inp`, writes $1^{n+1}$ into `nn`,
$1^S$ into `sr` (Horner evaluation of $e m^{d+1}$ at $m = n + 1$), $1^{rw (2 S + 1)}$ into `wid`,
$0^S 1 0^S$ into `ru` and the $(n+1)$-bit numeral of $n + 1$ into `nr`, using `one`, `cnt`,
`y1`, `y2`, `cy` as scratch registers. -/
def setupC (e d rw : ℕ) (inp nn sr wid ru nr one cnt y1 y2 cy : R) : Cmd R J P :=
  fill true inp nn y1 ;; .push nn true ;; hornerC nn sr y1 y2 (e :: List.replicate (d + 1) 0) ;;
    hornerC sr wid y1 y2 [2 * rw, rw] ;; fill false sr ru y1 ;; .push ru true ;;
    fill false sr ru y1 ;; fill false nn nr y1 ;; fill false inp one y1 ;; .push one true ;;
    cp nn cnt y1 ;; .whl cnt true true (.pop cnt ;; addB nr one cy y1 y2) ;; clr one

private theorem foldl_replicate_zero (m : ℕ) : ∀ (k A : ℕ),
    (List.replicate k 0).foldl (fun A a => A * m + a) A = A * m ^ k
  | 0, A => by simp
  | k + 1, A => by
    simp only [List.replicate_succ, List.foldl_cons, foldl_replicate_zero m k]; ring

private theorem bin_zero : ∀ w : ℕ, bin w 0 = List.replicate w false
  | 0 => rfl
  | w + 1 => by simp [bitsOfNat, bin_zero w, List.replicate_succ]

private theorem bin_one (w : ℕ) : bin (w + 1) 1 = true :: List.replicate w false := by
  simp [bitsOfNat, bin_zero]

private theorem fill_into {n L k : ℕ} {s : Regs R} (b : Bool) {wid z y : R} (hwz : wid ≠ z)
    (hwy : wid ≠ y) (hzy : z ≠ y) (hy : s y = []) (hn : n + 4 ≤ B) (hLB : L ≤ B) (hs : Bd L s)
    (hk : (s wid).length = k) {l : List Bool} (hz : s z = l) (hl : k + l.length ≤ L) :
    Exec body Ret B n (fill b wid z y) s (update s z (List.replicate k b ++ l)) := by
  have h := exec_fill (body := body) (Ret := Ret) b hwz hwy hzy hy hn (hs.mono hLB)
    (by rw [hk, hz]; exact (hs.update z (by simpa using hl)).mono hLB)
  rw [hk, hz] at h
  exact h

private theorem fill_nil {n L k : ℕ} {s : Regs R} (b : Bool) {wid z y : R} (hwz : wid ≠ z)
    (hwy : wid ≠ y) (hzy : z ≠ y) (hy : s y = []) (hn : n + 4 ≤ B) (hLB : L ≤ B) (hs : Bd L s)
    (hk : (s wid).length = k) (hz : s z = []) (hl : k ≤ L) :
    Exec body Ret B n (fill b wid z y) s (update s z (List.replicate k b)) := by
  have h := fill_into (body := body) (Ret := Ret) b hwz hwy hzy hy hn hLB hs hk hz
    (by simpa using hl)
  rw [List.append_nil] at h
  exact h

private theorem push_into {n L : ℕ} {s : Regs R} (b : Bool) {z : R} {l : List Bool}
    (hz : s z = l) (hn : n ≤ B) (hLB : L ≤ B) (hs : Bd L s) (hl : l.length + 1 ≤ L) :
    Exec body Ret B n (.push z b) s (update s z (b :: l)) := by
  have h := exec_push (body := body) (Ret := Ret) (s := s) z b hn
    ((hs.update z (l := b :: s z) (by rw [hz]; simpa using hl)).mono hLB)
  rw [hz] at h
  exact h

private theorem cp_nil {n L : ℕ} {s : Regs R} {a t y : R} (hat : a ≠ t) (hay : a ≠ y)
    (hty : t ≠ y) (hy : s y = []) (hn : n + 4 ≤ B) (hLB : L ≤ B) (hs : Bd L s) {l : List Bool}
    (ha : s a = l) (ht : s t = []) (hl : l.length ≤ L) :
    Exec body Ret B n (cp a t y) s (update s t l) := by
  have h := exec_cp (body := body) (Ret := Ret) hat hay hty hy hn (hs.mono hLB)
    (by rw [ha, ht, List.append_nil]; exact (hs.update t hl).mono hLB)
  rw [ha, ht, List.append_nil] at h
  exact h

/-- The counting loop adds `bin w 1` to `nr` once per unit of `cnt`. -/
private theorem exec_cntLoop {n L w : ℕ} {nr one cnt y1 y2 cy : R} (hRO : nr ≠ one)
    (hRC : nr ≠ cnt) (hRA : nr ≠ y1) (hRB : nr ≠ y2) (hRY : nr ≠ cy) (hOC : one ≠ cnt)
    (hOA : one ≠ y1) (hOB : one ≠ y2) (hCA : cnt ≠ y1) (hCB : cnt ≠ y2) (hCY : cnt ≠ cy)
    (hAB : y1 ≠ y2) (hAY : y1 ≠ cy) (hBY : y2 ≠ cy) (hn : n + 10 ≤ B) (hLB : L + 4 ≤ B)
    (hwL : w + 1 ≤ L) :
    ∀ (k a : ℕ) (u : Regs R), u nr = bin w a → u cnt = List.replicate k true →
      u one = bin w 1 → u cy = [] → u y1 = [] → u y2 = [] → Bd L u →
      Exec body Ret B n (.whl cnt true true (.pop cnt ;; addB nr one cy y1 y2)) u
        (update (update u nr (bin w (a + k))) cnt []) := by
  intro k
  induction k with
  | zero =>
    intro a u hnr hcnt _ _ _ _ hu
    have hc0 : u cnt = [] := hcnt
    refine (Exec.whlF (by rw [hc0]; rfl) ⟨by omega, hu.mono (by omega)⟩).cast ?_
    rw [Nat.add_zero, ← hnr, update_eq_self, ← hc0, update_eq_self]
  | succ k ih =>
    intro a u hnr hcnt hone hcy hy1 hy2 hu
    have heq : update (update (update (update u cnt (List.replicate k true)) nr
        (bin w (a + 1))) nr (bin w (a + 1 + k))) cnt [] =
        update (update u nr (bin w (a + (k + 1)))) cnt [] := by
      clear ih
      rw [show a + 1 + k = a + (k + 1) by omega]
      regs_eq
    have hk : k + 1 ≤ L := by
      have := hu cnt; rw [hcnt, List.length_replicate] at this; exact this
    have hpop := exec_pop (body := body) (Ret := Ret) (B := B) (n := n + 2) (s := u) cnt
      (by omega) (hu.mono (by omega))
    rw [hcnt, List.replicate_succ, List.tail_cons] at hpop
    have hb1 : Bd L (update u cnt (List.replicate k true)) :=
      hu.update cnt (by rw [List.length_replicate]; omega)
    have hadd := exec_addB (body := body) (Ret := Ret) (B := B) (n := n + 1) (L := L)
      (s := update u cnt (List.replicate k true)) hRY hRA hRB hOA hOB (Ne.symm hAY) (Ne.symm hBY)
      hAB
      (by rw [update_of_ne (Ne.symm hCY), hcy]) (by rw [update_of_ne (Ne.symm hCA), hy1])
      (by rw [update_of_ne (Ne.symm hCB), hy2])
      (by rw [update_of_ne hRC, update_of_ne hOC, hnr, hone, length_bin, length_bin])
      (by omega) hLB (by omega) hb1
    rw [update_of_ne hRC, update_of_ne hOC, hnr, hone, addAux_bin, Bool.toNat_false,
      Nat.add_zero] at hadd
    have ih' := ih (a + 1) (update (update u cnt (List.replicate k true)) nr (bin w (a + 1)))
      (update_self _ _ _) (by rw [update_of_ne (Ne.symm hRC), update_self])
      (by rw [update_of_ne (Ne.symm hRO), update_of_ne hOC, hone])
      (by rw [update_of_ne (Ne.symm hRY), update_of_ne (Ne.symm hCY), hcy])
      (by rw [update_of_ne (Ne.symm hRA), update_of_ne (Ne.symm hCA), hy1])
      (by rw [update_of_ne (Ne.symm hRB), update_of_ne (Ne.symm hCB), hy2])
      (hb1.update nr (by rw [length_bin]; omega))
    exact .whlT (by rw [hcnt]; rfl) (.seq hpop hadd) (ih'.cast heq)

private theorem setup_final {s : Regs R} {nn sr wid ru nr one cnt : R} (_hNS : nn ≠ sr)
    (_hNW : nn ≠ wid) (_hNU : nn ≠ ru) (_hNR : nn ≠ nr) (_hNO : nn ≠ one) (_hNC : nn ≠ cnt)
    (_hSW : sr ≠ wid) (_hSU : sr ≠ ru) (_hSR : sr ≠ nr) (_hSO : sr ≠ one) (_hSC : sr ≠ cnt)
    (_hWU : wid ≠ ru) (_hWR : wid ≠ nr) (_hWO : wid ≠ one) (_hWC : wid ≠ cnt) (_hUR : ru ≠ nr)
    (_hUO : ru ≠ one) (_hUC : ru ≠ cnt) (_hRO : nr ≠ one) (_hRC : nr ≠ cnt) (_hOC : one ≠ cnt)
    (hone : s one = []) (hcnt : s cnt = []) (a b c d f g h k : List Bool) :
    update (update (update (update (update (update (update (update (update (update s nn a)
      sr b) wid c) ru d) nr f) one g) cnt h) nr k) cnt []) one [] =
    update (update (update (update (update s nn a) sr b) wid c) ru d) nr k := by
  regs_eq

/-- **Effect of `setupC`.** With $n = |x|$, the reversed input in `inp`, the other ten
registers distinct and empty, and room in the bounds, `setupC` sets `nn` to $1^{n+1}$, `sr` to
$1^S$ with $S$ = `setupS e d x`, `wid` to $1^{rw (2S+1)}$, `ru` to $0^S 1 0^S$ and `nr` to
`bin (n + 1) (n + 1)`, and changes nothing else. -/
theorem exec_setupC {n L : ℕ} {s : Regs R} {x : List Bool} (e d rw : ℕ)
    {inp nn sr wid ru nr one cnt y1 y2 cy : R}
    (hd : [inp, nn, sr, wid, ru, nr, one, cnt, y1, y2, cy].Nodup) (hinp : s inp = x.reverse)
    (hnn : s nn = []) (hsr : s sr = []) (hwid : s wid = []) (hru : s ru = []) (hnr : s nr = [])
    (hone : s one = []) (hcnt : s cnt = []) (hy1 : s y1 = []) (hy2 : s y2 = []) (hcy : s cy = [])
    (hn : n + 40 ≤ B) (hLB : L + 10 ≤ B) (hs : Bd L s)
    (hL1 : (e + 1) * (x.length + 2) ^ (d + 2) ≤ L)
    (hL2 : 3 * (rw + 1) * (setupS e d x + 1) ^ 2 ≤ L) :
    Exec body Ret B n (setupC e d rw inp nn sr wid ru nr one cnt y1 y2 cy) s
      (update (update (update (update (update s nn (List.replicate (x.length + 1) true))
        sr (List.replicate (setupS e d x) true))
        wid (List.replicate (rw * (2 * setupS e d x + 1)) true))
        ru (List.replicate (setupS e d x) false ++ true :: List.replicate (setupS e d x) false))
        nr (bin (x.length + 1) (x.length + 1))) := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true, or_false] at hd
  obtain ⟨⟨hIN, hIS, hIW, hIU, hIR, hIO, hIC, hIA, hIB, hIY⟩,
    ⟨hNS, hNW, hNU, hNR, hNO, hNC, hNA, hNB, hNY⟩,
    ⟨hSW, hSU, hSR, hSO, hSC, hSA, hSB, hSY⟩,
    ⟨hWU, hWR, hWO, hWC, hWA, hWB, hWY⟩,
    ⟨hUR, hUO, hUC, hUA, hUB, hUY⟩,
    ⟨hRO, hRC, hRA, hRB, hRY⟩,
    ⟨hOC, hOA, hOB, hOY⟩,
    ⟨hCA, hCB, hCY⟩, ⟨hAB, hAY⟩, hBY⟩ := hd
  obtain ⟨S, hS⟩ : ∃ S, setupS e d x = S := ⟨_, rfl⟩
  have hS' : e * (x.length + 1) ^ (d + 1) = S := hS
  rw [hS] at hL2 ⊢
  obtain ⟨N, hN⟩ : ∃ N, x.length = N := ⟨_, rfl⟩
  rw [hN] at hL1 hS' ⊢
  have hlinp : (s inp).length = N := by rw [hinp, List.length_reverse, hN]
  -- bounds
  have LB : L ≤ B := by omega
  have hNL : N + 2 ≤ L := by
    have h1 : N + 2 ≤ (N + 2) ^ (d + 2) := Nat.le_self_pow (by omega) _
    have h2 : (N + 2) ^ (d + 2) ≤ (e + 1) * (N + 2) ^ (d + 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hsq : 2 * S + 1 ≤ (S + 1) ^ 2 := by nlinarith
  have hSL : 2 * S + 1 ≤ L := by
    have : (S + 1) ^ 2 ≤ 3 * (rw + 1) * (S + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hWL : rw * (2 * S + 1) ≤ L :=
    le_trans (Nat.mul_le_mul_left _ hsq) (le_trans (Nat.mul_le_mul_right _ (by omega)) hL2)
  have hH1 : (0 + (e :: List.replicate (d + 1) 0).sum) * (N + 1 + 1) ^
      (e :: List.replicate (d + 1) 0).length ≤ L := by
    have h : (0 + (e :: List.replicate (d + 1) 0).sum) * (N + 1 + 1) ^
        (e :: List.replicate (d + 1) 0).length = e * (N + 2) ^ (d + 2) := by
      simp only [List.sum_cons, List.sum_replicate, smul_zero, add_zero, zero_add,
        List.length_cons, List.length_replicate]
    rw [h]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hL1
  have hH2 : (0 + [2 * rw, rw].sum) * (S + 1) ^ [2 * rw, rw].length ≤ L := by
    have h : (0 + [2 * rw, rw].sum) * (S + 1) ^ [2 * rw, rw].length =
        3 * rw * (S + 1) ^ 2 := by
      simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]; ring
    rw [h]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hL2
  have hf1 : (e :: List.replicate (d + 1) 0).foldl (fun A a => A * (N + 1) + a) 0 = S := by
    simp only [List.foldl_cons, foldl_replicate_zero]; rw [← hS']; ring
  have hf2 : [2 * rw, rw].foldl (fun A a => A * S + a) 0 = rw * (2 * S + 1) := by
    simp only [List.foldl_cons, List.foldl_nil]; ring
  -- steps 1-2: `nn`
  obtain ⟨t1, ht1⟩ : ∃ t, t = update s nn (List.replicate N true) := ⟨_, rfl⟩
  have hb1 : Bd L t1 := by
    rw [ht1]; exact hs.update nn (by simp only [List.length_replicate]; omega)
  have h1 : Exec body Ret B (n + 1) (fill true inp nn y1) s t1 :=
    (fill_nil true hIN hIA hNA hy1 (by omega) LB hs hlinp hnn (by omega)).cast ht1.symm
  obtain ⟨t2, ht2⟩ : ∃ t, t = update s nn (List.replicate (N + 1) true) := ⟨_, rfl⟩
  have hb2 : Bd L t2 := by
    rw [ht2]; exact hs.update nn (by simp only [List.length_replicate]; omega)
  have h2 : Exec body Ret B (n + 1) (.push nn true) t1 t2 :=
    (push_into (l := List.replicate N true) true (by rw [ht1, update_self]) (by omega) LB hb1
      (by simp only [List.length_replicate]; omega)).cast
      (by rw [ht1, ht2, update_idem, List.replicate_succ])
  -- steps 3-4: `sr` and `wid`
  obtain ⟨t3, ht3⟩ : ∃ t, t = update t2 sr (List.replicate S true) := ⟨_, rfl⟩
  have hb3 : Bd L t3 := by
    rw [ht3]; exact hb2.update sr (by simp only [List.length_replicate]; omega)
  have h3 : Exec body Ret B (n + 1) (hornerC nn sr y1 y2 (e :: List.replicate (d + 1) 0))
      t2 t3 := by
    have h := exec_horner (body := body) (Ret := Ret) (n := n + 1) (L := L) (m := N + 1)
      hNS hNA hNB hSA hSB hAB (by omega) LB (e :: List.replicate (d + 1) 0) 0 t2
      (by rw [ht2, update_self]) (by rw [ht2, update_of_ne (Ne.symm hNS), hsr, List.replicate_zero])
      (by rw [ht2, update_of_ne (Ne.symm hNA), hy1]) (by rw [ht2, update_of_ne (Ne.symm hNB), hy2])
      hb2 hH1
    rw [hf1, ← ht3] at h
    exact h
  obtain ⟨t4, ht4⟩ : ∃ t, t = update t3 wid (List.replicate (rw * (2 * S + 1)) true) :=
    ⟨_, rfl⟩
  have hb4 : Bd L t4 := by
    rw [ht4]; exact hb3.update wid (by simp only [List.length_replicate]; omega)
  have h4 : Exec body Ret B (n + 1) (hornerC sr wid y1 y2 [2 * rw, rw]) t3 t4 := by
    have h := exec_horner (body := body) (Ret := Ret) (n := n + 1) (L := L) (m := S)
      hSW hSA hSB hWA hWB hAB (by omega) LB [2 * rw, rw] 0 t3 (by rw [ht3, update_self])
      (by rw [ht3, update_of_ne (Ne.symm hSW), ht2, update_of_ne (Ne.symm hNW), hwid,
        List.replicate_zero])
      (by rw [ht3, update_of_ne (Ne.symm hSA), ht2, update_of_ne (Ne.symm hNA), hy1])
      (by rw [ht3, update_of_ne (Ne.symm hSB), ht2, update_of_ne (Ne.symm hNB), hy2]) hb3 hH2
    rw [hf2, ← ht4] at h
    exact h
  have e4 : ∀ r, r ≠ nn → r ≠ sr → r ≠ wid → t4 r = s r := by
    intro r h1 h2 h3; rw [ht4, update_of_ne h3, ht3, update_of_ne h2, ht2, update_of_ne h1]
  have hnn4 : t4 nn = List.replicate (N + 1) true := by
    rw [ht4, update_of_ne hNW, ht3, update_of_ne hNS, ht2, update_self]
  have hsr4 : t4 sr = List.replicate S true := by rw [ht4, update_of_ne hSW, ht3, update_self]
  have hy14 : t4 y1 = [] := by rw [e4 _ (Ne.symm hNA) (Ne.symm hSA) (Ne.symm hWA), hy1]
  have hy24 : t4 y2 = [] := by rw [e4 _ (Ne.symm hNB) (Ne.symm hSB) (Ne.symm hWB), hy2]
  have hcy4 : t4 cy = [] := by rw [e4 _ (Ne.symm hNY) (Ne.symm hSY) (Ne.symm hWY), hcy]
  have hru4 : t4 ru = [] := by rw [e4 _ (Ne.symm hNU) (Ne.symm hSU) (Ne.symm hWU), hru]
  have hnr4 : t4 nr = [] := by rw [e4 _ (Ne.symm hNR) (Ne.symm hSR) (Ne.symm hWR), hnr]
  have hone4 : t4 one = [] := by rw [e4 _ (Ne.symm hNO) (Ne.symm hSO) (Ne.symm hWO), hone]
  have hcnt4 : t4 cnt = [] := by rw [e4 _ (Ne.symm hNC) (Ne.symm hSC) (Ne.symm hWC), hcnt]
  -- steps 5-7: `ru`
  obtain ⟨t5, ht5⟩ : ∃ t, t = update t4 ru (List.replicate S false) := ⟨_, rfl⟩
  have hb5 : Bd L t5 := by
    rw [ht5]; exact hb4.update ru (by simp only [List.length_replicate]; omega)
  have h5 : Exec body Ret B (n + 1) (fill false sr ru y1) t4 t5 :=
    (fill_nil false hSU hSA hUA hy14 (by omega) LB hb4 (by rw [hsr4, List.length_replicate])
      hru4 (by omega)).cast ht5.symm
  obtain ⟨t6, ht6⟩ : ∃ t, t = update t4 ru (true :: List.replicate S false) := ⟨_, rfl⟩
  have hb6 : Bd L t6 := by
    rw [ht6]
    exact hb4.update ru (by simp only [List.length_cons, List.length_replicate]; omega)
  have h6 : Exec body Ret B (n + 1) (.push ru true) t5 t6 :=
    (push_into (l := List.replicate S false) true (by rw [ht5, update_self]) (by omega) LB hb5
      (by simp only [List.length_replicate]; omega)).cast (by rw [ht5, ht6, update_idem])
  have e6 : ∀ r, r ≠ ru → t6 r = t4 r := by intro r h; rw [ht6, update_of_ne h]
  obtain ⟨t7, ht7⟩ : ∃ t, t = update t4 ru
      (List.replicate S false ++ true :: List.replicate S false) := ⟨_, rfl⟩
  have hb7 : Bd L t7 := by
    rw [ht7]
    exact hb4.update ru (by
      simp only [List.length_append, List.length_cons, List.length_replicate]; omega)
  have h7 : Exec body Ret B (n + 1) (fill false sr ru y1) t6 t7 :=
    (fill_into (l := true :: List.replicate S false) false hSU hSA hUA
      (by rw [e6 _ (Ne.symm hUA), hy14]) (by omega) LB hb6
      (by rw [e6 _ hSU, hsr4, List.length_replicate]) (by rw [ht6, update_self])
      (by simp only [List.length_cons, List.length_replicate]; omega)).cast
      (by rw [ht6, ht7, update_idem])
  have e7 : ∀ r, r ≠ ru → t7 r = t4 r := by intro r h; rw [ht7, update_of_ne h]
  -- step 8: `nr` cleared to zero
  obtain ⟨t8, ht8⟩ : ∃ t, t = update t7 nr (List.replicate (N + 1) false) := ⟨_, rfl⟩
  have hb8 : Bd L t8 := by
    rw [ht8]; exact hb7.update nr (by simp only [List.length_replicate]; omega)
  have hy17 : t7 y1 = [] := by rw [e7 _ (Ne.symm hUA), hy14]
  have h8 : Exec body Ret B (n + 1) (fill false nn nr y1) t7 t8 :=
    (fill_nil false hNR hNA hRA hy17 (by omega) LB hb7
      (by rw [e7 _ hNU, hnn4, List.length_replicate]) (by rw [e7 _ (Ne.symm hUR), hnr4])
      (by omega)).cast ht8.symm
  have e8 : ∀ r, r ≠ nr → t8 r = t7 r := by intro r h; rw [ht8, update_of_ne h]
  -- steps 9-10: `one`
  have hy18 : t8 y1 = [] := by rw [e8 _ (Ne.symm hRA), hy17]
  obtain ⟨t9, ht9⟩ : ∃ t, t = update t8 one (List.replicate N false) := ⟨_, rfl⟩
  have hb9 : Bd L t9 := by
    rw [ht9]; exact hb8.update one (by simp only [List.length_replicate]; omega)
  have h9 : Exec body Ret B (n + 1) (fill false inp one y1) t8 t9 :=
    (fill_nil false hIO hIA hOA hy18 (by omega) LB hb8
      (by rw [e8 _ hIR, e7 _ hIU, e4 _ hIN hIS hIW, hlinp])
      (by rw [e8 _ (Ne.symm hRO), e7 _ (Ne.symm hUO), hone4]) (by omega)).cast ht9.symm
  obtain ⟨t10, ht10⟩ : ∃ t, t = update t8 one (true :: List.replicate N false) := ⟨_, rfl⟩
  have hb10 : Bd L t10 := by
    rw [ht10]
    exact hb8.update one (by simp only [List.length_cons, List.length_replicate]; omega)
  have h10 : Exec body Ret B (n + 1) (.push one true) t9 t10 :=
    (push_into (l := List.replicate N false) true (by rw [ht9, update_self]) (by omega) LB hb9
      (by simp only [List.length_replicate]; omega)).cast (by rw [ht9, ht10, update_idem])
  have e10 : ∀ r, r ≠ one → t10 r = t8 r := by intro r h; rw [ht10, update_of_ne h]
  -- step 11: `cnt`
  have hy110 : t10 y1 = [] := by rw [e10 _ (Ne.symm hOA), hy18]
  obtain ⟨t11, ht11⟩ : ∃ t, t = update t10 cnt (List.replicate (N + 1) true) := ⟨_, rfl⟩
  have hb11 : Bd L t11 := by
    rw [ht11]; exact hb10.update cnt (by simp only [List.length_replicate]; omega)
  have h11 : Exec body Ret B (n + 1) (cp nn cnt y1) t10 t11 :=
    (cp_nil (l := List.replicate (N + 1) true) hNC hNA hCA hy110 (by omega) LB hb10
      (by rw [e10 _ hNO, e8 _ hNR, e7 _ hNU, hnn4])
      (by rw [e10 _ (Ne.symm hOC), e8 _ (Ne.symm hRC), e7 _ (Ne.symm hUC), hcnt4])
      (by simp only [List.length_replicate]; omega)).cast ht11.symm
  have e11 : ∀ r, r ≠ cnt → t11 r = t10 r := by intro r h; rw [ht11, update_of_ne h]
  -- step 12: the counting loop
  obtain ⟨t12, ht12⟩ : ∃ t, t = update (update t11 nr (bin (N + 1) (N + 1))) cnt [] :=
    ⟨_, rfl⟩
  have hb12 : Bd L t12 := by
    rw [ht12]; exact (hb11.update nr (by rw [length_bin]; omega)).update cnt (by simp)
  have h12 : Exec body Ret B (n + 1)
      (.whl cnt true true (.pop cnt ;; addB nr one cy y1 y2)) t11 t12 := by
    have h := exec_cntLoop (body := body) (Ret := Ret) (B := B) (n := n + 1) (L := L)
      (w := N + 1)
      hRO hRC hRA hRB hRY hOC hOA hOB hCA hCB hCY hAB hAY hBY (by omega) (by omega) (by omega)
      (N + 1) 0 t11 (by rw [e11 _ hRC, e10 _ hRO, ht8, update_self, bin_zero])
      (by rw [ht11, update_self]) (by rw [e11 _ hOC, ht10, update_self, bin_one])
      (by rw [e11 _ (Ne.symm hCY), e10 _ (Ne.symm hOY), e8 _ (Ne.symm hRY), e7 _ (Ne.symm hUY),
        hcy4])
      (by rw [e11 _ (Ne.symm hCA), hy110])
      (by rw [e11 _ (Ne.symm hCB), e10 _ (Ne.symm hOB), e8 _ (Ne.symm hRB), e7 _ (Ne.symm hUB),
        hy24]) hb11
    rw [Nat.zero_add, ← ht12] at h
    exact h
  -- step 13: clear `one`
  have h13 := exec_clr (body := body) (Ret := Ret) (n := n) one (by omega) (hb12.mono LB)
  unfold setupC
  refine .seq h1 (.seq h2 (.seq h3 (.seq h4 (.seq h5 (.seq h6 (.seq h7 (.seq h8 (.seq h9
    (.seq h10 (.seq h11 (.seq h12 (h13.cast ?_))))))))))))
  rw [ht12, ht11, ht10, ht8, ht7, ht4, ht3, ht2]
  exact setup_final hNS hNW hNU hNR hNO hNC hSW hSU hSR hSO hSC hWU hWR hWO hWC hUR hUO hUC
    hRO hRC hOC hone hcnt _ _ _ _ _ _ _ _

end Cslib.Complexity.Savitch
