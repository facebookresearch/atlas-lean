/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.RawAnchors
public import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.Transport
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# From aligned cut points to a solution in the coordinate group

Internal helpers for `MathlibExt.GroupTheory.FreeGroupImplicitFunction.Commutator`.

A cut equation without cancellation at a twisted solution cuts the reduced words of its entries.
Suppose that every cut point has a vertex with the same residual and nearly the same height, that
all occurrences of a long variable join the same two vertices through the same letters, and that
the finitely many vertices involved satisfy the conditions of `CutNetwork.correct_heights` and
`CutNetwork.exists_strip` (`AlignedData`). Then the heights can be made exact, and the cut equation
has a solution in the coordinate group (`exists_coordCut_of_alignedData`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal

open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open CutNetwork Transport

variable {r : ℕ}

/-! ### Words and heights of places -/

-- The letters `0` and `1` before the index `i` in the word of the entry `j`, as an element of the
-- free group on two letters.
def pre (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) (i : ℕ) : FreeGroup (Fin 2) :=
  (((genLetters p l j).take i).map FreeGroup.of).prod

-- The height of a place: that of the letters before it, with the steps `P` and `-Q`.
def ptH (p : ℕ → ℕ) (l : ℕ) (P Q : ℤ) (π : Pt) : ℤ :=
  cheight P Q ((genLetters p l π.1).take π.2.1)

/-! ### Chains between two places of an entry -/

-- The letter `1` is `true`.
private def letterBool (c : Fin 2) : Bool := decide (c = 1)

private theorem symbol_letterBool (c : Fin 2) :
    symbol (FreeGroup.of 0) (FreeGroup.of 1) (letterBool c) = FreeGroup.of c := by
  fin_cases c <;> rfl

-- The chain that reads the `n` letters of the entry `j` from the index `i` on, and then goes to the
-- vertex `w` without reading a letter. The map `ι` turns places into vertices.
private def fwdChain {V : Type} (ι : Pt → V) (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) (i n : ℕ) (w : V) :
    List (V × Option Bool) :=
  ((List.range n).map fun t =>
    (ι (j, i + t + 1, 0), some (letterBool ((genLetters p l j).getD (i + t) 0)))) ++
    [(w, none)]

private theorem getLastD_fwdChain {V : Type} (ι : Pt → V) (p : ℕ → ℕ) (l : ℕ) (j : Fin 2)
    (i n : ℕ) (u w : V) : ((fwdChain ι p l j i n w).map Prod.fst).getLastD u = w := by
  simp [fwdChain, List.getLastD_eq_getLast?, List.getLast?_append]

private theorem chainWord_append {V : Type} (cs ds : List (V × Option Bool)) :
    chainWord (cs ++ ds) = chainWord cs * chainWord ds := by
  induction cs with
  | nil => simp [chainWord]
  | cons q cs ih =>
    obtain ⟨v, _ | c⟩ := q
    · simp only [List.cons_append, chainWord, ih]
    · simp only [List.cons_append, chainWord, ih, mul_assoc]

-- The next `n` letters.
private theorem pre_add (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) (i : ℕ) :
    ∀ n, i + n ≤ (genLetters p l j).length →
      pre p l j (i + n) = pre p l j i * ((List.range n).map fun t =>
        FreeGroup.of ((genLetters p l j).getD (i + t) 0)).prod
  | 0, _ => by simp [pre]
  | n + 1, hn => by
    have hlt : i + n < (genLetters p l j).length := by omega
    rw [show i + (n + 1) = (i + n) + 1 by omega, pre, List.take_add_one,
      List.getElem?_eq_getElem hlt, Option.toList_some, List.map_append, List.prod_append,
      ← pre, pre_add p l j i n hlt.le, List.range_succ, List.map_append, List.prod_append,
      mul_assoc]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

-- The word of the chain.
private theorem chainWord_fwdChain {V : Type} (ι : Pt → V) (p : ℕ → ℕ) (l : ℕ) (j : Fin 2)
    (i n : ℕ) (w : V) (hn : i + n ≤ (genLetters p l j).length) :
    chainWord (fwdChain ι p l j i n w) = (pre p l j i)⁻¹ * pre p l j (i + n) := by
  rw [pre_add p l j i n hn, inv_mul_cancel_left, fwdChain, chainWord_append]
  have h : ∀ (L : List ℕ), chainWord (L.map fun t => (ι (j, i + t + 1, 0),
      some (letterBool ((genLetters p l j).getD (i + t) 0)))) =
      (L.map fun t => FreeGroup.of ((genLetters p l j).getD (i + t) 0)).prod := by
    intro L
    induction L with
    | nil => rfl
    | cons t L ih => simp only [List.map_cons, chainWord, ih, symbol_letterBool, List.prod_cons]
  rw [h]
  simp [chainWord]

-- One letter changes the height by `P` or `-Q`.
private theorem ptH_succ (p : ℕ → ℕ) (l : ℕ) (P Q : ℤ) (j : Fin 2) (k : ℕ)
    (hk : k < (genLetters p l j).length) (t t' : ℕ) :
    ptH p l P Q (j, k + 1, t) = ptH p l P Q (j, k, t') +
      (bif letterBool ((genLetters p l j).getD k 0) then -Q else P) := by
  simp only [ptH, cheight, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.count_append, List.getD_eq_getElem?_getD, Option.getD_some]
  generalize (genLetters p l j)[k] = c
  fin_cases c <;> simp [letterBool] <;> ring

private theorem ASteps.mono {V : Type} {a b e e' : ℤ} (he : e ≤ e') (f : V → ℤ) :
    ∀ (u : V) (cs : List (V × Option Bool)), ASteps a b e f u cs → ASteps a b e' f u cs
  | _, [], _ => trivial
  | _, (v, none) :: rest, ⟨h, hr⟩ => ⟨h.trans he, ASteps.mono he f v rest hr⟩
  | _, (v, some _) :: rest, ⟨h, hr⟩ => ⟨h.trans he, ASteps.mono he f v rest hr⟩

-- The chain has approximate heights if the heights of its two ends are close to those of the
-- places.
private theorem asteps_fwdChain {V : Type} (ι : Pt → V) (f : V → ℤ) (p : ℕ → ℕ) (l : ℕ)
    (P Q : ℤ) (hf : ∀ π, f (ι π) = ptH p l P Q π) (j : Fin 2) {e₁ e₂ : ℤ}
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (w : V) :
    ∀ (n i : ℕ) (u : V), i + n ≤ (genLetters p l j).length →
      |f u - ptH p l P Q (j, i, 0)| ≤ e₁ →
      |f w - ptH p l P Q (j, i + n, 0)| ≤ e₂ →
      ASteps P Q (e₁ + e₂) f u (fwdChain ι p l j i n w)
  | 0, i, u, _, h₁, h₂ => by
    simp only [fwdChain, List.range_zero, List.map_nil, List.nil_append, ASteps, and_true]
    rw [Nat.add_zero] at h₂
    have := abs_sub_le (f w) (ptH p l P Q (j, i, 0)) (f u)
    rw [abs_sub_comm (ptH p l P Q (j, i, 0))] at this
    exact this.trans ((add_le_add h₂ h₁).trans (add_comm e₂ e₁).le)
  | n + 1, i, u, hn, h₁, h₂ => by
    have hlt : i < (genLetters p l j).length := by omega
    have hrest : fwdChain ι p l j i (n + 1) w = (ι (j, i + 1, 0),
        some (letterBool ((genLetters p l j).getD i 0))) :: fwdChain ι p l j (i + 1) n w := by
      unfold fwdChain
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
      congr 1
      simp only [List.append_cancel_right_eq, List.map_inj_left, List.mem_range,
        Function.comp_apply, Nat.succ_eq_add_one, Prod.mk.injEq, Option.some.injEq]
      intro t _
      rw [show i + (t + 1) = i + 1 + t by omega]
      simp
    rw [hrest]
    refine ⟨?_, ?_⟩
    · rw [hf, ptH_succ p l P Q j i hlt 0 0]
      have h1 : |ptH p l P Q (j, i, 0) - f u| ≤ e₁ := by rwa [abs_sub_comm]
      rw [show ptH p l P Q (j, i, 0) + (bif letterBool ((genLetters p l j).getD i 0) then -Q
          else P) - f u - (bif letterBool ((genLetters p l j).getD i 0) then -Q
          else P) = ptH p l P Q (j, i, 0) - f u by ring]
      exact h1.trans (le_add_of_nonneg_right he₂)
    · have h := asteps_fwdChain ι f p l P Q hf j (le_refl 0) he₂ w n (i + 1) (ι (j, i + 1, 0))
        (by omega) (by simp [hf]) (by rw [show i + 1 + n = i + (n + 1) by omega]; exact h₂)
      exact ASteps.mono (by rw [zero_add]; exact le_add_of_nonneg_left he₁) _ _ _ h

-- The value of the letters before the index `i`.
private def basePre (x : Env r) (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) (i : ℕ) :
    FreeGroup (Fin r) :=
  (((genLetters p l j).take i).map (baseOf x)).prod

private theorem twoVal_pre {d : FreeGroup (Fin r)} (x : Env r) (p : ℕ → ℕ) (l : ℕ)
    (j : Fin 2) (i : ℕ) :
    twoVal (qmk d (iC (x 0))) (qmk d (iC (x 1))) (pre p l j i) =
      qmk d (iC (basePre x p l j i)) := by
  unfold pre basePre
  rw [map_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  fin_cases c <;> simp [twoVal, baseOf]

private theorem pre_zero (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) : pre p l j 0 = 1 := by
  simp [pre]

private theorem pre_length (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) :
    pre p l j (genLetters p l j).length = letterWord p l j := by
  simp [pre, letterWord]

private theorem qmk_val_eq_target {d : FreeGroup (Fin r)} (z : Env r) (t : Atom r) :
    qmk d (iC (value z [t])) = target d z t := by
  obtain ⟨c | k, _ | _⟩ := t <;> simp [value, target, signed, FreeGroup.lift_mk, iC]

-- The letter is a long variable.
def isLongAtom (long : ℕ → Bool) (t : Atom r) : Bool :=
  match t.1 with
  | .inl _ => false
  | .inr k => long k

-- The map `posOf` gives the place of a vertex, and `ι` a vertex at each place. The cut points
-- `pt e m` of each interval have vertices `κ e m` in `supp` with the same residual and with heights
-- that differ by at most `ε`. The first and the last vertex are the root. The value of each letter
-- of the interval is the part between its two cut points. All occurrences of a long variable join
-- the same two vertices through the same letters, in the opposite direction if the sign is `false`.
-- For the other letters, `supp` contains the vertex `ι (e.1, q, 0)` for every index `q` that is
-- larger than the smaller factor index of the two cut points and at most the larger one.
def AlignedCut {V : Type} (posOf : V → Pt) (ι : Pt → V) (x : Env r)
    (p : ℕ → ℕ) (l : ℕ) (C : Cuts r) (z : Env r) (pt : Interval r → ℕ → Pt)
    (κ : Interval r → ℕ → V) (root : V) (long : ℕ → Bool) (start stop : ℕ → V)
    (lw : ℕ → FreeGroup (Fin 2)) (supp : Finset V) (P Q ε : ℤ) : Prop :=
  (∀ π, posOf (ι π) = π) ∧ posOf root = (0, 0, 0) ∧ ∀ e ∈ C.intervals,
    (∀ m ≤ e.2.2.length, (pt e m).1 = e.1 ∧ (pt e m).2.1 ≤ (genLetters p l e.1).length ∧
      ptRes x p l (posOf (κ e m)) = ptRes x p l (pt e m) ∧
      |ptH p l P Q (posOf (κ e m)) - ptH p l P Q (pt e m)| ≤ ε ∧ κ e m ∈ supp) ∧
    κ e 0 = root ∧ κ e e.2.2.length = root ∧
    (pt e 0).2.1 = (bif e.2.1 then 0 else (genLetters p l e.1).length) ∧
    (pt e e.2.2.length).2.1 = (bif e.2.1 then (genLetters p l e.1).length else 0) ∧
    ∀ m (hm : m < e.2.2.length),
      value z [e.2.2[m]] = (ptVal x p l (pt e m))⁻¹ * ptVal x p l (pt e (m + 1)) ∧
      (isLongAtom long e.2.2[m] = false → ∀ q, min (pt e m).2.1 (pt e (m + 1)).2.1 < q →
        q ≤ max (pt e m).2.1 (pt e (m + 1)).2.1 → ι (e.1, q, 0) ∈ supp) ∧
      ∀ k b, e.2.2[m] = (Sum.inr k, b) → long k = true →
        κ e m = (bif b then start k else stop k) ∧
        κ e (m + 1) = (bif b then stop k else start k) ∧
        (pre p l e.1 (pt e m).2.1)⁻¹ * pre p l e.1 (pt e (m + 1)).2.1 =
          (bif b then lw k else (lw k)⁻¹)

private theorem ptH_congr (p : ℕ → ℕ) (l : ℕ) (P Q : ℤ) {π : Pt} {j : Fin 2} (hj : π.1 = j)
    (t : ℕ) : ptH p l P Q (j, π.2.1, t) = ptH p l P Q π := by
  simp [ptH, hj]

-- The value of a short letter between two cut points.
private theorem short_identity {d : FreeGroup (Fin r)} (x : Env r) (p : ℕ → ℕ) (l : ℕ)
    (z : Env r) (t : Atom r) (j : Fin 2) {π π' ν ν' : Pt} (hπ : π.1 = j) (hπ' : π'.1 = j)
    (hν : ptRes x p l ν = ptRes x p l π) (hν' : ptRes x p l ν' = ptRes x p l π')
    (hv : value z [t] = (ptVal x p l π)⁻¹ * ptVal x p l π') :
    (qmk d (iC (ptRes x p l ν)))⁻¹ * twoVal (qmk d (iC (x 0))) (qmk d (iC (x 1)))
      ((pre p l j π.2.1)⁻¹ * pre p l j π'.2.1) * qmk d (iC (ptRes x p l ν')) = target d z t := by
  subst hπ
  rw [← qmk_val_eq_target, hv, _root_.map_mul, _root_.map_inv, twoVal_pre, twoVal_pre, hν, hν']
  simp only [ptVal, hπ', basePre, _root_.map_mul, _root_.map_inv, mul_inv_rev, mul_assoc]

-- Aligned cut points give a path with approximate steps for each interval.
private theorem dev_of_alignedCut {d : FreeGroup (Fin r)} {V : Type} (posOf : V → Pt)
    (ι : Pt → V) (x : Env r) (p : ℕ → ℕ) (l : ℕ) (C : Cuts r) (z : Env r)
    (pt : Interval r → ℕ → Pt) (κ : Interval r → ℕ → V) (root : V) (long : ℕ → Bool)
    (start stop : ℕ → V) (lw : ℕ → FreeGroup (Fin 2)) (supp : Finset V) (P Q ε : ℤ) (hε : 0 ≤ ε)
    (h : AlignedCut posOf ι x p l C z pt κ root long start stop lw supp P Q ε) (e : Interval r)
    (he : e ∈ C.intervals) :
    Dev (SuppSteps P Q (2 * ε) (fun v => ptH p l P Q (posOf v)) supp)
      (fun v => qmk d (iC (ptRes x p l (posOf v))))
      (qmk d (iC (x 0))) (qmk d (iC (x 1))) long start stop lw z root root
      (bif e.2.1 then letterWord p l e.1 else (letterWord p l e.1)⁻¹) e.2.2 := by
  obtain ⟨hι, -, hall⟩ := h
  obtain ⟨hpts, h0, hn, hb0, hbn, hatoms⟩ := hall e he
  set n := e.2.2.length with hn_def
  set j := e.1
  set f : V → ℤ := fun v => ptH p l P Q (posOf v) with hf_def
  have hf : ∀ π, f (ι π) = ptH p l P Q π := fun π => by simp [f, hι]
  have key : ∀ k m, m + k = n → Dev (SuppSteps P Q (2 * ε) f supp)
      (fun v => qmk d (iC (ptRes x p l (posOf v)))) (qmk d (iC (x 0))) (qmk d (iC (x 1))) long
      start stop lw z (κ e m) (κ e n)
      ((pre p l j (pt e m).2.1)⁻¹ * pre p l j (pt e n).2.1) (e.2.2.drop m) := by
    intro k
    induction k with
    | zero =>
      intro m hm
      rw [Nat.add_zero] at hm
      subst hm
      rw [List.drop_length, inv_mul_cancel]
      exact .nil _
    | succ k ih =>
      intro m hm
      have hmn : m < n := by omega
      have IH := ih (m + 1) (by omega)
      obtain ⟨hval, hsupp, hlong⟩ := hatoms m hmn
      obtain ⟨hj1, hlen1, hres1, hh1, hs1⟩ := hpts m hmn.le
      obtain ⟨hj2, hlen2, hres2, hh2, hs2⟩ := hpts (m + 1) (by omega)
      rw [List.drop_eq_getElem_cons hmn]
      set t := e.2.2[m]
      have hword : (pre p l j (pt e m).2.1)⁻¹ * pre p l j (pt e n).2.1 =
          ((pre p l j (pt e m).2.1)⁻¹ * pre p l j (pt e (m + 1)).2.1) *
            ((pre p l j (pt e (m + 1)).2.1)⁻¹ * pre p l j (pt e n).2.1) := by group
      cases hL : isLongAtom long t with
      | true =>
        obtain ⟨⟨c | k', b⟩, ht⟩ : ∃ t' : Atom r, t = t' := ⟨t, rfl⟩
        · rw [ht] at hL
          simp [isLongAtom] at hL
        · rw [ht] at hL
          have hk : long k' = true := hL
          obtain ⟨e1, e2, e3⟩ := hlong k' b ht hk
          rw [hword, e3, e1, ht]
          rw [e2] at IH
          exact .long hk IH
      | false =>
        have hl : ∀ i, t.1 = .inr i → long i = false := by
          intro i hi
          simpa [isLongAtom, hi] using hL
        rw [hword]
        refine .short hl ?_ IH
        have hid := short_identity (d := d) x p l z t j hj1 hj2 hres1 hres2 hval
        rcases le_total (pt e m).2.1 (pt e (m + 1)).2.1 with hle | hle
        · set i₁ := (pt e m).2.1
          set i₂ := (pt e (m + 1)).2.1
          refine ⟨⟨fwdChain ι p l j i₁ (i₂ - i₁) (κ e (m + 1)), .inl ⟨⟨hs1, ?_, ?_⟩, ?_, ?_⟩⟩,
            hid⟩
          · intro q hq
            simp only [fwdChain, List.mem_append, List.mem_map, List.mem_range,
              List.mem_singleton] at hq
            rcases hq with ⟨t', ht', rfl⟩ | rfl
            · exact hsupp hL _ (by omega) (by omega)
            · exact hs2
          · have ha := asteps_fwdChain ι f p l P Q hf j hε hε (κ e (m + 1)) (i₂ - i₁) i₁
              (κ e m) (by omega) (by rw [ptH_congr p l P Q hj1]; exact hh1)
              (by rw [Nat.add_sub_cancel' hle, ptH_congr p l P Q hj2]; exact hh2)
            rwa [two_mul]
          · exact getLastD_fwdChain ι p l j i₁ (i₂ - i₁) _ _
          · rw [chainWord_fwdChain ι p l j i₁ (i₂ - i₁) _ (by omega), Nat.add_sub_cancel' hle]
        · set i₁ := (pt e m).2.1
          set i₂ := (pt e (m + 1)).2.1
          refine ⟨⟨fwdChain ι p l j i₂ (i₁ - i₂) (κ e m), .inr ⟨⟨hs2, ?_, ?_⟩, ?_, ?_⟩⟩, hid⟩
          · intro q hq
            simp only [fwdChain, List.mem_append, List.mem_map, List.mem_range,
              List.mem_singleton] at hq
            rcases hq with ⟨t', ht', rfl⟩ | rfl
            · exact hsupp hL _ (by omega) (by omega)
            · exact hs1
          · have ha := asteps_fwdChain ι f p l P Q hf j hε hε (κ e m) (i₁ - i₂) i₂
              (κ e (m + 1)) (by omega) (by rw [ptH_congr p l P Q hj2]; exact hh2)
              (by rw [Nat.add_sub_cancel' hle, ptH_congr p l P Q hj1]; exact hh1)
            rwa [two_mul]
          · exact getLastD_fwdChain ι p l j i₂ (i₁ - i₂) _ _
          · rw [chainWord_fwdChain ι p l j i₂ (i₁ - i₂) _ (by omega), Nat.add_sub_cancel' hle,
              mul_inv_rev, inv_inv]
  have hd := key n 0 (by omega)
  rw [List.drop_zero, h0, hn, hb0, hbn] at hd
  cases hdir : e.2.1 <;> simp only [hdir, Bool.cond_true, Bool.cond_false] at hd ⊢
  · rw [pre_zero, mul_one, pre_length] at hd
    exact hd
  · rw [pre_zero, inv_one, one_mul, pre_length] at hd
    exact hd

/-! ### Aligned cut points -/

-- Aligned cut points for some graph, with steps `P` and `Q` for which the heights of the finite set
-- `supp` can be made exact.
def AlignedData (x : Env r) (p : ℕ → ℕ) (l : ℕ) (C : Cuts r) (z : Env r) :
    Prop :=
  ∃ (V : Type) (posOf : V → Pt) (ι : Pt → V) (pt : Interval r → ℕ → Pt) (κ : Interval r → ℕ → V)
    (root : V) (long : ℕ → Bool) (start stop : ℕ → V) (lw : ℕ → FreeGroup (Fin 2))
    (supp : Finset V) (P Q k ε : ℤ),
    0 < P ∧ 0 < Q ∧ k * P ≡ 1 [ZMOD P + Q] ∧ (supp.card : ℤ) + 1 < P + Q ∧ 0 ≤ ε ∧
    CutNetwork.Gap P Q (2 * ε) supp.card ∧ root ∈ supp ∧
    (∀ v ∈ supp, -P ≤ ptH p l P Q (posOf v) ∧ ptH p l P Q (posOf v) ≤ Q) ∧
    AlignedCut posOf ι x p l C z pt κ root long start stop lw supp P Q ε

-- **Solution from aligned cut points.** If a cut equation has aligned data at a twist of a
-- solution, then it has a solution in the coordinate group.
theorem exists_coordCut_of_alignedData {d : FreeGroup (Fin r)} {x : Env r} (hx : CommSolves d x)
    {p : ℕ → ℕ} {l : ℕ} {C : Cuts r} {z : Env r} (h : AlignedData x p l C z) :
    ∃ Z : ℕ → FreeGroup (Fin r ⊕ Fin 2), CoordCut d C Z := by
  classical
  obtain ⟨V, posOf, ι, pt, κ, root, long, start, stop, lw, supp, P, Q, k, ε,
    hP, hQ, hk, hcard, hε, hgap, hrs, hband, hal⟩ := h
  have hpr : posOf root = (0, 0, 0) := hal.2.1
  let f : V → ℤ := fun v => ptH p l P Q (posOf v)
  let R : V → Fibre d := fun v => qmk d (iC (ptRes x p l (posOf v)))
  have hroot : f root = 0 := by simp [f, hpr, ptH, cheight]
  have hR : R root = 1 := by simp [R, hpr, ptRes, ← FreeGroup.one_eq_mk]
  let f' : {v // v ∈ supp} → ℤ := fun v => f v.1
  have hcard' : (Fintype.card {v // v ∈ supp} : ℤ) + 1 < P + Q := by simpa using hcard
  have hgap' : CutNetwork.Gap P Q (2 * ε) (Fintype.card {v // v ∈ supp}) := by
    simpa using hgap
  obtain ⟨g', hg0, hgb, hstep⟩ := CutNetwork.correct_heights (by omega) hgap' f' ⟨root, hrs⟩
    hroot (fun v => hband v.1 v.2)
  obtain ⟨S, hSa, hSb, hfits⟩ := CutNetwork.exists_strip hP hQ hk hcard' g' hgb
  let g : V → ℤ := fun v => if hv : v ∈ supp then g' ⟨v, hv⟩ else 0
  have hgr : g root = 0 := by
    simp only [g, hrs, ↓reduceDIte]
    exact hg0
  have hfits' : ∀ v, S.Fits (g v) := by
    intro v
    by_cases hv : v ∈ supp
    · simpa [g, hv] using hfits ⟨v, hv⟩
    · have h0 := hfits ⟨root, hrs⟩
      rw [hg0] at h0
      simpa [g, hv] using h0
  have hstep' : ∀ u ∈ supp, ∀ v ∈ supp, ∀ i j : ℤ, |i| + |j| ≤ 1 →
      |f v - f u - (i * P + j * Q)| ≤ 2 * ε → g v = g u + (i * P + j * Q) := by
    intro u hu v hv i j hij h
    have := hstep ⟨u, hu⟩ ⟨v, hv⟩ i j hij h
    simp only [g, hu, hv, ↓reduceDIte]
    exact this
  obtain ⟨α, β, hcw, hc⟩ := formal_pair hx p l
  exact production C S g hfits' R α β _ _ root long start stop lw z (letterWord p l) hc hgr hR hcw
    fun e he => (dev_of_alignedCut posOf ι x p l C z pt κ root long start stop lw supp P Q ε hε
      hal e he).mono (steps_of_suppSteps S hSa hSb f g supp hstep')

end MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal
