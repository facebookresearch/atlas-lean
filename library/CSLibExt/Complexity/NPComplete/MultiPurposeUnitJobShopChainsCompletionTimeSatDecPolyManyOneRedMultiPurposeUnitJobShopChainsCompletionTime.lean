/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTimeDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import Mathlib.Tactic.FinCases
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Fin.Basic

/-!
# SAT reduces to two-machine unit job shop with chains and total completion time

The reduction from SAT to three-coloring is followed by a shuffle construction. For each
vertex there are three color rows. Every edge and color gives a label shared by the two
endpoint rows and one filler row. The first pass through the labels enforces a proper coloring.
Binary blocks have positive balance at every nonempty proper prefix, so a shuffle cannot
split a block across boundaries in the target word.

A clock job reserves one machine in each slot of that word. A chain of unit jobs on the first
machine forces the clock to run without delay and gives all rows a deadline. The encoder builds
the resulting lists of unit operations using polynomially bounded iteration.

Before adding the clock job, `satClock` and `satRows` give a binary placement problem.
`satDec_iff_placement` characterizes its solutions, and `satWords_size` and `satWords_balanced`
apply even to rejected inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTime

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible
  IsMPMJobShopSchedule MPMWellFormed)

-- The finite index conversions below transport inequalities between definitionally equal rows.
set_option backward.isDefEq.respectTransparency false

private abbrev Word := List Bool
private abbrev JobId (ws : List Word) := Fin ws.length
private abbrev Pos (ws : List Word) (j : JobId ws) := Fin (ws.get j).length
private abbrev Cell (ws : List Word) := (j : JobId ws) × Pos ws j

private def bitAt {ws : List Word} (t : Cell ws) : Bool := (ws.get t.1).get t.2

private def unitOp (b : Bool) : ℕ × List ℕ := (1, [if b then 2 else 1])

private def shop (ws : List Word) (arcs : List (ℕ × ℕ)) (K : ℕ) :
    MultiPurposeUnitJobShopChainsCompletionTimeInstance :=
  ((2, ws.map (List.map unitOp), K), arcs)

private def jobId {ws : List Word} {arcs : List (ℕ × ℕ)} {K : ℕ}
    (j : JobId ws) : Fin (shop ws arcs K).1.2.1.length :=
  ⟨j, by simp [shop]⟩

private theorem opCount (ws : List Word) (arcs : List (ℕ × ℕ)) (K : ℕ)
    (j : Fin (shop ws arcs K).1.2.1.length) :
    ((shop ws arcs K).1.2.1.get j).length =
      (ws.get ⟨j, by simpa [shop] using j.isLt⟩).length := by
  have hj : j.val < ws.length := by simpa [shop] using j.isLt
  change ((ws.map (List.map unitOp))[j.val]).length = (ws[j.val]).length
  rw [List.getElem_map, List.length_map]

private def cellEquiv (ws : List Word) (arcs : List (ℕ × ℕ)) (K : ℕ) :
    Cell ws ≃ Operation (shop ws arcs K).1 where
  toFun t := ⟨jobId t.1, ⟨t.2, t.2.isLt.trans_eq (opCount ws arcs K (jobId t.1)).symm⟩⟩
  invFun t := ⟨⟨t.1, by simpa [shop] using t.1.isLt⟩,
    ⟨t.2, t.2.isLt.trans_eq (opCount ws arcs K t.1)⟩⟩
  left_inv := by rintro ⟨⟨j, hj⟩, ⟨k, hk⟩⟩; rfl
  right_inv := by rintro ⟨⟨j, hj⟩, ⟨k, hk⟩⟩; rfl

private theorem cellFields (ws : List Word) (arcs : List (ℕ × ℕ)) (K : ℕ)
    (t : Cell ws) :
    opLength (shop ws arcs K).1 (cellEquiv ws arcs K t) = 1 ∧
      eligible (shop ws arcs K).1 (cellEquiv ws arcs K t) =
        [if bitAt t then 2 else 1] := by
  rcases t with ⟨j, k⟩
  let o := ((ws.map (List.map unitOp))[j.val])[k.val]'(by
    have h := k.isLt
    change k.val < (ws[j.val]).length at h
    simpa only [List.getElem_map, List.length_map] using h)
  change o.1 = 1 ∧ o.2 = [if (ws[j.val])[k.val] then 2 else 1]
  simp only [o, List.getElem_map, unitOp, true_and]

private theorem formed_shop {ws : List Word} {arcs : List (ℕ × ℕ)} {K : ℕ}
    (hn : ∀ w ∈ ws, w ≠ []) (hr : ∀ e ∈ arcs, e.2 = e.1 + 1 ∧ e.2 < ws.length) :
    WellFormed (shop ws arcs K) := by
  have getOp : ∀ j ∈ (shop ws arcs K).1.2.1, ∀ o ∈ j, ∃ b, o = unitOp b := by
    intro j hj o ho
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hj
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ho
    exact ⟨b, rfl⟩
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hj
    simpa using hn w hw
  · intro j hj o ho
    obtain ⟨b, rfl⟩ := getOp j hj o ho
    simp [unitOp]
  · intro j hj o ho M hM
    obtain ⟨b, rfl⟩ := getOp j hj o ho
    cases b <;> simp_all [unitOp, shop]
  · intro j hj o ho
    obtain ⟨b, rfl⟩ := getOp j hj o ho
    rfl
  · intro e he
    have ⟨h, hb⟩ := hr e he
    simp only [shop, List.length_map]
    omega
  · intro e he f hf h
    exact Prod.ext h (by have := (hr e he).1; have := (hr f hf).1; omega)
  · intro e he f hf h
    exact Prod.ext (by have := (hr e he).1; have := (hr f hf).1; omega) h
  · intro j hj
    have increasing : ∀ {a b}, Arc (shop ws arcs K) a b → a < b := by
      intro a b h
      have := (hr _ h).1
      change a.val < b.val
      omega
    have hlt : ∀ {a b}, Relation.TransGen (Arc (shop ws arcs K)) a b → a < b := by
      intro a b h
      induction h with
      | single h => exact increasing h
      | tail _ h ih => exact ih.trans (increasing h)
    exact (lt_irrefl j) (hlt hj)

private def Timing (ws : List Word) (arcs : List (ℕ × ℕ)) (K : ℕ) : Prop :=
  ∃ s : Cell ws → ℕ, ∃ C : JobId ws → ℕ,
    (∀ t u, s t = s u → bitAt t = bitAt u → t = u) ∧
    (∀ j (k l : Pos ws j), k.val + 1 = l.val → s ⟨j, k⟩ < s ⟨j, l⟩) ∧
    (∀ j l, (j.val, l.val) ∈ arcs → ∀ (k : Pos ws j) (k' : Pos ws l),
      k.val + 1 = (ws.get j).length → k'.val = 0 → s ⟨j, k⟩ < s ⟨l, k'⟩) ∧
    (∀ j (k : Pos ws j), k.val + 1 = (ws.get j).length → C j = s ⟨j, k⟩ + 1) ∧
    ∑ j, C j ≤ K

private theorem shop_iff (ws : List Word) (arcs : List (ℕ × ℕ)) (K : ℕ) :
    MultiPurposeUnitJobShopChainsCompletionTimeFeasible (shop ws arcs K) ↔ Timing ws arcs K := by
  let e := cellEquiv ws arcs K
  let f : JobId ws ≃ Fin (shop ws arcs K).1.2.1.length :=
    finCongr (by simp [shop])
  have len (j : JobId ws) : ((shop ws arcs K).1.2.1.get (f j)).length =
      (ws.get j).length := opCount ws arcs K (f j)
  have field (t : Cell ws) :
      opLength (shop ws arcs K).1 (e t) = 1 ∧
        eligible (shop ws arcs K).1 (e t) = [if bitAt t then 2 else 1] :=
    cellFields ws arcs K t
  constructor
  · rintro ⟨a, s, ⟨ha, hm, hj⟩, harc, C, hc, hsum⟩
    have am (t : Cell ws) : a (e t) = if bitAt t then 2 else 1 := by
      simpa [(field t).2] using ha (e t)
    refine ⟨s ∘ e, C ∘ f, ?_, ?_, ?_, ?_, ?_⟩
    · intro t u ht hb
      by_contra hne
      have hh := hm (e t) (e u) (fun h => hne (e.injective h))
        ((am t).trans (hb ▸ (am u).symm))
      rw [(field t).1, (field u).1] at hh
      specialize hh (by decide) (by decide)
      change s (e t) = s (e u) at ht
      omega
    · intro j k l hk
      have h := hj (jobId j) (e ⟨j, k⟩).2 (e ⟨j, l⟩).2 hk.symm
      change s (e ⟨j, k⟩) + opLength _ (e ⟨j, k⟩) ≤ s (e ⟨j, l⟩) at h
      rw [(field ⟨j, k⟩).1] at h
      exact h
    · intro j l h k k' hk hk'
      have h' := harc (jobId j) (jobId l) h (e ⟨j, k⟩).2 (e ⟨l, k'⟩).2
        (hk.trans (len j).symm) hk'
      change s (e ⟨j, k⟩) + opLength _ (e ⟨j, k⟩) ≤ s (e ⟨l, k'⟩) at h'
      rw [(field ⟨j, k⟩).1] at h'
      exact h'
    · intro j k hk
      have h := hc (f j) (e ⟨j, k⟩).2 (hk.trans (len j).symm)
      change C (f j) = s (e ⟨j, k⟩) + opLength _ (e ⟨j, k⟩) at h
      rwa [(field ⟨j, k⟩).1] at h
    · change (∑ j, C (f j)) ≤ K
      rw [Equiv.sum_comp f C]
      exact hsum
  · rintro ⟨s, C, hm, hj, harc, hc, hsum⟩
    let a : Operation (shop ws arcs K).1 → ℕ := fun t => if bitAt (e.symm t) then 2 else 1
    refine ⟨a, s ∘ e.symm, ⟨?_, ?_, ?_⟩, ?_, C ∘ f.symm, ?_, ?_⟩
    · intro t
      obtain ⟨t, rfl⟩ := e.surjective t
      simp [a, (field t).2]
    · intro t u hne ha _ _
      obtain ⟨t, rfl⟩ := e.surjective t
      obtain ⟨u, rfl⟩ := e.surjective u
      simp only [a, e.symm_apply_apply] at ha
      have he : bitAt t = bitAt u := by
        cases ht : bitAt t <;> cases hu : bitAt u <;> simp_all
      have hne' : s t ≠ s u := fun h => hne (congrArg e (hm _ _ h he))
      simp only [Function.comp_apply, e.symm_apply_apply, (field t).1, (field u).1]
      omega
    · intro j k l hk
      obtain ⟨j', rfl⟩ := f.surjective j
      let k' : Pos ws j' := ⟨k, len j' ▸ k.isLt⟩
      let l' : Pos ws j' := ⟨l, len j' ▸ l.isLt⟩
      change (s ∘ e.symm) (e ⟨j', k'⟩) + opLength _ (e ⟨j', k'⟩) ≤
        (s ∘ e.symm) (e ⟨j', l'⟩)
      simpa [(field ⟨j', k'⟩).1] using hj j' k' l' hk.symm
    · intro j l h k k' hk hk'
      obtain ⟨j, rfl⟩ := f.surjective j
      obtain ⟨l, rfl⟩ := f.surjective l
      let p : Pos ws j := ⟨k, len j ▸ k.isLt⟩
      let q : Pos ws l := ⟨k', len l ▸ k'.isLt⟩
      change (s ∘ e.symm) (e ⟨j, p⟩) + opLength _ (e ⟨j, p⟩) ≤
        (s ∘ e.symm) (e ⟨l, q⟩)
      simpa [(field ⟨j, p⟩).1] using harc j l h p q (hk.trans (len j)) hk'
    · intro j k hk
      obtain ⟨j, rfl⟩ := f.surjective j
      let p : Pos ws j := ⟨k, len j ▸ k.isLt⟩
      change C (f.symm (f j)) = (s ∘ e.symm) (e ⟨j, p⟩) + opLength _ (e ⟨j, p⟩)
      simpa [(field ⟨j, p⟩).1] using hc j p (hk.trans (len j))
    · change (∑ j, C (f.symm j)) ≤ K
      rw [Equiv.sum_comp f.symm C]
      exact hsum


/-- A placement assigns distinct positions in `w` to all row entries, matching their letters
and preserving the order within each row. It need not use all positions of `w`. -/
@[expose] public def Placement {α : Type} (rows : List (List α)) (w : List α) : Prop :=
  ∃ f : ((j : Fin rows.length) × Fin (rows.get j).length) → Fin w.length,
    Function.Injective f ∧
    (∀ j, StrictMono fun k => f ⟨j, k⟩) ∧
    ∀ t, w.get (f t) = (rows.get t.1).get t.2

private def slack (w : Word) (rows : List Word) : ℕ := w.length * rows.length

private def tailCount (w : Word) (rows : List Word) : ℕ := 2 * (slack w rows + 1)

private def clockWords (w : Word) (rows : List Word) : List Word :=
  (w.map not :: List.replicate (tailCount w rows) [false]) ++ rows

private def clockArcs (w : Word) (rows : List Word) : List (ℕ × ℕ) :=
  (List.range (tailCount w rows)).map fun j => (j, j + 1)

private def budget (w : Word) (rows : List Word) : ℕ :=
  (∑ j : Fin (tailCount w rows + 1), (w.length + j.val)) + slack w rows

private def clockShop (w : Word) (rows : List Word) :=
  shop (clockWords w rows) (clockArcs w rows) (budget w rows)

private theorem clockWords_length (w : Word) (rows : List Word) :
    (clockWords w rows).length = tailCount w rows + 1 + rows.length := by
  simp [clockWords, Nat.add_right_comm]

private def clockId (w : Word) (rows : List Word) (j : Fin (tailCount w rows + 1)) :
    JobId (clockWords w rows) := ⟨j, by rw [clockWords_length]; omega⟩

private def rowId (w : Word) (rows : List Word) (j : JobId rows) :
    JobId (clockWords w rows) :=
  ⟨tailCount w rows + 1 + j, by rw [clockWords_length]; omega⟩

private theorem word_clockId (w : Word) (rows : List Word) (j : Fin (tailCount w rows + 1)) :
    (clockWords w rows).get (clockId w rows j) = if j.val = 0 then w.map not else [false] := by
  rcases j with ⟨_ | k, hk⟩
  · simp [clockWords, clockId, List.get_eq_getElem]
  · have h : k < tailCount w rows := by omega
    simp [clockWords, clockId, List.get_eq_getElem, List.getElem_append_left, h]

private theorem word_rowId (w : Word) (rows : List Word) (j : JobId rows) :
    (clockWords w rows).get (rowId w rows j) = rows.get j := by
  simp only [clockWords, rowId, List.get_eq_getElem]
  rw [List.getElem_append_right (by simp)]
  congr 1
  simp

private theorem clockLen (w : Word) (rows : List Word) :
    ((clockWords w rows).get (clockId w rows 0)).length = w.length := by
  rw [word_clockId]
  simp

private theorem tailLen (w : Word) (rows : List Word) (k : Fin (tailCount w rows)) :
    ((clockWords w rows).get (clockId w rows k.succ)).length = 1 := by
  rw [word_clockId]
  simp

private theorem rowLen (w : Word) (rows : List Word) (j : JobId rows) :
    ((clockWords w rows).get (rowId w rows j)).length = (rows.get j).length :=
  congrArg List.length (word_rowId w rows j)

private theorem get_eq_cast {α : Type} {a b : List α} (h : a = b) {i : ℕ}
    (ha : i < a.length) (hb : i < b.length) :
    a.get ⟨i, ha⟩ = b.get ⟨i, hb⟩ := by subst b; rfl

private def clockPos (w : Word) (rows : List Word) (k : Fin w.length) :
    Cell (clockWords w rows) :=
  ⟨clockId w rows 0, ⟨k, k.isLt.trans_eq (clockLen w rows).symm⟩⟩

private def tailPos (w : Word) (rows : List Word) (k : Fin (tailCount w rows)) :
    Cell (clockWords w rows) :=
  ⟨clockId w rows k.succ, ⟨0, Nat.zero_lt_one.trans_eq (tailLen w rows k).symm⟩⟩

private def rowPos (w : Word) (rows : List Word) (t : Cell rows) :
    Cell (clockWords w rows) :=
  ⟨rowId w rows t.1, ⟨t.2, t.2.isLt.trans_eq (rowLen w rows t.1).symm⟩⟩

private theorem bit_clockPos (w : Word) (rows : List Word) (k : Fin w.length) :
    bitAt (clockPos w rows k) = !(w.get k) := by
  have he : (clockWords w rows).get (clockId w rows 0) = w.map not := by
    rw [word_clockId]
    rfl
  refine (get_eq_cast he (i := k.val) (clockPos w rows k).2.isLt
    (by simpa only [List.length_map] using k.isLt)).trans ?_
  simp only [List.get_eq_getElem, List.getElem_map]

private theorem bit_tailPos (w : Word) (rows : List Word) (k : Fin (tailCount w rows)) :
    bitAt (tailPos w rows k) = false := by
  have he : (clockWords w rows).get (clockId w rows k.succ) = [false] := by
    rw [word_clockId]
    simp
  change ((clockWords w rows).get (clockId w rows k.succ)).get ⟨0, _⟩ = _
  rw [get_eq_cast he _ (by decide)]
  rfl

private theorem bit_rowPos (w : Word) (rows : List Word) (t : Cell rows) :
    bitAt (rowPos w rows t) = bitAt t := by
  exact get_eq_cast (word_rowId w rows t.1) _ t.2.isLt

private theorem sum_clockWords (w : Word) (rows : List Word) (C : JobId (clockWords w rows) → ℕ) :
    (∑ j, C j) = (∑ j, C (clockId w rows j)) + ∑ j, C (rowId w rows j) := by
  let e : Fin (tailCount w rows + 1 + rows.length) ≃ JobId (clockWords w rows) :=
    finCongr (clockWords_length w rows).symm
  rw [← Equiv.sum_comp e C, Fin.sum_univ_add]
  rfl

private theorem clockShop_formed {w : Word} {rows : List Word} (hw : w ≠ [])
    (hr : ∀ r ∈ rows, r ≠ []) : WellFormed (clockShop w rows) := by
  refine formed_shop ?_ ?_
  · intro v hv
    simp only [clockWords, List.mem_append, List.mem_cons] at hv
    rcases hv with (rfl | hm) | hm
    · simpa using hw
    · have he := List.eq_of_mem_replicate hm
      simp [he]
    · exact hr _ hm
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have := List.mem_range.mp hj
    rw [clockWords_length]
    exact ⟨rfl, by omega⟩

private theorem inc_fin {n : ℕ} {s : Fin n → ℕ}
    (h : ∀ i j : Fin n, i.val + 1 = j.val → s i < s j) :
    ∀ i j : Fin n, i ≤ j → s i + j.val ≤ s j + i.val := by
  intro i j hij
  have aux (v : ℕ) (hv : v < n) (hle : i.val ≤ v) :
      s i + v ≤ s ⟨v, hv⟩ + i.val := by
    induction v, hle using Nat.le_induction with
    | base => rfl
    | succ v hle ih =>
      have hlt : v < n := by omega
      have ha := ih hlt
      have hb := h ⟨v, hlt⟩ ⟨v + 1, hv⟩ rfl
      omega
  exact aux j.val j.isLt hij

private theorem delay_sum {M L S : ℕ} (hm : M = 2 * (S + 1)) {c : Fin (M + 1) → ℕ}
    (hc : ∀ j, L + j.val ≤ c j)
    (hs : ∑ j, c j ≤ (∑ j : Fin (M + 1), (L + j.val)) + S)
    (hi : ∀ i j, i ≤ j → c i + j.val ≤ c j + i.val)
    (j : Fin (M + 1)) (hj : j.val ≤ S + 1) : c j = L + j.val := by
  by_contra hn
  have hgt : L + j.val < c j := lt_of_le_of_ne (hc j) (Ne.symm hn)
  let extra (i : Fin (M + 1)) := c i - (L + i.val)
  have hsum : (∑ i, extra i) ≤ S := by
    have he : (∑ i, c i) =
        (∑ i : Fin (M + 1), (L + i.val)) + ∑ i, extra i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        have := hc i
        dsimp [extra]
        omega
    omega
  let e (i : Fin (S + 1)) : Fin (M + 1) := ⟨S + 1 + i.val, by omega⟩
  have hb : (∑ _i : Fin (S + 1), (1 : ℕ)) ≤ ∑ i, extra i := by
    refine Finset.sum_le_sum_of_injOn e ?_ (fun _ _ => Finset.mem_univ _) ?_
      (fun _ _ _ => Nat.zero_le _)
    · intro i _ k _ he
      apply Fin.ext
      have := congrArg Fin.val he
      dsimp [e] at this
      omega
    · intro i _
      have hle : j ≤ e i := hj.trans (Nat.le_add_right _ _)
      have := hi j (e i) hle
      dsimp [extra]
      omega
  simp at hb
  omega

private theorem cell_coords {ws : List Word} {t u : Cell ws}
    (hj : t.1.val = u.1.val) (hk : t.2.val = u.2.val) : t = u := by
  rcases t with ⟨i, k⟩
  rcases u with ⟨j, l⟩
  obtain rfl : i = j := Fin.ext hj
  obtain rfl : k = l := Fin.ext hk
  rfl

private theorem clock_cases (w : Word) (rows : List Word) (t : Cell (clockWords w rows)) :
    (∃ k, t = clockPos w rows k) ∨ (∃ k, t = tailPos w rows k) ∨
      ∃ u, t = rowPos w rows u := by
  have hj := t.1.isLt.trans_eq (clockWords_length w rows)
  by_cases h0 : t.1.val = 0
  · have he : t.1 = clockId w rows 0 := Fin.ext h0
    have hk := t.2.isLt.trans_eq
      ((congrArg (fun j => ((clockWords w rows).get j).length) he).trans (clockLen w rows))
    exact .inl ⟨⟨_, hk⟩, cell_coords h0 rfl⟩
  · by_cases hm : t.1.val ≤ tailCount w rows
    · let k : Fin (tailCount w rows) := ⟨t.1.val - 1, by omega⟩
      have hki : t.1.val = k.val + 1 := by dsimp [k]; omega
      have he : t.1 = clockId w rows k.succ := Fin.ext hki
      have hk := t.2.isLt.trans_eq
        ((congrArg (fun j => ((clockWords w rows).get j).length) he).trans (tailLen w rows k))
      exact .inr (.inl ⟨k, cell_coords hki (by change t.2.val = 0; omega)⟩)
    · let i : JobId rows := ⟨t.1.val - (tailCount w rows + 1), by omega⟩
      have hi : t.1.val = tailCount w rows + 1 + i.val := by dsimp [i]; omega
      have he : t.1 = rowId w rows i := Fin.ext hi
      have hk := t.2.isLt.trans_eq
        ((congrArg (fun j => ((clockWords w rows).get j).length) he).trans (rowLen w rows i))
      exact .inr (.inr ⟨⟨i, ⟨_, hk⟩⟩, cell_coords hi rfl⟩)

private theorem clockShop_sound {w : Word} {rows : List Word} (hw : w ≠ [])
    (hr : ∀ j : JobId rows, ∃ k : Pos rows j,
      k.val + 1 = (rows.get j).length ∧ bitAt ⟨j, k⟩ = false)
    (h : MultiPurposeUnitJobShopChainsCompletionTimeFeasible (clockShop w rows)) :
    Placement rows w := by
  obtain ⟨s, C, hsep, hcon, harc, hC, hsum⟩ := (shop_iff _ _ _).mp h
  let L := w.length
  let M := tailCount w rows
  let S := slack w rows
  let clock := clockPos w rows
  let tail := tailPos w rows
  let row := rowPos w rows
  let c (j : Fin (M + 1)) := C (clockId w rows j)
  have hL : 0 < L := List.length_pos_iff_ne_nil.mpr hw
  let last : Fin L := ⟨L - 1, by omega⟩
  have hlast : last.val + 1 = L := by dsimp [last]; omega
  have c0 : c 0 = s (clock last) + 1 :=
    hC _ _ (hlast.trans (clockLen w rows).symm)
  have cs (k : Fin M) : c k.succ = s (tail k) + 1 :=
    hC _ _ (tailLen w rows k).symm
  have incClock := inc_fin (s := s ∘ clock) fun i j h =>
    hcon _ _ _ h
  have hmono := inc_fin (s := c) (by
    intro i j hij
    have hi : i.val < M := by have := j.isLt; omega
    let k : Fin M := ⟨i.val, hi⟩
    obtain rfl : j = k.succ := Fin.ext hij.symm
    rw [cs]
    have ha : (i.val, i.val + 1) ∈ clockArcs w rows :=
      List.mem_map.mpr ⟨i.val, List.mem_range.mpr hi, rfl⟩
    rcases i with ⟨_ | i, hi'⟩
    · rw [show (⟨0, hi'⟩ : Fin (M + 1)) = 0 from rfl, c0]
      have hb := harc _ _ ha (clock last).2 (tail k).2
        (hlast.trans (clockLen w rows).symm) rfl
      exact Nat.succ_lt_succ hb
    · let l : Fin M := ⟨i, by omega⟩
      rw [show (⟨i + 1, hi'⟩ : Fin (M + 1)) = l.succ from rfl, cs]
      have hb := harc _ _ ha (tail l).2 (tail k).2
        (tailLen w rows l).symm rfl
      exact Nat.succ_lt_succ hb)
  have cLB (j : Fin (M + 1)) : L + j.val ≤ c j := by
    have h₀ := incClock ⟨0, hL⟩ last (by exact Nat.zero_le _)
    have h₁ := hmono 0 j (Fin.zero_le _)
    dsimp at h₀ h₁
    omega
  rw [sum_clockWords] at hsum
  change (∑ j, c j) + (∑ j, C (rowId w rows j)) ≤ budget w rows at hsum
  have hcSum : ∑ j, c j ≤ (∑ j : Fin (M + 1), (L + j.val)) + S :=
    (Nat.le_add_right _ _).trans hsum
  have hrigid (j : Fin (M + 1)) (hj : j.val ≤ S + 1) : c j = L + j.val :=
    delay_sum rfl cLB hcSum hmono j hj
  have clockTime (k : Fin L) : s (clock k) = k.val := by
    have hlow := incClock ⟨0, hL⟩ k (Nat.zero_le _)
    have hhigh := incClock k last (by change k.val ≤ L - 1; have := k.isLt; omega)
    have he := hrigid 0 (by simp)
    dsimp at hlow hhigh he
    omega
  have cRow (j : JobId rows) : C (rowId w rows j) ≤ S := by
    have hj := Finset.single_le_sum (f := fun j => C (rowId w rows j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hb := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => cLB i)
    change (∑ j, c j) + (∑ j, C (rowId w rows j)) ≤
      (∑ j : Fin (M + 1), (L + j.val)) + S at hsum
    omega
  have rowTime (t : Cell rows) : s (row t) < L := by
    obtain ⟨k, hk, hbit⟩ := hr t.1
    have hEnd := hC (rowId w rows t.1) (row ⟨t.1, k⟩).2
      (hk.trans (rowLen w rows t.1).symm)
    change C (rowId w rows t.1) = s (row ⟨t.1, k⟩) + 1 at hEnd
    have hEndBound := cRow t.1
    by_cases hlt : s (row ⟨t.1, k⟩) < L
    · have hinc := inc_fin (s := fun p => s (row ⟨t.1, p⟩))
        (fun i j hij => hcon _ _ _ hij) t.2 k
        (by change t.2.val ≤ k.val; have := t.2.isLt; omega)
      have hle : t.2.val ≤ k.val := by have := t.2.isLt; omega
      change s (row ⟨t.1, t.2⟩) < L
      omega
    · let i : Fin M := ⟨s (row ⟨t.1, k⟩) - L, by
        change s (row ⟨t.1, k⟩) - L < 2 * (S + 1)
        omega⟩
      have he := hrigid i.succ (by
        change s (row ⟨t.1, k⟩) - L + 1 ≤ S + 1
        omega)
      have ht : s (tail i) = s (row ⟨t.1, k⟩) := by
        rw [cs] at he
        change s (tail i) + 1 = L + (s (row ⟨t.1, k⟩) - L + 1) at he
        omega
      have hb : bitAt (tail i) = bitAt (row ⟨t.1, k⟩) := by
        simpa [tail, row, bit_tailPos, bit_rowPos] using hbit.symm
      have hEq := congrArg (fun u : Cell (clockWords w rows) => u.1.val)
        (hsep _ _ ht hb)
      have hil := i.isLt
      change i.val + 1 = M + 1 + t.1.val at hEq
      omega
  let f (t : Cell rows) : Fin L := ⟨s (row t), rowTime t⟩
  have hbit (t : Cell rows) : w.get (f t) = bitAt t := by
    by_contra hne
    have ha : bitAt (clock (f t)) = bitAt (row t) := by
      rw [bit_clockPos, bit_rowPos]
      cases h₁ : w.get (f t) <;> cases h₂ : bitAt t <;> simp_all
    have hb : s (clock (f t)) = s (row t) := clockTime _
    have he := congrArg (fun u : Cell (clockWords w rows) => u.1.val) (hsep _ _ hb ha)
    change 0 = M + 1 + t.1.val at he
    omega
  refine ⟨f, ?_, ?_, hbit⟩
  · intro t u ht
    have hb : bitAt (row t) = bitAt (row u) := by rw [bit_rowPos, bit_rowPos, ← hbit t, ht, hbit]
    have he := hsep (row t) (row u) (congrArg Fin.val ht) hb
    have hj := congrArg (fun v : Cell (clockWords w rows) => v.1.val) he
    have hk := congrArg (fun v : Cell (clockWords w rows) => v.2.val) he
    change M + 1 + t.1.val = M + 1 + u.1.val at hj
    exact cell_coords (by omega) hk
  · intro j i k hik
    have hi := inc_fin (s := fun p => s (row ⟨j, p⟩))
      (fun a b hab => hcon _ _ _ hab) i k hik.le
    change i.val < k.val at hik
    change s (row ⟨j, i⟩) < s (row ⟨j, k⟩)
    omega

private theorem clockShop_complete {w : Word} {rows : List Word} (hw : w ≠ [])
    (hn : ∀ r ∈ rows, r ≠ []) (h : Placement rows w) :
    MultiPurposeUnitJobShopChainsCompletionTimeFeasible (clockShop w rows) := by
  classical
  obtain ⟨f, hf, hinc, hbit⟩ := h
  apply (shop_iff _ _ _).mpr
  let L := w.length
  let M := tailCount w rows
  let p := clockPos w rows
  let q := tailPos w rows
  let r := rowPos w rows
  have hL : 0 < L := List.length_pos_iff_ne_nil.mpr hw
  let s (t : Cell (clockWords w rows)) : ℕ :=
    if t.1.val = 0 then t.2.val
    else if h₁ : t.1.val ≤ M then L + (t.1.val - 1)
    else
      let i : JobId rows := ⟨t.1.val - (M + 1), by
        have hi := t.1.isLt.trans_eq (clockWords_length w rows)
        omega⟩
      let k : Pos rows i := ⟨t.2.val, by
        have he : t.1 = rowId w rows i := Fin.ext (by dsimp [rowId, i]; omega)
        exact t.2.isLt.trans_eq (congrArg (fun j => ((clockWords w rows).get j).length) he |>.trans
          (congrArg List.length (word_rowId w rows i)))⟩
      (f ⟨i, k⟩).val
  have ps (k : Fin L) : s (p k) = k.val := rfl
  have qs (k : Fin M) : s (q k) = L + k.val := by
    have hk := k.isLt
    simp [s, q, tailPos, clockId, Fin.val_succ, Nat.succ_le_iff.mpr hk]
  have rs (t : Cell rows) : s (r t) = (f t).val := by
    have hm : ¬ M + 1 + t.1.val ≤ M := by omega
    have h0 : M + 1 + t.1.val ≠ 0 := by omega
    have hi : ((r t).1.val - (M + 1)) = t.1.val := by
      change M + 1 + t.1.val - (M + 1) = t.1.val
      omega
    dsimp only [s]
    rw [ite_eq_right (show (r t).1.val ≠ 0 from h0), dite_eq_right (show ¬ (r t).1.val ≤ M from hm)]
    exact congrArg (fun u : Cell rows => (f u).val) (cell_coords hi rfl)
  have nonempty (j : JobId (clockWords w rows)) : (clockWords w rows).get j ≠ [] := by
    have hj := List.get_mem (l := clockWords w rows) j
    unfold clockWords at hj ⊢
    simp only [List.mem_append, List.mem_cons] at hj
    rcases hj with (he | he) | he
    · rw [he]
      simpa using hw
    · rw [List.eq_of_mem_replicate he]
      simp
    · exact hn _ he
  let last (j : JobId (clockWords w rows)) : Pos (clockWords w rows) j :=
    ⟨((clockWords w rows).get j).length - 1, by
      have := List.length_pos_iff_ne_nil.mpr (nonempty j)
      omega⟩
  let C (j : JobId (clockWords w rows)) := s ⟨j, last j⟩ + 1
  refine ⟨s, C, ?_, ?_, ?_, ?_, ?_⟩
  · intro t u he hb
    rcases clock_cases w rows t with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases clock_cases w rows u with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [ps, ps] at he
      exact congrArg p (Fin.ext he)
    · rw [ps, qs] at he
      have := a.isLt
      omega
    · rw [ps, rs] at he
      have hab : a = f b := Fin.ext he
      rw [bit_clockPos, bit_rowPos, hab, hbit b] at hb
      change (!bitAt b) = bitAt b at hb
      cases h : bitAt b <;> rw [h] at hb <;> contradiction
    · rw [qs, ps] at he
      have := b.isLt
      omega
    · rw [qs, qs] at he
      exact congrArg q (Fin.ext (by omega))
    · rw [qs, rs] at he
      have := (f b).isLt
      omega
    · rw [rs, ps] at he
      have hab : f a = b := Fin.ext he
      rw [bit_rowPos, bit_clockPos, ← hab, hbit a] at hb
      change bitAt a = (!bitAt a) at hb
      cases h : bitAt a <;> rw [h] at hb <;> contradiction
    · rw [rs, qs] at he
      have := (f a).isLt
      omega
    · rw [rs, rs] at he
      exact congrArg r (hf (Fin.ext he))
  · intro j k k' he
    rcases clock_cases w rows (⟨j, k⟩ : Cell _) with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩
    · have hj := congrArg Sigma.fst ha
      have hlen : ((clockWords w rows).get j).length = L :=
        (congrArg (fun i => ((clockWords w rows).get i).length) hj).trans (clockLen w rows)
      let b : Fin L := ⟨k'.val, hlen ▸ k'.isLt⟩
      have hb : (⟨j, k'⟩ : Cell _) = p b := cell_coords (congrArg Fin.val hj) rfl
      rw [ha, hb, ps, ps]
      exact (congrArg (fun t : Cell (clockWords w rows) => t.2.val) ha ▸ he) ▸
        Nat.lt_succ_self a.val
    · have hj := congrArg Sigma.fst ha
      have hk := k.isLt
      have hk' := k'.isLt
      have hlen := (congrArg (fun i => ((clockWords w rows).get i).length) hj).trans
        (tailLen w rows a)
      have h₁ := hk.trans_eq hlen
      have h₂ := hk'.trans_eq hlen
      omega
    · have hj := congrArg Sigma.fst ha
      have hlen : ((clockWords w rows).get j).length = (rows.get a.1).length := by
        exact (congrArg (fun i => ((clockWords w rows).get i).length) hj).trans (rowLen w rows a.1)
      let b : Cell rows := ⟨a.1, ⟨k'.val, hlen ▸ k'.isLt⟩⟩
      have hb : (⟨j, k'⟩ : Cell _) = r b := cell_coords (congrArg Fin.val hj) rfl
      rw [ha, hb, rs, rs]
      apply hinc a.1
      have hak := congrArg (fun t : Cell (clockWords w rows) => t.2.val) ha
      change k.val = a.2.val at hak
      change a.2.val < k'.val
      omega
  · intro j l h k k' hk hk'
    obtain ⟨a, ha, hpair⟩ := List.mem_map.mp h
    have hM := List.mem_range.mp ha
    have hj : a = j.val := congrArg Prod.fst hpair
    have hl : a + 1 = l.val := congrArg Prod.snd hpair
    let b : Fin M := ⟨a, hM⟩
    have hto : (⟨l, k'⟩ : Cell _) = q b := cell_coords hl.symm hk'
    rw [hto, qs]
    cases a with
    | zero =>
      have hj' : j = clockId w rows 0 := Fin.ext hj.symm
      have hk' : k.val < L := by
        exact k.isLt.trans_eq
          ((congrArg (fun i => ((clockWords w rows).get i).length) hj').trans (clockLen w rows))
      let z : Fin L := ⟨k.val, hk'⟩
      rw [cell_coords (t := ⟨j, k⟩) (u := p z) hj.symm rfl, ps]
      exact hk'.trans_le (Nat.le_add_right _ _)
    | succ a =>
      let z : Fin M := ⟨a, by omega⟩
      have hj' : j = clockId w rows z.succ := Fin.ext hj.symm
      have hk0 : k.val = 0 := by
        have hlen := (congrArg (fun i => ((clockWords w rows).get i).length) hj').trans
          (tailLen w rows z)
        omega
      rw [cell_coords (t := ⟨j, k⟩) (u := q z) hj.symm hk0, qs]
      exact Nat.add_lt_add_left (Nat.lt_succ_self a) L
  · intro j k hk
    have he : k = last j := Fin.ext (by
      change k.val = ((clockWords w rows).get j).length - 1
      omega)
    rw [he]
  · rw [sum_clockWords]
    have ha (j : Fin (M + 1)) : C (clockId w rows j) = L + j.val := by
      cases j with
      | mk j hj =>
        cases j with
        | zero =>
          let k : Fin L := ⟨L - 1, by omega⟩
          have he : (⟨clockId w rows (⟨0, hj⟩ : Fin (M + 1)),
                last (clockId w rows ⟨0, hj⟩)⟩ : Cell _) = p k := by
            refine cell_coords ?_ ?_
            · rfl
            · change ((clockWords w rows).get (clockId w rows 0)).length - 1 = L - 1
              rw [clockLen]
          change s _ + 1 = _
          rw [he, ps]
          change L - 1 + 1 = L + 0
          omega
        | succ j =>
          let k : Fin M := ⟨j, by omega⟩
          have he : (⟨clockId w rows (⟨j + 1, hj⟩ : Fin (M + 1)),
                last (clockId w rows ⟨j + 1, hj⟩)⟩ : Cell _) = q k := by
            refine cell_coords ?_ ?_
            · rfl
            · change ((clockWords w rows).get (clockId w rows k.succ)).length - 1 = 0
              rw [tailLen]
          change s _ + 1 = _
          rw [he, qs]
          exact Nat.add_assoc L j 1
    have hb (j : JobId rows) : C (rowId w rows j) ≤ L := by
      let k : Pos rows j := ⟨(last (rowId w rows j)).val,
        (last (rowId w rows j)).isLt.trans_eq (congrArg List.length (word_rowId w rows j))⟩
      have he : (⟨rowId w rows j, last (rowId w rows j)⟩ : Cell _) = r ⟨j, k⟩ :=
        cell_coords rfl rfl
      change s _ + 1 ≤ L
      rw [he, rs]
      exact (f ⟨j, k⟩).isLt
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hb j)
    simpa [ha, budget, slack, L, M, Nat.mul_comm] using Nat.add_le_add_left hs
      (∑ j : Fin (M + 1), (L + j.val))


/-! ### Encoding a finite alphabet with binary blocks -/

private def width (D : ℕ) := 2 * (D + 2)

private def symbol (D a : ℕ) : Word :=
  List.replicate (min a D + 2) true ++ List.replicate 1 false ++
  List.replicate (D - min a D) true ++ List.replicate (D + 1) false

private def binary (D : ℕ) (v : List ℕ) : Word := v.flatMap (symbol D)

private theorem symbol_length (D a : ℕ) : (symbol D a).length = width D := by
  simp only [symbol, List.length_append, List.length_replicate, width]
  have := min_le_right a D
  omega

private theorem binary_length (D : ℕ) (v : List ℕ) :
    (binary D v).length = width D * v.length := by
  induction v with
  | nil => simp [binary]
  | cons a v ih =>
    change (symbol D a ++ binary D v).length = width D * (v.length + 1)
    rw [List.length_append, symbol_length, ih, Nat.mul_succ, Nat.add_comm]

private theorem symbol_at (D a r : ℕ) (hr : r < width D) :
    (symbol D a)[r]'((symbol_length D a).symm ▸ hr) =
      decide (r < D + 3 ∧ r ≠ min a D + 2) := by
  have hmin := min_le_right a D
  unfold symbol
  by_cases hlt : r < D + 3
  · rw [List.getElem_append_left (by simp; omega)]
    by_cases hlt' : r < min a D + 3
    · rw [List.getElem_append_left (by simp; omega)]
      by_cases he : r < min a D + 2
      · rw [List.getElem_append_left (by simpa using he)]
        simp [hlt, ne_of_lt he]
      · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt he)]
        have : r = min a D + 2 := by omega
        simp [this]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [hlt, show r ≠ min a D + 2 by omega]
  · rw [List.getElem_append_right (by simp; omega)]
    simp [hlt]

private theorem binary_at (D : ℕ) (v : List ℕ) (k r : ℕ) (hk : k < v.length)
    (hr : r < width D) :
    (binary D v)[width D * k + r]'(by
      rw [binary_length]
      have h := Nat.mul_le_mul_left (width D) (Nat.succ_le_of_lt hk)
      rw [Nat.mul_succ] at h
      omega) = decide (r < D + 3 ∧ r ≠ min v[k] D + 2) := by
  induction v generalizing k with
  | nil => simp at hk
  | cons a v ih =>
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      have ha : r < (symbol D a ++ binary D v).length := by
        rw [List.length_append, symbol_length]
        omega
      change (symbol D a ++ binary D v)[r]'ha = _
      rw [List.getElem_append_left ((symbol_length D a).symm ▸ hr)]
      exact symbol_at _ _ _ hr
    | succ k =>
      have he : width D * (k + 1) + r = (symbol D a).length + (width D * k + r) := by
        rw [symbol_length, Nat.mul_succ]
        omega
      have h₁ : k < v.length := by simpa using hk
      have h₂ : width D * k + r < (binary D v).length := by
        rw [binary_length]
        have h := Nat.mul_le_mul_left (width D) (Nat.succ_le_of_lt h₁)
        rw [Nat.mul_succ] at h
        omega
      have h₃ : width D * (k + 1) + r < (symbol D a ++ binary D v).length := by
        rw [he, List.length_append]
        omega
      change (symbol D a ++ binary D v)[width D * (k + 1) + r]'h₃ = _
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_cons_succ]
      have h₄ : width D * (k + 1) + r - (symbol D a).length = width D * k + r := by
        omega
      exact (congrArg (fun j : Fin (binary D v).length => (binary D v).get j)
        (Fin.ext h₄)).trans (ih k h₁)

private def charge (b : Bool) : ℤ := if b then 1 else -1

private def balance (v : Word) : ℤ := (v.map charge).sum

private theorem balance_append (a b : Word) : balance (a ++ b) = balance a + balance b := by
  simp [balance]

private theorem symbol_balance (D a t : ℕ) (ht : t ≤ width D) :
    0 ≤ balance ((symbol D a).take t) ∧
      (balance ((symbol D a).take t) = 0 ↔ t = 0 ∨ t = width D) := by
  have hm := min_le_right a D
  have br (b : Bool) (n : ℕ) : balance (List.replicate n b) = (n : ℤ) * charge b := by
    simp [balance, List.sum_replicate]
  simp only [symbol, List.take_append, List.length_append, List.length_replicate,
    List.take_replicate, balance_append, br, charge, Bool.false_eq_true, ↓reduceIte, mul_one,
    mul_neg, width] at ht ⊢
  omega

private theorem binary_prefix (D : ℕ) (v : List ℕ) (t : ℕ) (ht : t ≤ (binary D v).length) :
    0 ≤ balance ((binary D v).take t) ∧
      (balance ((binary D v).take t) = 0 ↔ width D ∣ t) := by
  induction v generalizing t with
  | nil =>
    have : t = 0 := by simpa [binary] using ht
    subst t
    simp [balance]
  | cons a v ih =>
    have hl := symbol_length D a
    change t ≤ (symbol D a ++ binary D v).length at ht
    change 0 ≤ balance ((symbol D a ++ binary D v).take t) ∧
      (balance ((symbol D a ++ binary D v).take t) = 0 ↔ _)
    by_cases h : t ≤ width D
    · rw [List.take_append_of_le_length (h.trans_eq hl.symm)]
      rw [(symbol_balance D a t h).2]
      refine ⟨(symbol_balance D a t h).1, ?_⟩
      constructor
      · rintro (rfl | rfl) <;> simp
      · rintro ⟨k, rfl⟩
        cases k with
        | zero => simp
        | succ k =>
          right
          rw [Nat.mul_succ] at h ⊢
          omega
    · have hs := (symbol_balance D a (width D) le_rfl).2.mpr (Or.inr rfl)
      rw [← hl, List.take_length] at hs
      rw [List.take_append, List.take_of_length_le (by omega), hl, balance_append, hs, zero_add]
      rw [(ih _ (by simp only [List.length_append, hl] at ht; omega)).2]
      refine ⟨(ih _ (by simp only [List.length_append, hl] at ht; omega)).1, ?_⟩
      have he : width D + (t - width D) = t := by omega
      conv_rhs => rw [← he]
      exact Nat.dvd_add_iff_right (Nat.dvd_refl (width D))

private theorem binary_balanced (D : ℕ) (v : List ℕ) :
    (binary D v).count true = (binary D v).count false := by
  have count (w : Word) : balance w = (w.count true : ℤ) - w.count false := by
    induction w with
    | nil => simp [balance]
    | cons b w ih =>
      change charge b + balance w = _
      cases b <;> simp [ih, charge] <;> omega
  have h := (binary_prefix D v _ le_rfl).2.mpr (by rw [binary_length]; exact dvd_mul_right _ _)
  rw [List.take_length, count] at h
  omega

private theorem balance_take_sum (v : Word) (t : ℕ) :
    balance (v.take t) = ∑ k : Fin v.length, if k.val < t then charge (v.get k) else 0 := by
  classical
  induction v generalizing t with
  | nil => simp [balance]
  | cons b v ih =>
    cases t with
    | zero => simp [balance]
    | succ t =>
      rw [List.take_succ_cons]
      change _ = ∑ k : Fin (v.length + 1), _
      rw [Fin.sum_univ_succ]
      simp only [balance, List.map_cons, List.sum_cons, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte,
        List.get_cons_zero, Fin.val_succ, Nat.succ_lt_succ_iff]
      simpa [balance] using congrArg (charge b + ·) (ih t)

private theorem monotone_cut {m n : ℕ} (f : Fin m → Fin n) (hf : StrictMono f) (t : ℕ) :
    ∃ c ≤ m, ∀ k, (f k).val < t ↔ k.val < c := by
  by_cases h : ∃ i : Fin m, t ≤ (f i).val
  · have he : ∃ i : ℕ, ∃ hi : i < m, t ≤ (f ⟨i, hi⟩).val := by
      obtain ⟨i, hi⟩ := h
      exact ⟨_, i.isLt, hi⟩
    let c := Nat.find he
    obtain ⟨hc, hfc⟩ := Nat.find_spec he
    refine ⟨c, hc.le, fun k => ⟨?_, ?_⟩⟩
    · intro hk
      by_contra hn
      exact (not_le_of_gt hk) (hfc.trans (hf.monotone (show (⟨c, hc⟩ : Fin m) ≤ k from
        le_of_not_gt hn)))
    · intro hk
      have hn := Nat.find_min he hk
      exact lt_of_not_ge (fun hge => hn ⟨k.isLt, hge⟩)
  · refine ⟨m, le_rfl, fun k => ⟨fun _ => k.isLt, fun _ => lt_of_not_ge fun hk => h ⟨k, hk⟩⟩⟩

private theorem prefix_preserved {rows : List Word} {w : Word}
    (f : Cell rows ≃ Fin w.length) (hbit : ∀ t, w.get (f t) = bitAt t)
    (t : ℕ) (c : JobId rows → ℕ)
    (hc : ∀ j (k : Pos rows j), (f ⟨j, k⟩).val < t ↔ k.val < c j) :
    balance (w.take t) = ∑ j : JobId rows, balance ((rows.get j).take (c j)) := by
  classical
  rw [balance_take_sum, ← Equiv.sum_comp f, Fintype.sum_sigma]
  simp only [balance_take_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hbit, ← if_congr (hc j k) rfl rfl]
  rfl

private abbrev Letter (rs : List (List ℕ)) := (j : Fin rs.length) × Fin (rs.get j).length

private def symbolAt {rs : List (List ℕ)} (t : Letter rs) : ℕ :=
  (rs.get t.1).get t.2

/-- The number of positions in a family of rows is the sum of its row lengths. -/
public theorem row_card {α : Type} (rows : List (List α)) :
    Fintype.card ((j : Fin rows.length) × Fin (rows.get j).length) =
      (rows.map List.length).sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, ← List.sum_ofFn]
  congr 1
  simpa only [List.ofFn_get, Function.comp_def] using
    (List.map_ofFn (f := rows.get) (g := List.length)).symm

private theorem surj_of_size {α β : Type} [Fintype α] [Fintype β] {f : α → β}
    (h : Fintype.card α = Fintype.card β) (hf : Function.Injective f) :
    Function.Surjective f :=
  (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq h)).mp hf

private def binRows (D : ℕ) (rs : List (List ℕ)) := rs.map (binary D)

private def binId (D : ℕ) {rs : List (List ℕ)} (j : Fin rs.length) : JobId (binRows D rs) :=
  ⟨j, by simp [binRows]⟩

private theorem binRow_get (D : ℕ) {rs : List (List ℕ)} (j : Fin rs.length) :
    (binRows D rs).get (binId D j) = binary D (rs.get j) := by
  simp [binRows, binId, List.get_eq_getElem]

private def blockPos (D : ℕ) {v : List ℕ} (k : Fin v.length) (r : Fin (width D)) :
    Fin (binary D v).length :=
  ⟨width D * k.val + r.val, by
    rw [binary_length]
    have h := Nat.mul_le_mul_left (width D) (Nat.succ_le_of_lt k.isLt)
    rw [Nat.mul_succ] at h
    exact (Nat.add_lt_add_left r.isLt _).trans_le h⟩

private def binCell (D : ℕ) {rs : List (List ℕ)} (t : Letter rs)
    (r : Fin (width D)) : Cell (binRows D rs) :=
  ⟨binId D t.1, ⟨(blockPos D t.2 r).val,
    (binRow_get D t.1).symm ▸ (blockPos D t.2 r).isLt⟩⟩

private theorem bit_binCell (D : ℕ) {rs : List (List ℕ)} (t : Letter rs) (r : Fin (width D)) :
    bitAt (binCell D t r) = decide (r.val < D + 3 ∧ r.val ≠ min (symbolAt t) D + 2) := by
  change ((binRows D rs).get (binId D t.1)).get _ = _
  refine (get_eq_cast (binRow_get D t.1) _ (blockPos D t.2 r).isLt).trans ?_
  exact binary_at D (rs.get t.1) t.2.val r.val t.2.isLt r.isLt

private theorem width_pos (D : ℕ) : 0 < width D := by simp [width]

private theorem block_arith {d i j k l : ℕ} (hk : k < d) (hl : l < d) :
    d * i + k < d * j + l ↔ i < j ∨ i = j ∧ k < l := by
  have hs (h : i < j) : d * i + k < d * j + l := by
    have hp := Nat.mul_le_mul_left d (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hp
    omega
  have ht (h : j < i) : d * j + l < d * i + k := by
    have hp := Nat.mul_le_mul_left d (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hp
    omega
  rcases lt_trichotomy i j with h | rfl | h
  · exact iff_of_true (hs h) (.inl h)
  · simp
  · exact iff_of_false (not_lt_of_gt (ht h)) (by omega)

private theorem blocks_surj (D : ℕ) {v : List ℕ} (k : Fin (binary D v).length) :
    ∃ (i : Fin v.length) (r : Fin (width D)), k = blockPos D i r := by
  have h := k.isLt.trans_eq (binary_length D v)
  have hd := width_pos D
  let i : Fin v.length := ⟨k.val / width D, (Nat.div_lt_iff_lt_mul hd).mpr (by
    simpa [Nat.mul_comm] using h)⟩
  let r : Fin (width D) := ⟨k.val % width D, Nat.mod_lt _ hd⟩
  exact ⟨i, r, Fin.ext ((Nat.mod_add_div _ _).symm.trans (Nat.add_comm _ _))⟩

private theorem binCells_surj (D : ℕ) {rs : List (List ℕ)} (t : Cell (binRows D rs)) :
    ∃ u r, t = binCell D u r := by
  let j : Fin rs.length := ⟨t.1.val, by simpa [binRows] using t.1.isLt⟩
  have hj : t.1 = binId D j := Fin.ext rfl
  have h := t.2.isLt.trans_eq ((congrArg (fun i => ((binRows D rs).get i).length) hj).trans
    (congrArg List.length (binRow_get D j)))
  obtain ⟨k, r, he⟩ := blocks_surj D (v := rs.get j) ⟨t.2.val, h⟩
  exact ⟨⟨j, k⟩, r, cell_coords rfl (congrArg (fun p => p.val) he)⟩

private theorem binary_forward (D : ℕ) {rs : List (List ℕ)} {v : List ℕ}
    (h : Placement rs v) : Placement (binRows D rs) (binary D v) := by
  classical
  obtain ⟨f, hi, hm, hb⟩ := h
  have unique {t u : Letter rs} {k l : Fin (width D)}
      (he : binCell D t k = binCell D u l) : t = u ∧ k = l := by
    rcases t with ⟨j, a⟩
    rcases u with ⟨j', b⟩
    have hj := congrArg (fun t : Cell (binRows D rs) => t.1.val) he
    obtain rfl : j = j' := Fin.ext hj
    have hV := congrArg (fun t : Cell (binRows D rs) => t.2.val) he
    change width D * a.val + k.val = width D * b.val + l.val at hV
    have h₁ := (block_arith k.isLt l.isLt).not.mp (not_lt_of_ge hV.ge)
    have h₂ := (block_arith l.isLt k.isLt).not.mp (not_lt_of_ge hV.le)
    obtain rfl : a = b := Fin.ext (by omega)
    exact ⟨rfl, Fin.ext (by omega)⟩
  let dec (a : Cell (binRows D rs)) : Letter rs × Fin (width D) :=
    let t := (binCells_surj D a).choose
    (t, (binCells_surj D a).choose_spec.choose)
  have hd (t : Letter rs) (k : Fin (width D)) : dec (binCell D t k) = (t, k) := by
    have h := (binCells_surj D (binCell D t k)).choose_spec.choose_spec
    exact Prod.ext (unique h.symm).1 (unique h.symm).2
  let g (a : Cell (binRows D rs)) := blockPos D (f (dec a).1) (dec a).2
  have hg (t : Letter rs) (k : Fin (width D)) : g (binCell D t k) = blockPos D (f t) k := by
    simp [g, hd]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro t u h
    obtain ⟨a, k, rfl⟩ := binCells_surj D t
    obtain ⟨b, l, rfl⟩ := binCells_surj D u
    rw [hg, hg] at h
    have he := congrArg Fin.val h
    change width D * (f a).val + k.val = width D * (f b).val + l.val at he
    have h₁ := (block_arith k.isLt l.isLt).not.mp (not_lt_of_ge he.ge)
    have h₂ := (block_arith l.isLt k.isLt).not.mp (not_lt_of_ge he.le)
    obtain rfl : a = b := hi (Fin.ext (by omega))
    obtain rfl : k = l := Fin.ext (by omega)
    rfl
  · intro j k l h
    obtain ⟨a, a', ha⟩ := binCells_surj D ⟨j, k⟩
    obtain ⟨b, b', hb⟩ := binCells_surj D ⟨j, l⟩
    change g ⟨j, k⟩ < g ⟨j, l⟩
    rw [ha, hb, hg, hg]
    have hj : a.1 = b.1 := Fin.ext
      ((congrArg (fun t : Cell (binRows D rs) => t.1.val) ha).symm.trans
        (congrArg (fun t : Cell (binRows D rs) => t.1.val) hb))
    have hak := congrArg (fun t : Cell (binRows D rs) => t.2.val) ha
    have hbk := congrArg (fun t : Cell (binRows D rs) => t.2.val) hb
    have h' : width D * a.2.val + a'.val < width D * b.2.val + b'.val := by
      change k.val = width D * a.2.val + a'.val at hak
      change l.val = width D * b.2.val + b'.val at hbk
      rwa [← hak, ← hbk]
    change width D * (f a).val + a'.val < width D * (f b).val + b'.val
    rw [block_arith a'.isLt b'.isLt]
    rcases (block_arith a'.isLt b'.isLt).mp h' with hh | ⟨he, he'⟩
    · left
      rcases a with ⟨i, u⟩
      rcases b with ⟨i', v⟩
      obtain rfl : i = i' := hj
      exact hm i hh
    · have heq : a = b := by
        rcases a with ⟨i, u⟩
        rcases b with ⟨i', v⟩
        obtain rfl : i = i' := hj
        obtain rfl : u = v := Fin.ext he
        rfl
      exact .inr ⟨congrArg (fun t => (f t).val) heq, he'⟩
  · intro t
    obtain ⟨a, k, rfl⟩ := binCells_surj D t
    change (binary D v).get (g (binCell D a k)) = bitAt (binCell D a k)
    rw [hg, bit_binCell]
    have h := binary_at D v (f a).val k.val (f a).isLt k.isLt
    change (binary D v).get (blockPos D (f a) k) =
      decide (k.val < D + 3 ∧ k.val ≠ min (v.get (f a)) D + 2) at h
    rw [h, hb a]
    rfl

private theorem binary_size (D : ℕ) {rs : List (List ℕ)} {v : List ℕ}
    (hsize : (rs.map List.length).sum = v.length) :
    ((binRows D rs).map List.length).sum = (binary D v).length := by
  rw [binary_length, ← hsize, ← List.sum_map_mul_left]
  simp only [binRows, List.map_map]
  congr 1
  exact List.map_congr_left fun _ _ => binary_length D _

private theorem binary_backward (D : ℕ) {rs : List (List ℕ)} {v : List ℕ}
    (hsize : (rs.map List.length).sum = v.length)
    (hrows : ∀ a ∈ rs.flatten, a ≤ D) (hword : ∀ a ∈ v, a ≤ D)
    (h : Placement (binRows D rs) (binary D v)) : Placement rs v := by
  classical
  obtain ⟨f, hf, hm, hb⟩ := h
  let d := width D
  have hd : 0 < d := width_pos D
  have hcard : Fintype.card (Cell (binRows D rs)) = Fintype.card (Fin (binary D v).length) := by
    rw [row_card, Fintype.card_fin, binary_size D hsize]
  let e := Equiv.ofBijective f ⟨hf, surj_of_size hcard hf⟩
  have cut (n : ℕ) (hn : n ≤ v.length) :
      ∃ c : JobId (binRows D rs) → ℕ,
        (∀ j, d ∣ c j) ∧ ∀ j (k : Pos (binRows D rs) j),
          (f ⟨j, k⟩).val < d * n ↔ k.val < c j := by
    choose c hle hcut using fun j => monotone_cut (fun k => f ⟨j, k⟩) (hm j) (d * n)
    have hp (j : JobId (binRows D rs)) :
        0 ≤ balance (((binRows D rs).get j).take (c j)) ∧
          (balance (((binRows D rs).get j).take (c j)) = 0 ↔ d ∣ c j) := by
      let j' : Fin rs.length := ⟨j, by simpa [binRows] using j.isLt⟩
      have he : j = binId D j' := Fin.ext rfl
      have hj := hle j
      rw [he, binRow_get] at hj ⊢
      exact binary_prefix D (rs.get j') _ hj
    have hs := prefix_preserved e hb (d * n) c hcut
    have hz := (binary_prefix D v (d * n) (by
      rw [binary_length]
      exact Nat.mul_le_mul_left d hn)).2.mpr (dvd_mul_right _ _)
    rw [hz, eq_comm, Fintype.sum_eq_zero_iff_of_nonneg (fun j => (hp j).1)] at hs
    exact ⟨c, fun j => (hp j).2.mp (congrFun hs j), hcut⟩
  let first : Fin d := ⟨0, hd⟩
  have approx (t : Letter rs) :
      ∃ k : Fin v.length, ∀ r : Fin d, (f (binCell D t r)).val = d * k.val + r.val := by
    obtain ⟨k, r, hk⟩ := blocks_surj D (v := v) (f (binCell D t first))
    let z (i : Fin d) := (f (binCell D t i)).val
    have hfirst : z first = d * k.val + r.val := congrArg Fin.val hk
    have hinc : StrictMono z := by
      intro i j hij
      apply hm (binId D t.1)
      change d * t.2.val + i.val < d * t.2.val + j.val
      exact Nat.add_lt_add_left hij _
    obtain ⟨c, hdiv, hcut⟩ := cut (k.val + 1) (Nat.succ_le_of_lt k.isLt)
    have hstart : d * t.2.val < c (binId D t.1) := by
      have h := (hcut _ (binCell D t first).2).mp (by
        change z first < d * (k.val + 1)
        rw [hfirst, Nat.mul_succ]
        exact Nat.add_lt_add_left r.isLt _)
      simpa [binCell, blockPos, first, d] using h
    obtain ⟨m, hcm⟩ := hdiv (binId D t.1)
    have htm : t.2.val < m := by
      rw [hcm] at hstart
      exact (Nat.mul_lt_mul_left hd).mp hstart
    have hup (i : Fin d) : z i < d * (k.val + 1) := (hcut _ (binCell D t i).2).mpr (by
      change d * t.2.val + i.val < c (binId D t.1)
      rw [hcm]
      exact (block_arith i.isLt hd).mpr (.inl htm))
    let last : Fin d := ⟨d - 1, by omega⟩
    have hLast : z last < d * k.val + d := by simpa [Nat.mul_succ] using hup last
    have hdis := inc_fin (s := z) fun i j hij => hinc (by change i.val < j.val; omega)
    refine ⟨k, fun i => ?_⟩
    have h₀ := hdis first i (Nat.zero_le _)
    have h₁ := hdis i last (by change i.val ≤ d - 1; have := i.isLt; omega)
    change z first + i.val ≤ z i + 0 at h₀
    change z i + (d - 1) ≤ z last + i.val at h₁
    change z i = d * k.val + i.val
    omega
  choose g hg using approx
  refine ⟨g, ?_, ?_, ?_⟩
  · intro t u he
    have eq : f (binCell D t first) = f (binCell D u first) :=
      Fin.ext ((hg t first).trans (he ▸ (hg u first).symm))
    have ht := hf eq
    rcases t with ⟨j, k⟩
    rcases u with ⟨l, p⟩
    obtain rfl : j = l := Fin.ext (congrArg (fun t : Cell (binRows D rs) => t.1.val) ht)
    have he := congrArg (fun t : Cell (binRows D rs) => t.2.val) ht
    change d * k.val + 0 = d * p.val + 0 at he
    have ee : k = p := Fin.ext (Nat.eq_of_mul_eq_mul_left hd (by simpa using he))
    subst p
    rfl
  · intro j k l hkl
    have hlt : (f (binCell D ⟨j, k⟩ first)).val < (f (binCell D ⟨j, l⟩ first)).val := by
      apply hm (binId D j)
      change d * k.val + 0 < d * l.val + 0
      exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hkl hd) _
    rw [hg, hg, (by rfl : first.val = 0), Nat.add_zero, Nat.add_zero] at hlt
    exact (Nat.mul_lt_mul_left hd).mp hlt
  · intro t
    have ha := hrows (symbolAt t)
      (List.mem_flatten.mpr ⟨rs.get t.1, List.get_mem _ _, List.get_mem _ _⟩)
    have hg' := hword (v.get (g t)) (List.get_mem _ _)
    let j : Fin d := ⟨symbolAt t + 2, by dsimp [d, width]; omega⟩
    have hEq : f (binCell D t j) = blockPos D (g t) j := Fin.ext (hg t j)
    have he := hb (binCell D t j)
    change (binary D v).get (f (binCell D t j)) = bitAt (binCell D t j) at he
    rw [hEq, bit_binCell] at he
    have hv := binary_at D v (g t).val j.val (g t).isLt j.isLt
    change (binary D v).get (blockPos D (g t) j) =
      decide (j.val < D + 3 ∧ j.val ≠ min (v.get (g t)) D + 2) at hv
    rw [hv, min_eq_left ha, min_eq_left hg'] at he
    have hj : j.val < D + 3 := by dsimp [j]; omega
    simp only [hj, true_and] at he
    have hj' : j.val = symbolAt t + 2 := rfl
    have hat : symbolAt t = v.get (g t) := by
      simpa [hj'] using he
    exact hat.symm

private theorem binary_nonempty {D : ℕ} {v : List ℕ} (h : v ≠ []) : binary D v ≠ [] := by
  intro he
  have hlen := binary_length D v
  rw [he, List.length_nil] at hlen
  exact h (List.length_eq_zero_iff.mp ((Nat.mul_eq_zero.mp hlen.symm).resolve_left
    (width_pos D).ne'))

private theorem binRows_last {D : ℕ} {rs : List (List ℕ)} (hn : ∀ r ∈ rs, r ≠ [])
    (i : JobId (binRows D rs)) :
    ∃ k : Pos (binRows D rs) i,
      k.val + 1 = ((binRows D rs).get i).length ∧ bitAt ⟨i, k⟩ = false := by
  have hs : Function.Surjective (binId D (rs := rs)) := fun i =>
    ⟨⟨i, by simpa [binRows] using i.isLt⟩, Fin.ext rfl⟩
  obtain ⟨j, rfl⟩ := hs i
  have hj : 0 < (rs.get j).length := List.length_pos_iff_ne_nil.mpr (hn _ (List.get_mem _ _))
  let p : Fin (rs.get j).length := ⟨(rs.get j).length - 1, by omega⟩
  let q : Fin (width D) := ⟨width D - 1, by have := width_pos D; omega⟩
  refine ⟨(binCell D ⟨j, p⟩ q).2, ?_, ?_⟩
  · change width D * p.val + q.val + 1 = ((binRows D rs).get (binId D j)).length
    rw [binRow_get, binary_length]
    change width D * ((rs.get j).length - 1) + (width D - 1) + 1 =
      width D * (rs.get j).length
    have he : (rs.get j).length - 1 + 1 = (rs.get j).length := by omega
    nth_rw 2 [← he]
    rw [Nat.mul_succ]
    have := width_pos D
    omega
  · change bitAt (binCell D ⟨j, p⟩ q) = false
    rw [bit_binCell]
    have he : ¬ q.val < D + 3 := by dsimp [q, width]; omega
    simp [he]


/-! ### Two passes through the labels of a three-coloring instance -/

private def choiceRows {U R : ℕ} (candidates : Fin U → Fin 3 → Fin R) : List (List ℕ) :=
  List.ofFn fun i =>
    ((List.finRange U).filter fun a => decide (∃ c, candidates a c = i)).map Fin.val

private def choiceWord (U : ℕ) : List ℕ :=
  List.ofFn fun p : Fin (3 * U) => if p.val < U then p.val else (p.val - U) / 2

private def choiceId {U R : ℕ} {cand : Fin U → Fin 3 → Fin R} (i : Fin R) :
    Fin (choiceRows cand).length := ⟨i, by simp [choiceRows]⟩

private theorem choiceRow_get {U R : ℕ} (cand : Fin U → Fin 3 → Fin R) (i : Fin R) :
    (choiceRows cand).get (choiceId i) =
      ((List.finRange U).filter fun a => decide (∃ c, cand a c = i)).map Fin.val := by
  simp [choiceRows, choiceId, List.get_eq_getElem]

private theorem choiceRow_mem {U R : ℕ} (cand : Fin U → Fin 3 → Fin R)
    (i : Fin R) (a : ℕ) :
    a ∈ (choiceRows cand).get (choiceId i) ↔ ∃ (h : a < U) (c : Fin 3), cand ⟨a, h⟩ c = i := by
  rw [choiceRow_get]
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    obtain ⟨c, hc⟩ := of_decide_eq_true (List.mem_filter.mp hb).2
    exact ⟨b.isLt, c, hc⟩
  · rintro ⟨ha, c, hc⟩
    exact List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_filter.mpr
      ⟨List.mem_finRange _, decide_eq_true ⟨c, hc⟩⟩, rfl⟩

private theorem choiceRow_increasing {U R : ℕ} {cand : Fin U → Fin 3 → Fin R}
    (i : Fin (choiceRows cand).length) : StrictMono ((choiceRows cand).get i).get := by
  have hs : Function.Surjective (choiceId (cand := cand)) := fun i =>
    ⟨⟨i, by simpa [choiceRows] using i.isLt⟩, Fin.ext rfl⟩
  obtain ⟨j, rfl⟩ := hs i
  have hs : (List.finRange U).Pairwise (· < ·) := by
    rw [List.pairwise_iff_get]
    simp
  have hp : ((choiceRows cand).get (choiceId j)).Pairwise (· < ·) := by
    rw [choiceRow_get, List.pairwise_map]
    exact hs.filter _
  exact fun _ _ h => List.pairwise_iff_get.mp hp _ _ h

private def choiceSlot (U : ℕ) (a : Fin U) (c : Fin 3) : Fin (choiceWord U).length :=
  ⟨if c.val = 0 then a.val else U + 2 * a.val + (c.val - 1), by
    have ha := a.isLt
    have hc := c.isLt
    simp only [choiceWord, List.length_ofFn]
    split <;> omega⟩

private theorem choiceSlot_at {U : ℕ} (a : Fin U) (c : Fin 3) :
    (choiceWord U).get (choiceSlot U a c) = a.val := by
  have ha := a.isLt
  have hc := c.isLt
  simp only [choiceWord, choiceSlot, List.get_eq_getElem, List.getElem_ofFn]
  split_ifs <;> omega

private theorem choiceWord_at {U : ℕ} (k : Fin (choiceWord U).length) :
    (choiceWord U).get k = if k.val < U then k.val else (k.val - U) / 2 := by
  simp [choiceWord, List.get_eq_getElem]

private theorem slot_inj {U : ℕ} {a b : Fin U} {c d : Fin 3}
    (he : choiceSlot U a c = choiceSlot U b d) : a = b ∧ c = d := by
  have hab := Fin.ext ((choiceSlot_at a c).symm.trans (he ▸ choiceSlot_at b d))
  subst b
  have := congrArg Fin.val he
  dsimp [choiceSlot] at this
  have := c.isLt
  have := d.isLt
  exact ⟨rfl, Fin.ext (by split_ifs at * <;> omega)⟩

private theorem candidates_for_letter {U R : ℕ} {cand : Fin U → Fin 3 → Fin R}
    (t : Letter (choiceRows cand)) :
    ∃ (h : symbolAt t < U) (c : Fin 3), t.1.val = (cand ⟨symbolAt t, h⟩ c).val := by
  let i : Fin R := ⟨t.1.val, by simpa [choiceRows] using t.1.isLt⟩
  have hi : t.1 = choiceId i := Fin.ext rfl
  have h := List.get_mem (l := (choiceRows cand).get t.1) t.2
  change symbolAt t ∈ _ at h
  rw [hi] at h
  obtain ⟨ha, c, h⟩ := (choiceRow_mem cand i _).mp h
  exact ⟨ha, c, congrArg Fin.val h.symm⟩

private theorem letter_for_candidate {U R : ℕ} (cand : Fin U → Fin 3 → Fin R)
    (a : Fin U) (c : Fin 3) :
    ∃ t : Letter (choiceRows cand), symbolAt t = a.val ∧ t.1 = choiceId (cand a c) := by
  have h := (choiceRow_mem cand (cand a c) a.val).mpr ⟨a.isLt, c, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
  exact ⟨⟨_, i⟩, hi, rfl⟩

private theorem letter_unique {U R : ℕ} {cand : Fin U → Fin 3 → Fin R}
    {t u : Letter (choiceRows cand)} (h : t.1 = u.1) (he : symbolAt t = symbolAt u) :
    t = u := by
  rcases t with ⟨t, i⟩
  rcases u with ⟨u, j⟩
  obtain rfl : t = u := h
  obtain rfl : i = j := (choiceRow_increasing t).injective he
  rfl

private noncomputable def letterEquiv {U R : ℕ} (cand : Fin U → Fin 3 → Fin R)
    (h : ∀ a, Function.Injective (cand a)) : (Fin U × Fin 3) ≃ Letter (choiceRows cand) :=
  Equiv.ofBijective (fun p => (letter_for_candidate cand p.1 p.2).choose) (by
    have spec (a : Fin U) (c : Fin 3) := (letter_for_candidate cand a c).choose_spec
    constructor
    · rintro ⟨a, c⟩ ⟨b, d⟩ he
      have hab : a = b := Fin.ext ((spec a c).1.symm.trans
        ((congrArg symbolAt he).trans (spec b d).1))
      subst b
      have hcd := ((spec a c).2.symm.trans (congrArg Sigma.fst he)).trans (spec a d).2
      exact Prod.ext rfl (h a (Fin.ext (congrArg (fun j => j.val) hcd)))
    · intro t
      obtain ⟨ht, c, hc⟩ := candidates_for_letter t
      let a : Fin U := ⟨symbolAt t, ht⟩
      exact ⟨(a, c), letter_unique (by apply Fin.ext; rw [(spec a c).2]; exact hc.symm)
        (spec a c).1⟩)

private theorem choice_size {U R : ℕ} (cand : Fin U → Fin 3 → Fin R)
    (h : ∀ a, Function.Injective (cand a)) :
    ((choiceRows cand).map List.length).sum = (choiceWord U).length := by
  rw [← row_card, ← Fintype.card_congr (letterEquiv cand h)]
  simp [choiceWord, Nat.mul_comm]

private theorem choice_complete {U R : ℕ} {cand : Fin U → Fin 3 → Fin R}
    (hi : ∀ a, Function.Injective (cand a)) (sel : Fin R → Prop)
    (hc : ∀ a, ∃! c, sel (cand a c)) :
    Placement (choiceRows cand) (choiceWord U) := by
  classical
  let e := letterEquiv cand hi
  let decode (t : Letter (choiceRows cand)) := e.symm t
  have fields (t : Letter (choiceRows cand)) :
      symbolAt t = (decode t).1.val ∧ t.1 = choiceId (cand (decode t).1 (decode t).2) := by
    have h := (letter_for_candidate cand (decode t).1 (decode t).2).choose_spec
    change symbolAt (e (decode t)) = _ ∧ (e (decode t)).1 = _ at h
    simpa only [decode, Equiv.apply_symm_apply] using h
  let c (a : Fin U) : Fin 3 := (hc a).choose
  let p (a : Fin U) := Equiv.swap (c a) 0
  have phase (a : Fin U) (b : Fin 3) : (p a b).val = 0 ↔ sel (cand a b) := by
    change (p a b).val = (0 : Fin 3).val ↔ _
    rw [← Fin.ext_iff]
    constructor
    · intro he
      have : b = c a := (p a).injective (he.trans (Equiv.swap_apply_left _ _).symm)
      rw [this]
      exact (hc a).choose_spec.1
    · intro he
      rw [(hc a).choose_spec.2 _ he]
      exact Equiv.swap_apply_left _ _
  let f (t : Letter (choiceRows cand)) :=
    let a := decode t
    choiceSlot U a.1 (p a.1 a.2)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro t u he
    obtain ⟨ha, hb⟩ := slot_inj he
    apply e.symm.injective
    refine Prod.ext ha ((p (decode t).1).injective ?_)
    simpa only [← ha] using hb
  · intro j k l hkl
    let t : Letter (choiceRows cand) := ⟨j, k⟩
    let u : Letter (choiceRows cand) := ⟨j, l⟩
    let a := decode t
    let b := decode u
    have hrow : cand a.1 a.2 = cand b.1 b.2 :=
      Fin.ext (congrArg (fun j => j.val) ((fields t).2.symm.trans (fields u).2))
    have hx : a.1.val < b.1.val := by
      rw [← (fields t).1, ← (fields u).1]
      exact choiceRow_increasing j hkl
    have hsel : sel (cand a.1 a.2) ↔ sel (cand b.1 b.2) := by rw [hrow]
    have hp := (phase a.1 a.2).trans (hsel.trans (phase b.1 b.2).symm)
    have ha := (p a.1 a.2).isLt
    have hb := (p b.1 b.2).isLt
    change (choiceSlot U a.1 (p a.1 a.2)).val < (choiceSlot U b.1 (p b.1 b.2)).val
    simp only [choiceSlot]
    split_ifs <;> omega
  · intro t
    rw [choiceSlot_at]
    exact (fields t).1.symm

private theorem choice_first {U R : ℕ} {cand : Fin U → Fin 3 → Fin R}
    (hi : ∀ a, Function.Injective (cand a))
    {f : Letter (choiceRows cand) → Fin (choiceWord U).length} (hf : Function.Injective f)
    (hb : ∀ t, (choiceWord U).get (f t) = symbolAt t) :
    (∀ a : Fin U, ∃ t, symbolAt t = a.val ∧ (f t).val < U) ∧
    ∀ t u, symbolAt t = symbolAt u → (f t).val < U → (f u).val < U → t = u := by
  have he := surj_of_size (f := f) (by rw [row_card, Fintype.card_fin, choice_size cand hi]) hf
  constructor
  · intro a
    obtain ⟨t, ht⟩ := he (choiceSlot U a 0)
    refine ⟨t, ?_, ?_⟩
    · rw [← hb, ht, choiceSlot_at]
    · simp [ht, choiceSlot]
  · intro t u he ht hu
    apply hf
    apply Fin.ext
    simpa only [← hb t, ← hb u, choiceWord_at, ite_eq_left ht, ite_eq_left hu] using he


open Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)

private def endpoint (n : ℕ) (hn : 0 < n) (e : ℕ × ℕ) (right : Bool) : Fin n :=
  ⟨(if right then e.2 else e.1) % n, Nat.mod_lt _ hn⟩

private def vertexRow {n m : ℕ} (j : Fin n) (c : Fin 3) : Fin (3 * (n + m)) :=
  ⟨3 * j.val + c.val, by have := j.isLt; have := c.isLt; omega⟩

private def edgeRow {n m : ℕ} (j : Fin m) (c : Fin 3) : Fin (3 * (n + m)) :=
  ⟨3 * n + 3 * j.val + c.val, by have := j.isLt; have := c.isLt; omega⟩

private def vertexLabel {n m : ℕ} (j : Fin n) : Fin (3 * m + n) :=
  ⟨3 * m + j.val, by have := j.isLt; omega⟩

private def edgeLabel {n m : ℕ} (e : Fin m) (c : Fin 3) : Fin (3 * m + n) :=
  ⟨3 * e.val + c.val, by have := e.isLt; have := c.isLt; omega⟩

private def graphCandidate (n : ℕ) (hn : 0 < n) (es : List (ℕ × ℕ))
    (a : Fin (3 * es.length + n)) (c : Fin 3) : Fin (3 * (n + es.length)) :=
  if h : a.val < 3 * es.length then
    let e : Fin es.length := ⟨a.val / 3, by omega⟩
    let k : Fin 3 := ⟨a.val % 3, by omega⟩
    if c.val = 2 then edgeRow e k
    else vertexRow (endpoint n hn (es.get e) (c.val = 1)) k
  else vertexRow ⟨a.val - 3 * es.length, by have := a.isLt; omega⟩ c

private theorem candidate_vertex {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ))
    (j : Fin n) (c : Fin 3) :
    graphCandidate n hn es (vertexLabel j) c = vertexRow j c := by
  apply Fin.ext
  simp [graphCandidate, vertexLabel, vertexRow]

private theorem candidate_edge {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ))
    (e : Fin es.length) (k c : Fin 3) :
    graphCandidate n hn es (edgeLabel e k) c =
      if c.val = 2 then edgeRow e k
      else vertexRow (endpoint n hn (es.get e) (c.val = 1)) k := by
  have he := e.isLt
  have hk := k.isLt
  have heq : (⟨(3 * e.val + k.val) / 3, by omega⟩ : Fin es.length) = e :=
    Fin.ext (by dsimp; omega)
  have hc : (⟨(3 * e.val + k.val) % 3, by omega⟩ : Fin 3) = k :=
    Fin.ext (by dsimp; omega)
  simp only [graphCandidate, edgeLabel, show 3 * e.val + k.val < 3 * es.length by omega,
    ↓reduceDIte, heq, hc]

private theorem graph_label_cases {n m : ℕ} (a : Fin (3 * m + n)) :
    (∃ v, a = vertexLabel v) ∨ ∃ e c, a = edgeLabel e c := by
  have ha := a.isLt
  by_cases h : a.val < 3 * m
  · exact .inr ⟨⟨a.val / 3, by omega⟩, ⟨a.val % 3, by omega⟩, Fin.ext (by
      change a.val = 3 * (a.val / 3) + a.val % 3
      omega)⟩
  · exact .inl ⟨⟨a.val - 3 * m, by omega⟩, Fin.ext (by
      change a.val = 3 * m + (a.val - 3 * m)
      omega)⟩

private theorem candidate_inj {n : ℕ} (hn : 0 < n) {es : List (ℕ × ℕ)}
    (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ a, Function.Injective (graphCandidate n hn es a) := by
  intro a c d he
  rcases graph_label_cases a with ⟨j, rfl⟩ | ⟨e, k, rfl⟩
  · rw [candidate_vertex, candidate_vertex] at he
    apply Fin.ext
    have := congrArg Fin.val he
    dsimp [vertexRow] at this
    omega
  · rw [candidate_edge, candidate_edge] at he
    have ⟨ha, hb, hne⟩ := hv (es.get e) (List.get_mem _ _)
    simp only [List.get_eq_getElem] at ha hb hne
    have hc := congrArg (fun i => i.val) he
    clear he
    have he := e.isLt
    fin_cases c <;> fin_cases d <;>
      simp [vertexRow, edgeRow, endpoint, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hc ⊢ <;>
      omega

private theorem graphRows_nonempty {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ)) :
    ∀ row ∈ choiceRows (graphCandidate n hn es), row ≠ [] := by
  intro row hr
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
  let j : Fin (3 * (n + es.length)) := ⟨i.val, by simpa [choiceRows] using i.isLt⟩
  have hi : i = choiceId j := Fin.ext rfl
  rw [hi]
  have hj := j.isLt
  by_cases hv : j.val < 3 * n
  · let v : Fin n := ⟨j.val / 3, by omega⟩
    let c : Fin 3 := ⟨j.val % 3, by omega⟩
    have he : vertexRow (m := es.length) v c = j := Fin.ext (by
      change 3 * (j.val / 3) + j.val % 3 = j.val
      omega)
    have hm := (choiceRow_mem (graphCandidate n hn es) j (vertexLabel (m := es.length) v).val).mpr
      ⟨(vertexLabel (m := es.length) v).isLt, c, by rw [candidate_vertex, he]⟩
    exact List.ne_nil_of_mem hm
  · let e : Fin es.length := ⟨(j.val - 3 * n) / 3, by omega⟩
    let c : Fin 3 := ⟨(j.val - 3 * n) % 3, by omega⟩
    have he : edgeRow (n := n) e c = j := Fin.ext (by
      change 3 * n + 3 * ((j.val - 3 * n) / 3) + (j.val - 3 * n) % 3 = j.val
      omega)
    have hm := (choiceRow_mem (graphCandidate n hn es) j (edgeLabel (n := n) e c).val).mpr
      ⟨(edgeLabel (n := n) e c).isLt, 2, by rw [candidate_edge]; simpa using he⟩
    exact List.ne_nil_of_mem hm

private theorem graph_placement {n : ℕ} (hn : 0 < n) {es : List (ℕ × ℕ)}
    (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    Placement (choiceRows (graphCandidate n hn es)) (choiceWord (3 * es.length + n)) ↔
      ∃ color, ColProper color es := by
  classical
  let cand := graphCandidate n hn es
  let U := 3 * es.length + n
  have hi := candidate_inj hn hv
  constructor
  · rintro ⟨f, hf, hm, hb⟩
    obtain ⟨exist, uniq⟩ := choice_first hi hf hb
    have endOf (v : Fin n) : ∃ c : Fin 3, ∃ t : Letter (choiceRows cand),
        t.1 = choiceId (vertexRow v c) ∧ symbolAt t = (vertexLabel (m := es.length) v).val ∧
          (f t).val < U := by
      let a := vertexLabel (m := es.length) v
      obtain ⟨t, ht, hft⟩ := exist a
      obtain ⟨h, c, hcan⟩ := candidates_for_letter t
      have he : (⟨symbolAt t, h⟩ : Fin U) = a := Fin.ext ht
      rw [he, candidate_vertex] at hcan
      exact ⟨c, t, Fin.ext hcan, ht, hft⟩
    choose col terminal htrow htlabel htphase using endOf
    let color (v : ℕ) := if h : v < n then col ⟨v, h⟩ else 0
    refine ⟨color, fun e he hc => ?_⟩
    obtain ⟨a, rfl⟩ := List.mem_iff_get.mp he
    have ⟨hu, hw, hdiff⟩ := hv (es.get a) (List.get_mem _ _)
    change es[a.val].1 < n at hu
    change es[a.val].2 < n at hw
    let u : Fin n := ⟨(es.get a).1, hu⟩
    let w : Fin n := ⟨(es.get a).2, hw⟩
    have heq : col u = col w := by simpa [color, hu, hw, u, w] using hc
    let x := edgeLabel (n := n) a (col u)
    have mem (j : Fin n) (i : Fin 3) (h : cand x i = vertexRow j (col j)) :
        ∃ t : Letter (choiceRows cand), t.1 = (terminal j).1 ∧ symbolAt t = x.val := by
      obtain ⟨t, h₁, h₂⟩ := letter_for_candidate cand x i
      exact ⟨t, h₂.trans (h ▸ (htrow j).symm), h₁⟩
    obtain ⟨t, ht, htx⟩ := mem u 0 (by
      simp [cand, x, candidate_edge, endpoint, Nat.mod_eq_of_lt hu, u])
    obtain ⟨s, hs, hsx⟩ := mem w 1 (by
      simp [cand, x, candidate_edge, endpoint, Nat.mod_eq_of_lt hw, w, heq])
    have early (j : Fin n) (b : Letter (choiceRows cand)) (hr : b.1 = (terminal j).1)
        (hb : symbolAt b = x.val) : (f b).val < U := by
      have hl : symbolAt b < symbolAt (terminal j) := by
        rw [hb, htlabel]
        have := a.isLt
        have := (col u).isLt
        change 3 * a.val + (col u).val < 3 * es.length + j.val
        omega
      rcases b with ⟨i, p⟩
      rcases hterm : terminal j with ⟨i', p'⟩
      obtain rfl : i = i' := hr.trans (congrArg Sigma.fst hterm)
      rw [hterm] at hl
      have hp : p < p' := (choiceRow_increasing i).lt_iff_lt.mp hl
      exact (show (f ⟨i, p⟩).val < (f ⟨i, p'⟩).val from hm i hp).trans
        (hterm ▸ htphase j)
    have heq' := uniq t s (htx.trans hsx.symm) (early u t ht htx) (early w s hs hsx)
    have hj := congrArg Fin.val ((htrow u).symm.trans (ht.symm.trans
      ((congrArg Sigma.fst heq').trans (hs.trans (htrow w)))))
    change 3 * u.val + (col u).val = 3 * w.val + (col w).val at hj
    have : u.val = w.val := by rw [heq] at hj; omega
    exact hdiff this
  · rintro ⟨color, hc⟩
    let sel (i : Fin (3 * (n + es.length))) : Prop :=
      if i.val < 3 * n then color (i.val / 3) = ⟨i.val % 3, by omega⟩
      else
        let e := es[(i.val - 3 * n) / 3]!
        let k : Fin 3 := ⟨(i.val - 3 * n) % 3, by omega⟩
        color e.1 ≠ k ∧ color e.2 ≠ k
    have sv (j : Fin n) (k : Fin 3) :
        sel (vertexRow j k) ↔ color j.val = k := by
      have hj := j.isLt
      have hk := k.isLt
      simp [sel, vertexRow, show 3 * j.val + k.val < 3 * n by omega,
        show (3 * j.val + k.val) / 3 = j.val by omega,
        show (3 * j.val + k.val) % 3 = k.val by omega]
    have se (e : Fin es.length) (k : Fin 3) :
        sel (edgeRow e k) ↔ color (es.get e).1 ≠ k ∧ color (es.get e).2 ≠ k := by
      have hk := k.isLt
      simp [sel, edgeRow, List.get_eq_getElem, e.isLt,
        show ¬ 3 * n + 3 * e.val + k.val < 3 * n by omega,
        show (3 * n + 3 * e.val + k.val - 3 * n) / 3 = e.val by omega,
        show (3 * n + 3 * e.val + k.val - 3 * n) % 3 = k.val by omega]
    apply choice_complete hi sel
    intro a
    rcases graph_label_cases a with ⟨j, rfl⟩ | ⟨e, k, rfl⟩
    · simp only [candidate_vertex, sv]
      exact ⟨color j.val, rfl, fun _ h => h.symm⟩
    · have ⟨hu, hw, _⟩ := hv (es.get e) (List.get_mem _ _)
      have hne := hc (es.get e) (List.get_mem _ _)
      simp only [List.get_eq_getElem] at hu hw hne
      have left : sel (cand (edgeLabel e k) 0) ↔ color (es.get e).1 = k := by
        simpa [cand, candidate_edge, endpoint, Nat.mod_eq_of_lt hu] using
          sv (endpoint n hn (es.get e) false) k
      have right : sel (cand (edgeLabel e k) 1) ↔ color (es.get e).2 = k := by
        simpa [cand, candidate_edge, endpoint, Nat.mod_eq_of_lt hw] using
          sv (endpoint n hn (es.get e) true) k
      have fill : sel (cand (edgeLabel e k) 2) ↔
          color (es.get e).1 ≠ k ∧ color (es.get e).2 ≠ k := by
        simpa [cand, candidate_edge] using se e k
      by_cases hl : color (es.get e).1 = k
      · refine ⟨0, left.mpr hl, fun j hj => ?_⟩
        fin_cases j
        · rfl
        · exact (hne (hl.trans (right.mp hj).symm)).elim
        · exact ((fill.mp hj).1 hl).elim
      · by_cases hr : color (es.get e).2 = k
        · refine ⟨1, right.mpr hr, fun j hj => ?_⟩
          fin_cases j
          · exact (hl (left.mp hj)).elim
          · rfl
          · exact ((fill.mp hj).2 hr).elim
        · refine ⟨2, fill.mpr ⟨hl, hr⟩, fun j hj => ?_⟩
          fin_cases j
          · exact (hl (left.mp hj)).elim
          · exact (hr (right.mp hj)).elim
          · rfl


private def graphShop (n : ℕ) (es : List (ℕ × ℕ)) :
    MultiPurposeUnitJobShopChainsCompletionTimeInstance :=
  let D := 3 * es.length + (n + 1)
  clockShop (binary D (choiceWord D))
    (binRows D (choiceRows (graphCandidate (n + 1) (Nat.succ_pos _) es)))

private theorem graphWords_correct (n : ℕ) (es : List (ℕ × ℕ))
    (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let D := 3 * es.length + (n + 1)
    let w := binary D (choiceWord D)
    let rows := binRows D (choiceRows (graphCandidate (n + 1) (Nat.succ_pos n) es))
    (w ≠ [] ∧ (∀ r ∈ rows, r ≠ []) ∧ (rows.map List.length).sum = w.length) ∧
    (col3Dec (encodeE n es) = true ↔ Placement rows w) ∧
    ∀ j : JobId rows, ∃ k : Pos rows j,
      k.val + 1 = (rows.get j).length ∧ bitAt ⟨j, k⟩ = false := by
  let D := 3 * es.length + (n + 1)
  let cand := graphCandidate (n + 1) (Nat.succ_pos n) es
  let rs := choiceRows cand
  let v := choiceWord D
  have hv' (e : ℕ × ℕ) (he : e ∈ es) : e.1 < n + 1 ∧ e.2 < n + 1 ∧ e.1 ≠ e.2 :=
    ⟨(hv e he).1.trans (Nat.lt_succ_self _), (hv e he).2.1.trans (Nat.lt_succ_self _),
      (hv e he).2.2⟩
  have hn : ∀ r ∈ rs, r ≠ [] := graphRows_nonempty _ _
  have hw : v ≠ [] := by
    intro h
    have he := congrArg List.length h
    simp [v, D, choiceWord] at he
  have hbin : ∀ r ∈ binRows D rs, r ≠ [] := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact binary_nonempty (hn q hq)
  have hsize := choice_size cand (candidate_inj (Nat.succ_pos n) hv')
  have hrange (a : ℕ) (ha : a ∈ rs.flatten) : a ≤ D := by
    obtain ⟨r, hr, ha⟩ := List.mem_flatten.mp ha
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    let j : Fin (3 * (n + 1 + es.length)) :=
      ⟨i.val, by simpa [rs, choiceRows] using i.isLt⟩
    have he : i = choiceId j := Fin.ext rfl
    rw [he] at ha
    exact ((choiceRow_mem cand j a).mp ha).choose.le
  have hwrange (a : ℕ) (ha : a ∈ v) : a ≤ D := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    rw [choiceWord_at]
    have hi := i.isLt
    simp only [v, choiceWord, List.length_ofFn] at hi
    split <;> omega
  refine ⟨⟨binary_nonempty hw, hbin, binary_size D hsize⟩, ?_, binRows_last hn⟩
  rw [col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hv]
  constructor
  · exact fun h => binary_forward D ((graph_placement (Nat.succ_pos n) hv').mpr h.2)
  · exact fun h => ⟨fun e he => ⟨(hv e he).1, (hv e he).2.1⟩,
      (graph_placement (Nat.succ_pos n) hv').mp (binary_backward D hsize hrange hwrange h)⟩

private theorem graphShop_correct (n : ℕ) (es : List (ℕ × ℕ))
    (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (graphShop n es) ∧
      col3Dec (encodeE n es) = multiPurposeUnitJobShopChainsCompletionTimeDec
        (bitEncode (graphShop n es)) := by
  obtain ⟨⟨hw, hn, -⟩, hp, hl⟩ := graphWords_correct n es hv
  have form : WellFormed (graphShop n es) := clockShop_formed hw hn
  refine ⟨form, Bool.eq_iff_iff.mpr ?_⟩
  simp only [multiPurposeUnitJobShopChainsCompletionTimeDec, bitDecode_bitEncode,
    decide_eq_true_eq, form, true_and]
  exact hp.trans ⟨clockShop_complete hw hn, clockShop_sound hw hl⟩


/-! ### Polynomial-time generation of the explicit operations -/

open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.BitstringEncoding (delimit length_delimit)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.ZipXor
open Computability (encodeNat)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)

private theorem polyId : IsPolyTime (id : Word → Word) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyLetters (emit : Bool → Word) :
    IsPolyTime (fun w : Word => w.flatMap emit) := by
  have he (w : Word) : scan (fun (_ : Unit) b => ((), emit b)) (fun _ => []) () w =
      w.flatMap emit := by
    induction w <;> simp_all [scan]
  simp_rw [← he]
  exact polyScan _ _ _

private theorem polyRepeat (r : Word) :
    IsPolyTime (fun w : Word => (List.replicate w.length r).flatten) := by
  have he (w : Word) : w.flatMap (fun _ => r) = (List.replicate w.length r).flatten := by
    induction w <;> simp_all [List.replicate_succ]
  simp_rw [← he]
  exact polyLetters _

private theorem polyZeros : IsPolyTime (fun w : Word => List.replicate w.length false) := by
  have he (w : Word) : w.flatMap (fun _ => [false]) = List.replicate w.length false := by
    induction w <;> simp_all [List.replicate_succ]
  simp_rw [← he]
  exact polyLetters _

private def loopState (c n a : Word) : Word := delimit c ++ (delimit n ++ delimit a)

private def loopLimit (l : ℕ) (z : Word) : Word := (z ++ List.replicate l false).take l

private theorem loopLimit_eq (l : ℕ) (z : Word) (h : z.length ≤ l) :
    loopLimit l z = z ++ List.replicate (l - z.length) false := by
  simp [loopLimit, List.take_append, List.take_of_length_le h, List.take_replicate]

private theorem polyLimit {g : Word → Word} (hg : IsPolyTime g) :
    IsPolyTime (fun s => loopLimit s.length (g s)) := by
  have h := (polyPair (polyAppend hg polyZeros) polyZeros).comp
    isPolyTime_zipWith_xor
  convert h using 2 with s
  change loopLimit s.length (g s) =
    List.zipWith xor (g s ++ List.replicate s.length false) (List.replicate s.length false)
  unfold loopLimit
  generalize g s ++ List.replicate s.length false = z
  have he (n : ℕ) (x : Word) :
      List.zipWith xor x (List.replicate n false) = x.take n := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      cases x with
      | nil => simp
      | cons b xs => cases b <;> simp [List.replicate_succ, ih]
  exact (he _ _).symm

private def tabulate (f : Word → ℕ → Word) (c : Word) (n : ℕ) : Word :=
  (List.range n).flatMap (f c)

private def tabulateStep (f : Word → ℕ → Word) (s : Word) : Word :=
  let c := firstFrame s
  let n := firstFrame (afterFrame s)
  let a := firstFrame (afterFrame (afterFrame s))
  if n.isEmpty then s else
    loopLimit s.length (loopState c n.tail (f c n.tail.length ++ a))

private theorem tabulateStep_poly {f : Word → ℕ → Word}
    (hf : IsPolyTime (fun s => f (firstFrame s) (afterFrame s).length)) :
    IsPolyTime (tabulateStep f) := by
  have hc := polyFirstFrame
  have hn := polyAfterFrame.comp polyFirstFrame
  have hnt := hn.comp polyTail
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hb : IsPolyTime (fun s => f (firstFrame s) (firstFrame (afterFrame s)).tail.length) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hc hnt).comp hf
  apply polyIte (hn.comp polyIsEmpty) polyId
  exact polyLimit (polyPack hc (polyPack hnt ((polyAppend hb ha).comp polyDelimit)))

private theorem tabulate_poly {f : Word → ℕ → Word} {ctx count : Word → Word}
    (hf : IsPolyTime (fun s => f (firstFrame s) (afterFrame s).length))
    (hx : IsPolyTime ctx) (hn : IsPolyTime count) :
    IsPolyTime (fun s => tabulate f (ctx s) (count s).length) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  let base (x : Word) := delimit (ctx x) ++ count x
  let reserve (x : Word) := 2 * ((base x).length * p.eval (base x).length)
  let init (x : Word) := loopState (ctx x) (List.replicate (count x).length false) [] ++
    List.replicate (reserve x) false
  have basePoly : IsPolyTime base := polyPack hx hn
  have padPoly : IsPolyTime (fun x => List.replicate (reserve x) false) := by
    convert basePoly.comp (polySize (Polynomial.C 2 * Polynomial.X * p)) using 2 with x
    simp [reserve, Polynomial.eval_mul, Nat.mul_assoc]
  have initPoly : IsPolyTime init := polyAppend
    (polyPack hx (polyPack (hn.comp polyZeros) (polyConst (delimit [])))) padPoly
  have stepPoly := tabulateStep_poly hf
  have lengthStep (s : Word) : (tabulateStep f s).length = s.length := by
    simp only [tabulateStep, loopLimit]
    split
    · rfl
    · simp
  have iteratePoly := stepPoly.iterate 0 (fun s => by
    simp [length_bitEncode_bits, lengthStep])
  let out := fun s : Word => firstFrame (afterFrame (afterFrame s))
  have outPoly : IsPolyTime out := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  convert (initPoly.comp iteratePoly).comp outPoly using 2 with x
  let c := ctx x
  let N := (count x).length
  let q := p.eval (base x).length
  let cap := (init x).length
  let state (n : ℕ) (a : Word) :=
    loopLimit cap (loopState c (List.replicate n false) a)
  have room (n : ℕ) (a : Word) (hl : n ≤ N) (ha : a.length ≤ (N - n) * q) :
      (loopState c (List.replicate n false) a).length ≤ cap := by
    have hn' : N ≤ (base x).length := by simp [base, N]
    have hq := Nat.mul_le_mul_right q (Nat.sub_le N n |>.trans hn')
    calc
      _ = 2 * c.length + 2 * n + 2 * a.length + 3 := by simp [loopState, length_delimit]; omega
      _ ≤ 2 * c.length + 2 * N + 2 * ((base x).length * q) + 3 := by omega
      _ = cap := by simp [cap, init, reserve, loopState, c, N, q, length_delimit]; omega
  have hf' (i : ℕ) (hi : i < N) : (f c i).length ≤ q := by
    have h := hp (delimit c ++ List.replicate i false)
    simp only [firstFrame_delimit, afterFrame_delimit, List.length_replicate] at h
    apply h.trans (TM2Composition.eval_mono p ?_)
    simp [base, c, N] at hi ⊢
    omega
  have expand (n : ℕ) (a : Word) (hl : n ≤ N) (ha : a.length ≤ (N - n) * q) :
      state n a = loopState c (List.replicate n false) a ++
        List.replicate (cap - (loopState c (List.replicate n false) a).length) false :=
    loopLimit_eq _ _ (room n a hl ha)
  have run (k n : ℕ) (a : Word) (hk : n ≤ k) (hn' : n ≤ N)
      (ha : a.length ≤ (N - n) * q) :
      out ((tabulateStep f)^[k] (state n a)) = tabulate f c n ++ a := by
    induction k generalizing n a with
    | zero =>
      obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hk
      rw [expand 0 a hn' ha]
      simp [loopState, out, tabulate, List.append_assoc]
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases n with
      | zero =>
        have fixed : tabulateStep f (state 0 a) = state 0 a := by
          rw [expand 0 a hn' ha]
          simp [tabulateStep, loopState, List.append_assoc]
        rw [fixed]
        exact ih 0 a (Nat.zero_le _) hn' ha
      | succ n =>
        have hs : (f c n ++ a).length ≤ (N - n) * q := by
          have he : N - n = N - (n + 1) + 1 := by omega
          rw [List.length_append, he, Nat.add_mul, Nat.one_mul]
          have := hf' n (by omega)
          omega
        have he : tabulateStep f (state (n + 1) a) = state n (f c n ++ a) := by
          have hlen : (state (n + 1) a).length = cap := by
            rw [expand (n + 1) a hn' ha, List.length_append, List.length_replicate]
            exact Nat.add_sub_of_le (room (n + 1) a hn' ha)
          unfold tabulateStep
          rw [hlen, expand (n + 1) a hn' ha]
          simp [loopState, state, List.append_assoc, List.replicate_succ]
        rw [he, ih n _ (by omega) (by omega) hs]
        simp [tabulate, List.range_succ, List.flatMap_append, List.append_assoc]
  have hinit : init x = state N [] := by
    rw [expand N [] le_rfl (by simp)]
    simp only [cap, init, List.length_append, List.length_replicate, Nat.add_sub_cancel_left,
      c, N]
  change tabulate f c N =
    out ((tabulateStep f)^[(bitEncode (init x)).length + 1] (init x))
  have hN : N ≤ (bitEncode (init x)).length + 1 := by
    simp [N, init, loopState, length_bitEncode_bits, length_delimit]
    omega
  rw [show out ((tabulateStep f)^[(bitEncode (init x)).length + 1] (init x)) =
      out ((tabulateStep f)^[(bitEncode (init x)).length + 1] (state N [])) from
    congrArg (fun z => out ((tabulateStep f)^[(bitEncode (init x)).length + 1] z)) hinit]
  rw [run _ N [] hN le_rfl (by simp), List.append_nil]


private def UnaryPoly (f : Word → ℕ) : Prop :=
  IsPolyTime fun s => List.replicate (f s) false

private theorem unary_len {f : Word → Word} (hf : IsPolyTime f) :
    UnaryPoly (fun s => (f s).length) :=
  hf.comp polyZeros

private theorem unary_const (k : ℕ) : UnaryPoly (fun _ => k) := polyConst _

private theorem UnaryPoly.add {a b : Word → ℕ} (ha : UnaryPoly a) (hb : UnaryPoly b) :
    UnaryPoly (fun s => a s + b s) := by
  simpa only [UnaryPoly, List.replicate_add] using polyAppend ha hb

private theorem UnaryPoly.scale (k : ℕ) {a : Word → ℕ} (ha : UnaryPoly a) :
    UnaryPoly (fun s => k * a s) := by
  have aux (n : ℕ) : (List.replicate n false).flatMap (fun _ => List.replicate k false) =
      List.replicate (k * n) false := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatMap_cons, ih, Nat.mul_succ, Nat.add_comm,
        List.replicate_add]
  unfold UnaryPoly
  simpa only [Function.comp_def, aux] using
    IsPolyTime.comp ha (polyLetters (fun _ => List.replicate k false))

private theorem UnaryPoly.le {a b : Word → ℕ} (ha : UnaryPoly a) (hb : UnaryPoly b) :
    IsPolyTime (fun s => decide (a s ≤ b s)) := by
  simpa only [Function.comp_def, List.length_replicate] using (polyPair hb ha).comp polyLengthLe

private theorem UnaryPoly.lt {a b : Word → ℕ} (ha : UnaryPoly a) (hb : UnaryPoly b) :
    IsPolyTime (fun s => decide (a s < b s)) :=
  by simpa only [Nat.succ_le_iff] using (ha.add (unary_const 1)).le hb

private theorem polyUnaryBinary : IsPolyTime (fun s : Word => encodeNat s.length) := by
  let code := delimit (bitEncode (1 : ℕ))
  have h (s : Word) : (List.replicate s.length code).flatten =
      bitEncode (List.replicate s.length (1 : ℕ)) := by
    induction s with
    | nil => rfl
    | cons _ s ih =>
      simp only [List.length_cons, List.replicate_succ, List.flatten_cons, bitEncode_cons, ih]
      rfl
  have ht := ((polyRepeat code).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame
  convert ht using 2 with s
  simp [h, Partition.reduceToSubsetSum, encodeSS]

private theorem UnaryPoly.encode {a : Word → ℕ} (ha : UnaryPoly a) :
    IsPolyTime (fun s => bitEncode (a s)) := by
  change IsPolyTime (fun s => encodeNat (a s))
  simpa only [Function.comp_def, List.length_replicate] using IsPolyTime.comp ha polyUnaryBinary

private theorem unary_index : UnaryPoly (fun s => (afterFrame s).length) := unary_len polyAfterFrame

private theorem UnaryPoly.mul {a b : Word → ℕ} (ha : UnaryPoly a) (hb : UnaryPoly b) :
    UnaryPoly (fun s => a s * b s) := by
  unfold UnaryPoly
  have aux (m n : ℕ) : tabulate (fun v _ => v) (List.replicate m false) n =
      List.replicate (m * n) false := by
    induction n with
    | zero => simp [tabulate]
    | succ n ih =>
      unfold tabulate at ih ⊢
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Nat.mul_succ,
        List.replicate_add]
  simpa only [List.length_replicate, aux] using
    tabulate_poly (f := fun v _ => v) polyFirstFrame ha hb

private def rawChunk (D a : ℕ) : Word := tabulate (fun _ i =>
  [decide (i < D + 3 ∧ i ≠ min a D + 2)]) [] (width D)

private theorem rawChunk_eq (D a : ℕ) : rawChunk D a = symbol D a := by
  have hm (xs : List ℕ) (g : ℕ → Bool) :
      xs.flatMap (fun i => [g i]) = xs.map g := by induction xs <;> simp_all
  simp only [rawChunk, tabulate, hm]
  apply List.ext_getElem
  · simp [symbol_length]
  · intro j _ hk
    simp only [List.getElem_map, List.getElem_range]
    exact (symbol_at D a j (by simpa only [symbol_length] using hk)).symm

private theorem polyChunk {D a : Word → ℕ} (hD : UnaryPoly D) (ha : UnaryPoly a) :
    IsPolyTime (fun s => symbol (D s) (a s)) := by
  have hctx := polyPack hD ha
  have hsize : UnaryPoly fun s => width (D s) := ((hD.add (unary_const 2)).scale 2)
  have hd : UnaryPoly (fun s => (firstFrame (firstFrame s)).length) :=
    unary_len (polyFirstFrame.comp polyFirstFrame)
  have ha' : UnaryPoly (fun s => (afterFrame (firstFrame s)).length) :=
    unary_len (polyFirstFrame.comp polyAfterFrame)
  have hmin : UnaryPoly (fun s =>
      min (afterFrame (firstFrame s)).length (firstFrame (firstFrame s)).length) := by
    have h := (polyPair ha' hd).comp isPolyTime_zipWith_xor
    simpa [UnaryPoly, Function.comp_def, List.zipWith_replicate] using h
  have ht := unary_index.lt (hd.add (unary_const 3))
  have eql := unary_index.le (hmin.add (unary_const 2))
  have eqr := (hmin.add (unary_const 2)).le unary_index
  have htest : IsPolyTime (fun s => decide ((afterFrame s).length <
      (firstFrame (firstFrame s)).length + 3 ∧ (afterFrame s).length ≠
        min (afterFrame (firstFrame s)).length (firstFrame (firstFrame s)).length + 2)) := by
    have he := IsPolyTime.combine Bool.and eql eqr
    convert IsPolyTime.combine Bool.and ht (polyNotB he) using 2 with s
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  have hraw := tabulate_poly
    (f := fun c i => [decide (i < (firstFrame c).length + 3 ∧
      i ≠ min (afterFrame c).length (firstFrame c).length + 2)])
    (htest.comp MetaMathlibExt.ComplexityTheory.isPolyTime_singleton) hctx hsize
  convert hraw using 2 with s
  rw [← rawChunk_eq]
  simp only [rawChunk, tabulate, firstFrame_delimit, afterFrame_delimit, List.length_replicate]

private def graphScan (mode : Fin 4) : Bool → Bool → Bool × Word
  | false, b => if b then (false, if mode = 0 then [false] else []) else (true, [])
  | true, b => (true, if mode = 0 then [] else if mode = 1 then
      if b then [] else [false] else if b then [true, false] else [false])

private def graphTokens (mode : Fin 4) := scan (graphScan mode) (fun _ => []) false

private theorem graphTokens_poly (mode : Fin 4) : IsPolyTime (graphTokens mode) := polyScan _ _ _

private def ends (es : List (ℕ × ℕ)) : List Word :=
  es.flatMap fun e => [List.replicate e.1 false, List.replicate e.2 false]

private theorem graphTokens_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    graphTokens 0 (encodeE n es) = List.replicate n false ∧
      graphTokens 1 (encodeE n es) = List.replicate (2 * es.length) false ∧
      graphTokens 2 (encodeE n es) = (ends es).flatMap delimit := by
  let read (mode : Fin 4) := scan (graphScan mode) (fun _ => [])
  have header (mode : Fin 4) (r : Word) (k : ℕ) :
      read mode false (List.replicate k true ++ false :: r) =
        (if mode = 0 then List.replicate k false else []) ++ read mode true r := by
    induction k with
    | zero => simp [read, scan, graphScan]
    | succ k ih =>
      by_cases h : mode = 0 <;> simp [h, read, scan, graphScan, List.replicate_succ] at ih ⊢ <;>
        simpa only [List.cons_append] using ih
  have field (mode : Fin 4) (r : Word) (k : ℕ) :
      read mode true (List.replicate k true ++ false :: r) =
        (if mode = 0 then [] else if mode = 1 then [false]
          else delimit (List.replicate k false)) ++ read mode true r := by
    induction k with
    | zero => simp [read, scan, graphScan, delimit]
    | succ k ih =>
      by_cases h : mode = 0 <;> by_cases h' : mode = 1 <;>
        simp_all [read, scan, graphScan, delimit, List.replicate_succ]
  have body : read 0 true (edgeBits es) = [] ∧
      read 1 true (edgeBits es) = List.replicate (2 * es.length) false ∧
      read 2 true (edgeBits es) = (ends es).flatMap delimit := by
    induction es with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons e es ih =>
      have h : edgeBits (e :: es) = List.replicate e.1 true ++ false ::
          (List.replicate e.2 true ++ false :: edgeBits es) := by
        simp [edgeBits, List.append_assoc]
      simp [h, field, ih.1, ih.2.1, ih.2.2, ends, Nat.mul_succ, List.replicate_succ]
  rw [encodeE_eq]
  change read 0 false _ = _ ∧ read 1 false _ = _ ∧ read 2 false _ = _
  simp [header, body.1, body.2.1, body.2.2]

private def inputVertices (s : Word) : ℕ := (graphTokens 0 s).length + 1
private def inputEdges (s : Word) : ℕ := (graphTokens 1 s).length / 2

private def countPairs :=
  scan (fun q (_ : Bool) => (!q, if q then [false] else [])) (fun _ => []) false

private theorem countPairs_eq (xs : Word) :
    countPairs xs = List.replicate (xs.length / 2) false := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton a => cases a <;> rfl
  | cons_cons a b xs ih =>
    change false :: countPairs xs = _
    rw [ih, show (a :: b :: xs).length / 2 = xs.length / 2 + 1 by simp; omega]
    rfl

private theorem polyVertices : UnaryPoly inputVertices :=
  (unary_len (graphTokens_poly 0)).add (unary_const 1)

private theorem polyEdges : UnaryPoly inputEdges := by
  unfold UnaryPoly inputEdges
  simp_rw [← countPairs_eq]
  exact (graphTokens_poly 1).comp (polyScan _ _ _)

private def inputEnd (x : Word) (e : ℕ) (b : Bool) : ℕ :=
  (frameAt (encodeNat (2 * e + b.toNat)) (graphTokens 2 x)).length

private theorem polyEnd (b : Bool) :
    UnaryPoly (fun s => inputEnd (firstFrame s) (afterFrame s).length b) := by
  apply unary_len
  exact polyFrameAt ((unary_index.scale 2).add (unary_const b.toNat)).encode
    (polyFirstFrame.comp (graphTokens_poly 2))

private theorem inputEnd_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (e : Fin es.length) (b : Bool) :
    inputEnd (encodeE n es) e.val b = if b then (es.get e).2 else (es.get e).1 := by
  have atEnd (ps : List (ℕ × ℕ)) (j : Fin ps.length) :
      (ends ps)[2 * j.val + b.toNat]? =
        some (List.replicate (if b then (ps.get j).2 else (ps.get j).1) false) := by
    induction ps with
    | nil => exact Fin.elim0 j
    | cons p ps ih =>
      rcases j with ⟨_ | k, hk⟩
      · cases b <;> rfl
      · have h : k < ps.length := Nat.lt_of_succ_lt_succ hk
        have idx : 2 * (k + 1) + b.toNat = (2 * k + b.toNat) + 2 := by omega
        change (ends (p :: ps))[2 * (k + 1) + b.toNat]? = _
        rw [idx]
        exact ih ⟨k, h⟩
  unfold inputEnd
  rw [(graphTokens_encodeE n es).2.2, List.flatMap_def]
  simp [frameAt, BitstringEncoding.undelimitBlocks_flatten_delimit,
    List.getD_eq_getElem?_getD, atEnd]


private theorem UnaryPoly.comp {a : Word → ℕ} {f : Word → Word} (ha : UnaryPoly a)
    (hf : IsPolyTime f) : UnaryPoly (a ∘ f) := hf.comp ha

private theorem UnaryPoly.eq {a b : Word → ℕ} (ha : UnaryPoly a) (hb : UnaryPoly b) :
    IsPolyTime (fun s => decide (a s = b s)) := by
  convert IsPolyTime.combine Bool.and (ha.le hb) (hb.le ha) using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp
  omega

private theorem UnaryPoly.ite {p : Word → Bool} {a b : Word → ℕ}
    (hp : IsPolyTime p) (ha : UnaryPoly a) (hb : UnaryPoly b) :
    UnaryPoly (fun s => if p s then a s else b s) := by
  unfold UnaryPoly
  convert polyIte (f := fun s => List.replicate (a s) false) hp ha hb using 2 with s
  by_cases h : p s <;> simp [h]

private theorem UnaryPoly.sub {a b : Word → ℕ} (ha : UnaryPoly a) (hb : UnaryPoly b) :
    UnaryPoly (fun s => a s - b s) := by
  have hh : IsPolyTime (fun s => if (firstFrame s).length ≤ (afterFrame s).length then
      [false] else []) :=
    by simpa only [decide_eq_true_eq] using
         polyIte ((unary_len polyFirstFrame).le unary_index) (polyConst [false]) (polyConst [])
  have ht := tabulate_poly (f := fun c i => if c.length ≤ i then [false] else []) hh hb ha
  unfold UnaryPoly
  convert ht using 2 with x
  have aux (n m : ℕ) :
      tabulate (fun c i => if c.length ≤ i then [false] else []) (List.replicate m false) n =
        List.replicate (n - m) false := by
    induction n with
    | zero => simp [tabulate]
    | succ n ih =>
      unfold tabulate at ih ⊢
      rw [List.range_succ, List.flatMap_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_replicate]
      by_cases h : m ≤ n
      · rw [ite_eq_left h, ← List.replicate_succ', show n + 1 - m = n - m + 1 by omega]
      · rw [ite_eq_right h, List.append_nil, show n + 1 - m = n - m by omega]
  simpa only [List.length_replicate] using (aux (a x) (b x)).symm

private def quotientStep (b : Bool) (q : Fin (if b then 3 else 2)) (_ : Bool) :
    Fin (if b then 3 else 2) × Word :=
  if h : q.val + 1 < (if b then 3 else 2) then (⟨q.val + 1, h⟩, []) else
    (⟨0, by cases b <;> decide⟩, [false])

private theorem quotient_eq (b : Bool) (q : Fin (if b then 3 else 2)) (s : Word) :
    scan (quotientStep b) (fun _ => []) q s =
      List.replicate ((q.val + s.length) / (if b then 3 else 2)) false := by
  induction s generalizing q with
  | nil =>
    simp only [scan, List.length_nil, Nat.add_zero, Nat.div_eq_of_lt q.isLt, List.replicate_zero]
  | cons t s ih =>
    let d : ℕ := if b then 3 else 2
    have hq : q.val < d := q.isLt
    by_cases h : q.val + 1 < d
    · let next : Fin d := ⟨q.val + 1, h⟩
      have step : quotientStep b q t = (next, []) := dite_eq_left h
      rw [scan, step]
      change scan _ _ next s = _
      rw [ih]
      change List.replicate ((q.val + 1 + s.length) / d) false = _
      rw [show q.val + 1 + s.length = q.val + (t :: s).length by simp; omega]
    · have hd : q.val + 1 = d := by omega
      let zero : Fin d := ⟨0, by omega⟩
      have step : quotientStep b q t = (zero, [false]) := dite_eq_right h
      rw [scan, step]
      change false :: scan _ _ zero s = _
      rw [ih, ← List.replicate_succ]
      apply congrArg (fun n => List.replicate n false)
      change (0 + s.length) / d + 1 = (q.val + (s.length + 1)) / d
      rw [Nat.zero_add, show q.val + (s.length + 1) = s.length + d by omega,
        Nat.add_div_right _ (by omega)]

private theorem UnaryPoly.quotient (b : Bool) {a : Word → ℕ} (ha : UnaryPoly a) :
    UnaryPoly (fun s => a s / if b then 3 else 2) := by
  have h : IsPolyTime (scan (quotientStep b) (fun _ => []) ⟨0, by cases b <;> decide⟩) :=
    polyScan _ _ _
  simpa only [UnaryPoly, Function.comp_def, quotient_eq, List.length_replicate, Nat.zero_add]
    using IsPolyTime.comp ha h

private def labelCount (x : Word) := 3 * inputEdges x + inputVertices x
private def rowCount (x : Word) := 3 * (inputVertices x + inputEdges x)

private theorem polyLabels : UnaryPoly labelCount := (polyEdges.scale 3).add polyVertices
private theorem polyRows : UnaryPoly rowCount := (polyVertices.add polyEdges).scale 3

private def putLabel (x : Word) (p : ℕ) : Word :=
  symbol (labelCount x) (if p < labelCount x then p else (p - labelCount x) / 2)

private theorem putLabel_poly :
    IsPolyTime (fun s => putLabel (firstFrame s) (afterFrame s).length) := by
  let D := polyLabels.comp polyFirstFrame
  simpa only [putLabel, decide_eq_true_eq, Function.comp_apply, Bool.false_eq_true,
    ↓reduceIte] using
    polyChunk D (UnaryPoly.ite (unary_index.lt D) unary_index ((unary_index.sub D).quotient false))

private def clockBits (x : Word) := tabulate putLabel x (3 * labelCount x)

private theorem clockBits_poly : IsPolyTime clockBits := by
  unfold clockBits
  simpa only [ List.length_replicate, id_eq] using
    tabulate_poly putLabel_poly polyId (polyLabels.scale 3)

private def appears (x : Word) (i a : ℕ) : Bool :=
  if a < 3 * inputEdges x then
    let e := a / 3
    let c := a % 3
    decide (i = 3 * inputEnd x e false + c ∨ i = 3 * inputEnd x e true + c ∨
      i = 3 * inputVertices x + a)
  else decide (3 * (a - 3 * inputEdges x) ≤ i ∧ i < 3 * (a - 3 * inputEdges x) + 3)

private def putRowLabel (ctx : Word) (a : ℕ) : Word :=
  let x := firstFrame ctx
  if appears x (afterFrame ctx).length a then symbol (labelCount x) a else []

private theorem putRowLabel_poly :
    IsPolyTime (fun s => putRowLabel (firstFrame s) (afterFrame s).length) := by
  let x := firstFrame ∘ firstFrame
  have hx : IsPolyTime x := polyFirstFrame.comp polyFirstFrame
  have hi := unary_len (polyFirstFrame.comp polyAfterFrame)
  have ha := unary_index
  have he := ha.quotient true
  have hc : UnaryPoly (fun s => (afterFrame s).length % 3) := by
    have h := ha.sub (he.scale 3)
    unfold UnaryPoly at h ⊢
    convert h using 2 with s
    congr 1
    change (afterFrame s).length % 3 = (afterFrame s).length - 3 * ((afterFrame s).length / 3)
    omega
  have hn := polyVertices.comp hx
  have hm := (polyEdges.comp hx).scale 3
  have hl := (ha.sub hm).scale 3
  have hend (b : Bool) : UnaryPoly (fun s => inputEnd (x s) ((afterFrame s).length / 3) b) := by
    have h := (polyEnd b).comp (polyPack hx he)
    simpa [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h
  have hu := hi.eq (((hend false).scale 3).add hc)
  have hv := hi.eq (((hend true).scale 3).add hc)
  have hf := hi.eq ((hn.scale 3).add ha)
  have hvtx := IsPolyTime.combine Bool.and (hl.le hi) (hi.lt (hl.add (unary_const 3)))
  have h := polyIteB (ha.lt hm) (IsPolyTime.combine Bool.or hu
    (IsPolyTime.combine Bool.or hv hf)) hvtx
  have hap : IsPolyTime (fun s =>
      appears (x s) (afterFrame (firstFrame s)).length (afterFrame s).length) := by
    convert h using 2 with s
    unfold appears
    split_ifs <;> simp_all [x, Function.comp_def]
    omega
  exact polyIte hap (polyChunk (polyLabels.comp hx) ha) (polyConst [])

private theorem tabulate_pack {f : Word → ℕ → Word} {g : Word → Word} {n : Word → ℕ}
    (hf : IsPolyTime (fun s => f (firstFrame s) (afterFrame s).length))
    (hg : IsPolyTime g) (hn : UnaryPoly n) :
    IsPolyTime (fun s => tabulate f (g s) (n s)) := by
  have ht := tabulate_poly hf hg hn
  simpa using ht

private def encodeJob (complement : Bool) (word : Word) : Word :=
  word.flatMap fun b => delimit (bitEncode (unitOp (if complement then !b else b)))

private theorem encodeJob_poly (b : Bool) : IsPolyTime (encodeJob b) := polyLetters _

private theorem encodeJob_eq (b : Bool) (w : Word) : encodeJob b w =
    bitEncode (if b then (w.map not).map unitOp else w.map unitOp) := by
  cases b <;> simp [encodeJob, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    List.flatMap_map, Function.comp_def]

private def rowBits (x : Word) (i : ℕ) :=
  tabulate putRowLabel (delimit x ++ List.replicate i false) (labelCount x)

private def rowWords (x : Word) := List.ofFn fun i : Fin (rowCount x) => rowBits x i.val

private def writeRows (x : Word) := bitEncode ((rowWords x).map (List.map unitOp))

private theorem tabulate_ofFn (f : Word → ℕ → Word) (x : Word) (n : ℕ) :
    tabulate f x n = (List.ofFn (fun i : Fin n => f x i.val)).flatten := by
  have hr : List.ofFn (fun i : Fin n => i.val) = List.range n := by
    apply List.ext_getElem <;> simp
  rw [tabulate, ← hr, List.flatMap_def, List.map_ofFn]
  rfl

-- Use the same tabulation both for the words and for the lists of unit operations.
private theorem rowWords_map_poly {α : Type} [BitstringEncoding α] (f : Word → α)
    (hf : IsPolyTime (fun w => bitEncode (f w))) :
    IsPolyTime (fun x => bitEncode ((rowWords x).map f)) := by
  have hrow : IsPolyTime (fun s => rowBits (firstFrame s) (afterFrame s).length) :=
    tabulate_pack putRowLabel_poly (polyPack polyFirstFrame unary_index)
      (polyLabels.comp polyFirstFrame)
  have h := tabulate_pack (f := fun x i => delimit (bitEncode (f (rowBits x i))))
    ((hrow.comp hf).comp polyDelimit) polyId polyRows
  simpa only [id_eq, tabulate_ofFn, rowWords,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_def, List.map_ofFn,
    Function.comp_def] using h

private theorem writeRows_poly : IsPolyTime writeRows := by
  apply rowWords_map_poly (List.map unitOp)
  simpa only [funext (encodeJob_eq false), Bool.false_eq_true, ↓reduceIte] using
    encodeJob_poly false

private theorem compilerParams (n : ℕ) (es : List (ℕ × ℕ)) :
    inputVertices (encodeE n es) = n + 1 ∧ inputEdges (encodeE n es) = es.length := by
  have h := graphTokens_encodeE n es
  simp [inputVertices, inputEdges, h.1, h.2.1]

private theorem clockBits_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    clockBits (encodeE n es) = binary (3 * es.length + (n + 1))
      (choiceWord (3 * es.length + (n + 1))) := by
  have hp := compilerParams n es
  rw [clockBits, tabulate_ofFn]
  simp only [putLabel, labelCount, hp.1, hp.2, binary, choiceWord, List.flatMap_def,
    List.map_ofFn, Function.comp_def, Fin.val_cast]

private theorem appears_encodeE {n : ℕ} {es : List (ℕ × ℕ)}
    (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (a : Fin (3 * es.length + (n + 1))) (i : Fin (3 * (n + 1 + es.length))) :
    appears (encodeE n es) i.val a.val ↔
      ∃ c : Fin 3, graphCandidate (n + 1) (Nat.succ_pos n) es a c = i := by
  have hp := compilerParams n es
  rcases graph_label_cases a with ⟨v, rfl⟩ | ⟨e, k, rfl⟩
  · have he (c : Fin 3) := candidate_vertex (Nat.succ_pos n) es v c
    have h₂ : ¬ (vertexLabel (m := es.length) v).val < 3 * es.length := by
      dsimp [vertexLabel]; omega
    simp only [appears, hp.1, hp.2, ite_eq_right h₂, decide_eq_true_eq, he]
    have hv : (vertexLabel (m := es.length) v).val - 3 * es.length = v.val := by
      dsimp [vertexLabel]; omega
    rw [hv]
    constructor
    · rintro ⟨h₀, h₁⟩
      exact ⟨⟨i.val - 3 * v.val, by omega⟩, Fin.ext (by dsimp [vertexRow]; omega)⟩
    · rintro ⟨c, hc⟩
      have hh := congrArg Fin.val hc
      change 3 * v.val + c.val = i.val at hh
      have := c.isLt
      omega
  · have he : (edgeLabel (n := n + 1) e k).val / 3 = e.val := by
      dsimp [edgeLabel]; have := k.isLt; omega
    have hk : (edgeLabel (n := n + 1) e k).val % 3 = k.val := by
      dsimp [edgeLabel]; have := k.isLt; omega
    have hl : (edgeLabel (n := n + 1) e k).val < 3 * es.length := by
      dsimp [edgeLabel]; have := k.isLt; have := e.isLt; omega
    have hv' := hv (es.get e) (List.get_mem _ _)
    have h₀ : es[e.val].1 < n + 1 := hv'.1.trans (Nat.lt_succ_self _)
    have h₁ : es[e.val].2 < n + 1 := hv'.2.1.trans (Nat.lt_succ_self _)
    simp only [appears, hp.1, hp.2, ite_eq_left hl, he, hk, inputEnd_encodeE,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, candidate_edge]
    constructor
    · rintro (h | h | h)
      · exact ⟨0, Fin.ext (by simpa [vertexRow, endpoint, Nat.mod_eq_of_lt h₀] using h.symm)⟩
      · exact ⟨1, Fin.ext (by simpa [vertexRow, endpoint, Nat.mod_eq_of_lt h₁] using h.symm)⟩
      · exact ⟨2, Fin.ext (by simpa [edgeRow, edgeLabel, Nat.add_assoc] using h.symm)⟩
    · rintro ⟨c, hc⟩
      fin_cases c
      · exact .inl (by
          simpa [vertexRow, endpoint, Nat.mod_eq_of_lt h₀] using (congrArg Fin.val hc).symm)
      · exact .inr (.inl (by
          simpa [vertexRow, endpoint, Nat.mod_eq_of_lt h₁] using (congrArg Fin.val hc).symm))
      · exact .inr (.inr (by
          simpa [edgeRow, edgeLabel, Nat.add_assoc] using (congrArg Fin.val hc).symm))

private theorem rowWords_encodeE (n : ℕ) (es : List (ℕ × ℕ))
    (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    rowWords (encodeE n es) = binRows (3 * es.length + (n + 1))
      (choiceRows (graphCandidate (n + 1) (Nat.succ_pos n) es)) := by
  let D := 3 * es.length + (n + 1)
  let R := 3 * (n + 1 + es.length)
  have hp := compilerParams n es
  have hr : rowCount (encodeE n es) = R := by simp [rowCount, hp.1, hp.2, R]
  have hn : labelCount (encodeE n es) = D := by simp [labelCount, hp.1, hp.2, D]
  unfold rowWords
  rw [hr]
  simp only [binRows, choiceRows, List.map_ofFn, Function.comp_def]
  apply congrArg List.ofFn
  funext i
  rw [rowBits, hn, tabulate_ofFn]
  simp only [putRowLabel, firstFrame_delimit, afterFrame_delimit, List.length_replicate, hn,
    binary, List.flatMap_def, List.map_map, Function.comp_def]
  have fold (xs : List (Fin D)) :
      (xs.map fun a => if appears (encodeE n es) i.val a.val then symbol D a.val else []).flatten =
        ((xs.filter fun a => appears (encodeE n es) i.val a.val).map
          fun a => symbol D a.val).flatten := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      cases he : appears (encodeE n es) i.val a.val <;> simp [he, ih]
  have hmap (g : Fin D → Word) : List.ofFn g = (List.finRange D).map g := by
    simp only [← List.ofFn_id, List.map_ofFn, Function.comp_def, id_eq]
  rw [hmap, fold]
  congr 3
  funext a
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using appears_encodeE hv a i)


/-! ### Binary placement before adding the clock job -/

/-- The binary target word for the graph produced by the SAT reduction on `x`. -/
public def satClock (x : List Bool) : List Bool := clockBits (reduceCol x)

/-- The binary rows to place in `satClock x`. The construction adds one isolated vertex to the
SAT reduction's graph, then generates three rows per vertex and three per edge-list entry. -/
public def satRows (x : List Bool) : List (List Bool) := rowWords (reduceCol x)

/-- The binary target word is computable in polynomial time. -/
public theorem satClock_poly : IsPolyTime satClock := isPolyTime_reduceCol.comp clockBits_poly

/-- The list of binary rows, with its canonical list encoding, is computable in polynomial time. -/
public theorem satRows_poly : IsPolyTime satRows := by
  apply isPolyTime_reduceCol.comp (g := rowWords)
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyDecode
  simpa only [List.map_id] using rowWords_map_poly id
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- The clock and each row are nonempty. The rows together have as many bits as the clock. -/
public theorem satWords_size (x : List Bool) :
    satClock x ≠ [] ∧ (∀ r ∈ satRows x, r ≠ []) ∧
      ((satRows x).map List.length).sum = (satClock x).length := by
  obtain ⟨n, es, he, hv⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satRows, satClock, he, rowWords_encodeE n es hv, clockBits_encodeE]
  exact (graphWords_correct n es hv).1

/-- The clock and each row have equally many true and false bits, independently of SAT. -/
public theorem satWords_balanced (x : List Bool) :
    (satClock x).count true = (satClock x).count false ∧
      ∀ r ∈ satRows x, r.count true = r.count false := by
  obtain ⟨n, es, he, hv⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satRows, satClock, he, rowWords_encodeE n es hv, clockBits_encodeE]
  refine ⟨binary_balanced _ _, ?_⟩
  intro r hr
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
  exact binary_balanced _ _

/-- SAT accepts a bit string exactly when its binary rows can be placed into its clock. -/
public theorem satDec_iff_placement (x : List Bool) :
    Cslib.CookLevin.satDec x = true ↔ Placement (satRows x) (satClock x) := by
  obtain ⟨n, es, he, hv⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, satRows, satClock, he, rowWords_encodeE n es hv,
    clockBits_encodeE]
  exact (graphWords_correct n es hv).2.1

/-! ### Encoding the clock job and its chain -/

private def clockLength (s : Word) := (clockBits s).length
private def slackCount (s : Word) := clockLength s * rowCount s
private def paddingCount (s : Word) := 2 * (slackCount s + 1)

private theorem clockLength_poly : UnaryPoly clockLength := unary_len clockBits_poly

private theorem slackCount_poly : UnaryPoly slackCount := clockLength_poly.mul polyRows

private theorem paddingCount_poly : UnaryPoly paddingCount :=
  (slackCount_poly.add (unary_const 1)).scale 2

private def sumWord (s : Word) :=
  tabulate (fun x j => List.replicate (clockLength x + j) false) s (paddingCount s + 1)

private theorem sumWord_poly : IsPolyTime sumWord :=
  tabulate_pack ((clockLength_poly.comp polyFirstFrame).add unary_index)
    polyId (paddingCount_poly.add (unary_const 1))

private theorem sumWord_length (s : Word) :
    (sumWord s).length = ∑ j : Fin (paddingCount s + 1), (clockLength s + j.val) := by
  rw [sumWord, tabulate_ofFn, List.length_flatten]
  simp only [List.map_ofFn, Function.comp_def, List.length_replicate, List.sum_ofFn]

private def emitArc (_ : Word) (j : ℕ) : Word := delimit (bitEncode (j, j + 1))

private theorem emitArc_poly :
    IsPolyTime (fun s => emitArc (firstFrame s) (afterFrame s).length) :=
  (polyPack unary_index.encode (unary_index.add (unary_const 1)).encode).comp polyDelimit

private def tailJobCode := delimit (bitEncode ([unitOp false] : List (ℕ × List ℕ)))

private def emitShop (s : Word) : Word :=
  let jobs := delimit (encodeJob true (clockBits s)) ++
    ((List.replicate (paddingCount s) tailJobCode).flatten ++ writeRows s)
  let bound := (sumWord s).length + slackCount s
  let arcs := tabulate emitArc s (paddingCount s)
  delimit (delimit (bitEncode (2 : ℕ)) ++ (delimit jobs ++ bitEncode bound)) ++ arcs

private theorem emitShop_poly : IsPolyTime emitShop := by
  have pad := paddingCount_poly.comp (f := id) polyId
  have pad' := (show IsPolyTime (fun s => List.replicate (paddingCount s) false) from pad).comp
    (polyRepeat tailJobCode)
  have jobs := polyPack (clockBits_poly.comp (encodeJob_poly true)) (polyAppend pad' writeRows_poly)
  have bound := ((unary_len sumWord_poly).add slackCount_poly).encode
  have arcs := tabulate_pack emitArc_poly polyId paddingCount_poly
  unfold emitShop
  simpa only [Function.comp_def, List.length_replicate, id_eq] using
    polyPack (polyPack (polyConst (bitEncode (2 : ℕ))) (polyPack jobs bound)) arcs

private theorem emitShop_encodeE (n : ℕ) (es : List (ℕ × ℕ))
    (hv : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    emitShop (encodeE n es) = bitEncode (graphShop n es) := by
  let D := 3 * es.length + (n + 1)
  let rs := binRows D (choiceRows (graphCandidate (n + 1) (Nat.succ_pos n) es))
  let w := binary D (choiceWord D)
  have hp := compilerParams n es
  have hn : rowCount (encodeE n es) = rs.length := by
    simp [rowCount, hp.1, hp.2, rs, binRows, choiceRows]
  have hw : clockLength (encodeE n es) = w.length := by
    simp [clockLength, w, D, clockBits_encodeE]
  have hs : slackCount (encodeE n es) = slack w rs := by rw [slackCount, hw, hn]; rfl
  have hm : paddingCount (encodeE n es) = tailCount w rs := by
    rw [paddingCount, hs]
    rfl
  have hpad (k : ℕ) :
      (List.replicate k tailJobCode).flatten =
        bitEncode (List.replicate k ([unitOp false] : List (ℕ × List ℕ))) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ, bitEncode_cons]
      rfl
  have hadd {α : Type} [BitstringEncoding α] (a b : List α) :
      bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
    simp [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_append]
  have harc : tabulate emitArc (encodeE n es) (tailCount w rs) = bitEncode (clockArcs w rs) := by
    simp [tabulate, clockArcs, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
      List.flatMap_map]
    rfl
  unfold emitShop
  change delimit (delimit (bitEncode (2 : ℕ)) ++ (delimit _ ++ bitEncode _)) ++ _ =
    delimit (delimit (bitEncode (2 : ℕ)) ++
      (delimit (bitEncode ((clockWords w rs).map (List.map unitOp))) ++
        bitEncode (budget w rs))) ++ bitEncode (clockArcs w rs)
  have hb : (sumWord (encodeE n es)).length + slackCount (encodeE n es) = budget w rs := by
    rw [sumWord_length, hm, hs, budget, hw]
  have hclock : clockBits (encodeE n es) = w := clockBits_encodeE _ _
  have hrows : writeRows (encodeE n es) = bitEncode (rs.map (List.map unitOp)) := by
    rw [writeRows, rowWords_encodeE n es hv]
  rw [hb, hm, hclock, encodeJob_eq, hrows, harc, hpad]
  simp only [clockWords, List.map_append, List.map_cons, List.map_nil, List.map_replicate,
    hadd, bitEncode_cons, ↓reduceIte, List.append_assoc]

/-- **SAT reduction with singleton eligibility.** A polynomial-time reduction sends every bit
string to the encoding of a well-formed two-machine unit job shop with chains, a bound on total
completion time and just one eligible machine per operation. -/
public theorem exists_satDec_reduction_singleton :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x,
      Cslib.CookLevin.satDec x = multiPurposeUnitJobShopChainsCompletionTimeDec (f x) ∧
      ∃ i : MultiPurposeUnitJobShopChainsCompletionTimeInstance, f x = bitEncode i ∧
        WellFormed i ∧ ∀ t, ∃ M, eligible i.1 t = [M] := by
  refine ⟨emitShop ∘ reduceCol, isPolyTime_reduceCol.comp emitShop_poly, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, he, hv⟩ :=
    MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness.reduceCol_range x
  rw [he, emitShop_encodeE n es hv]
  obtain ⟨hf, hd⟩ := graphShop_correct n es hv
  refine ⟨hd, graphShop n es, rfl, hf, ?_⟩
  suffices ∀ ws arcs K, ∀ t, ∃ M, eligible (shop ws arcs K).1 t = [M] from
    this _ _ _
  intro ws arcs K t
  obtain ⟨u, rfl⟩ := (cellEquiv ws arcs K).surjective t
  exact ⟨_, (cellFields ws arcs K u).2⟩

/-- **SAT reduces to MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|chains;p_ij=1|ΣC_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (1998); Brucker and Knust, scheduling
classification, class `mpm_shop`. -/
public theorem satDec_polyManyOneRed_multiPurposeUnitJobShopChainsCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiPurposeUnitJobShopChainsCompletionTimeDec := by
  obtain ⟨f, hp, hf⟩ := exists_satDec_reduction_singleton
  exact ⟨f, hp, fun x => (hf x).1⟩

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTime
