/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MonroeApprovalDefs

import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# A polynomial-time reduction from SAT to approval Monroe

`satDec_polyManyOneRed_monroeApproval` transports exact-size vertex cover to
approval Monroe. Each vertex pair contributes one voter per committee seat.
For an edge, one of these voters approves only its endpoints. The other
voters approve every candidate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MonroeApproval

section Helpers

open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory
open MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Bits := List Bool

open Function
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime _⟩

private def pack (a b : Bits) : Bits := delimit a ++ b

private theorem polyPack' {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => pack (f s) (g s)) := polyPack hf hg

-- The iteration machine only needs a polynomial bound on its intermediate encodings.
open Turing TM2Iteration TM2Composition in
private theorem polyIterate {f : Bits → Bits} (hf : IsPolyTime f) (B : Polynomial ℕ)
    (hB : ∀ s i, i ≤ (bitEncode s).length + 1 →
      (bitEncode (f^[i] s)).length ≤ B.eval (bitEncode s).length) :
    IsPolyTime fun s => f^[(bitEncode s).length + 1] s := by
  obtain ⟨h⟩ := hf
  let time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
    (h.time.comp B + Polynomial.C 4 * B + Polynomial.C 3)
  refine ⟨{ tm := iterTM h.tm (glue h h)
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet
            time := time
            outputsFun := fun s => Classical.choice ?_ }⟩
  let N := (bitEncode s).length
  let x := inp h s
  have hN : x.length = N := by
    change (List.map h.inputAlphabet.invFun (bitEncode s)).length = (bitEncode s).length
    exact List.length_map _
  have h₁ := cnt_loop (glue h h) x h.tm.initialState none (initList h.tm x).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at h₁
  have h₂ := rst_loop (glue h h) (x.reverse ++ []) h.tm.initialState none
    (fun _ => []) (x.reverse ++ [])
  have hx : (x.reverse ++ []).reverse ++ (fun _ => []) h.tm.k₀ = x := by simp
  rw [hx, update_nil_eq_initList] at h₂
  obtain ⟨t, ht, h₃⟩ := run_loop h (B.eval N) N s (x.reverse ++ []) (by simp [hN])
    (hB s)
  refine ⟨⟨⟨t + (2 * (x.reverse ++ []).length + 1) + (2 * x.length + 1), ?_⟩, ?_⟩⟩
  · change (flip bind (iterTM h.tm (glue h h)).step)^[_]
      (some (initList (iterTM h.tm (glue h h)) x)) =
        some (haltList (iterTM h.tm (glue h h)) (out h (f^[N + 1] s)))
    rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (prog h.tm (glue h h))))^[_] _ = _
    erw [iterate_add_apply, iterate_add_apply, h₁, h₂]
    exact h₃
  · change _ ≤ time.eval N
    simp only [List.append_nil, List.length_reverse, hN, time, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_comp]
    omega

-- Each pass consumes one bit and emits a chunk. The chunk sees the fixed
-- context, a unary index, and the suffix beginning at the current bit.
private def walk (F : Bits → Bits → Bits → Bits) (c p : Bits) : Bits → Bits
  | [] => []
  | b :: xs => F c p (b :: xs) ++ walk F c (false :: p) xs

private def walkStep (F : Bits → Bits → Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let p := firstFrame (afterFrame s)
  let xs := firstFrame (afterFrame (afterFrame s))
  let out := afterFrame (afterFrame (afterFrame s))
  if xs.isEmpty then s
  else pack c (pack (false :: p) (pack xs.tail (out ++ F c p xs)))

private theorem walk_iterate (F : Bits → Bits → Bits → Bits) (c p xs out : Bits)
    (i : ℕ) (hi : xs.length ≤ i) :
    afterFrame (afterFrame (afterFrame ((walkStep F)^[i] (pack c (pack p (pack xs out)))))) =
      out ++ walk F c p xs := by
  induction i generalizing p xs out with
  | zero =>
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hx, walk, pack]
  | succ i ih =>
    rw [iterate_succ_apply]
    cases xs with
    | nil =>
      have h : walkStep F (pack c (pack p (pack [] out))) = pack c (pack p (pack [] out)) := by
        simp [walkStep, pack]
      rw [h]
      exact ih p [] out (by simp)
    | cons b xs =>
      have h : walkStep F (pack c (pack p (pack (b :: xs) out))) =
          pack c (pack (false :: p) (pack xs (out ++ F c p (b :: xs)))) := by
        simp [walkStep, pack]
      rw [h, ih _ _ _ (by simpa using hi)]
      simp [walk, List.append_assoc]

private def walkSize (s : Bits) : ℕ :=
  2 * ((firstFrame s).length + (firstFrame (afterFrame s)).length +
    (firstFrame (afterFrame (afterFrame s))).length)

private theorem walkSize_le (s : Bits) :
    walkSize s + (afterFrame (afterFrame (afterFrame s))).length ≤ s.length := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  unfold walkSize
  omega

private theorem walkStep_size (F : Bits → Bits → Bits → Bits) (s : Bits) :
    walkSize (walkStep F s) = walkSize s := by
  simp only [walkStep]
  split
  · rfl
  · rename_i h
    have hx : (firstFrame (afterFrame (afterFrame s))).length ≠ 0 := by simpa using h
    simp [walkSize, pack]
    omega

private theorem walk_bounds (F : Bits → Bits → Bits → Bits) (B : Polynomial ℕ)
    (hB : ∀ c p xs, (F c p xs).length ≤ B.eval (2 * (c.length + p.length) + xs.length + 2))
    (s : Bits) (i : ℕ) :
    ((walkStep F)^[i] s).length ≤ s.length + i * (B.eval (s.length + 2) + 5) := by
  have hs (i : ℕ) : walkSize ((walkStep F)^[i] s) = walkSize s := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', walkStep_size, ih]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply', Nat.succ_mul]
    let t := (walkStep F)^[i] s
    have hkey : walkSize t ≤ s.length := by
      have := walkSize_le s
      rw [show walkSize t = walkSize s from hs i]
      omega
    have hout := walkSize_le t
    have hF := (hB (firstFrame t) (firstFrame (afterFrame t))
      (firstFrame (afterFrame (afterFrame t)))).trans
      (TM2Composition.eval_mono B (b := s.length + 2) (by unfold walkSize at hkey; omega))
    change t.length ≤ _ at ih
    change (walkStep F t).length ≤ _
    simp only [walkStep]
    split
    · omega
    · simp only [pack, List.length_append, length_delimit, List.length_cons, List.length_tail]
      unfold walkSize at hout
      omega

private theorem polyWalk {F : Bits → Bits → Bits → Bits}
    (hF : IsPolyTime fun s => F (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) :
    IsPolyTime fun s => walk F (firstFrame s) [] (afterFrame s) := by
  let a := polyFirstFrame
  let b := polyAfterFrame
  have hstep : IsPolyTime (walkStep F) := by
    have hp := b.comp a
    have hx := b.comp (b.comp a)
    have ho := b.comp (b.comp b)
    have hchunk := (polyPack' a (polyPack' hp hx)).comp hF
    exact polyIte (hx.comp polyIsEmpty) polyId
      (polyPack' a (polyPack' (polyAppend (polyConst [false]) hp)
        (polyPack' (hx.comp polyTail) (polyAppend ho (by simpa [pack, Function.comp_def] using
          hchunk)))))
  obtain ⟨B, hB⟩ := IsPolyTime.length_bound hF
  have hb (c p xs : Bits) :
      (F c p xs).length ≤ B.eval (2 * (c.length + p.length) + xs.length + 2) := by
    have hlen : (pack c (pack p xs)).length = 2 * (c.length + p.length) + xs.length + 2 := by
      simp only [pack, List.length_append, length_delimit]
      omega
    have h := hB (pack c (pack p xs))
    rw [hlen] at h
    simpa only [pack, firstFrame_delimit, afterFrame_delimit] using h
  let P := Polynomial.C 3 * (Polynomial.X + (Polynomial.X + 1) *
    (B.comp (Polynomial.X + Polynomial.C 2) + Polynomial.C 5))
  have hi := polyIterate hstep P (fun s i h => by
    rw [length_bitEncode_bits] at h
    simp only [P, length_bitEncode_bits, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    have h₁ := walk_bounds F B hb s i
    have h₂ := Nat.mul_le_mul h
      (Nat.add_le_add_right (TM2Composition.eval_mono B (by omega : s.length + 2 ≤
        3 * s.length + 2)) 5)
    omega)
  let init (s : Bits) := pack (firstFrame s) (pack [] (pack (afterFrame s) []))
  have hinit : IsPolyTime init :=
    polyPack' a (polyPack' (polyConst []) (polyPack' b (polyConst [])))
  have h := (hinit.comp hi).comp (b.comp (b.comp b))
  convert h using 2 with s
  symm
  simpa [Function.comp_def, init] using
    walk_iterate F (firstFrame s) [] (afterFrame s) [] ((bitEncode (init s)).length + 1) (by
      simp only [init, pack, length_bitEncode_bits, List.length_append, length_delimit,
        List.length_nil]
      omega)

private theorem polyWalkOf {F : Bits → Bits → Bits → Bits}
    (hF : IsPolyTime fun s => F (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) {c xs : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime xs) :
    IsPolyTime fun s => walk F (c s) [] (xs s) := by
  simpa [Function.comp_def, pack] using (polyPack' hc hx).comp (polyWalk hF)

private def approvalRows (n k : ℕ) (rows : List Bits) : List Bits :=
  rows.flatMap fun row => row :: List.replicate k (List.replicate n true)

private abbrev election (n k : ℕ) (rows : List Bits) : MonroeApprovalInstance :=
  (n, approvalRows n k rows, k + 1, 0)

private theorem length_approvalRows (n k : ℕ) (rows : List Bits) :
    (approvalRows n k rows).length = rows.length * (k + 1) := by
  induction rows with
  | nil => simp [approvalRows]
  | cons a rows ih =>
    simp only [approvalRows, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_replicate, Nat.add_mul, Nat.one_mul] at ih ⊢
    omega

private def voterEquiv (n k : ℕ) (rows : List Bits) :
    Fin rows.length × Fin (k + 1) ≃ Fin (approvalRows n k rows).length :=
  finProdFinEquiv.trans (finCongr (length_approvalRows n k rows).symm)

private theorem voterEquiv_val (n k : ℕ) (rows : List Bits) (i : Fin rows.length)
    (j : Fin (k + 1)) :
    (voterEquiv n k rows (i, j)).val = j.val + (k + 1) * i.val := rfl

private theorem get_approvalRows (n k : ℕ) (rows : List Bits) (i : Fin rows.length)
    (j : Fin (k + 1)) :
    (approvalRows n k rows).get (voterEquiv n k rows (i, j)) =
      if j = 0 then rows.get i else List.replicate n true := by
  induction rows with
  | nil => exact Fin.elim0 i
  | cons row rows ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · have hj : j.val < (row :: List.replicate k (List.replicate n true)).length := by
        simpa using j.isLt
      simp only [List.get_eq_getElem, voterEquiv_val, Fin.val_zero, Nat.mul_zero, Nat.add_zero]
      change ((row :: List.replicate k (List.replicate n true)) ++ approvalRows n k rows)[j.val] = _
      rw [List.getElem_append_left hj]
      rcases j with ⟨j, hj'⟩
      cases j with
      | zero => simp
      | succ j => simp
    · have hj : (row :: List.replicate k (List.replicate n true)).length ≤
          j.val + (k + 1) * i.succ.val := by
        simp [Nat.mul_succ]
        omega
      have hlt : j.val + (k + 1) * i.succ.val <
          ((row :: List.replicate k (List.replicate n true)) ++ approvalRows n k rows).length := by
        change _ < (approvalRows n k (row :: rows)).length
        rw [← voterEquiv_val n k (row :: rows) i.succ j]
        exact (voterEquiv n k (row :: rows) (i.succ, j)).isLt
      simp only [List.get_eq_getElem, voterEquiv_val]
      change ((row :: List.replicate k (List.replicate n true)) ++ approvalRows n k rows)[
        j.val + (k + 1) * i.succ.val]'hlt = _
      rw [List.getElem_append_right hj]
      have he : j.val + (k + 1) * i.succ.val -
          (row :: List.replicate k (List.replicate n true)).length =
          (voterEquiv n k rows (i, j)).val := by
        simp [voterEquiv_val, Nat.mul_succ]
        omega
      simp only [he]
      simpa only [Fin.val_succ, List.getElem_cons_succ, List.get_eq_getElem] using ih i

private theorem election_wellFormed {n k : ℕ} {rows : List Bits}
    (hlen : ∀ row ∈ rows, row.length = n) : WellFormed (election n k rows) := by
  refine ⟨?_, Nat.succ_pos _⟩
  intro row hr
  obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp hm with rfl | h
  · exact hlen _ ha
  · rw [List.eq_of_mem_replicate h]
    exact List.length_replicate

private theorem mem_assigned_iff {i : MonroeApprovalInstance}
    (w : Fin i.2.1.length → Fin i.1) (v : Fin i.2.1.length) (c : Fin i.1) :
    v ∈ assigned i w c ↔ w v = c := by
  unfold assigned
  rw [Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨Finset.mem_univ _, h⟩⟩

private theorem election_feasible (n k : ℕ) (rows : List Bits) (hrows : 0 < rows.length) :
    MonroeApprovalFeasible (election n k rows) ↔
      ∃ s : Finset (Fin n), s.card = k + 1 ∧
        ∀ row ∈ rows, ∃ c ∈ s, row.getD c.val false = true := by
  classical
  let e := voterEquiv n k rows
  constructor
  · rintro ⟨s, hs, w, hw, _, _, hmis⟩
    refine ⟨s, hs, fun row hr => ?_⟩
    obtain ⟨i, hi⟩ := List.get_of_mem hr
    let v := e (i, 0)
    refine ⟨w v, hw v, ?_⟩
    have hz : (Finset.univ.filter fun v : Fin (approvalRows n k rows).length =>
        ((approvalRows n k rows).get v).getD (w v).val false = false) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hmis)
    have hv : ((approvalRows n k rows).get v).getD (w v).val false = true := by
      by_contra h
      have hm : v ∈ Finset.univ.filter (fun v : Fin (approvalRows n k rows).length =>
          ((approvalRows n k rows).get v).getD (w v).val false = false) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_of_not_eq_true h⟩
      rw [hz] at hm
      exact Finset.notMem_empty _ hm
    change ((approvalRows n k rows).get (voterEquiv n k rows (i, 0))).getD (w v).val false =
      true at hv
    rw [get_approvalRows, ite_eq_left rfl, hi] at hv
    exact hv
  · rintro ⟨s, hs, hcover⟩
    have hchoose (i : Fin rows.length) :
        ∃ c : s, (rows.get i).getD c.val.val false = true := by
      obtain ⟨c, hc, ha⟩ := hcover _ (List.get_mem _ _)
      exact ⟨⟨c, hc⟩, ha⟩
    let a (i : Fin rows.length) : s := (hchoose i).choose
    let b : Fin (k + 1) ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
    let p (i : Fin rows.length) : Fin (k + 1) ≃ s :=
      (Equiv.swap 0 (b.symm (a i))).trans b
    have hp (i : Fin rows.length) : p i 0 = a i := by simp [p]
    let w (v : Fin (approvalRows n k rows).length) : Fin n :=
      (p (e.symm v).1 (e.symm v).2).val
    have hw (i : Fin rows.length) (j : Fin (k + 1)) :
        w (e (i, j)) = (p i j).val := by simp [w]
    refine ⟨s, hs, w, fun v => (p (e.symm v).1 (e.symm v).2).property, ?_, ?_, ?_⟩
    · intro c hc
      let i : Fin rows.length := ⟨0, hrows⟩
      exact ⟨e (i, (p i).symm ⟨c, hc⟩), by simp [hw]⟩
    · intro c hc
      let d : s := ⟨c, hc⟩
      have hcard : (assigned (election n k rows) w c).card = rows.length := by
        let f : Fin rows.length ↪ Fin (approvalRows n k rows).length :=
          ⟨fun i => e (i, (p i).symm d), fun i j h => congrArg Prod.fst (e.injective h)⟩
        have he : assigned (election n k rows) w c = Finset.univ.map f := by
          ext v
          obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective v
          rw [mem_assigned_iff]
          constructor
          · intro h
            rw [hw] at h
            have hp' : p i j = d := Subtype.ext h
            refine Finset.mem_map.mpr ⟨i, Finset.mem_univ _, ?_⟩
            change e (i, (p i).symm d) = e (i, j)
            rw [← hp', Equiv.symm_apply_apply]
          · rintro h
            obtain ⟨i', _, hh⟩ := Finset.mem_map.mp h
            change e (i', (p i').symm d) = e (i, j) at hh
            rw [← hh, hw, Equiv.apply_symm_apply]
        rw [he]
        change (Finset.univ.map f).card = rows.length
        simp
      rw [hcard]
      change (approvalRows n k rows).length / (k + 1) ≤ rows.length ∧
        rows.length ≤ ((approvalRows n k rows).length + (k + 1) - 1) / (k + 1)
      rw [length_approvalRows]
      have hk : 0 < k + 1 := Nat.succ_pos _
      rw [Nat.mul_div_cancel _ hk]
      exact ⟨le_rfl, (Nat.le_div_iff_mul_le hk).2 (by omega)⟩
    · have happ (v : Fin (approvalRows n k rows).length) :
          ((approvalRows n k rows).get v).getD (w v).val false = true := by
        obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective v
        rw [hw, show e (i, j) = voterEquiv n k rows (i, j) from rfl, get_approvalRows]
        by_cases hj : j = 0
        · subst j
          simpa [hp, a] using (hchoose i).choose_spec
        · rw [ite_eq_right hj]
          exact List.getD_replicate _ (p i j).val.isLt
      change (Finset.univ.filter (fun v => ((approvalRows n k rows).get v).getD
        (w v).val false = false)).card ≤ 0
      apply Nat.le_of_eq
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact Bool.false_ne_true ((Finset.mem_filter.mp hv).2.symm.trans (happ v))

open Computability (encodeNat decodeNat)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private def edgeRow (n i j : ℕ) : Bits :=
  List.replicate i false ++ [true] ++ List.replicate (j - i - 1) false ++ [true] ++
    List.replicate (n - j - 1) false

private theorem edgeRow_length {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    (edgeRow n i j).length = n := by
  simp only [edgeRow, List.length_append, List.length_replicate, List.length_singleton]
  omega

private theorem edgeRow_getD {n i j c : ℕ} (hij : i < j) (hjn : j < n) (hc : c < n) :
    (edgeRow n i j).getD c false = true ↔ c = i ∨ c = j := by
  simp only [edgeRow, List.append_assoc, List.cons_append, List.nil_append]
  by_cases h₁ : c < i
  · rw [List.getD_append _ _ _ _ (by simpa using h₁), List.getD_replicate _ h₁]
    have hn₁ : c ≠ i := by omega
    have hn₂ : c ≠ j := by omega
    simp [hn₁, hn₂]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate]
    by_cases hi : c = i
    · simp [hi]
    · rw [show c - i = c - i - 1 + 1 by omega, List.getD_cons_succ]
      by_cases h₂ : c < j
      · have hlt : c - i - 1 < j - i - 1 := by omega
        rw [List.getD_append _ _ _ _ (by simpa using hlt), List.getD_replicate _ hlt]
        have hn₂ : c ≠ j := by omega
        simp [hi, hn₂]
      · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate]
        by_cases hj : c = j
        · simp [hj]
        · rw [show c - i - 1 - (j - i - 1) = c - j - 1 + 1 by omega,
            List.getD_cons_succ, List.getD_replicate _ (by omega)]
          simp [hi, hj]

private def graphRows (n : ℕ) (bits : Bits) : List Bits :=
  List.replicate n true :: ((pairs n).zip bits).map fun (p, b) =>
    if b then edgeRow n p.1 p.2 else List.replicate n true

private theorem graphRows_length {n : ℕ} (bits : Bits) :
    ∀ row ∈ graphRows n bits, row.length = n := by
  intro row hr
  rcases List.mem_cons.mp hr with rfl | h
  · simp
  · obtain ⟨⟨⟨i, j⟩, b⟩, hm, rfl⟩ := List.mem_map.mp h
    obtain ⟨hij, hjn⟩ := mem_pairs.mp (List.of_mem_zip hm).1
    cases b <;> simp [edgeRow_length hij hjn]

private def pairCovered {n : ℕ} (s : Finset (Fin n)) (p : ℕ × ℕ) (b : Bool) : Bool :=
  !b || decide (∃ c ∈ s, c.val = p.1 ∨ c.val = p.2)

private theorem cover_pairs {n : ℕ} {bits : Bits} (hlen : bits.length = (pairs n).length)
    (s : Finset (Fin n)) :
    KGVerify.SetOk .cover n bits s ↔
      ∀ pb ∈ (pairs n).zip bits, pairCovered s pb.1 pb.2 = true := by
  rw [← List.all_eq_true, KGVerify.all_zip_pairs hlen]
  unfold KGVerify.SetOk
  have test (a b : Fin n) (v : Bool) :
      KGVerify.Mode.cover.ok v (decide (a ∈ s)) (decide (b ∈ s)) = true ↔
        pairCovered s (a.val, b.val) v = true := by
    cases v with
    | false => rfl
    | true =>
      simp only [KGVerify.Mode.ok, pairCovered, Bool.not_true, Bool.false_or,
        Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (ha | hb)
        · exact ⟨a, ha, Or.inl rfl⟩
        · exact ⟨b, hb, Or.inr rfl⟩
      · rintro ⟨c, hc, h | h⟩
        · exact Or.inl (Fin.ext h ▸ hc)
        · exact Or.inr (Fin.ext h ▸ hc)
  constructor
  · intro h i j hij hjn
    exact (test ⟨i, by omega⟩ ⟨j, hjn⟩ _).1 (h ⟨i, by omega⟩ ⟨j, hjn⟩ hij)
  · intro h i j hij
    exact (test i j _).2 (h i.val j.val hij j.isLt)

private theorem cover_rows {n k : ℕ} {bits : Bits} (hlen : bits.length = (pairs n).length) :
    MonroeApprovalFeasible (election n k (graphRows n bits)) ↔
      ∃ s : Finset (Fin n), s.card = k + 1 ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  rw [election_feasible _ _ _ (by simp [graphRows]), KGVerify.cover_iff]
  refine exists_congr fun s => and_congr_right fun hs => ?_
  rw [cover_pairs hlen]
  have hu : ∃ c ∈ s, (List.replicate n true).getD c.val false = true := by
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    refine ⟨c, hc, ?_⟩
    exact List.getD_replicate _ c.isLt
  constructor
  · intro h pb hm
    rcases pb with ⟨⟨i, j⟩, b⟩
    obtain ⟨hij, hjn⟩ := mem_pairs.mp (List.of_mem_zip hm).1
    cases b with
    | false => rfl
    | true =>
      have hm' : edgeRow n i j ∈ graphRows n bits :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
      obtain ⟨c, hc, hrow⟩ := h _ hm'
      simpa [pairCovered] using
        (show ∃ c ∈ s, c.val = i ∨ c.val = j from
          ⟨c, hc, (edgeRow_getD hij hjn c.isLt).1 hrow⟩)
  · intro h row hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hu
    obtain ⟨⟨⟨i, j⟩, b⟩, hm, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hij, hjn⟩ := mem_pairs.mp (List.of_mem_zip hm).1
    cases b with
    | false => exact hu
    | true =>
      obtain ⟨c, hc, hrow⟩ : ∃ c ∈ s, c.val = i ∨ c.val = j := by
        simpa [pairCovered] using h ((i, j), true) hm
      exact ⟨c, hc, (edgeRow_getD hij hjn c.isLt).2 hrow⟩

private theorem encode_election (n k : ℕ) (rows : List Bits) :
    bitEncode (election n k rows) =
      pack (encodeNat n)
        (pack (bitEncode (approvalRows n k rows)) (delimit (encodeNat (k + 1)))) := by
  change pack (encodeNat n) (pack (bitEncode (approvalRows n k rows))
    (pack (encodeNat (k + 1)) (encodeNat 0))) = _
  simp [pack, show encodeNat 0 = [] from rfl]

private theorem walk_indices (F : Bits → Bits → Bits → Bits) (c xs : Bits) (a : ℕ) :
    walk F c (List.replicate a false) xs =
      (List.range xs.length).flatMap fun j =>
        F c (List.replicate (a + j) false) (xs.drop j) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    rw [walk, ← List.replicate_succ, ih, List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    simp [Nat.add_assoc, Nat.add_comm 1]

private def paint (b : Bool) (xs : Bits) : Bits := List.replicate xs.length b

private theorem polyPaint (b : Bool) : IsPolyTime (paint b) := by
  have h : scan (fun (_ : Unit) _ => ((), [b])) (fun _ => []) () = paint b := by
    funext x
    induction x with
    | nil => rfl
    | cons a x ih =>
      change b :: scan _ _ () x = b :: paint b x
      rw [ih]
  rw [← h]
  exact polyScan _ _ _

private theorem polyEncodeBits : IsPolyTime (bitEncode : Bits → Bits) :=
  KeyTheorems.PHCollapse.polyEncode

open Cslib.Complexity Turing TM2Program in
private theorem polyLengthNat : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  let comp := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := comp) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨v, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S])
    (by simp [S])
  exact ⟨v, U, by simpa [comp, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private def edgeChunk (p q ys : Bits) : Bits :=
  delimit (bitEncode (p ++ [true] ++ paint false ys.tail ++ [true] ++ q))

private theorem polyEdgeChunk :
    IsPolyTime fun s => edgeChunk (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have ha := polyFirstFrame
  have hb := polyAfterFrame
  have ht := polyConst [true]
  have hu := (hb.comp (hb.comp polyTail)).comp (polyPaint false)
  have h := polyAppend (polyAppend (polyAppend (polyAppend ha ht) hu) ht) (hb.comp ha)
  exact (h.comp polyEncodeBits).comp polyDelimit

private def pairedRows (u : Bits) : Bits :=
  walk (fun _ p xs => walk edgeChunk p [] xs.tail) [] [] u

private theorem polyPairedRows : IsPolyTime pairedRows := by
  apply polyWalkOf _ (polyConst []) polyId
  exact polyWalkOf polyEdgeChunk (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp (polyAfterFrame.comp polyTail))

private theorem range_reverse_above (n i : ℕ) :
    ((List.range n).reverse.filter (i < ·)) =
      (List.range (n - (i + 1))).map fun t => n - 1 - t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.filter_cons, ih]
    by_cases h : i < n
    · simp only [h, decide_true, ↓reduceIte, Nat.add_sub_cancel]
      rw [show n + 1 - (i + 1) = (n - (i + 1)) + 1 by omega, List.range_succ_eq_map,
        List.map_cons, List.map_map]
      simp only [Nat.sub_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro t _
      simp
      omega
    · have e : n - (i + 1) = 0 := by omega
      have e' : n + 1 - (i + 1) = 0 := by omega
      simp [h, e, e']

private theorem flatMap_comp {α β γ : Type} (f : α → List β) (g : β → List γ)
    (l : List α) : (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.flatMap_append, ih]

private theorem pairedRows_encode (u : Bits) :
    pairedRows u = bitEncode ((pairs u.length).map fun p => edgeRow u.length p.1 p.2) := by
  rw [pairedRows, show ([] : Bits) = List.replicate 0 false from rfl, walk_indices,
    bitEncode_eq_flatMap, pairs, List.map_flatMap, flatMap_comp]
  apply List.flatMap_congr
  intro i hi
  have hil := List.mem_range.mp hi
  rw [range_reverse_above, List.map_map, List.flatMap_map, List.flatMap_map, walk_indices]
  simp only [List.length_tail, List.length_drop, Nat.zero_add, Function.comp_def]
  rw [show u.length - i - 1 = u.length - (i + 1) by omega]
  apply List.flatMap_congr
  intro t ht
  have ht' := List.mem_range.mp ht
  simp only [edgeChunk, edgeRow, paint, List.length_tail, List.length_drop]
  rw [show u.length - i - 1 - t - 1 = u.length - 1 - t - i - 1 by omega,
    show u.length - (u.length - 1 - t) - 1 = t by omega]

private def universal (u : Bits) : Bits := delimit (bitEncode (paint true u))

private theorem polyUniversal : IsPolyTime universal :=
  ((polyPaint true).comp polyEncodeBits).comp polyDelimit

private def copies (u k : Bits) : Bits :=
  walk (fun c _ _ => c) (universal u) [] k

private theorem polyCopies :
    IsPolyTime (fun s => copies (firstFrame s) (afterFrame s)) :=
  polyWalkOf polyFirstFrame (polyFirstFrame.comp polyUniversal) polyAfterFrame

private theorem copies_encode (u k : Bits) :
    copies u k = bitEncode (List.replicate k.length (List.replicate u.length true)) := by
  have h (c p xs : Bits) :
      walk (fun c _ _ => c) c p xs = (List.replicate xs.length c).flatten := by
    induction xs generalizing p with
    | nil => rfl
    | cons b xs ih => simp [walk, ih, List.replicate_succ]
  rw [copies, h, bitEncode_eq_flatMap, List.flatMap_def, List.map_replicate]
  simp [universal, paint]

private def rowChunk (c p xs : Bits) : Bits :=
  (if xs.headD false then delimit (frameAt (encodeNat p.length) (firstFrame c))
    else firstFrame (afterFrame c)) ++ afterFrame (afterFrame c)

private theorem polyRowChunk :
    IsPolyTime (fun s => rowChunk (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) := by
  have ha := polyFirstFrame
  have hb := polyAfterFrame
  have hu := ha.comp (hb.comp ha)
  have hc := ha.comp (hb.comp hb)
  have hx := polyHead (hb.comp hb)
  have hi := (hb.comp ha).comp polyLengthNat
  have he := (polyFrameAt hi (ha.comp ha)).comp polyDelimit
  exact polyAppend (polyIte hx he hu) hc

private def framedVoters (u k bits : Bits) : Bits :=
  let all := universal u
  let extra := copies u k
  all ++ extra ++ walk rowChunk (pack (pairedRows u) (pack all extra)) [] bits

private theorem polyFramedVoters :
    IsPolyTime fun s => framedVoters (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have ha := polyFirstFrame
  have hb := polyAfterFrame
  have hu := ha.comp polyUniversal
  have he := (polyPack' ha (hb.comp ha)).comp polyCopies
  have hc := polyPack' (ha.comp polyPairedRows) (polyPack' hu (by
    simpa [pack, Function.comp_def] using he))
  have hw := polyWalkOf polyRowChunk hc (hb.comp hb)
  simpa [framedVoters, pack, Function.comp_def] using
    polyAppend (polyAppend hu he) hw

private theorem framedVoters_encode (u k bits : Bits)
    (hlen : bits.length = (pairs u.length).length) :
    framedVoters u k bits =
      bitEncode (approvalRows u.length k.length (graphRows u.length bits)) := by
  let all : Bits := List.replicate u.length true
  let extra := List.replicate k.length all
  let es := (pairs u.length).map fun p => edgeRow u.length p.1 p.2
  have hu : universal u = delimit (bitEncode all) := by simp [universal, all, paint]
  have hl : es.length = bits.length := by simp [es, hlen]
  have ha (i : ℕ) (hi : i < es.length) :
      frameAt (encodeNat i) (bitEncode es) = bitEncode es[i] := by
    change (match undelimitBlocks ((es.map bitEncode).map delimit).flatten with
      | some bs => bs.getD (decodeNat (encodeNat i)) []
      | none => []) = _
    rw [undelimitBlocks_flatten_delimit, Computability.decode_encodeNat]
    simp [List.getD_eq_getElem?_getD, hi]
  rw [framedVoters, hu, copies_encode, pairedRows_encode]
  change delimit (bitEncode all) ++ bitEncode extra ++
    walk rowChunk (pack (bitEncode es) (pack (delimit (bitEncode all)) (bitEncode extra))) [] bits =
      bitEncode (approvalRows u.length k.length (graphRows u.length bits))
  have encAppend (a b : List Bits) : bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
    simp only [bitEncode_eq_flatMap, List.flatMap_append]
  have hb (rs : List Bits) :
      bitEncode (approvalRows u.length k.length rs) =
        rs.flatMap fun row => delimit (bitEncode row) ++ bitEncode extra := by
    induction rs with
    | nil => rfl
    | cons a rs ih =>
      change bitEncode ((a :: extra) ++ approvalRows u.length k.length rs) = _
      rw [encAppend, bitEncode_cons, ih, List.flatMap_cons, List.append_assoc]
  have indexed {α β : Type} (F : α → List β) (l : List α) (default : α) :
      l.flatMap F = (List.range l.length).flatMap (fun i => F (l.getD i default)) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
        List.flatMap_map, ih]
      simp
  rw [hb, graphRows, List.flatMap_cons, List.flatMap_map,
    show ([] : Bits) = List.replicate 0 false from rfl, walk_indices]
  apply congrArg (fun tail => (delimit (bitEncode all) ++ bitEncode extra) ++ tail)
  rw [indexed _ _ ((0, 0), false)]
  simp only [Nat.zero_add]
  rw [show ((pairs u.length).zip bits).length = bits.length by simp [hlen]]
  apply List.flatMap_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  have hei : i < es.length := by omega
  have hz : i < ((pairs u.length).zip bits).length := by
    rw [List.length_zip, ← hlen, min_self]
    exact hi'
  simp only [rowChunk, pack, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz, Option.getD_some, List.getElem_zip]
  rw [ha i hei]
  simp only [es, List.getElem_map]
  have head_getD (xs : Bits) (j : ℕ) : (xs.drop j).headD false = xs.getD j false := by
    induction j generalizing xs with
    | zero => cases xs <;> rfl
    | succ j ih => cases xs <;> simp
  have head : (bits.drop i).headD false = bits[i] := by
    rw [head_getD]
    exact List.getD_eq_getElem _ _ hi'
  rw [head]
  split <;> rfl

private def unaryStep (keepCount : Bool) (active b : Bool) : Bool × Bits :=
  if active then (b, if b && keepCount then [true] else []) else
    (false, if keepCount then [] else [b])

private def unaryPart (keepCount : Bool) : Bits → Bits :=
  scan (unaryStep keepCount) (fun _ => []) true

private theorem unaryPart_eq (keepCount : Bool) (n : ℕ) (r : Bits) :
    unaryPart keepCount (List.replicate n true ++ false :: r) =
      if keepCount then List.replicate n true else r := by
  have done (r : Bits) : scan (unaryStep keepCount) (fun _ => []) false r =
      if keepCount then [] else r := by
    induction r with
    | nil => cases keepCount <;> rfl
    | cons b r ih => cases keepCount <;> simp [scan, unaryStep, ih]
  induction n with
  | zero => cases keepCount <;> simp [unaryPart, scan, unaryStep, done]
  | succ n ih =>
    cases keepCount with
    | false => exact ih
    | true => exact congrArg (true :: ·) ih

private def allFalse (bits : Bits) : Bool := bits.all (!·)

private theorem polyAllFalse : IsPolyTime allFalse := by
  let step (q b : Bool) : Bool × Bits := (q && !b, [])
  have hs (q : Bool) (x : Bits) :
      scan step (fun b => [b]) q x = [q && allFalse x] := by
    induction x generalizing q with
    | nil => simp [scan, allFalse]
    | cons b x ih => simp [scan, step, ih, allFalse, Bool.and_assoc]
  have h := polyHead (polyScan step (fun b => [b]) true)
  convert h using 2 with s
  simp [hs]

private def emitElection (u k bits : Bits) : Bits :=
  pack (encodeNat u.length) (pack (framedVoters u k bits) (delimit (encodeNat (k.length + 1))))

private theorem polyEmitElection :
    IsPolyTime fun s => emitElection (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have h := (polyAppend (polyConst [true]) (polyAfterFrame.comp polyFirstFrame)).comp polyLengthNat
  exact polyPack' (polyFirstFrame.comp polyLengthNat)
    (polyPack' polyFramedVoters (h.comp polyDelimit))

private def yesElection : MonroeApprovalInstance := election 1 0 [[true]]

private def noElection : MonroeApprovalInstance := election 0 0 [[]]

private theorem yes_accepts : monroeApprovalDec (bitEncode yesElection) = true := by
  classical
  rw [monroeApprovalDec, bitDecode_bitEncode]
  apply decide_eq_true
  refine ⟨election_wellFormed (by simp), (election_feasible _ _ _ (by simp)).2 ?_⟩
  exact ⟨{0}, by simp, by simp⟩

private theorem no_rejects : monroeApprovalDec (bitEncode noElection) = false := by
  rw [monroeApprovalDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, h⟩
  obtain ⟨s, hs, _⟩ := (election_feasible _ _ _ (by simp)).1 h
  simp [Finset.eq_empty_of_isEmpty s] at hs

private def fromCover (s : Bits) : Bits :=
  let kw := unaryPart true s
  let rest := unaryPart false s
  let nw := unaryPart true rest
  let bits := unaryPart false rest
  if kw.isEmpty then
    if allFalse bits then bitEncode yesElection else bitEncode noElection
  else emitElection nw kw.tail bits

private theorem polyFromCover : IsPolyTime fromCover := by
  have u (b : Bool) : IsPolyTime (unaryPart b) := polyScan _ _ _
  have hp := (polyPack' ((u false).comp (u true)) (polyPack' ((u true).comp polyTail)
    ((u false).comp (u false)))).comp polyEmitElection
  apply polyIte ((u true).comp polyIsEmpty)
    (polyIte (((u false).comp (u false)).comp polyAllFalse) (polyConst _) (polyConst _))
  simpa [pack, Function.comp_def] using hp

private theorem empty_cover {n : ℕ} {bits : Bits} (hlen : bits.length = (pairs n).length) :
    vertexCoverDec (encodeKG 0 n bits) = allFalse bits := by
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hlen,
    KGVerify.cover_iff]
  have hz : ∀ s : Finset (Fin n), s.card = 0 ↔ s = ∅ := fun _ => Finset.card_eq_zero
  simp only [hz, exists_eq_left]
  rw [cover_pairs hlen, allFalse, List.all_eq_true]
  simp only [pairCovered, Finset.notMem_empty, false_and, exists_false, decide_false,
    Bool.or_false]
  have he : ((pairs n).zip bits).map Prod.snd = bits := List.map_snd_zip (by omega)
  constructor
  · intro h b hb
    rw [← he] at hb
    obtain ⟨⟨p, v⟩, hm, rfl⟩ := List.mem_map.mp hb
    exact h (p, v) hm
  · intro h pb hp
    apply h
    rw [← he]
    exact List.mem_map_of_mem hp

private theorem fromCover_correct (k n : ℕ) (bits : Bits)
    (hlen : bits.length = (pairs n).length) :
    vertexCoverDec (encodeKG k n bits) = monroeApprovalDec (fromCover (encodeKG k n bits)) := by
  classical
  have h (b : Bool) : unaryPart b (encodeKG k n bits) =
      if b then List.replicate k true else List.replicate n true ++ false :: bits :=
    unaryPart_eq b k _
  cases k with
  | zero =>
    rw [empty_cover hlen]
    have hf : fromCover (encodeKG 0 n bits) =
        if allFalse bits then bitEncode yesElection else bitEncode noElection := by
      simp [fromCover, h, unaryPart_eq]
    rw [hf]
    cases allFalse bits
    · exact no_rejects.symm
    · exact yes_accepts.symm
  | succ k =>
    rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hlen]
    have he : fromCover (encodeKG (k + 1) n bits) =
        bitEncode (election n k (graphRows n bits)) := by
      have hv := framedVoters_encode (List.replicate n true) (List.replicate k true) bits
        (by simpa using hlen)
      rw [List.length_replicate, List.length_replicate] at hv
      simp [fromCover, emitElection, h, unaryPart_eq, List.replicate_succ, hv, encode_election]
    rw [he, monroeApprovalDec, bitDecode_bitEncode, decide_eq_true_eq,
      and_iff_right (election_wellFormed (graphRows_length bits)), cover_rows hlen]

private def coverMap : Bits → Bits := isToVc ∘ flipKG ∘ reduceClique

private theorem coverMap_encoded (x : Bits) :
    ∃ k n bits, coverMap x = encodeKG k n bits ∧ bits.length = (pairs n).length := by
  have hno : ∃ k n bits, noKG = encodeKG k n bits ∧ bits.length = (pairs n).length :=
    ⟨1, 0, [], rfl, rfl⟩
  cases hd : Cslib.CookLevin.decodeCNF x with
  | none =>
    have h : isToVc (flipKG noKG) = noKG := by decide
    simpa [coverMap, Function.comp_def, reduceClique, hd, h] using hno
  | some φ =>
    by_cases h : φ.length ≤ (occs φ).length
    · refine ⟨(occs φ).length - φ.length, (occs φ).length, (cliqueBits φ).map not, ?_, ?_⟩
      · simp [coverMap, reduceClique, hd, toClique, flipKG, isToVc, h]
      · simp [cliqueBits]
    · simpa [coverMap, reduceClique, hd, toClique, flipKG, isToVc, h] using hno

private theorem reduction :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec monroeApprovalDec := by
  have hp : IsPolyTime coverMap := isPolyTime_reduceClique.comp
    (isPolyTime_flipKG.comp isPolyTime_isToVc)
  refine ⟨fromCover ∘ coverMap, hp.comp polyFromCover, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG,
    indSetDec_eq_vertexCoverDec_isToVc]
  change vertexCoverDec (coverMap x) = monroeApprovalDec (fromCover (coverMap x))
  obtain ⟨k, n, bits, he, hl⟩ := coverMap_encoded x
  rw [he, fromCover_correct k n bits hl]

end Helpers

/-- **SAT reduces to MONROE MULTIWINNER (approval misrepresentation).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Procaccia, Rosenschein and Zohar (2008); Betzler, Slinko
and Uhlmann (2013), Theorem 1. -/
public theorem satDec_polyManyOneRed_monroeApproval :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec monroeApprovalDec
    := by
  exact reduction

end MetaMathlibExt.Complexity.NPComplete.MonroeApproval
