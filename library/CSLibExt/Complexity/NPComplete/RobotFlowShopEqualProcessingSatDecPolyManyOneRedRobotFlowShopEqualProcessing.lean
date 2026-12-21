/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopEqualProcessingDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# SAT reduces to robot flow-shop scheduling with equal processing times

`satDec_polyManyOneRed_robotFlowShopEqualProcessing` uses binary PARTITION.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopEqualProcessing

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)
open Cslib.Complexity.Karp

private abbrev Word := List Bool

private theorem pid : IsPolyTime (fun x : Word => x) := by
  have h := polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
  convert h using 2 with x
  induction x with
  | nil => rfl
  | cons b x ih => exact congrArg (b :: ·) ih

private def pack (x y : Word) := delimit x ++ y

private theorem polyDrop {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => (g x).drop (f x).length := by
  let step := fun s => if (firstFrame s).isEmpty then s else
    pack (firstFrame s).tail (afterFrame s).tail
  have hp : IsPolyTime step := polyIte (polyFirstFrame.comp polyIsEmpty) pid
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := hp.iterate 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    unfold step
    split
    · omega
    simp only [pack, List.length_append, length_delimit, List.length_tail]
    omega)
  have he (a b : Word) (k : ℕ) (hk : a.length ≤ k) :
      afterFrame (step^[k] (pack a b)) = b.drop a.length := by
    induction a generalizing b k with
    | nil =>
      have he : step (pack [] b) = pack [] b := by simp [step, pack, firstFrame_delimit]
      rw [Function.iterate_fixed he]
      simp [pack, afterFrame_delimit]
    | cons a as ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply]
        have hs : step (pack (a :: as) b) = pack as b.tail := by
          simp [step, pack, firstFrame_delimit, afterFrame_delimit]
        rw [hs, ih _ k (by simpa using hk)]
        cases b <;> simp [List.drop_succ_cons]
  convert ((polyPack hf hg).comp hi).comp polyAfterFrame using 2 with x
  exact (he _ _ _ (by
    simp only [length_bitEncode_bits, List.length_append, length_delimit]; omega)).symm

private def total (x : Word) := firstFrame (Partition.reduceToSubsetSum x)

private theorem polyTotal : IsPolyTime total :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem encCons (a : ℕ) (as : List ℕ) :
    bitEncode (a :: as) = pack (encodeNat a) (bitEncode as) := rfl

private theorem total_eq (as : List ℕ) : total (bitEncode as) = encodeNat as.sum := by
  simp only [total, Partition.reduceToSubsetSum, bitDecode_bitEncode, encodeSS, firstFrame_delimit]

-- The final field pays for copying p into each output frame.
private def state (p xs acc fuel : Word) := pack p (pack xs (pack acc fuel))

private def advance (s : Word) : Word :=
  let p := firstFrame s
  let xs := firstFrame (afterFrame s)
  let acc := firstFrame (afterFrame (afterFrame s))
  let fuel := afterFrame (afterFrame (afterFrame s))
  let v := total (pack p (delimit (firstFrame xs)))
  state p (afterFrame xs) (acc ++ delimit v) (fuel.drop (delimit (delimit p)).length)

private def step (s : Word) : Word :=
  if (firstFrame (afterFrame s)).isEmpty then s else
    if decide ((advance s).length ≤ (s ++ [false, false, false, false]).length) then advance s
    else s

private theorem polyStep : IsPolyTime step := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have xs := a.comp f
  have v := (polyPack f ((xs.comp f).comp polyDelimit)).comp polyTotal
  have h : IsPolyTime advance := polyPack f (polyPack (xs.comp a)
    (polyPack (polyAppend ((a.comp a).comp f) (v.comp polyDelimit))
      (polyDrop ((f.comp polyDelimit).comp polyDelimit) ((a.comp a).comp a))))
  exact polyIte (xs.comp polyIsEmpty) pid (polyIte
    ((polyPair (polyAppend pid (polyConst [false, false, false, false])) h).comp
      polyLengthLe) h pid)

private def run (s : Word) :=
  firstFrame (afterFrame (afterFrame (step^[(bitEncode s).length + 1] s)))

private theorem polyRun : IsPolyTime run := by
  have h := polyStep.iterate 12 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split
    · omega
    split
    · rename_i h
      simp at h
      omega
    · omega)
  exact ((h.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem run_aux (p : ℕ) (as : List ℕ) (acc fuel : Word) (k : ℕ)
    (hk : as.length ≤ k) (hf : as.length * (4 * (encodeNat p).length + 3) ≤ fuel.length) :
    firstFrame (afterFrame (afterFrame
      (step^[k] (state (encodeNat p) (bitEncode as) acc fuel)))) =
        acc ++ bitEncode (as.map (p + ·)) := by
  induction as generalizing k acc fuel with
  | nil =>
    have he : bitEncode ([] : List ℕ) = [] := rfl
    have hs : step (state (encodeNat p) (bitEncode ([] : List ℕ)) acc fuel) =
        state (encodeNat p) (bitEncode ([] : List ℕ)) acc fuel := by
      simp [step, state, pack, he, firstFrame_delimit, afterFrame_delimit]
    rw [Function.iterate_fixed hs]
    simp [state, pack, firstFrame_delimit, afterFrame_delimit, he]
  | cons a as ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply]
      let s := state (encodeNat p) (bitEncode (a :: as)) acc fuel
      let d := 4 * (encodeNat p).length + 3
      let acc' := acc ++ delimit (encodeNat (p + a))
      rw [List.length_cons, Nat.succ_mul] at hf
      have ha : advance s = state (encodeNat p) (bitEncode as) acc' (fuel.drop d) := by
        have ht : total (delimit (encodeNat p) ++ delimit (encodeNat a)) = encodeNat (p + a) := by
          simpa [encCons, pack, show bitEncode ([] : List ℕ) = [] from rfl] using total_eq [p, a]
        have hd : (delimit (delimit (encodeNat p))).length = d := by
          simp only [length_delimit, d]
          omega
        simp only [advance, s, state, encCons, pack, firstFrame_delimit, afterFrame_delimit,
          ht, hd, acc']
      have hl : (advance s).length ≤ (s ++ [false, false, false, false]).length := by
        rw [ha]
        have hb := SSVerify.length_addB false (encodeNat p) (encodeNat a)
        rw [SSVerify.addB_encodeNat, Bool.toNat_false, Nat.add_zero] at hb
        simp only [s, state, pack, encCons, acc', List.length_append, length_delimit,
          List.length_drop, d, List.length_cons, List.length_nil]
        omega
      have hs : step s = advance s := by
        have hn : (firstFrame (afterFrame s)).isEmpty = false := by
          simp only [s, state, pack, afterFrame_delimit, firstFrame_delimit, encCons]
          cases encodeNat a <;> rfl
        simp only [step, hn, Bool.false_eq_true, ↓reduceIte, decide_eq_true hl]
      rw [hs, ha, ih _ _ k (by simpa using hk) (by rw [List.length_drop]; unfold d; omega)]
      simp [acc', encCons, pack]

private def gadget (p : ℕ) (as : List ℕ) : RobotFlowShopEqualProcessingInstance :=
  (p, 0 :: as.map (p + ·), p + (p + (as.map (p + ·)).sum))

private noncomputable def budget : Polynomial ℕ :=
  Polynomial.X * (4 * Polynomial.X + 3)

private noncomputable def emit (s : Word) : Word :=
  let p := firstFrame s
  let jobs := run (state p (afterFrame s) [] (List.replicate (budget.eval s.length) false))
  pack p (pack ([false] ++ jobs) (total (pack p (pack p jobs))))

private theorem polyEmit : IsPolyTime emit := by
  have j := (polyPack polyFirstFrame
    (polyPack polyAfterFrame (polyPack (polyConst []) (polySize budget)))).comp polyRun
  exact polyPack polyFirstFrame (polyPack (polyAppend (polyConst [false]) j)
    ((polyPack polyFirstFrame (polyPack polyFirstFrame j)).comp polyTotal))

private theorem encLength (as : List ℕ) : as.length ≤ (bitEncode as).length := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [encCons, pack, List.length_append, length_delimit, List.length_cons]
    omega

private theorem emit_eq (as : List ℕ) (p : ℕ) :
    emit (encodeSS as p) = bitEncode (gadget p as) := by
  have he : encodeSS as p = pack (encodeNat p) (bitEncode as) := by
    change delimit (encodeNat p) ++ as.flatMap _ =
      delimit (encodeNat p) ++ ((as.map encodeNat).map delimit).flatten
    simp [List.flatMap_def, Function.comp_def]
  let s := pack (encodeNat p) (bitEncode as)
  let fuel := List.replicate (budget.eval s.length) false
  have h := encLength as
  have hj : run (state (encodeNat p) (bitEncode as) [] fuel) =
      bitEncode (as.map (p + ·)) := by
    apply run_aux
    · simp only [length_bitEncode_bits, state, pack, List.length_append, length_delimit]
      omega
    · simp only [fuel, List.length_replicate, budget, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      apply Nat.mul_le_mul
      · simp only [s, pack, List.length_append, length_delimit]
        omega
      · simp only [s, pack, List.length_append, length_delimit]
        omega
  rw [he]
  simp only [emit, pack, firstFrame_delimit, afterFrame_delimit]
  unfold fuel s pack at hj
  rw [hj]
  have ht := total_eq (p :: p :: as.map (p + ·))
  simp only [encCons, pack, List.sum_cons] at ht
  rw [ht]
  rfl

private noncomputable def reduce (x : Word) :=
  if (bitDecode (α := List ℕ) x).isSome then emit (Partition.reduceToSubsetSum x) else []

private theorem polyReduce : IsPolyTime reduce :=
  polyIte (polyDecodable_list polyDecodable_nat _ pid)
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyEmit) (polyConst [])

private structure Job where
  t : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

private def Valid (p D : ℕ) (j : Job) :=
  j.x + p ≤ j.y ∧ j.y + j.t ≤ j.z ∧ j.z + p ≤ D

private def Sep (p : ℕ) (i j : Job) :=
  (i.x + p ≤ j.x ∨ j.x + p ≤ i.x) ∧
  (i.y + i.t ≤ j.y ∨ j.y + j.t ≤ i.y) ∧
  (i.z + p ≤ j.z ∨ j.z + p ≤ i.z)

private theorem symmSep {p : ℕ} {i j : Job} (h : Sep p i j) : Sep p j i :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

private def Plan (p D : ℕ) (ts : List ℕ) :=
  ∃ js : List Job, js.map Job.t = ts ∧ (∀ j ∈ js, Valid p D j) ∧ js.Pairwise (Sep p)

private theorem plan_iff (p D : ℕ) (ts : List ℕ) :
    RobotFlowShopEqualProcessingFeasible (p, ts, D) ↔ Plan p D ts := by
  let I : FlowShopScheduling.FlowShopSchedulingInstance :=
    (3, ts.map (fun t => [p, t, p]), D)
  have hl : I.2.1.length = ts.length := List.length_map _
  have len (m : Fin 3) (j : Fin I.2.1.length) :
      FlowShopScheduling.len I m j = [p, ts[j.val]'(by omega), p].getD m.val 0 := by
    have hj : j.val < ts.length := by omega
    simp [FlowShopScheduling.len, I, hj]
  change FlowShopScheduling.FlowShopSchedulingFeasible I ↔ _
  constructor
  · rintro ⟨σ, hd, hs, ho⟩
    let f (j : Fin I.2.1.length) : Job :=
      ⟨ts[j.val]'(by omega), σ (0 : Fin 3) j, σ (1 : Fin 3) j, σ (2 : Fin 3) j⟩
    refine ⟨List.ofFn f, ?_, ?_, ?_⟩
    · apply List.ext_getElem
      · simp [hl]
      · intro i hi hi'
        simp [f]
    · intro j hj
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
      have h₁ := ho (0 : Fin 3) (by change 1 < 3; decide) k
      have h₂ := ho (1 : Fin 3) (by change 2 < 3; decide) k
      have h₃ := hd (2 : Fin 3) k
      rw [len] at h₁ h₂ h₃
      exact ⟨h₁, h₂, h₃⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      have hp (m : Fin 3) := hs m ⟨i, hi⟩ ⟨j, hj⟩ (by simp; omega)
      simp only [len] at hp
      exact ⟨hp 0, hp 1, hp 2⟩
  · rintro ⟨js, rfl, hv, hs⟩
    have he : I.2.1.length = js.length := hl.trans (List.length_map _)
    let f (j : Fin I.2.1.length) := js[j.val]'(by omega)
    have ht (j : Fin I.2.1.length) :
        (js.map Job.t)[j.val]'(by omega) = (f j).t := List.getElem_map _
    let σ (m : Fin 3) (j : Fin I.2.1.length) :=
      if m.val = 0 then (f j).x else if m.val = 1 then (f j).y else (f j).z
    have good (j) : Valid p D (f j) := hv _ (List.getElem_mem _)
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro m j
      obtain ⟨a,b,c⟩ := good j
      change Fin 3 at m
      rw [len, ht]
      change _ ≤ D
      fin_cases m <;> simp [σ] <;> omega
    · intro m j k hjk
      have sep : Sep p (f j) (f k) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with h | h
        · exact List.pairwise_iff_getElem.mp hs _ _ (by omega) (by omega) h
        · exact symmSep (List.pairwise_iff_getElem.mp hs _ _ (by omega) (by omega) h)
      change Fin 3 at m
      rw [len, len, ht, ht]
      fin_cases m
      · exact sep.1
      · exact sep.2.1
      · exact sep.2.2
    · intro m hm j
      change Fin 3 at m
      rw [len, ht]
      change m.val + 1 < 3 at hm
      fin_cases m
      · exact (good j).1
      · exact (good j).2.1
      · contradiction

private theorem liftPerm {xs ys : List ℕ} (h : xs.Perm ys) (js : List Job)
    (he : js.map Job.t = xs) : ∃ ks : List Job, js.Perm ks ∧ ks.map Job.t = ys := by
  induction h generalizing js with
  | nil => exact ⟨js, .refl _, he⟩
  | cons a h ih =>
    cases js with
    | nil => simp at he
    | cons j js =>
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨ks, hk, he'⟩ := ih js he.2
      exact ⟨j :: ks, hk.cons _, by simp [he.1, he']⟩
  | swap a b l =>
    match js with
    | [] | [_] => simp at he
    | i :: j :: js =>
      simp only [List.map_cons, List.cons.injEq] at he
      exact ⟨j :: i :: js, .swap _ _ _, by simp [he.1, he.2.1, he.2.2]⟩
  | trans _ _ ih ih' =>
    obtain ⟨ks, hk, he'⟩ := ih js he
    obtain ⟨ls, hl, he''⟩ := ih' ks he'
    exact ⟨ls, hk.trans hl, he''⟩

private def Ready (p D x y : ℕ) (ts : List ℕ) :=
  ∃ js : List Job, js.map Job.t = ts ∧
    (∀ j ∈ js, Valid p D j ∧ x ≤ j.x ∧ y ≤ j.y ∧ x + 3 * p ≤ j.z) ∧
    js.Pairwise (Sep p)

private theorem prepend {p D x y t : ℕ} {ts : List ℕ}
    (h₁ : x + p ≤ y) (h₂ : y + t ≤ x + 3 * p) (h₃ : x + 4 * p ≤ D)
    (h : Ready p D (x + p) (y + t) ts) : Ready p D x y (t :: ts) := by
  obtain ⟨js, he, hv, hs⟩ := h
  refine ⟨⟨t,x,y,x + 3 * p⟩ :: js, by simp [he], ?_, List.pairwise_cons.mpr ⟨?_, hs⟩⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨⟨h₁, h₂, by dsimp; omega⟩, le_rfl, le_rfl, le_rfl⟩
    · obtain ⟨a,b,c,d⟩ := hv j hj
      exact ⟨a, by omega, by omega, by omega⟩
  · intro j hj
    obtain ⟨_,b,c,d⟩ := hv j hj
    exact ⟨.inl b, .inl c, .inl (by dsimp; omega)⟩

private theorem block (p D x : ℕ) (as ts : List ℕ) (ha : as.sum ≤ p)
    (hd : x + as.length * p + 3 * p ≤ D)
    (h : Ready p D (x + as.length * p) (x + as.length * p + 2 * p) ts) :
    Ready p D x (x + 2 * p - as.sum) (as.map (p + ·) ++ ts) := by
  induction as generalizing x with
  | nil =>
    simp only [List.length_nil, zero_mul, Nat.add_zero] at h
    simp only [List.sum_nil, Nat.sub_zero, List.map_nil, List.nil_append]
    exact h
  | cons a as ih =>
    rw [List.sum_cons] at ha ⊢
    rw [List.length_cons, Nat.succ_mul] at hd h
    simp only [List.map_cons, List.cons_append]
    apply prepend (by omega) (by omega) (by omega)
    rw [show x + 2 * p - (a + as.sum) + (p + a) = x + p + 2 * p - as.sum by omega]
    apply ih _ (by omega) (by omega)
    convert h using 1 <;> omega

private theorem sumTimes (p : ℕ) (as : List ℕ) :
    (as.map (p + ·)).sum = as.length * p + as.sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, List.sum_cons]
    omega

private theorem forward (p : ℕ) (as : List ℕ) (ht : as.sum = 2 * p)
    (h : ∃ s : List ℕ, s.Sublist as ∧ s.sum = p) :
    RobotFlowShopEqualProcessingFeasible (gadget p as) := by
  obtain ⟨s, hs, he⟩ := h
  obtain ⟨r, hr⟩ := hs.exists_perm_append
  have hr' := hr.sum_eq
  rw [List.sum_append] at hr'
  have hl := hr.length_eq
  rw [List.length_append] at hl
  let D := p + (p + (as.map (p + ·)).sum)
  have hd : D = s.length * p + r.length * p + 4 * p := by
    unfold D
    rw [sumTimes, hl, Nat.add_mul, ht]
    omega
  have h₂ := block p D (0 + s.length * p + p) r [] (by omega) (by omega)
    ⟨[], rfl, by simp, by simp⟩
  rw [show 0 + s.length * p + p + 2 * p - r.sum = 0 + s.length * p + 2 * p by omega] at h₂
  have h₃ := prepend (x := 0 + s.length * p) (y := 0 + s.length * p + 2 * p)
    (t := 0) (by omega) (by omega) (by omega) h₂
  obtain ⟨js, hj, hv, hp⟩ := block p D 0 s _ (by omega) (by omega) h₃
  have perm : (s.map (p + ·) ++ 0 :: r.map (p + ·)).Perm
      (0 :: as.map (p + ·)) := by
    have hm := hr.symm.map (p + ·)
    rw [List.map_append] at hm
    exact List.perm_middle.trans (hm.cons _)
  rw [List.append_nil] at hj
  obtain ⟨ks, hk, he'⟩ := liftPerm perm js hj
  apply (plan_iff _ _ _).mpr
  exact ⟨ks, he', fun j hj => (hv j (hk.mem_iff.mpr hj)).1, hp.perm hk symmSep⟩

-- Count occupied unit intervals on one machine.
private theorem capacity {p : ℕ} (start dur : Job → ℕ)
    (sep : ∀ i j, Sep p i j → start i + dur i ≤ start j ∨ start j + dur j ≤ start i)
    (js : List Job) (hp : js.Pairwise (Sep p)) (lo hi : ℕ)
    (bounds : ∀ j ∈ js, lo ≤ start j ∧ start j + dur j ≤ hi) :
    (js.map dur).sum ≤ hi - lo := by
  let slots (j : Job) := Finset.Ico (start j) (start j + dur j)
  have aux (l : List Job) (h : l.Pairwise (Sep p)) :
      ∃ s : Finset ℕ, s.card = (l.map dur).sum ∧ ∀ k ∈ s, ∃ j ∈ l, k ∈ slots j := by
    induction l with
    | nil => exact ⟨∅, by simp, by simp⟩
    | cons i l ih =>
      obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
      obtain ⟨s,hs,hm⟩ := ih hb
      have hd : Disjoint (slots i) s := by
        apply Finset.disjoint_left.mpr
        intro k hk hk'
        obtain ⟨j,hj,hk''⟩ := hm k hk'
        have := sep i j (ha j hj)
        have := Finset.mem_Ico.mp hk
        have := Finset.mem_Ico.mp hk''
        omega
      refine ⟨slots i ∪ s, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hd, hs]
        simp [slots]
      · intro k hk
        rcases Finset.mem_union.mp hk with hk | hk
        · exact ⟨i, by simp, hk⟩
        obtain ⟨j,hj,hk⟩ := hm k hk
        exact ⟨j, List.mem_cons_of_mem _ hj, hk⟩
  obtain ⟨s,hs,hm⟩ := aux js hp
  have sub : s ⊆ Finset.Ico lo hi := by
    intro k hk
    obtain ⟨j,hj,hk⟩ := hm k hk
    obtain ⟨a,b⟩ := bounds j hj
    obtain ⟨c,d⟩ := Finset.mem_Ico.mp hk
    exact Finset.mem_Ico.mpr ⟨a.trans c, d.trans_le b⟩
  simpa [hs] using Finset.card_le_card sub

private theorem splitJobs (m : Job) (js : List Job) (p : ℕ)
    (h : ∀ j ∈ js, Sep p m j) :
    ∃ l r : List Job, js.Perm (l ++ r) ∧ l.Sublist js ∧
      (∀ j ∈ l, j.y + j.t ≤ m.y) ∧ ∀ j ∈ r, m.y ≤ j.y := by
  induction js with
  | nil => exact ⟨[], [], .refl _, .slnil, by simp, by simp⟩
  | cons j js ih =>
    obtain ⟨l,r,hp,hs,hl,hr⟩ := ih (fun i hi => h i (by simp [hi]))
    rcases (h j (by simp)).2.1 with hj | hj
    · refine ⟨l, j :: r, (hp.cons j).trans List.perm_middle.symm, hs.cons _, hl, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      exact hr _ hi
    · refine ⟨j :: l, r, hp.cons j, hs.cons_cons _, ?_, hr⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hj
      exact hl _ hi

private theorem constSum (js : List Job) (p : ℕ) :
    (js.map (fun _ => p)).sum = js.length * p := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem backward (p : ℕ) (as : List ℕ) (ht : as.sum = 2 * p)
    (h : RobotFlowShopEqualProcessingFeasible (gadget p as)) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = p := by
  let D := p + (p + (as.map (p + ·)).sum)
  obtain ⟨jobs,he,hv,hp⟩ := (plan_iff p D (0 :: as.map (p + ·))).mp h
  cases jobs with
  | nil => simp at he
  | cons m js =>
    obtain ⟨hm,he⟩ := List.cons.inj he
    obtain ⟨hmj,hj⟩ := List.pairwise_cons.mp hp
    obtain ⟨l,r,hperm,hsub,hl,hr⟩ := splitJobs m js p hmj
    have hpair := hj.perm hperm symmSep
    obtain ⟨pl,pr,pc⟩ := List.pairwise_append.mp hpair
    have hmem (j) (hj : j ∈ l ∨ j ∈ r) := hperm.mem_iff.mpr (List.mem_append.mpr hj)
    have vl (j) (hj : j ∈ l) := hv j (List.mem_cons_of_mem _ (hmem j (.inl hj)))
    have vr (j) (hj : j ∈ r) := hv j (List.mem_cons_of_mem _ (hmem j (.inr hj)))
    have vm := hv m (by simp)
    have hn : as.length = l.length + r.length := by
      have ha := congrArg List.length he
      have hb := hperm.length_eq
      simp only [List.length_map, List.length_append] at ha hb
      omega
    have hd : D = l.length * p + r.length * p + 4 * p := by
      unfold D
      rw [sumTimes, ht, hn, Nat.add_mul]
      omega
    let cut := l.length * p + 2 * p
    have left (i) (hi : i ∈ l) : i.y + i.t ≤ cut := by
      have hs : (i :: m :: r).Pairwise (Sep p) := by
        simp only [List.pairwise_cons]
        refine ⟨?_, fun j hj => hmj _ (hmem j (.inr hj)), pr⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact symmSep (hmj _ (hmem i (.inl hi)))
        exact pc i hi j hj
      have hc := capacity Job.z (fun _ => p) (fun _ _ h => h.2.2) _ hs (i.y + i.t) D
        (by
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact ⟨(vl _ hi).2.1, (vl _ hi).2.2⟩
          have := hl i hi
          rcases List.mem_cons.mp hj with rfl | hj
          · unfold Valid at vm
            constructor <;> omega
          obtain ⟨_,a,b⟩ := vr j hj
          have := hr j hj
          exact ⟨by omega, b⟩)
      rw [constSum, List.length_cons, List.length_cons, Nat.succ_mul, Nat.succ_mul] at hc
      have := (vl i hi).2
      unfold cut
      omega
    have right (i) (hi : i ∈ r) : cut ≤ i.y := by
      have hs : (i :: m :: l).Pairwise (Sep p) := by
        simp only [List.pairwise_cons]
        refine ⟨?_, fun j hj => hmj _ (hmem j (.inl hj)), pl⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact symmSep (hmj _ (hmem i (.inr hi)))
        exact symmSep (pc j hj i hi)
      have hc := capacity Job.x (fun _ => p) (fun _ _ h => h.1) _ hs 0 i.y
        (by
          intro j hj
          refine ⟨Nat.zero_le _, ?_⟩
          rcases List.mem_cons.mp hj with rfl | hj
          · exact (vr _ hi).1
          have := hr i hi
          rcases List.mem_cons.mp hj with rfl | hj
          · exact vm.1.trans this
          have := hl j hj
          have := (vl j hj).1
          omega)
      rw [constSum, List.length_cons, List.length_cons, Nat.succ_mul, Nat.succ_mul] at hc
      unfold cut
      omega
    have lc := capacity Job.y Job.t (fun _ _ h => h.2.1) l pl p cut
      (fun j hj => ⟨by have := (vl j hj).1; omega, left j hj⟩)
    have rc := capacity Job.y Job.t (fun _ _ h => h.2.1) r pr cut (D - p)
      (fun j hj => ⟨right j hj, by obtain ⟨_,a,b⟩ := vr j hj; omega⟩)
    have hsum := (hperm.map Job.t).sum_eq
    rw [he, List.map_append, List.sum_append, sumTimes, ht, hn, Nat.add_mul] at hsum
    have hs := hsub.map Job.t
    rw [he] at hs
    obtain ⟨s,hs,hs'⟩ := List.sublist_map_iff.mp hs
    have hlen := congrArg List.length hs'
    simp only [List.length_map] at hlen
    rw [hs', sumTimes, ← hlen] at lc hsum
    refine ⟨s,hs,?_⟩
    unfold cut at lc rc
    omega

private theorem correct (x : Word) :
    Partition.partitionDec x = robotFlowShopEqualProcessingDec (reduce x) := by
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp only [Partition.partitionDec, reduce, hx, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]
    rfl
  | some as =>
    have ht : (as.map (· * 2)).sum = 2 * as.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    rw [Bool.eq_iff_iff]
    simp only [Partition.partitionDec, reduce, hx, Option.isSome_some, ↓reduceIte,
      Partition.reduceToSubsetSum, emit_eq, robotFlowShopEqualProcessingDec,
      bitDecode_bitEncode, decide_eq_true_eq]
    rw [Partition.feasible_iff_doubled_sublist]
    exact ⟨fun h => ⟨trivial, forward _ _ ht h⟩, fun h => backward _ _ ht h.2⟩

end Helpers

/-- **SAT reduces to F2;R1|p_ij=p;t_j|C_max.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Hurink and Knust (2001), Theorem 2. -/
public theorem satDec_polyManyOneRed_robotFlowShopEqualProcessing :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopEqualProcessingDec
    := by
  obtain ⟨f, hf, he⟩ := Partition.partition_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact ⟨reduce ∘ f, hf.comp polyReduce, fun x => (he x).trans (correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopEqualProcessing
