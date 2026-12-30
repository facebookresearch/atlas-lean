/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeReleaseMakespanDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.HamPathCheck
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.EquivFin

/-!
# SAT to multiprocessor-task open shop with tree precedence and release dates

Take the graph from `Cslib.Complexity.Karp.reduceCol` and pad it with isolated vertices to
`n`, the length of its unary encoding. Make `n` jobs with unit processing times and three
stages `(u, c)` per vertex `u`. Each stage has a private machine and uses the machine for `u`.
For each edge `uv` and each `c`, give `(u, c)` and `(v, c)` a shared machine. The makespan
bound is `3n`, all release dates are zero and there are no precedence arcs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeReleaseMakespan

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode polySize)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open UnitFlowShopPrecedenceMakespan (UnitJobs Prec)
open MultiprocessorTaskOpenShopPrecedenceMakespan
  (IsMPTOpenShopPrecedenceSchedule IsMPTOpenShopSchedule)
open MultiprocessorTaskFlowShopTreeReleaseMakespan
  (MultiprocessorTaskFlowShopTreeReleaseMakespanInstance releaseDate WellFormed)

/-! ### Stage machine sets -/

-- `A u i` records incidence of vertex `u` with edge number `i`. In each block of seven
-- machine numbers, offset 0 is a vertex, 1–3 are private and 4–6 are for an edge.
private def machines (n : ℕ) (A : ℕ → ℕ → Bool) (u : ℕ) (c : Fin 3) : List ℕ :=
  7 * u :: (7 * u + 1 + c.val) :: (List.range n).flatMap fun i =>
    if A u i then [7 * i + 4 + c.val] else []

private def stages (n : ℕ) (A : ℕ → ℕ → Bool) :=
  (List.finRange n ×ˢ List.finRange 3).map fun s => machines n A s.1 s.2

private def shop (n : ℕ) (A : ℕ → ℕ → Bool) :
    MultiprocessorTaskFlowShopTreeReleaseMakespanInstance :=
  (7 * n, stages n A, List.replicate n (List.replicate (n * 3) 1, 0), [], n * 3)

variable {n : ℕ} {A : ℕ → ℕ → Bool}

private theorem mem_machines {u k : ℕ} {c : Fin 3} : k ∈ machines n A u c ↔
    k = 7 * u ∨ k = 7 * u + 1 + c.val ∨ ∃ i < n, A u i ∧ k = 7 * i + 4 + c.val := by
  simp [machines, List.mem_flatMap, apply_ite (fun l : List ℕ => k ∈ l)]

private theorem private_machine {u v : ℕ} {c d : Fin 3}
    (h : 7 * u + 1 + c.val ∈ machines n A v d) : u = v ∧ c = d := by
  rcases mem_machines.mp h with h | h | ⟨i, _, _, h⟩ <;> omega

private theorem shared_machine {u v k : ℕ} {c d : Fin 3} (hne : u ≠ v)
    (hu : k ∈ machines n A u c) (hv : k ∈ machines n A v d) :
    c = d ∧ ∃ i < n, A u i ∧ A v i := by
  rcases mem_machines.mp hu with h | h | ⟨i, hi, hui, h⟩ <;>
    rcases mem_machines.mp hv with g | g | ⟨j, hj, hvj, g⟩ <;> try omega
  obtain rfl : i = j := by omega
  exact ⟨by omega, i, hi, hui, hvj⟩

private theorem wellFormed (hn : 0 < n) (A : ℕ → ℕ → Bool) : WellFormed (shop n A) := by
  have noPath {m : ℕ} (a b : Fin m) : ¬ Relation.TransGen (Prec []) a b := by
    simp [Relation.TransGen.head'_iff, Prec]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ⟨by simp [shop], fun j => noPath j j⟩,
    Or.inl fun j a _ h _ => (noPath j a h.1).elim⟩
  · apply List.ne_nil_of_length_pos
    simp [shop, stages, List.length_product, hn]
  · intro M hM k hk
    obtain ⟨⟨u, c⟩, _, rfl⟩ := List.mem_map.mp hM
    change k < 7 * n
    rcases mem_machines.mp hk with h | h | ⟨i, hi, _, h⟩ <;> omega
  · change ((stages n A).map List.toFinset).Nodup
    rw [stages, List.map_map]
    apply List.Nodup.map _ ((List.nodup_finRange n).product (List.nodup_finRange 3))
    rintro ⟨u, c⟩ ⟨v, d⟩ h
    change (machines n A u c).toFinset = (machines n A v d).toFinset at h
    have hm : 7 * u.val + 1 + c.val ∈ (machines n A v d).toFinset := by
      rw [← h, List.mem_toFinset]
      exact mem_machines.mpr (.inr (.inl rfl))
    obtain ⟨hu, hc⟩ := private_machine (List.mem_toFinset.mp hm)
    exact Prod.ext (Fin.ext hu) hc
  · intro M hM
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hM
    exact List.cons_ne_nil _ _
  · simp [shop, stages, UnitJobs, List.mem_replicate, List.length_product]

private theorem stageIndex (n : ℕ) (A : ℕ → ℕ → Bool) :
    ∃ p : Fin (stages n A).length ≃ Fin n × Fin 3,
      ∀ s, (stages n A).get s = machines n A (p s).1 (p s).2 := by
  let L := List.finRange n ×ˢ List.finRange 3
  have hb : Function.Bijective L.get := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨List.nodup_iff_injective_get.mp ((List.nodup_finRange _).product
      (List.nodup_finRange _)), by simp [L, List.length_product]⟩
  refine ⟨(finCongr (show (stages n A).length = L.length from List.length_map _)).trans
    (Equiv.ofBijective L.get hb), fun s => ?_⟩
  exact List.getElem_map ..

/-! ### Time slots and colors -/

private def Colored (n : ℕ) (A : ℕ → ℕ → Bool) : Prop :=
  ∃ f : Fin n → Fin 3, ∀ (u v : Fin n) (i : ℕ), i < n → A u i → A v i → f u = f v → u = v

private theorem schedule_iff : MultiprocessorTaskOpenShopTreeReleaseMakespanFeasible (shop n A) ↔
    ∃ σ : Fin n → Fin (stages n A).length → ℕ,
      (∀ j, Function.Injective (σ j)) ∧
      (∀ j s k t, (∃ m, m ∈ (stages n A).get s ∧ m ∈ (stages n A).get t) →
        σ j s = σ k t → (j, s) = (k, t)) ∧ ∀ j s, σ j s < n * 3 := by
  simp only [MultiprocessorTaskOpenShopTreeReleaseMakespanFeasible, shop, releaseDate,
    List.get_eq_getElem, List.getElem_replicate, Nat.zero_le,
    IsMPTOpenShopPrecedenceSchedule, Prec, List.not_mem_nil, false_implies,
    IsMPTOpenShopSchedule, Nat.Ico_succ_singleton, Finset.disjoint_singleton,
    completionTime, Finset.sup_le_iff]
  rw [List.length_replicate]
  constructor
  · rintro ⟨σ, ⟨⟨hj, hs⟩, _⟩, _, ht⟩
    exact ⟨σ, fun j _ _ he => of_not_not fun hne => hj j _ _ hne he,
      fun j s k t hm he => of_not_not fun hne => hs j s k t hne hm he,
      fun j s => ht j s (Finset.mem_univ s)⟩
  · rintro ⟨σ, hj, hs, ht⟩
    exact ⟨σ, ⟨⟨fun j _ _ hne he => hne (hj j he),
      fun j s k t hne hm he => hne (hs j s k t hm he)⟩, fun _ _ => trivial⟩,
      fun _ _ => trivial, fun j s _ => ht j s⟩

private theorem feasible_of_colored (hn : 0 < n) (h : Colored n A) :
    MultiprocessorTaskOpenShopTreeReleaseMakespanFeasible (shop n A) := by
  let inst : NeZero n := ⟨hn.ne'⟩
  obtain ⟨f, hf⟩ := h
  obtain ⟨p, hp⟩ := stageIndex n A
  -- The job and the vertex select a block cyclically; the color rotates its three slots.
  let time (j : Fin n) (s : Fin (stages n A).length) :=
    finProdFinEquiv (j + (p s).1, f (p s).1 + (p s).2)
  have same {j k : Fin n} {s t : Fin (stages n A).length}
      (he : (time j s).val = (time k t).val) :
      j + (p s).1 = k + (p t).1 ∧ f (p s).1 + (p s).2 = f (p t).1 + (p t).2 :=
    Prod.mk.inj (finProdFinEquiv.injective (Fin.ext he))
  have unique {j k : Fin n} {s t : Fin (stages n A).length}
      (he : (time j s).val = (time k t).val) (hu : (p s).1 = (p t).1) : (j, s) = (k, t) := by
    obtain ⟨h₁, h₂⟩ := same he
    rw [hu] at h₁ h₂
    exact Prod.ext (add_right_cancel h₁) (p.injective (Prod.ext hu (add_left_cancel h₂)))
  refine schedule_iff.mpr ⟨fun j s => (time j s).val, ?_, ?_, fun j s => (time j s).isLt⟩
  · intro j s t he
    exact (Prod.mk.inj (unique he (add_left_cancel (same he).1))).2
  · rintro j s k t ⟨m, hs, ht⟩ he
    refine unique he ?_
    by_contra hne
    rw [hp] at hs ht
    obtain ⟨hc, i, hi, hu, hv⟩ := shared_machine (fun e => hne (Fin.ext e)) hs ht
    have he' := (same he).2
    rw [hc] at he'
    exact hne (hf _ _ i hi hu hv (add_right_cancel he'))

private theorem colored_of_feasible
    (h : MultiprocessorTaskOpenShopTreeReleaseMakespanFeasible (shop n A)) : Colored n A := by
  obtain ⟨σ, _, hshare, htime⟩ := schedule_iff.mp h
  obtain ⟨p, hp⟩ := stageIndex n A
  have hm (u : Fin n) (c : Fin 3) :
      (stages n A).get (p.symm (u, c)) = machines n A u c := by rw [hp, p.apply_symm_apply]
  -- At each vertex, its 3n operations occupy distinct slots, including slot zero.
  have busy (u : Fin n) : ∃ z : Fin n × Fin 3, σ z.1 (p.symm (u, z.2)) = 0 := by
    let run (z : Fin n × Fin 3) : Fin (n * 3) := ⟨σ z.1 (p.symm (u, z.2)), htime _ _⟩
    have hb : Function.Bijective run := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp⟩
      rintro ⟨j, c⟩ ⟨k, d⟩ he
      have eq := hshare j (p.symm (u, c)) k (p.symm (u, d))
        ⟨7 * u.val, by rw [hm]; simp [machines], by rw [hm]; simp [machines]⟩ (congrArg Fin.val he)
      exact Prod.ext (Prod.mk.inj eq).1 (Prod.mk.inj (p.symm.injective (Prod.mk.inj eq).2)).2
    obtain ⟨z, hz⟩ := hb.surjective ⟨0, by have := u.isLt; omega⟩
    exact ⟨z, congrArg Fin.val hz⟩
  choose z hz using busy
  refine ⟨fun u => (z u).2, fun u v i hi hu hv hc => ?_⟩
  have eq := hshare _ _ _ _ ⟨7 * i + 4 + (z u).2.val, ?_, ?_⟩ ((hz u).trans (hz v).symm)
  · exact (Prod.mk.inj (p.symm.injective (Prod.mk.inj eq).2)).1
  · rw [hm]; exact mem_machines.mpr (.inr (.inr ⟨i, hi, hu, rfl⟩))
  · change (z u).2 = (z v).2 at hc
    rw [hm, hc]
    exact mem_machines.mpr (.inr (.inr ⟨i, hi, hv, rfl⟩))

/-! ### Reading the unary graph -/

-- Turn each unary field into a frame of the same payload length.
private def fields := scan (fun (_ : Unit) b => ((), if b then [true, false] else [false]))
  (fun _ => []) ()

private theorem fields_cons (a : ℕ) (s : Bits) :
    fields (List.replicate a true ++ false :: s) =
      delimit (List.replicate a false) ++ fields s := by
  induction a with
  | zero => rfl
  | succ a ih => simpa [fields, scan, List.replicate_succ, delimit] using ih

private def incident (x : Bits) (u i : ℕ) : Bool :=
  let t := afterFrame (fields x)
  frameLt (encodeNat (2 * i)) t &&
    (decide (u = (frameAt (encodeNat (2 * i)) t).length) ||
     decide (u = (frameAt (encodeNat (2 * i + 1)) t).length))

private theorem incident_iff (m : ℕ) (es : List (ℕ × ℕ)) (u i : ℕ) :
    incident (encodeE m es) u i ↔ ∃ e, es[i]? = some e ∧ (u = e.1 ∨ u = e.2) := by
  let rows (l : List (ℕ × ℕ)) := l.flatMap fun e =>
    [List.replicate e.1 false, List.replicate e.2 false]
  have hr : fields (edgeBits es) = ((rows es).map delimit).flatten := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [HamVerify.edgeBits_cons, fields_cons, fields_cons, ih]
      rfl
  simp only [incident, encodeE_eq, fields_cons, afterFrame_delimit, hr, frameLt, frameAt,
    undelimitBlocks_flatten_delimit, decode_encodeNat, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.getD_eq_getElem?_getD]
  clear hr
  induction es generalizing i with
  | nil => simp [rows]
  | cons e es ih =>
    cases i with
    | zero => simp [rows]
    | succ i =>
      rw [Nat.mul_succ]
      simpa [rows, Nat.add_assoc] using ih i

private theorem colored_iff {m : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2) :
    Colored (encodeE m es).length (incident (encodeE m es)) ↔ (edgeGraph m es).Colorable 3 := by
  have hm : m ≤ (encodeE m es).length := by simp [encodeE_eq]
  have hl : es.length ≤ (encodeE m es).length := by
    have h : es.length ≤ (edgeBits es).length := by
      clear hm hb
      induction es with
      | nil => simp
      | cons e es ih =>
        rw [HamVerify.edgeBits_cons]
        simp only [List.length_append, List.length_cons, List.length_replicate]
        omega
    rw [encodeE_eq, List.length_append, List.length_cons]
    omega
  rw [colorable_iff_exists_colProper hb]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun u => if h : u < (encodeE m es).length then f ⟨u, h⟩ else 0, fun e he => ?_⟩
    obtain ⟨hu, hv, hne⟩ := hb e he
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    have hi' := (List.getElem?_eq_some_iff.mp hi).choose
    simp only [hu.trans_le hm, hv.trans_le hm, dite_true]
    intro heq
    exact hne (congrArg Fin.val (hf _ _ i (hi'.trans_le hl)
      ((incident_iff ..).mpr ⟨e, hi, .inl rfl⟩) ((incident_iff ..).mpr ⟨e, hi, .inr rfl⟩) heq))
  · rintro ⟨f, hf⟩
    refine ⟨fun u => f u, fun u v i _ hu hv heq => ?_⟩
    obtain ⟨e, he, hu'⟩ := (incident_iff ..).mp hu
    obtain ⟨e', he', hv'⟩ := (incident_iff ..).mp hv
    obtain rfl := Option.some.inj (he'.symm.trans he)
    have hne := hf _ (List.mem_iff_getElem?.mpr ⟨i, he'⟩)
    change f u.val = f v.val at heq
    apply Fin.ext
    rcases hu' with h | h <;> rcases hv' with g | g <;> rw [h, g] at heq ⊢ <;> grind

/-! ### Writing the shop encoding in polynomial time -/

private theorem polyAffine {w : Bits → Bits} (hw : IsPolyTime w) (a b : ℕ) :
    IsPolyTime fun s => encodeNat (a * (w s).length + b) := by
  have h := hw.comp (polySize (Polynomial.C a * Polynomial.X + Polynomial.C b))
  have h' := (h.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  have head (x : Bits) : firstFrame (delimit x) = x := by simpa using firstFrame_delimit x []
  simpa [Function.comp_def, head] using h'

private theorem polyIncident {x u i : Bits → Bits} (hx : IsPolyTime x) (hu : IsPolyTime u)
    (hi : IsPolyTime i) : IsPolyTime fun s => incident (x s) (u s).length (i s).length := by
  have ht : IsPolyTime (fun s => afterFrame (fields (x s))) :=
    (hx.comp (polyScan _ _ _)).comp polyAfterFrame
  have h₀ := polyAffine hi 2 0
  have h₁ := polyAffine hi 2 1
  have eq {v : Bits → Bits} (hv : IsPolyTime v) :
      IsPolyTime fun s => decide ((u s).length = (v s).length) := by
    simpa using polyNatEq (polyAffine hu 1 0) (polyAffine hv 1 0)
  exact IsPolyTime.combine Bool.and (polyFrameLt h₀ ht)
    (IsPolyTime.combine Bool.or (eq (polyFrameAt h₀ ht)) (eq (polyFrameAt h₁ ht)))

private theorem polyMachines (c : Fin 3) : IsPolyTime fun s =>
    bitEncode (machines (afterFrame s).length (incident (afterFrame s))
      (firstFrame s).length c) := by
  simp only [machines, bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_assoc, Nat.add_assoc]
  refine polyAppend ((polyAffine polyFirstFrame 7 0).comp polyDelimit) ?_
  refine polyAppend ((polyAffine polyFirstFrame 7 (1 + c.val)).comp polyDelimit) ?_
  have hn := polyAfterFrame.comp (polySize Polynomial.X)
  simp only [Function.comp_def, Polynomial.eval_X] at hn
  apply polyFlatMapRange hn
  have h := polyIncident (polyAfterFrame.comp polyAfterFrame) (polyAfterFrame.comp polyFirstFrame)
    polyFirstFrame
  convert polyIte h ((polyAffine polyFirstFrame 7 (4 + c.val)).comp polyDelimit)
    (polyConst []) using 2 with s
  dsimp only [Function.comp_apply]
  split <;> simp [BinaryNatEncoding.bitEncode_nat]

private theorem polyStages :
    IsPolyTime fun x : Bits => bitEncode (stages x.length (incident x)) := by
  let emit (x : Bits) (u : ℕ) (c : Fin 3) :=
    delimit (bitEncode (machines x.length (incident x) u c))
  have row (cs : List (Fin 3)) : IsPolyTime fun s =>
      cs.flatMap (emit (afterFrame s) (firstFrame s).length) := by
    induction cs with
    | nil => exact polyConst []
    | cons c cs ih => exact polyAppend ((polyMachines c).comp polyDelimit) ih
  have h := polyFlatMapRange (n := List.length)
    (f := fun x i => (List.finRange 3).flatMap (emit x i))
    (by simpa using polySize Polynomial.X) (row _)
  convert h using 2 with x
  rw [stages, bitEncode_eq_flatMap, ← List.map_coe_finRange_eq_range]
  simp only [SProd.sprod, List.product, List.flatMap_map, List.flatMap_assoc]
  rfl

private theorem polyJobs : IsPolyTime fun x : Bits =>
    bitEncode (List.replicate x.length (List.replicate (x.length * 3) (1 : ℕ), (0 : ℕ))) := by
  have times : IsPolyTime fun s =>
      bitEncode (List.replicate ((afterFrame s).length * 3) (1 : ℕ)) := by
    have bound := polyAfterFrame.comp (polySize (Polynomial.X * Polynomial.C 3))
    simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C] at bound
    convert polyFlatMapRange bound (f := fun _ _ => delimit (bitEncode (1 : ℕ)))
      (polyConst _) using 2 with s
    rw [bitEncode_eq_flatMap]
    simp [List.flatMap_def, List.map_const']
  have h := polyFlatMapRange (n := List.length)
    (f := fun x _ => delimit (bitEncode (List.replicate (x.length * 3) (1 : ℕ), (0 : ℕ))))
    (by simpa using polySize Polynomial.X) ((polyPack times (polyConst [])).comp polyDelimit)
  convert h using 2 with x
  rw [bitEncode_eq_flatMap]
  simp [List.flatMap_def, List.map_const']

private def convertGraph (x : Bits) := bitEncode (shop x.length (incident x))

private theorem polyConvert : IsPolyTime convertGraph := by
  have hid : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have hk : IsPolyTime fun x : Bits => encodeNat (x.length * 3) := by
    simpa [Nat.mul_comm] using polyAffine hid 3 0
  exact polyPack (polyAffine hid 7 0) (polyPack polyStages (polyPack polyJobs
    (polyPack (polyConst []) hk)))

/-- **SAT reduces to `OMPT|tree; r_i; p_ij = 1|C_max`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (2003); Brucker and Knust, *Complexity results
for scheduling problems*; Brucker (2004), Chapter 11. -/
public theorem satDec_polyManyOneRed_multiprocessorTaskOpenShopTreeReleaseMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskOpenShopTreeReleaseMakespanDec := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvert, fun x => ?_⟩
  obtain ⟨m, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hn : 0 < (encodeE m es).length := by simp [encodeE_eq]
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true]
  simp only [convertGraph, multiprocessorTaskOpenShopTreeReleaseMakespanDec, bitDecode_bitEncode,
    decide_eq_true_eq, wellFormed hn, true_and, ← colored_iff hb]
  exact ⟨fun h => feasible_of_colored hn h.2, fun h =>
    ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, colored_of_feasible h⟩⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeReleaseMakespan
