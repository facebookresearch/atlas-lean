/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.OrienteeringDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds

/-!
# ORIENTEERING is NP-complete

`MetaMathlibExt.Complexity.NPComplete.Orienteering.orienteering_npComplete` uses vertex lists
as certificates. The verifier checks the instance, the endpoints, the distinctness of the
vertices, the total travel time and the total score.

For hardness, add two endpoints to an undirected graph on `n` vertices. Each original vertex
scores one and each endpoint scores zero. A step costs one if it touches a new endpoint or
follows an original edge, and costs two otherwise. Reaching score `n` forces a simple route
to visit every vertex. Its `n + 1` steps meet the time limit `n + 1` exactly when the interior
vertices form a Hamiltonian path. To keep the matrix polynomial in the input length, the
reduction rejects graphs with more than `2m + 1` vertices for `m` listed edges. Every vertex
after the first on a Hamiltonian path occurs among the endpoints of those edges.

B. L. Golden, L. Levy and R. Vohra, "The orienteering problem", Naval Research Logistics 34
(1987), 307–318 (problem and optimization hardness).
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), [GT39], pp. 199–200
(Hamiltonian path).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Orienteering

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

private def steps {α : Type} (p : List α) : List (α × α) := p.zip p.tail

private theorem steps_cons {α : Type} (a b : α) (p : List α) :
    steps (a :: b :: p) = (a, b) :: steps (b :: p) := rfl

private theorem chain_iff_steps {α : Type} (R : α → α → Prop) (p : List α) :
    p.IsChain R ↔ ∀ e ∈ steps p, R e.1 e.2 := by
  induction p with
  | nil => simp [steps]
  | cons a p ih =>
    cases p with
    | nil => simp [steps]
    | cons b p => simp [steps_cons, List.isChain_cons_cons, ih]

private theorem steps_length {α : Type} (p : List α) : (steps p).length = p.length - 1 := by
  simp [steps]

private theorem steps_map {α β : Type} (f : α → β) (p : List α) :
    steps (p.map f) = (steps p).map (fun e => (f e.1, f e.2)) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p => simp [steps_cons, ← ih]

private theorem walk_steps {α : Type} {G : SimpleGraph α} {u v : α} (w : G.Walk u v) :
    steps w.support = w.darts.map (fun d => (d.fst, d.snd)) := by
  induction w with
  | nil => rfl
  | @cons a b c hab w ih =>
    cases w <;> simp_all [SimpleGraph.Walk.support, SimpleGraph.Walk.darts, steps]

private theorem walk_of_chain {α : Type} {G : SimpleGraph α} {p : List α} {a b : α}
    (hs : p.head? = some a) (ht : p.getLast? = some b) (hc : p.IsChain G.Adj) :
    ∃ w : G.Walk a b, w.support = p := by
  have hn : p ≠ [] := by
    intro h
    simp [h] at hs
  have ha := Option.some.inj ((List.head?_eq_some_head hn).symm.trans hs)
  have hb := Option.some.inj ((List.getLast?_eq_some_getLast hn).symm.trans ht)
  exact ⟨(SimpleGraph.Walk.ofSupport p hn hc).copy ha hb, by simp⟩

private theorem lift_vertices (n : ℕ) (p : List ℕ) (hp : ∀ a ∈ p, a < n) :
    ∃ q : List (Fin n), q.map Fin.val = p := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | cons a p ih =>
    obtain ⟨q, hq⟩ := ih (fun v hv => hp v (by simp [hv]))
    exact ⟨⟨a, hp a (by simp)⟩ :: q, by simp [hq]⟩

private def Route (i : OrienteeringInstance) (p : List ℕ) : Prop :=
  p.head? = some i.2.2.1 ∧ p.getLast? = some i.2.2.2.1 ∧ p.Nodup ∧
    (∀ a ∈ p, a < i.1) ∧
    ((steps p).map fun e => travelTime i e.1 e.2).sum ≤ i.2.2.2.2.2.1 ∧
    i.2.2.2.2.2.2 ≤ (p.map (score i)).sum

private theorem feasible_iff_route (i : OrienteeringInstance) :
    OrienteeringFeasible i ↔ ∃ p, Route i p := by
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, htime, hscore⟩
    refine ⟨w.support.map Fin.val, ?_, ?_, hw.support_nodup.map Fin.val_injective,
      ?_, ?_, ?_⟩
    · simp only [List.head?_map, List.head?_eq_some_head w.support_ne_nil, w.head_support,
        Option.map_some, hu]
    · simp only [List.getLast?_map, List.getLast?_eq_some_getLast w.support_ne_nil,
        w.getLast_support, Option.map_some, hv]
    · intro a ha
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact x.isLt
    · simpa [steps_map, walk_steps, List.map_map, Function.comp_def] using htime
    · simpa [List.map_map, Function.comp_def] using hscore
  · rintro ⟨p, hs, ht, hn, hb, htime, hscore⟩
    obtain ⟨q, hq⟩ := lift_vertices i.1 p hb
    have hqn : q.Nodup := List.Nodup.of_map Fin.val (by rwa [hq])
    rw [← hq, List.head?_map] at hs
    rw [← hq, List.getLast?_map] at ht
    obtain ⟨u, hu, hus⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨v, hv, hvt⟩ := Option.map_eq_some_iff.mp ht
    have hc : q.IsChain (⊤ : SimpleGraph (Fin i.1)).Adj := by
      rw [List.isChain_iff_getElem]
      intro j hj
      change q[j] ≠ q[j + 1]
      exact fun he => by
        have hj' : j < q.length := by omega
        have he' : (⟨j, hj'⟩ : Fin q.length) = ⟨j + 1, hj⟩ :=
          (List.nodup_iff_injective_getElem.mp hqn) he
        exact (Nat.lt_succ_self j).ne (congrArg Fin.val he')
    obtain ⟨w, hw⟩ := walk_of_chain hu hv hc
    refine ⟨u, v, w, hus, hvt, ?_, ?_, ?_⟩
    · rwa [SimpleGraph.Walk.isPath_def, hw]
    · rw [← hq, ← hw, steps_map, walk_steps] at htime
      simpa [List.map_map, Function.comp_def] using htime
    · rw [← hq, ← hw] at hscore
      simpa [List.map_map, Function.comp_def] using hscore

private theorem bounded_nodup {p : List ℕ} {n : ℕ}
    (hn : p.Nodup) (hb : ∀ a ∈ p, a < n) : p.length ≤ n := by
  have hsub : p ⊆ List.range n := fun a ha => List.mem_range.mpr (hb a ha)
  simpa using (hn.subperm hsub).length_le

private theorem route_size {x : List Bool} {i : OrienteeringInstance} {p : List ℕ}
    (hx : bitDecode x = some i) (hf : WellFormed i) (hp : Route i p) :
    (bitEncode p).length ≤ x.length * (2 * x.length + 1) := by
  have hn := decoded_middle_list_length_le hx
  rw [hf.1] at hn
  exact bounded_nat_list_encode_length_le p x.length
    ((bounded_nodup hp.2.2.1 hp.2.2.2.1).trans hn)
    (fun a ha => (hp.2.2.2.1 a ha).trans_le hn)

section Encoding

open FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x = g x)) :=
  (hf.pair hg).comp PolyRaw.natEq

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x < g x)) :=
  (hf.pair hg).comp PolyRaw.natLt

private theorem rawLe {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x ≤ g x)) :=
  (hf.pair hg).comp BinaryNatArith.natLe_raw

private theorem rawNot {f : α → Bool} (hf : PolyRaw f) :
    PolyRaw (fun x => !(f x)) :=
  PolyRaw.boolOp (fun b _ => !b) hf (PolyRaw.const false)

private theorem rawAnd {f g : α → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x && g x) :=
  PolyRaw.boolOp (· && ·) hf hg

private theorem rawOr {f g : α → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x || g x) :=
  PolyRaw.boolOp (· || ·) hf hg

private theorem rawAt (d : β) :
    PolyRaw (fun q : List β × ℕ => q.1.getD q.2 d) := by
  refine ⟨fun x => if frameLt (afterFrame x) (firstFrame x)
    then frameAt (afterFrame x) (firstFrame x) else bitEncode d,
    polyIte (polyFrameLt polyAfterFrame polyFirstFrame)
      (polyFrameAt polyAfterFrame polyFirstFrame) (polyConst _), ?_⟩
  intro ⟨xs, j⟩
  have hf := undelimitBlocks_flatten_delimit (xs.map bitEncode)
  simp only [PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit, frameLt, frameAt,
    PolyRaw.encode_nat, Computability.decode_encodeNat, PolyRaw.encode_list, hf, List.length_map]
  by_cases hj : j < xs.length
  · simp [hj]
  · simp [hj]

private theorem rawTail : PolyRaw (fun l : List β => l.tail) := by
  refine ⟨afterFrame, polyAfterFrame, fun l => ?_⟩
  cases l with
  | nil => rfl
  | cons x l => simp [PolyRaw.encode_cons]

private theorem rawAll {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun q : α × β => f q.1 q.2)) :
    PolyRaw (fun x => (l x).all (f x)) := by
  obtain ⟨L, hL, eL⟩ := hl
  obtain ⟨F, hF, eF⟩ := hf
  let check := fun c b => (F (delimit c ++ b)).headD false
  have hc : IsPolyTime (fun s => check (firstFrame s) (afterFrame s)) :=
    polyHead ((polyPack polyFirstFrame polyAfterFrame).comp hF)
  refine ⟨fun x => [allF check x (L x)], polyBit (polyAllF hc polyId hL), fun x => ?_⟩
  have he (y : β) : check (bitEncode x) (bitEncode y) = f x y := by
    change (F (bitEncode (x, y))).headD false = _
    rw [eF, PolyRaw.encode_bool]
    rfl
  simp only [eL, PolyRaw.encode_bool, allF, PolyRaw.encode_list, undelimitBlocks_flatten_delimit,
    List.all_map, Function.comp_def, he]

private theorem rawFilter {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun q : α × β => f q.1 q.2)) :
    PolyRaw (fun x => (l x).filter (f x)) := by
  refine (PolyRaw.listFlatMap (f := fun x y => if f x y then [y] else []) hl
    (PolyRaw.ite hf (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun x => ?_
  generalize l x = ys
  induction ys with
  | nil => rfl
  | cons y ys ih => cases h : f x y <;> simp [h, ih]

private def distinct {β : Type} [BEq β] (p : List β) : Bool :=
  p.all fun a => decide (p.count a = 1)

private theorem distinct_spec {β : Type} [BEq β] [LawfulBEq β] (p : List β) :
    distinct p = true ↔ p.Nodup := by
  simp [distinct, List.nodup_iff_count_eq_one]

private theorem rawDistinct [BEq β] [LawfulBEq β]
    (he : PolyRaw (fun p : β × β => p.1 == p.2)) :
    PolyRaw (distinct : List β → Bool) := by
  unfold distinct
  apply rawAll PolyRaw.id
  apply rawEq _ (PolyRaw.const 1)
  simp only [List.count_eq_length_filter]
  apply PolyRaw.comp _ PolyRaw.length
  apply rawFilter PolyRaw.fst
  exact (PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd)).comp he

private theorem rawSum : PolyRaw (List.sum : List ℕ → ℕ) := by
  have hfold : ∀ (ys : List ℕ) (a : ℕ), ys.foldl (· + ·) a = a + ys.sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons b ys ih => intro a; simp [ih, Nat.add_assoc]
  have hsize (m n : ℕ) :
      (bitEncode (m + n)).length ≤ (bitEncode m).length + (bitEncode n).length + 1 := by
    have h := Cslib.Complexity.Karp.SSVerify.length_addB false
      (Computability.encodeNat m) (Computability.encodeNat n)
    simpa only [PolyRaw.encode_nat, Cslib.Complexity.Karp.SSVerify.addB_encodeNat,
      Bool.toNat_false, Nat.add_zero] using h
  have hbound (ys : List ℕ) : (bitEncode ys.sum).length ≤ (bitEncode ys).length := by
    induction ys with
    | nil => decide
    | cons b ys ih =>
      rw [List.sum_cons, PolyRaw.encode_cons, List.length_append, length_delimit]
      have := hsize b ys.sum
      omega
  refine ((PolyRaw.pair (PolyRaw.const 0) PolyRaw.id).comp
    (PolyRaw.foldl BinaryNatArith.natAdd_raw Polynomial.X ?_)).congr fun ys => by simp [hfold]
  intro a ys
  rw [hfold, Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
  have := hsize a ys.sum
  have := hbound ys
  omega

private theorem rawSteps : PolyRaw (steps : List ℕ → List (ℕ × ℕ)) :=
  (PolyRaw.id.pair rawTail).comp PolyRaw.zip

private theorem rawTravel : PolyRaw (fun q : OrienteeringInstance × (ℕ × ℕ) =>
    travelTime q.1 q.2.1 q.2.2) :=
  (((PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)).pair
    (PolyRaw.snd.comp PolyRaw.fst)).comp (rawAt []) |>.pair
    (PolyRaw.snd.comp PolyRaw.snd)).comp (rawAt 0)

private theorem rawScore : PolyRaw (fun q : OrienteeringInstance × ℕ => score q.1 q.2) :=
  ((PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp
    (PolyRaw.snd.comp PolyRaw.fst))))).pair PolyRaw.snd).comp (rawAt 0)

-- The matrix supplies the iteration bound even when the encoded vertex count is too large.
private def symmetryCheck (i : OrienteeringInstance) : Bool :=
  (List.range i.2.1.length).all fun a => (List.range i.2.1.length).all fun b =>
    decide (travelTime i a b = travelTime i b a)

private theorem rawSymmetry : PolyRaw symmetryCheck := by
  let vertices : OrienteeringInstance → List ℕ := fun i => List.range i.2.1.length
  have hv : PolyRaw vertices :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.rangeLength
  unfold symmetryCheck
  apply rawAll hv
  apply rawAll (PolyRaw.fst.comp hv)
  apply rawEq
  · exact ((PolyRaw.fst.comp PolyRaw.fst).pair
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd)).comp rawTravel
  · exact ((PolyRaw.fst.comp PolyRaw.fst).pair
      (PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd))).comp rawTravel

private def instanceCheck (i : OrienteeringInstance) : Bool :=
  decide (i.2.1.length = i.1) &&
  (i.2.1.all fun r => decide (r.length = i.1)) &&
  symmetryCheck i &&
  decide (i.2.2.1 < i.1) &&
  decide (i.2.2.2.1 < i.1) &&
  !(decide (i.2.2.1 = i.2.2.2.1)) &&
  decide (i.2.2.2.2.1.length = i.1) &&
  decide (score i i.2.2.1 = 0) &&
  decide (score i i.2.2.2.1 = 0)

private theorem instanceCheck_spec (i : OrienteeringInstance) :
    instanceCheck i = true ↔ WellFormed i := by
  simp only [instanceCheck, symmetryCheck, WellFormed, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_range, and_assoc]
  constructor <;> rintro ⟨h, hr, hm, hs, ht, hst, hw, hz, hz'⟩ <;>
    exact ⟨h, hr, by simpa only [h] using hm, hs, ht, hst, hw, hz, hz'⟩

private theorem rawInstanceCheck : PolyRaw instanceCheck := by
  have hn : PolyRaw (fun i : OrienteeringInstance => i.1) := PolyRaw.fst
  have hm : PolyRaw (fun i : OrienteeringInstance => i.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have hs : PolyRaw (fun i : OrienteeringInstance => i.2.2.1) :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have ht : PolyRaw (fun i : OrienteeringInstance => i.2.2.2.1) :=
    PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have hw : PolyRaw (fun i : OrienteeringInstance => i.2.2.2.2.1) :=
    PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)))
  unfold instanceCheck
  exact rawAnd (rawAnd (rawAnd (rawAnd (rawAnd (rawAnd (rawAnd
    (rawAnd (rawEq (hm.comp PolyRaw.length) hn)
      (rawAll hm (rawEq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.fst.comp hn))))
    rawSymmetry) (rawLt hs hn)) (rawLt ht hn)) (rawNot (rawEq hs ht)))
    (rawEq (hw.comp PolyRaw.length) hn))
    (rawEq ((PolyRaw.id.pair hs).comp rawScore) (PolyRaw.const 0)))
    (rawEq ((PolyRaw.id.pair ht).comp rawScore) (PolyRaw.const 0))

private def routeCheck (i : OrienteeringInstance) (p : List ℕ) : Bool :=
  decide (0 < p.length) &&
  decide (p.getD 0 0 = i.2.2.1) &&
  decide (p.getD (p.length - 1) 0 = i.2.2.2.1) &&
  distinct p &&
  (p.all fun a => decide (a < i.1)) &&
  decide (((steps p).map fun e => travelTime i e.1 e.2).sum ≤ i.2.2.2.2.2.1) &&
  decide (i.2.2.2.2.2.2 ≤ (p.map (score i)).sum)

private theorem routeCheck_spec (i : OrienteeringInstance) (p : List ℕ) :
    routeCheck i p = true ↔ Route i p := by
  cases p with
  | nil => simp [routeCheck, Route]
  | cons a p =>
    have hlast : (a :: p).getD ((a :: p).length - 1) 0 =
        (a :: p).getLast (by simp) := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getLast_eq_getElem]
    simp only [routeCheck, Route, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      distinct_spec, List.getLast?_eq_some_getLast (by simp : a :: p ≠ []),
      List.head?_cons, List.getD_cons_zero, Option.some.injEq, and_assoc, hlast]
    simp

private theorem rawRouteCheck :
    PolyRaw (fun q : OrienteeringInstance × List ℕ => routeCheck q.1 q.2) := by
  let Input := OrienteeringInstance × List ℕ
  have hp : PolyRaw (fun x : Input => x.2) := PolyRaw.snd
  have hi : PolyRaw (fun x : Input => x.1) := PolyRaw.fst
  have hn : PolyRaw (fun x : Input => x.2.length) := hp.comp PolyRaw.length
  have hj : PolyRaw (fun x : Input => x.2.length - 1) :=
    (hn.pair (PolyRaw.const 1)).comp BinaryNatArith.natSub_raw
  have hs : PolyRaw (fun x : Input => x.1.2.2.1) :=
    hi.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have ht : PolyRaw (fun x : Input => x.1.2.2.2.1) :=
    hi.comp (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)))
  have hfields : PolyRaw (fun x : Input => x.1.2.2.2.2.2) :=
    hi.comp (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd))))
  have htime : PolyRaw (fun x : Input => (steps x.2).map (fun e => travelTime x.1 e.1 e.2)) :=
    PolyRaw.listMap (f := fun (x : Input) (e : ℕ × ℕ) => travelTime x.1 e.1 e.2)
      (hp.comp rawSteps) (((PolyRaw.fst.comp hi).pair PolyRaw.snd).comp rawTravel)
  have hscore : PolyRaw (fun x : Input => x.2.map (score x.1)) :=
    PolyRaw.listMap (f := fun (x : Input) (a : ℕ) => score x.1 a)
      hp (((PolyRaw.fst.comp hi).pair PolyRaw.snd).comp rawScore)
  have hbound : PolyRaw (fun x : Input => x.2.all (fun a => decide (a < x.1.1))) :=
    rawAll hp (rawLt PolyRaw.snd (PolyRaw.fst.comp (hi.comp PolyRaw.fst)))
  have hdistinct : PolyRaw (fun x : Input => distinct x.2) :=
    hp.comp (rawDistinct (PolyRaw.natEq.congr fun q => by simp [beq_eq_decide]))
  unfold routeCheck
  exact rawAnd (rawAnd (rawAnd (rawAnd (rawAnd (rawAnd
    (rawLt (PolyRaw.const 0) hn) (rawEq ((hp.pair (PolyRaw.const 0)).comp (rawAt 0)) hs))
    (rawEq ((hp.pair hj).comp (rawAt 0)) ht)) hdistinct) hbound)
    (rawLe (htime.comp rawSum) (hfields.comp PolyRaw.fst)))
    (rawLe (hfields.comp PolyRaw.snd) (hscore.comp rawSum))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := OrienteeringInstance) q.1).elim false fun i =>
    (bitDecode (α := List ℕ) q.2).elim false fun p => instanceCheck i && routeCheck i p

private theorem polyVerify : IsPolyTime verify := by
  have hc := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_nat))
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))))
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))
  have ha := PolyRaw.decodeElim
    (polyCanonical_prod hc (polyCanonical_list polyCanonical_nat))
    (polyDecodable_prod hd (polyDecodable_list polyDecodable_nat))
    (rawAnd (PolyRaw.fst.comp rawInstanceCheck) rawRouteCheck) false
  have hb : IsPolyTime (fun q : List Bool × List Bool => delimit q.1 ++ q.2) := by
    have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
    apply polyEncoded ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode)
    intro q
    simp [PolyRaw.encode_prod, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  convert hb.comp ha using 1
  funext q
  obtain ⟨x, w⟩ := q
  dsimp only [Function.comp_apply]
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  cases hi : bitDecode (α := OrienteeringInstance) x <;>
    cases hw : bitDecode (α := List ℕ) w <;> simp [verify, hi, hw]

private theorem memNP : orienteeringDec ∈ NP := by
  classical
  refine ⟨Polynomial.X * (2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := OrienteeringInstance) x with
  | none => simp [orienteeringDec, verify, hx]
  | some i =>
    simp only [orienteeringDec, hx, decide_eq_true_eq, feasible_iff_route]
    constructor
    · rintro ⟨hf, p, hp⟩
      refine ⟨bitEncode p, ?_, ?_⟩
      · simpa using route_size hx hf hp
      · simp [verify, hx, bitDecode_bitEncode, (instanceCheck_spec i).mpr hf,
          (routeCheck_spec i p).mpr hp]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hx, hw] at hv
      | some p =>
        simp only [verify, hx, hw, Option.elim_some, Bool.and_eq_true, instanceCheck_spec,
          routeCheck_spec] at hv
        exact ⟨hv.1, p, hv.2⟩

end Encoding

section Reduction

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance HamiltonianPathUndirectedFeasible
    hamiltonianPathUndirectedDec)

private abbrev Source := HamiltonianPathUndirectedInstance

private abbrev SourceWell (g : Source) :=
  HamiltonianPathUndirected.WellFormed g

private abbrev Near (g : Source) (a b : ℕ) : Prop := (a, b) ∈ g.2 ∨ (b, a) ∈ g.2

private theorem source_path_iff (g : Source) :
    HamiltonianPathUndirectedFeasible g ↔
      ∃ p : List ℕ, p.Nodup ∧ p.length = g.1 ∧ (∀ a ∈ p, a < g.1) ∧ p.IsChain (Near g) := by
  constructor
  · rintro ⟨p, hn, hl, -, hc⟩
    refine ⟨p.map Fin.val, hn.map Fin.val_injective, by simpa using hl, ?_, ?_⟩
    · intro a ha
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
      exact v.isLt
    · apply (List.isChain_map _).mpr
      rw [List.isChain_iff_getElem]
      intro j hj
      exact ((SimpleGraph.fromRel_adj _ _ _).mp (hc j hj)).2
  · rintro ⟨p, hn, hl, hb, hc⟩
    obtain ⟨q, hq⟩ := lift_vertices g.1 p hb
    have hqnd : q.Nodup := List.Nodup.of_map Fin.val (by rwa [hq])
    have hql : q.length = g.1 := by simpa using (congrArg List.length hq).trans hl
    have hsub : p ⊆ List.range g.1 := fun a ha => List.mem_range.mpr (hb a ha)
    have hperm := (hn.subperm hsub).perm_of_length_le (by simp [hl])
    refine ⟨q, hqnd, hql, ?_, ?_⟩
    · intro a
      have ha : (a : ℕ) ∈ q.map Fin.val := by
        rw [hq]
        exact hperm.mem_iff.mpr (List.mem_range.mpr a.isLt)
      obtain ⟨b, hb', he⟩ := List.mem_map.mp ha
      exact (Fin.ext he : b = a) ▸ hb'
    · have hc' : q.IsChain (fun a b : Fin g.1 => Near g a b) :=
        (List.isChain_map _).mp (by simpa only [hq] using hc)
      intro j hj
      apply (SimpleGraph.fromRel_adj _ _ _).mpr
      refine ⟨?_, List.isChain_iff_getElem.mp hc' j hj⟩
      intro h
      have hj' : j < q.length := by omega
      have he : (⟨j, hj'⟩ : Fin q.length) = ⟨j + 1, hj⟩ :=
        (List.nodup_iff_injective_getElem.mp hqnd) h
      exact (Nat.lt_succ_self j).ne (congrArg Fin.val he)

private theorem tail_vertices {g : Source} {p : List ℕ} (hp : p.IsChain (Near g)) :
    p.tail ⊆ g.2.map Prod.fst ++ g.2.map Prod.snd := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp hp
      intro v hv
      rcases List.mem_cons.mp hv with he | hv
      · subst v
        rcases hab with hab | hba
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨(a, b), hab, rfl⟩)
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨(b, a), hba, rfl⟩)
      · exact ih ht hv

private def vertexBound (g : Source) := g.2.length + g.2.length + 1

private theorem source_size {g : Source} (h : HamiltonianPathUndirectedFeasible g) :
    g.1 ≤ vertexBound g := by
  obtain ⟨p, hn, hl, -, hc⟩ := (source_path_iff g).mp h
  have ht := (hn.tail.subperm (tail_vertices hc)).length_le
  simp only [List.length_tail, List.length_append, List.length_map, hl] at ht
  unfold vertexBound
  omega

private def edgeTime (g : Source) (a b : ℕ) : ℕ :=
  if g.1 ≤ a ∨ g.1 ≤ b ∨ Near g a b then 1 else 2

private def vertexScore (g : Source) (a : ℕ) : ℕ := if a < g.1 then 1 else 0

private def construct (g : Source) (vs : List ℕ) : OrienteeringInstance :=
  (g.1 + 2, vs.map (fun a => vs.map (edgeTime g a)), g.1, g.1 + 1,
    vs.map (vertexScore g), g.1 + 1, g.1)

private def extended (g : Source) : OrienteeringInstance :=
  construct g (List.range (g.1 + 2))

private theorem lookup_range {β : Type} (f : ℕ → β) (d : β) {a n : ℕ} (ha : a < n) :
    ((List.range n).map f).getD a d = f a := by
  rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getElem_range]

private theorem extended_time {g : Source} {a b : ℕ} (ha : a < g.1 + 2) (hb : b < g.1 + 2) :
    travelTime (extended g) a b = edgeTime g a b := by
  change (((List.range (g.1 + 2)).map
    (fun a => (List.range (g.1 + 2)).map (edgeTime g a))).getD a []).getD b 0 = _
  rw [lookup_range _ _ ha, lookup_range _ _ hb]

private theorem extended_score {g : Source} {a : ℕ} (ha : a < g.1 + 2) :
    score (extended g) a = vertexScore g a :=
  lookup_range _ _ ha

private theorem extended_well (g : Source) : WellFormed (extended g) := by
  refine ⟨by simp [extended, construct], ?_, ?_, by simp [extended, construct],
    by simp [extended, construct], by simp [extended, construct],
    by simp [extended, construct], ?_, ?_⟩
  · intro r hr
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hr
    simp [extended, construct]
  · intro a ha b hb
    change a < g.1 + 2 at ha
    change b < g.1 + 2 at hb
    rw [extended_time ha hb, extended_time hb ha]
    simp only [edgeTime, Near, or_comm, or_left_comm]
  · change score (extended g) g.1 = 0
    rw [extended_score (by omega)]
    simp [vertexScore]
  · change score (extended g) (g.1 + 1) = 0
    rw [extended_score (by omega)]
    simp [vertexScore]

private theorem step_vertices {α : Type} {p : List α} {e : α × α} (he : e ∈ steps p) :
    e.1 ∈ p ∧ e.2 ∈ p := by
  have hm := List.of_mem_zip he
  exact ⟨hm.1, List.mem_of_mem_tail hm.2⟩

private theorem extended_route_time {g : Source} {p : List ℕ}
    (hp : ∀ a ∈ p, a < g.1 + 2) :
    ((steps p).map (fun e => travelTime (extended g) e.1 e.2)).sum =
      ((steps p).map (fun e => edgeTime g e.1 e.2)).sum := by
  congr 1
  exact List.map_congr_left fun e he =>
    let hv := step_vertices he
    extended_time (hp _ hv.1) (hp _ hv.2)

private theorem extended_route_score {g : Source} {p : List ℕ} (hp : ∀ a ∈ p, a < g.1) :
    (((g.1 :: (p ++ [g.1 + 1])).map (score (extended g)))).sum = p.length := by
  have hmap : p.map (score (extended g)) = p.map (fun _ => 1) :=
    List.map_congr_left fun a ha => by
      have hb := hp a ha
      rw [extended_score (by omega)]
      simp [vertexScore, hb]
  rw [List.map_cons, List.map_append, hmap, List.map_singleton, List.sum_cons, List.sum_append,
    extended_score (by omega), extended_score (by omega)]
  simp [vertexScore, List.map_const']

private theorem one_sum {α : Type} (f : α → ℕ) (l : List α) (hf : ∀ a ∈ l, 1 ≤ f a) :
    l.length ≤ (l.map f).sum ∧ ((l.map f).sum ≤ l.length → ∀ a ∈ l, f a = 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hl, he⟩ := ih (fun b hb => hf b (by simp [hb]))
    have ha := hf a (by simp)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨by omega, fun hs b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact he (by omega) b hb

private theorem extended_equiv (g : Source) :
    OrienteeringFeasible (extended g) ↔ HamiltonianPathUndirectedFeasible g := by
  rw [feasible_iff_route, source_path_iff]
  constructor
  · rintro ⟨p, hs, ht, hn, hb, htime, hscore⟩
    cases p with
    | nil => simp at hs
    | cons s p =>
      have hstart : s = g.1 := by simpa [extended, construct] using hs
      subst s
      cases p with
      | nil => simp [extended, construct] at ht
      | cons a p =>
        have hlast : (a :: p).getLast? = some (g.1 + 1) := by
          simpa [extended, construct] using ht
        obtain ⟨q, hq⟩ : ∃ q, a :: p = q ++ [g.1 + 1] :=
          ⟨_, (List.dropLast_append_getLast? (g.1 + 1) hlast).symm⟩
        rw [hq] at hn hb htime hscore
        have hnq : q.Nodup := (List.nodup_append.mp (List.nodup_cons.mp hn).2).1
        have hbq : ∀ v ∈ q, v < g.1 := by
          intro v hv
          have hvp : v ∈ g.1 :: (q ++ [g.1 + 1]) := by simp [hv]
          have hlt : v < g.1 + 2 := hb v hvp
          have hne : v ≠ g.1 := by
            intro h
            subst v
            exact (List.nodup_cons.mp hn).1 (by simp [hv])
          have hne' : v ≠ g.1 + 1 := by
            intro h
            subst v
            have hd := (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.2
            exact hd _ hv _ (by simp) rfl
          omega
        have hlen : q.length = g.1 := by
          rw [extended_route_score hbq] at hscore
          exact le_antisymm (bounded_nodup hnq hbq) hscore
        rw [extended_route_time hb] at htime
        have hslen : (steps (g.1 :: (q ++ [g.1 + 1]))).length = g.1 + 1 := by
          simp [steps_length, hlen, Nat.add_comm]
        have htight : ((steps (g.1 :: (q ++ [g.1 + 1]))).map
            (fun e => edgeTime g e.1 e.2)).sum ≤ (steps (g.1 :: (q ++ [g.1 + 1]))).length := by
          rw [hslen]
          exact htime
        have hu := (one_sum (fun e : ℕ × ℕ => edgeTime g e.1 e.2) _ (by
          intro e _
          unfold edgeTime
          split <;> decide)).2 htight
        have hall : (g.1 :: (q ++ [g.1 + 1])).IsChain (fun a b => edgeTime g a b = 1) :=
          (chain_iff_steps _ _).mpr hu
        have hmid := (List.isChain_append.mp (List.isChain_cons.mp hall).2).1
        refine ⟨q, hnq, hlen, hbq, (chain_iff_steps _ _).mpr fun e he => ?_⟩
        obtain ⟨ha, hb'⟩ := step_vertices he
        have ht' := (chain_iff_steps _ _).mp hmid e he
        by_contra hne
        have hnle : ¬ (g.1 ≤ e.1 ∨ g.1 ≤ e.2 ∨ Near g e.1 e.2) :=
          fun h => h.elim (Nat.not_le_of_lt (hbq _ ha))
            (fun h' => h'.elim (Nat.not_le_of_lt (hbq _ hb')) hne)
        simp only [edgeTime, ite_eq_right hnle] at ht'
        contradiction
  · rintro ⟨p, hn, hlen, hb, hc⟩
    have hb' : ∀ a ∈ g.1 :: (p ++ [g.1 + 1]), a < g.1 + 2 := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      rcases List.mem_append.mp ha with ha | ha
      · have := hb a ha
        omega
      · simp only [List.mem_singleton] at ha
        omega
    refine ⟨g.1 :: (p ++ [g.1 + 1]), rfl, ?_, ?_, hb', ?_, ?_⟩
    · change (g.1 :: (p ++ [g.1 + 1])).getLast? = some (g.1 + 1)
      rw [← List.cons_append, List.getLast?_concat]
    · rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_, hn, by simp, ?_⟩
      · simp only [List.mem_append, List.mem_singleton]
        exact fun h => h.elim (fun h => (Nat.lt_irrefl _ (hb _ h))) (by omega)
      · intro a ha b hb'' he
        have ha' := hb a ha
        simp only [List.mem_singleton] at hb''
        omega
    · rw [extended_route_time hb']
      have hall : (g.1 :: (p ++ [g.1 + 1])).IsChain (fun a b => edgeTime g a b = 1) := by
        apply List.isChain_cons.mpr
        refine ⟨?_, List.isChain_append.mpr ⟨?_, List.isChain_singleton _, ?_⟩⟩
        · intro b _
          simp [edgeTime]
        · exact hc.imp fun a b hab => by simp [edgeTime, hab]
        · intro a _ b hb''
          simp only [List.head?_singleton, Option.mem_some_iff] at hb''
          subst b
          simp [edgeTime]
      have hmap :
          (steps (g.1 :: (p ++ [g.1 + 1]))).map (fun e => edgeTime g e.1 e.2) =
            (steps (g.1 :: (p ++ [g.1 + 1]))).map (fun _ => 1) :=
        List.map_congr_left ((chain_iff_steps _ _).mp hall)
      rw [hmap]
      simp [extended, construct, steps_length, hlen, Nat.add_comm, List.map_const']
    · rw [extended_route_score hb]
      exact hlen.ge

private theorem rawEdgeEq : PolyRaw (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1 == q.2) :=
  (rawAnd (rawEq (PolyRaw.fst.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.fst))
    (rawEq (PolyRaw.fst.comp PolyRaw.snd) (PolyRaw.snd.comp PolyRaw.snd))).congr
    fun q => by rw [Bool.eq_iff_iff]; simp [Prod.ext_iff]

private theorem rawEdgeMember :
    PolyRaw (fun q : List (ℕ × ℕ) × (ℕ × ℕ) => decide (q.2 ∈ q.1)) := by
  refine (rawNot (rawAll (f := fun q e => !(q.2 == e)) PolyRaw.fst
    (rawNot (((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp rawEdgeEq)))).congr
    fun q => ?_
  by_cases h : q.2 ∈ q.1
  · have hall : (q.1.all fun e => !(q.2 == e)) = false := by
      rw [Bool.eq_false_iff]
      intro hall
      have he := List.all_eq_true.mp hall q.2 h
      simp at he
    simp [h, hall]
  · have hall : (q.1.all fun e => !(q.2 == e)) = true :=
      List.all_eq_true.mpr fun e he => by
        have hn : q.2 ≠ e := fun heq => h (heq.symm ▸ he)
        simp [hn]
    simp [h, hall]

private def sourceCheck (g : Source) : Bool :=
  decide (0 < g.1) && distinct g.2 &&
    g.2.all fun e => decide (e.1 < g.1) && decide (e.2 < g.1) &&
      !(decide (e.1 = e.2)) && !(decide ((e.2, e.1) ∈ g.2))

private theorem sourceCheck_spec (g : Source) : sourceCheck g = true ↔ SourceWell g := by
  simp [sourceCheck, HamiltonianPathUndirected.WellFormed, distinct_spec, and_assoc]

private theorem rawSourceCheck : PolyRaw sourceCheck := by
  have ha : PolyRaw (fun q : Source × (ℕ × ℕ) => q.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have hb : PolyRaw (fun q : Source × (ℕ × ℕ) => q.2.2) :=
    PolyRaw.snd.comp PolyRaw.snd
  have hn : PolyRaw (fun q : Source × (ℕ × ℕ) => q.1.1) :=
    PolyRaw.fst.comp PolyRaw.fst
  have he := ((PolyRaw.fst.comp (PolyRaw.snd (α := ℕ))).pair (hb.pair ha)).comp rawEdgeMember
  exact rawAnd (rawAnd (rawLt (PolyRaw.const 0) PolyRaw.fst)
    (PolyRaw.snd.comp (rawDistinct rawEdgeEq)))
    (rawAll PolyRaw.snd
      (rawAnd (rawAnd (rawAnd (rawLt ha hn) (rawLt hb hn)) (rawNot (rawEq ha hb))) (rawNot he)))

private theorem rawVertexBound : PolyRaw vertexBound :=
  let hl : PolyRaw (fun g : Source => g.2.length) := PolyRaw.snd.comp PolyRaw.length
  ((hl.pair hl).comp BinaryNatArith.natAdd_raw).comp PolyRaw.succ

private theorem rawEdgeTime :
    PolyRaw (fun q : Source × (ℕ × ℕ) => edgeTime q.1 q.2.1 q.2.2) := by
  have hl : PolyRaw (fun q : Source × (ℕ × ℕ) => q.1.2) :=
    PolyRaw.fst.comp PolyRaw.snd
  have hn : PolyRaw (fun q : Source × (ℕ × ℕ) => q.1.1) :=
    PolyRaw.fst.comp PolyRaw.fst
  have ha : PolyRaw (fun q : Source × (ℕ × ℕ) => q.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have hb : PolyRaw (fun q : Source × (ℕ × ℕ) => q.2.2) :=
    PolyRaw.snd.comp PolyRaw.snd
  have hnear := rawOr ((hl.pair (ha.pair hb)).comp rawEdgeMember)
    ((hl.pair (hb.pair ha)).comp rawEdgeMember)
  refine (PolyRaw.ite (rawOr (rawLe hn ha) (rawOr (rawLe hn hb) hnear))
    (PolyRaw.const 1) (PolyRaw.const 2)).congr fun q => ?_
  simp [edgeTime]

private theorem rawVertexScore :
    PolyRaw (fun q : Source × ℕ => vertexScore q.1 q.2) :=
  (PolyRaw.ite (rawLt PolyRaw.snd (PolyRaw.fst.comp PolyRaw.fst))
    (PolyRaw.const 1) (PolyRaw.const 0)).congr fun q => by simp [vertexScore]

private theorem rawConstruct :
    PolyRaw (fun q : Source × List ℕ => construct q.1 q.2) := by
  have hn : PolyRaw (fun q : Source × List ℕ => q.1.1) :=
    PolyRaw.fst.comp PolyRaw.fst
  have ht := hn.comp PolyRaw.succ
  have hn' := ht.comp PolyRaw.succ
  have hm : PolyRaw (fun q : Source × List ℕ => q.2.map (fun a => q.2.map (edgeTime q.1 a))) := by
    apply PolyRaw.listMap PolyRaw.snd
    apply PolyRaw.listMap (PolyRaw.fst.comp PolyRaw.snd)
    exact ((PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)).pair
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd)).comp rawEdgeTime
  have hs : PolyRaw (fun q : Source × List ℕ => q.2.map (vertexScore q.1)) :=
    PolyRaw.listMap PolyRaw.snd ((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd |>.comp
      rawVertexScore)
  exact hn'.pair (hm.pair (hn.pair (ht.pair (hs.pair (ht.pair hn)))))

-- In a Hamiltonian path, every vertex after the first is an endpoint of a listed edge.
private def boundedVertices (g : Source) : List ℕ :=
  List.range (if g.1 ≤ vertexBound g then g.1 + 2 else 0)

private theorem rawBoundedVertices : PolyRaw boundedVertices := by
  have hn : PolyRaw (fun g : Source => g.1 + 2) :=
    (PolyRaw.fst.comp PolyRaw.succ).comp PolyRaw.succ
  have h : PolyRaw (fun g : Source => if g.1 ≤ vertexBound g then g.1 + 2 else 0) :=
    (PolyRaw.ite (rawLe PolyRaw.fst rawVertexBound) hn (PolyRaw.const 0)).congr
      (fun g => by simp)
  refine PolyRaw.range h (2 * Polynomial.X + 3) fun g => ?_
  have hl := PolyRaw.length_le_encode_list g.2
  rw [PolyRaw.encode_prod, List.length_append]
  simp only [BinaryNatEncoding.bitEncode_nat, length_delimit, BinaryNatEncoding.length_encodeNat,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, ge_iff_le]
  split
  · unfold vertexBound at *
    omega
  · omega

private def reject : OrienteeringInstance := (0, [], 0, 0, [], 0, 0)

private def mapSource (g : Source) : OrienteeringInstance :=
  if sourceCheck g && decide (g.1 ≤ vertexBound g) then
    construct g (boundedVertices g)
  else reject

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := Source) x).elim reject mapSource)

private theorem polyReduce : IsPolyTime reduce :=
  (PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_list
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)))
    (PolyRaw.ite (rawAnd rawSourceCheck (rawLe PolyRaw.fst rawVertexBound))
      ((PolyRaw.id.pair rawBoundedVertices).comp rawConstruct) (PolyRaw.const reject)) reject).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem success_of_mapSource {g : Source} (hf : SourceWell g)
    (hb : g.1 ≤ vertexBound g) : mapSource g = extended g := by
  simp [mapSource, (sourceCheck_spec g).mpr hf, boundedVertices, hb, extended]

private theorem target_iff (i : OrienteeringInstance) :
    orienteeringDec (bitEncode i) = true ↔ WellFormed i ∧ OrienteeringFeasible i := by
  simp [orienteeringDec, bitDecode_bitEncode]

private theorem reduction_correct (x : List Bool) :
    hamiltonianPathUndirectedDec x = orienteeringDec (reduce x) := by
  classical
  have hn : ¬ WellFormed reject := by simp [WellFormed, reject]
  rw [Bool.eq_iff_iff]
  cases hd : bitDecode (α := Source) x with
  | none => simp [hamiltonianPathUndirectedDec, reduce, hd, target_iff, hn]
  | some g =>
    simp only [hamiltonianPathUndirectedDec, reduce, hd, Option.elim_some, decide_eq_true_eq,
      target_iff]
    constructor
    · rintro ⟨hf, hp⟩
      rw [success_of_mapSource hf (source_size hp)]
      exact ⟨extended_well g, (extended_equiv g).mpr hp⟩
    · rintro ⟨hf, hp⟩
      have hgood : (sourceCheck g && decide (g.1 ≤ vertexBound g)) = true := by
        by_contra h
        exact hn (by simpa [mapSource, h] using hf)
      obtain ⟨hs, hbound⟩ := Bool.and_eq_true_iff.mp hgood
      have hs := (sourceCheck_spec g).mp hs
      have hbound := of_decide_eq_true hbound
      rw [success_of_mapSource hs hbound] at hp
      exact ⟨hs, (extended_equiv g).mp hp⟩

end Reduction

/-- **ORIENTEERING is NP-complete.** Source: Golden, Levy and Vohra (1987) (problem, NP-hardness);
Garey and Johnson (1979), [GT39] (reduction in the module docstring). -/
public theorem orienteering_npComplete :
    orienteeringDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L orienteeringDec := by
  refine ⟨memNP, ?_⟩
  exact Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    (Cslib.Complexity.PolyManyOneRed.trans
      HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected
      ⟨reduce, polyReduce, reduction_correct⟩)

end MetaMathlibExt.Complexity.NPComplete.Orienteering
