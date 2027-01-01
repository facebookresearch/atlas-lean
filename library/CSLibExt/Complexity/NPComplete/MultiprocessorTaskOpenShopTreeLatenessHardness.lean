/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLatenessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.List.Enum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Hardness of the unit-time multiprocessor-task open shop with tree precedence
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLateness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec UnitJobs)
open MultiprocessorTaskFlowShopTreeLateness
  (MultiprocessorTaskFlowShopTreeLatenessInstance dueDate bound WellFormed)
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open BitstringEncoding ComplexityTheory
open GraphColoring.Hardness (target gad)
open GraphColoring.Transducer (convF isPolyTime_convF)

private abbrev Edges := List (ℕ × ℕ)

-- Machine tags modulo eight: vertex (0), stage (1–3), incident edge and color (4–6).
private def machines (es : Edges) (v c : ℕ) : List ℕ :=
  8 * v :: (8 * v + 1 + c) :: es.zipIdx.flatMap fun p =>
    if decide (p.1.1 = v) || decide (p.1.2 = v) then [8 * p.2 + 4 + c] else []

private def stages (n : ℕ) (es : Edges) : List (List ℕ) :=
  (List.range (n * 3)).map fun s => machines es (s / 3) (s % 3)

private def shop (n : ℕ) (es : Edges) : MultiprocessorTaskFlowShopTreeLatenessInstance :=
  (8 * (n + es.length), stages n es,
    List.replicate n (List.replicate (n * 3) 1, n * 3, 0), [], 0, 0)

private abbrev Stage (n : ℕ) := Fin n × Fin 3

private def Share {n : ℕ} (es : Edges) (a b : Stage n) : Prop :=
  ∃ k, k ∈ machines es a.1 a.2 ∧ k ∈ machines es b.1 b.2

-- The same product indexes stages (vertex, color) and slots (round, position).
private def Packed (n : ℕ) (es : Edges) : Prop :=
  ∃ t : Fin n → Stage n → Stage n, (∀ i, Function.Injective (t i)) ∧
    ∀ i a j b, t i a = t j b → Share es a b → i = j ∧ a = b

private theorem mem_machines {es : Edges} {v c k : ℕ} :
    k ∈ machines es v c ↔ k = 8 * v ∨ k = 8 * v + 1 + c ∨
      ∃ (i : ℕ) (hi : i < es.length), (es[i].1 = v ∨ es[i].2 = v) ∧ k = 8 * i + 4 + c := by
  simp only [machines, List.mem_cons, List.mem_flatMap, List.exists_mem_zipIdx']
  simp

private theorem share_of_vertex {n : ℕ} {es : Edges} {a b : Stage n} (h : a.1 = b.1) :
    Share es a b := by
  exact ⟨8 * a.1.val, mem_machines.mpr (.inl rfl), mem_machines.mpr (.inl (by rw [h]))⟩

private theorem share_of_edge {n : ℕ} {es : Edges} {a b : Stage n}
    (h : (a.1.val, b.1.val) ∈ es) (hc : a.2 = b.2) : Share es a b := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  refine ⟨8 * i + 4 + a.2.val, mem_machines.mpr (.inr (.inr ⟨i, hi, ?_, rfl⟩)),
    mem_machines.mpr (.inr (.inr ⟨i, hi, ?_, by rw [hc]⟩))⟩ <;> simp [he]

private theorem vertex_eq_of_share {n : ℕ} {es : Edges} {f : ℕ → Fin 3}
    (hf : ColProper f es) {a b : Stage n} (h : Share es a b)
    (hc : a.2 + f a.1 = b.2 + f b.1) : a.1 = b.1 := by
  obtain ⟨k, ha, hb⟩ := h
  rcases mem_machines.mp ha with ha | ha | ⟨i, hi, ha, hka⟩ <;>
    rcases mem_machines.mp hb with hb | hb | ⟨j, hj, hb, hkb⟩ <;> try omega
  have hij : i = j := by omega
  subst j
  have he : a.2 = b.2 := by omega
  rw [he] at hc
  have hcol := add_left_cancel hc
  have hne := hf es[i] (List.getElem_mem hi)
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> try omega
  · exact (hne (by rw [ha, hb]; exact hcol)).elim
  · exact (hne (by rw [ha, hb]; exact hcol.symm)).elim

private theorem stages_length (n : ℕ) (es : Edges) : (stages n es).length = n * 3 := by
  simp [stages]

private theorem stages_wf {n : ℕ} (hn : 0 < n) (es : Edges) :
    StagesWellFormed (8 * (n + es.length)) (stages n es) := by
  refine ⟨List.ne_nil_of_length_pos (by rw [stages_length]; omega), ?_, ?_⟩
  · intro M hM k hk
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hM
    have hlt := List.mem_range.mp hs
    rcases mem_machines.mp hk with h | h | ⟨i, hi, _, h⟩ <;> omega
  · rw [stages, List.map_map]
    apply List.nodup_range.map_on
    intro i _ j _ he
    have h : 8 * (i / 3) + 1 + i % 3 ∈ (machines es (j / 3) (j % 3)).toFinset := by
      simp only [Function.comp_apply] at he
      rw [← he, List.mem_toFinset]
      exact mem_machines.mpr (.inr (.inl rfl))
    rcases mem_machines.mp (List.mem_toFinset.mp h) with h | h | ⟨k, _, _, h⟩ <;> omega

private theorem wellFormed_shop {n : ℕ} (hn : 0 < n) (es : Edges) :
    WellFormed (shop n es) := by
  have empty {m : ℕ} (i j : Fin m) (h : Relation.TransGen (Prec []) i j) : False := by
    cases h with
    | single h => exact List.not_mem_nil h
    | tail _ h => exact List.not_mem_nil h
  refine ⟨List.ne_nil_of_length_pos (by simpa [shop]), stages_wf hn es, ?_, ?_,
    ⟨by simp [shop], fun j => empty j j⟩, Or.inl (fun j a _ h _ => (empty j a h.1).elim)⟩
  · intro M hM
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hM
    simp [machines]
  · simp [shop, UnitJobs, stages_length, List.mem_replicate]

private def stageEquiv (n : ℕ) (es : Edges) : Fin (stages n es).length ≃ Stage n :=
  (finCongr (stages_length n es)).trans finProdFinEquiv.symm

private theorem get_stage {n : ℕ} {es : Edges} (s : Fin (stages n es).length) :
    (stages n es).get s = machines es (stageEquiv n es s).1 (stageEquiv n es s).2 := by
  change (stages n es).get s = machines es (s.val / 3) (s.val % 3)
  cases s
  simp [stages]

private theorem deadlines_iff {n : ℕ} {es : Edges}
    (σ : Fin (shop n es).2.2.1.length → Fin (stages n es).length → ℕ) (i) :
    (completionTime (fun _ _ => 1) σ i : ℤ) - dueDate (shop n es) i ≤ bound (shop n es) ↔
      ∀ s, σ i s < (stages n es).length := by
  have hd : dueDate (shop n es) i = ((n * 3 : ℕ) : ℤ) := by
    cases i
    simp [dueDate, shop]
  rw [hd, show bound (shop n es) = 0 by simp [bound, shop], sub_nonpos, Int.ofNat_le,
    completionTime, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun s => by rw [stages_length]; exact Iff.rfl

private theorem feasible_iff_packed (n : ℕ) (es : Edges) :
    MultiprocessorTaskOpenShopTreeLatenessFeasible (shop n es) ↔ Packed n es := by
  let J := finCongr (show (shop n es).2.2.1.length = n by simp [shop])
  let S := stageEquiv n es
  have hshare (s r : Fin (stages n es).length) :
      (∃ k, k ∈ (stages n es).get s ∧ k ∈ (stages n es).get r) ↔ Share es (S s) (S r) := by
    rw [get_stage, get_stage]
    exact Iff.rfl
  constructor
  · rintro ⟨σ, ⟨⟨hjob, hmach⟩, _⟩, hd⟩
    simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] at hjob hmach
    let t := fun (i : Fin n) (a : Stage n) => S ⟨σ (J.symm i) (S.symm a),
      (deadlines_iff σ _).mp (hd _) _⟩
    have eq {i j : Fin n} {a b : Stage n} (h : t i a = t j b) :
        σ (J.symm i) (S.symm a) = σ (J.symm j) (S.symm b) :=
      congrArg Fin.val (S.injective h)
    refine ⟨t, ?_, ?_⟩
    · intro i a b h
      by_contra hne
      exact hjob _ _ _ (S.symm.injective.ne hne) (eq h)
    · intro i a j b h hs
      have hsr := (hshare (S.symm a) (S.symm b)).mpr (by simpa using hs)
      have he := not_ne_iff.mp fun hne =>
        hmach (J.symm i) (S.symm a) (J.symm j) (S.symm b) hne hsr (eq h)
      exact ⟨J.symm.injective (Prod.mk.inj he).1, S.symm.injective (Prod.mk.inj he).2⟩
  · rintro ⟨t, hjob, hmach⟩
    let σ := fun i s => (S.symm (t (J i) (S s))).val
    have eq {i j s r} (h : σ i s = σ j r) : t (J i) (S s) = t (J j) (S r) :=
      S.symm.injective (Fin.ext h)
    refine ⟨σ, ⟨⟨?_, ?_⟩, fun _ _ h => (List.not_mem_nil h).elim⟩,
      fun i => (deadlines_iff σ i).mpr fun s => (S.symm (t (J i) (S s))).isLt⟩
    · intro i s r hne
      rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
      exact fun h => hne (S.injective (hjob _ (eq h)))
    · intro i s j r hne hs
      rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
      intro h
      obtain ⟨h₁, h₂⟩ := hmach _ _ _ _ (eq h) ((hshare s r).mp hs)
      exact hne (Prod.ext (J.injective h₁) (S.injective h₂))

private theorem pack_of_coloring {n : ℕ} (hn : 0 < n) {es : Edges} {f : ℕ → Fin 3}
    (hf : ColProper f es) : Packed n es := by
  let : NeZero n := ⟨hn.ne'⟩
  refine ⟨fun i a => (i + a.1, a.2 + f a.1), ?_, ?_⟩
  · intro i a b h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have hv := add_left_cancel h₁
    rw [hv] at h₂
    exact Prod.ext hv (add_right_cancel h₂)
  · intro i a j b h hs
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have hv := vertex_eq_of_share hf hs h₂
    rw [hv] at h₁ h₂
    exact ⟨add_right_cancel h₁, Prod.ext hv (add_right_cancel h₂)⟩

private theorem coloring_of_pack {n : ℕ} (hn : 0 < n) {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hp : Packed n es) :
    ∃ f, ColProper f es := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨t, hinj, hdisj⟩ := hp
  choose a ha using fun i => Finite.surjective_of_injective (hinj i) (0, 0)
  have hv : Function.Injective (fun i => (a i).1) := fun i j h =>
    (hdisj i (a i) j (a j) ((ha i).trans (ha j).symm) (share_of_vertex h)).1
  choose job hj using Finite.surjective_of_injective hv
  change ∀ v, (a (job v)).1 = v at hj
  refine ⟨fun v => if h : v < n then (a (job ⟨v, h⟩)).2 else 0, fun e he => ?_⟩
  obtain ⟨hu, hw, hne⟩ := hb e he
  simp only [hu, hw, dite_true]
  intro hc
  let u : Fin n := ⟨e.1, hu⟩
  let w : Fin n := ⟨e.2, hw⟩
  have hs : Share es (a (job u)) (a (job w)) := by
    apply share_of_edge _ hc
    rw [hj, hj]
    exact he
  have h := (hdisj _ _ _ _ ((ha _).trans (ha _).symm) hs).2
  exact hne (congrArg Fin.val ((hj u).symm.trans ((congrArg Prod.fst h).trans (hj w))))

private theorem shop_iff {n : ℕ} (hn : 0 < n) {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    multiprocessorTaskOpenShopTreeLatenessDec (bitEncode (shop n es)) = true ↔
      ∃ f, ColProper f es := by
  simp only [multiprocessorTaskOpenShopTreeLatenessDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_shop hn, true_and, feasible_iff_packed]
  exact ⟨coloring_of_pack hn hb, fun ⟨_, hf⟩ => pack_of_coloring hn hf⟩

private def transform (p : List Bool × GraphColoring.GraphColoringInstance) :=
  shop (4 * p.1.length + 1) p.2.2.1

private theorem poly_machines {α : Type} [BitstringEncoding α] {es : α → Edges} {v c : α → ℕ}
    (he : PolyRaw es) (hv : PolyRaw v) (hc : PolyRaw c) :
    PolyRaw (fun x => machines (es x) (v x) (c x)) := by
  have ha := (PolyRaw.const 8).natMul hv
  refine ha.cons (((ha.natAdd (PolyRaw.const 1)).natAdd hc).cons ?_)
  refine PolyRaw.listFlatMap (f := fun x p =>
    if decide (p.1.1 = v x) || decide (p.1.2 = v x) then [8 * p.2 + 4 + c x] else [])
    (he.comp PolyRaw.zipIdx) ?_
  have hp : PolyRaw (fun p : α × ((ℕ × ℕ) × ℕ) => p.2.1) := PolyRaw.snd_fst
  have hi : PolyRaw (fun p : α × ((ℕ × ℕ) × ℕ) => p.2.2) := PolyRaw.snd_snd
  have htest := PolyRaw.boolOp (· || ·)
    (((hp.comp PolyRaw.fst).pair (PolyRaw.fst.comp hv)).comp PolyRaw.natEq)
    (((hp.comp PolyRaw.snd).pair (PolyRaw.fst.comp hv)).comp PolyRaw.natEq)
  exact htest.ite ((((PolyRaw.const 8).natMul hi).natAdd (PolyRaw.const 4)).natAdd
    (PolyRaw.fst.comp hc)).singleton PolyRaw.nil

private theorem poly_transform : PolyRaw transform := by
  let N := fun x : List Bool => 4 * x.length + 1
  have hN : PolyRaw N := ((PolyRaw.const 4).natMul PolyRaw.length).natAdd (PolyRaw.const 1)
  have hR : PolyRaw (fun x => List.range (N x)) := by
    refine hN.range (Polynomial.C 4 * Polynomial.X + 1) fun x => ?_
    have := PolyRaw.length_le_encode_list x
    simp [N]
    omega
  have hT : PolyRaw (fun x => List.range (N x * 3)) := by
    refine (hN.natMul (PolyRaw.const 3)).range
      ((Polynomial.C 4 * Polynomial.X + 1) * Polynomial.C 3) fun x => ?_
    have := PolyRaw.length_le_encode_list x
    simp [N]
    omega
  have hu : PolyRaw (fun x => List.replicate (N x * 3) (1 : ℕ)) := by
    refine (hT.listMap (f := fun _ _ => (1 : ℕ)) (PolyRaw.const 1)).congr fun x => ?_
    rw [List.map_const', List.length_range]
  have hj := hu.pair ((hN.natMul (PolyRaw.const 3)).pair (PolyRaw.const 0))
  have hjobs : PolyRaw (fun x => List.replicate (N x)
      (List.replicate (N x * 3) (1 : ℕ), N x * 3, (0 : ℕ))) := by
    refine (hR.listMap (f := fun x _ => (List.replicate (N x * 3) (1 : ℕ), N x * 3, (0 : ℕ)))
      (PolyRaw.fst.comp hj)).congr fun x => ?_
    rw [List.map_const', List.length_range]
  let Input := List Bool × GraphColoring.GraphColoringInstance
  have hw : PolyRaw (fun p : Input => p.1) := PolyRaw.fst
  have he : PolyRaw (fun p : Input => p.2.2.1) := PolyRaw.snd.comp PolyRaw.snd_fst
  have hμ : PolyRaw (fun p : Input => stages (N p.1) p.2.2.1) := by
    have hs : PolyRaw (fun p : Input × ℕ => p.2) := PolyRaw.snd
    have hv := hs.natDiv (PolyRaw.const 3)
    have hc : PolyRaw (fun p : Input × ℕ => p.2 % 3) := by
      refine (hs.natSub ((PolyRaw.const 3).natMul hv)).congr fun p => ?_
      omega
    exact (hw.comp hT).listMap (f := fun p s => machines p.2.2.1 (s / 3) (s % 3))
      (poly_machines (PolyRaw.fst.comp he) hv hc)
  exact ((PolyRaw.const 8).natMul ((hw.comp hN).natAdd (he.comp PolyRaw.length))).pair
    (hμ.pair ((hw.comp hjobs).pair (PolyRaw.const ([], 0, 0))))

private def source (x : List Bool) := delimit (bitEncode x) ++ convF x

private theorem poly_source : IsPolyTime source :=
  FrameLoop.polyPack MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode isPolyTime_convF

private theorem source_encode (n : ℕ) (es : Edges) :
    source (encodeE n es) = bitEncode (encodeE n es, target n es) := by
  rw [source, GraphColoring.Hardness.convF_encodeE]
  rfl

private theorem transform_correct {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = multiprocessorTaskOpenShopTreeLatenessDec
      (bitEncode (transform (encodeE n es, target n es))) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg := (GraphColoring.Hardness.gad_good n es n le_rfl hr).2
  have ht : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hg e he).2.1, (hg e he).2.2.1, (hg e he).2.2.2.1⟩
  have hlen : n + 3 * es.length ≤ 4 * (encodeE n es).length + 1 := by
    have h : es.length ≤ (edgeBits es).length := by
      clear hr hg ht hb
      induction es with
      | nil => simp [edgeBits]
      | cons e es ih =>
        simp only [edgeBits, List.flatMap_cons, List.length_cons, List.length_append] at *
        omega
    rw [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hp : ∀ e ∈ gad n es, e.1 < 4 * (encodeE n es).length + 1 ∧
      e.2 < 4 * (encodeE n es).length + 1 ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(ht e he).1.trans_le hlen, (ht e he).2.1.trans_le hlen, (ht e he).2.2⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr,
    ← GraphColoring.Hardness.colorable_target_iff hb]
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper ht]
  exact (shop_iff (Nat.succ_pos _) hp).symm

/-- **SAT reduces to `OMPT|tree; p_ij = 1|L_max`.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (2003); Brucker and Knust, *Complexity results
for scheduling problems*; Brucker (2004), Chapter 11. -/
public theorem satDec_polyManyOneRed_multiprocessorTaskOpenShopTreeLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskOpenShopTreeLatenessDec := by
  obtain ⟨F, hF, he⟩ := poly_transform
  refine ⟨F ∘ source ∘ reduceCol, (isPolyTime_reduceCol.comp poly_source).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, source_encode, he]
  exact transform_correct hb

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLateness
