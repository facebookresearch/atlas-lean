/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Source
public import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Padding
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.FinRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Basic
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Emitting the interval graph

A fixed finite set of labels per clause suffices. Enumerate the pairs of labels with
increasing indices to ensure that every undirected edge is emitted exactly once.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Switch

open Cslib.Complexity.PolynomialEncoding

private abbrev Column (d : ℕ) := (Fin 3 × Bool) × Label d

private noncomputable def index (a : Source) (d : ℕ) :
    Site a × Label d ≃ Fin (a.2.length * Fintype.card (Column d)) :=
  ((Equiv.prodAssoc _ _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin (Column d)))).trans finProdFinEquiv

private abbrev Vertex (a : Source) (d : ℕ) := Site a × Label d

private def vertex {a : Source} {d : ℕ} (i : Fin a.2.length) (c : Column d) : Vertex a d :=
  ((i, c.1), c.2)

private noncomputable def labels (d : ℕ) : List (Column d) := Finset.univ.toList

private noncomputable def vertices (a : Source) (d : ℕ) : List (Vertex a d) :=
  ((List.finRange a.2.length).product (labels d)).map (fun p => vertex p.1 p.2)

private theorem vertices_spec (a : Source) (d : ℕ) :
    (vertices a d).Nodup ∧ ∀ x, x ∈ vertices a d := by
  constructor
  · refine List.Nodup.map ?_ ((List.nodup_finRange _).product (Finset.nodup_toList _))
    rintro ⟨i, c, l⟩ ⟨j, u, k⟩ he
    simp [vertex] at he ⊢
    tauto
  · rintro ⟨⟨i, c⟩, l⟩
    exact List.mem_map.mpr ⟨(i, (c, l)), by simp [labels], rfl⟩

open Classical in
private noncomputable def entry (a : Source) (d : ℕ) (x y : Vertex a d) : List (ℕ × ℕ) :=
  if (index a d x).val < (index a d y).val ∧ Padded (network a) d x y then
    [((index a d x).val, (index a d y).val)] else []

private noncomputable abbrev graphOf (a : Source) (d : ℕ) :
    UnitMultipleIntervalRecognitionInstance :=
  (a.2.length * Fintype.card (Column d), (vertices a d).flatMap fun x =>
    (vertices a d).flatMap (entry a d x))

private theorem entry_iff (a : Source) (d : ℕ) (x y : Vertex a d) (e : ℕ × ℕ) :
    e ∈ entry a d x y ↔ (index a d x).val < (index a d y).val ∧
      Padded (network a) d x y ∧ e = ((index a d x).val, (index a d y).val) := by
  classical
  unfold entry
  split <;> simp_all

private theorem mem_edges (a : Source) (d : ℕ) (e : ℕ × ℕ) :
    e ∈ (graphOf a d).2 ↔ ∃ x y, (index a d x).val < (index a d y).val ∧
      Padded (network a) d x y ∧ e = ((index a d x).val, (index a d y).val) := by
  simp only [List.mem_flatMap, (vertices_spec a d).2, true_and, entry_iff]

private theorem well_graph (a : Source) (d : ℕ) : WellFormed (graphOf a d) := by
  classical
  have hi := (index a d).injective
  have hd := (vertices_spec a d).1
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · intro x _
      apply List.nodup_flatMap.mpr
      constructor
      · intro y _
        unfold entry
        split <;> simp
      · apply List.Pairwise.imp _ hd
        intro y z hyz
        apply List.disjoint_left.mpr
        intro e h₁ h₂
        have he := ((entry_iff a d x y e).mp h₁).2.2.symm.trans ((entry_iff a d x z e).mp h₂).2.2
        exact hyz (hi (Fin.ext (Prod.mk.inj he).2))
    · apply List.Pairwise.imp _ hd
      intro x z hxz
      apply List.disjoint_left.mpr
      intro e h₁ h₂
      obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp h₁
      obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp h₂
      have he := ((entry_iff a d x y e).mp hy).2.2.symm.trans ((entry_iff a d z w e).mp hw).2.2
      exact hxz (hi (Fin.ext (Prod.mk.inj he).1))
  · intro e he
    obtain ⟨x, y, hlt, _, rfl⟩ := (mem_edges a d e).mp he
    refine ⟨(index a d x).isLt, (index a d y).isLt, hlt.ne, ?_⟩
    intro hrev
    obtain ⟨u, v, hlt', _, he⟩ := (mem_edges a d _).mp hrev
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    dsimp only at h₁ h₂
    omega

private theorem pad_ne {S : Type} {W : Wiring S} {d : ℕ} {x y : S × Label d}
    (h : Padded W d x y) : x ≠ y := by
  rintro rfl
  rcases x with ⟨s, r, _ | ⟨a, b, l⟩⟩
  · cases r <;> simp [Padded, Edge, wire, W.moves, star] at h
  · simp [Padded, star] at h

private theorem pad_rev {S : Type} {W : Wiring S} {d : ℕ} {x y : S × Label d}
    (h : Padded W d x y) : Padded W d y x := by
  rcases h with ⟨h₁, h₂, h⟩ | ⟨hs, hr, h⟩
  · exact .inl ⟨h₂, h₁, Or.symm h⟩
  refine .inr ⟨hs.symm, hr.symm, ?_⟩
  cases hx : x.2.2 <;> cases hy : y.2.2 <;> simp only [hx, hy] at h ⊢ <;> try assumption
  rename_i u v
  rcases u with ⟨i, b, l⟩
  rcases v with ⟨j, c, r⟩
  dsimp only at h ⊢
  exact ⟨h.1.symm, h.2.imp (fun hh => ⟨Ne.symm hh.1, hh.2.2, hh.2.1⟩)
    (fun hh => ⟨hh.1.symm, by have := hh.2; tauto⟩)⟩

private theorem adj_iff (a : Source) (d : ℕ) (x y : Vertex a d) :
    (Graph (graphOf a d)).Adj (index a d x) (index a d y) ↔ Padded (network a) d x y := by
  unfold Graph BalancedTwoIntervalGraphRecognition.Graph Cslib.Complexity.Karp.edgeGraph
  rw [SimpleGraph.fromRel_adj]
  have forward (u v : Vertex a d) :
      ((index a d u).val, (index a d v).val) ∈ (graphOf a d).2 → Padded (network a) d u v := by
    intro h
    obtain ⟨u', v', _, hh, he⟩ := (mem_edges a d _).mp h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    obtain rfl := (index a d).injective (Fin.ext h₁)
    obtain rfl := (index a d).injective (Fin.ext h₂)
    exact hh
  constructor
  · rintro ⟨_, h | h⟩
    · exact forward x y h
    · exact pad_rev (forward y x h)
  · intro h
    have hn := (index a d).injective.ne (pad_ne h)
    refine ⟨hn, ?_⟩
    rcases lt_or_gt_of_ne hn with hl | hg
    · exact .inl ((mem_edges a d _).mpr ⟨x, y, hl, h, rfl⟩)
    · exact .inr ((mem_edges a d _).mpr ⟨y, x, hg, pad_rev h, rfl⟩)

private theorem unit_near (x y : ℝ) :
    (Set.Icc x (x + 1) ∩ Set.Icc y (y + 1)).Nonempty ↔ Near (20*x) (20*y) := by
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff]
  unfold Near
  constructor
  · intro h; constructor <;> linarith
  · intro h; constructor <;> constructor <;> linarith

private theorem meets {d : ℕ} (x y : Fin d → ℝ) :
    ((⋃ i, Set.Icc (x i) (x i + 1)) ∩ (⋃ j, Set.Icc (y j) (y j + 1))).Nonempty ↔
      ∃ i j, Near (20 * x i) (20 * y j) := by
  constructor
  · rintro ⟨p, hp, hq⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    exact ⟨i, j, (unit_near _ _).mp ⟨p, hi, hj⟩⟩
  · rintro ⟨i, j, h⟩
    obtain ⟨p, hi, hj⟩ := (unit_near _ _).mpr h
    exact ⟨p, Set.mem_iUnion.mpr ⟨i, hi⟩, Set.mem_iUnion.mpr ⟨j, hj⟩⟩

private theorem graph_spec (a : Source) (d : ℕ) : WellFormed (graphOf a d) ∧
    (UnitMultipleIntervalRecognitionFeasible d (graphOf a d) ↔ Nonempty (Full (network a) d)) := by
  refine ⟨well_graph a d, ?_⟩
  constructor
  · rintro ⟨l, hd, he⟩
    let e := index a d
    refine ⟨⟨fun x i => 20 * l (e x) i, ?_, ?_, ?_⟩⟩
    · intro x i j h
      by_contra hn
      exact ((unit_near _ _).mpr h).ne_empty (Set.disjoint_iff_inter_eq_empty.mp (hd (e x) i j hn))
    · intro x y hn i j h
      exact (adj_iff a d x y).mp ((he (e x) (e y) (e.injective.ne hn)).mpr
        ((meets _ _).mpr ⟨i, j, h⟩))
    · intro x y h
      exact (meets _ _).mp ((he (e x) (e y) (e.injective.ne (pad_ne h))).mp
        ((adj_iff a d x y).mpr h))
  · rintro ⟨D⟩
    let e := index a d
    let l (v) (i) := D.loc (e.symm v) i / 20
    have scale (v i) : 20 * l v i = D.loc (e.symm v) i := by unfold l; linarith
    refine ⟨l, ?_, ?_⟩
    · intro v i j h
      apply Set.disjoint_iff_inter_eq_empty.mpr
      by_contra hn
      have h' := (unit_near (l v i) (l v j)).mp (Set.nonempty_iff_ne_empty.mpr hn)
      rw [scale, scale] at h'
      exact h (D.apart _ _ _ h')
    · intro u v hn
      rw [meets]
      have he := adj_iff a d (e.symm u) (e.symm v)
      rw [show index a d (e.symm u) = u from e.apply_symm_apply u,
        show index a d (e.symm v) = v from e.apply_symm_apply v] at he
      rw [he]
      simp only [scale]
      exact ⟨D.hit, fun ⟨_, _, h⟩ => D.sound (e.symm.injective.ne hn) h⟩

/-- Failed decoding and malformed formulas map to an out-of-range loop. -/
@[expose] public def reject : UnitMultipleIntervalRecognitionInstance := (0, [(0, 0)])

open Classical in
/-- Build the padded network for a well-formed monotone triple formula and return `reject`
for a malformed formula. -/
public noncomputable def output (d : ℕ) (a : Source) : UnitMultipleIntervalRecognitionInstance :=
  if MonotoneThreeSat.WellFormed a then graphOf a d else reject

/-- The output is well formed and feasible at multiplicity `d` precisely when the input
is well formed and its padded network has a drawing with `d` pieces per vertex. -/
public theorem output_spec (d : ℕ) (a : Source) :
    (WellFormed (output d a) ∧ UnitMultipleIntervalRecognitionFeasible d (output d a)) ↔
      MonotoneThreeSat.WellFormed a ∧ Nonempty (Full (network a) d) := by
  classical
  by_cases h : MonotoneThreeSat.WellFormed a
  · simp [output, h, (graph_spec a d).1, (graph_spec a d).2]
  · simp [output, h, reject, WellFormed, BalancedTwoIntervalGraphRecognition.WellFormed]

/-! ### Scans with a bounded row index

In a nested loop the logical input includes `Fin` indices whose bounds depend on the
formula. Each `Fast` witness supplies a total raw map on the encoded context, correct
on all such inputs. In particular the final context is the instance itself.
-/

open BitstringEncoding
open Cslib.Logic.LegacyPL (CNF CNFClause)

section Scans

variable {I J A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
    {e : I → A} {p q : I → Prop}

private def Fast (e : I → A) (f : I → B) : Prop :=
  ∃ g : A → B, PolyRaw g ∧ ∀ i, g (e i) = f i

private def Test (e : I → A) (p : I → Prop) : Prop :=
  ∃ g : A → Bool, PolyRaw g ∧ ∀ i, g (e i) = true ↔ p i

private theorem Fast.const (c : B) : Fast e (fun _ => c) := ⟨_, PolyRaw.const c, fun _ => rfl⟩

private theorem Fast.self (e : I → A) : Fast e e := ⟨_, PolyRaw.id, fun _ => rfl⟩

private theorem Fast.comp {f : I → B} {g : B → C} (h : Fast e f) (hg : PolyRaw g) :
    Fast e (fun i => g (f i)) := by
  obtain ⟨_, hf, he⟩ := h
  exact ⟨_, hf.comp hg, fun i => congrArg g (he i)⟩

private theorem Fast.pair {f : I → B} {g : I → C} (h : Fast e f) (k : Fast e g) :
    Fast e (fun i => (f i, g i)) := by
  obtain ⟨_, hf, he⟩ := h
  obtain ⟨_, hg, he'⟩ := k
  exact ⟨_, hf.pair hg, fun i => Prod.ext (he i) (he' i)⟩

private theorem Fast.lift {f : I → B} {e' : J → C} (h : Fast e f) (u : J → I)
    (k : Fast e' (fun j => e (u j))) : Fast e' (fun j => f (u j)) := by
  obtain ⟨g, hg, he⟩ := h
  rw [show (fun j => f (u j)) = (fun j => g (e (u j))) from funext fun j => (he _).symm]
  exact k.comp hg

private theorem Fast.add {f g : I → ℕ} (h : Fast e f) (k : Fast e g) :
    Fast e (fun i => f i + g i) :=
  (h.pair k).comp (PolyRaw.natAdd PolyRaw.fst PolyRaw.snd)

private theorem Fast.mul {f g : I → ℕ} (h : Fast e f) (k : Fast e g) :
    Fast e (fun i => f i * g i) :=
  (h.pair k).comp (PolyRaw.natMul PolyRaw.fst PolyRaw.snd)

private theorem Fast.eq {f g : I → ℕ} (h : Fast e f) (k : Fast e g) :
    Test e (fun i => f i = g i) := by
  obtain ⟨_, hf, he⟩ := (h.pair k).comp PolyRaw.natEq
  exact ⟨_, hf, fun i => by rw [he i]; simp⟩

private theorem Fast.lt {f g : I → ℕ} (h : Fast e f) (k : Fast e g) :
    Test e (fun i => f i < g i) := by
  obtain ⟨_, hf, he⟩ := (h.pair k).comp PolyRaw.natLt
  exact ⟨_, hf, fun i => by rw [he i]; simp⟩

private theorem Fast.bool {f : I → Bool} (h : Fast e f) (c : Bool) :
    Test e (fun i => f i = c) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, PolyRaw.boolOp (fun b _ => decide (b = c)) hg hg, fun i => by rw [he i]; simp⟩

private theorem Test.const (a : Prop) : Test e (fun _ => a) := by
  classical
  exact ⟨_, PolyRaw.const (decide a), fun _ => by simp⟩

private theorem Test.combine (h : Test e p) (k : Test e q) (op : Bool → Bool → Bool)
    {r : I → Prop} (hr : ∀ i a b, (a = true ↔ p i) → (b = true ↔ q i) →
      (op a b = true ↔ r i)) : Test e r := by
  obtain ⟨_, hf, he⟩ := h
  obtain ⟨_, hg, he'⟩ := k
  exact ⟨_, PolyRaw.boolOp op hf hg, fun i => hr i _ _ (he i) (he' i)⟩

private theorem Test.and (h : Test e p) (k : Test e q) : Test e (fun i => p i ∧ q i) :=
  h.combine k (· && ·) fun _ _ _ h₁ h₂ => by simp [h₁, h₂]

private theorem Test.or (h : Test e p) (k : Test e q) : Test e (fun i => p i ∨ q i) :=
  h.combine k (· || ·) fun _ _ _ h₁ h₂ => by simp [h₁, h₂]

private theorem Test.not (h : Test e p) : Test e (fun i => ¬p i) :=
  h.combine h (fun b _ => !b) fun _ _ _ h₁ _ => by rw [← h₁]; simp

private theorem Test.imp (h : Test e p) (k : Test e q) : Test e (fun i => p i → q i) :=
  h.combine k (fun a b => !a || b) fun _ _ _ h₁ h₂ => by rw [← h₁, ← h₂]; simp [imp_iff_not_or]

private theorem Test.iff (h : Test e p) (he : ∀ i, p i ↔ q i) : Test e q := by
  obtain ⟨_, hf, hf'⟩ := h
  exact ⟨_, hf, fun i => (hf' i).trans (he i)⟩

private theorem Test.ite [DecidablePred p] {f g : I → B} (h : Test e p) (hf : Fast e f)
    (hg : Fast e g) : Fast e (fun i => if p i then f i else g i) := by
  obtain ⟨_, hk, he⟩ := h
  obtain ⟨_, hf, he'⟩ := hf
  obtain ⟨_, hg, he''⟩ := hg
  exact ⟨_, PolyRaw.ite hk hf hg, fun i => by simp only [he i, he' i, he'' i]⟩

private theorem Fast.get {xs : I → List B} {n : I → ℕ} (h : Fast e xs) (k : Fast e n) (c : B) :
    Fast e (fun i => (xs i).getD (n i) c) := by
  apply (h.pair k).comp (g := fun z : List B × ℕ => z.1.getD z.2 c)
  obtain ⟨F, hf, he⟩ := PolyRaw.append (PolyRaw.dropTakeOne (β := B)) (PolyRaw.const [c])
  refine ⟨_, hf.comp FrameLoop.polyFirstFrame, ?_⟩
  rintro ⟨l, t⟩
  change FrameLoop.firstFrame (F (bitEncode (l, t))) = bitEncode (l.getD t c)
  rw [he (l, t)]
  simp only [List.take_one, List.head?_drop, List.getD_eq_getElem?_getD]
  cases l[t]? <;> simp [PolyRaw.encode_cons, FrameLoop.firstFrame_delimit]

private theorem Fast.rows {n : I → ℕ} (h : Fast e (fun i => List.range (n i)))
    (f : (i : I) → Fin (n i) → List B)
    (hf : Fast (fun z : Σ i, Fin (n i) => (e z.1, z.2.val)) (fun z => f z.1 z.2)) :
    Fast e (fun i => (List.finRange (n i)).flatMap (f i)) := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨w, hw, hw'⟩ := hf
  refine ⟨_, PolyRaw.listFlatMap (f := fun a j => w (a, j)) hg hw, fun i => ?_⟩
  have hr : List.range (n i) = (List.finRange (n i)).map Fin.val := by
    apply List.ext_getElem <;> simp
  simp only [he, hr, List.flatMap_map]
  exact List.flatMap_congr fun j _ => hw' ⟨i, j⟩

private theorem Test.rows {n : I → ℕ} (h : Fast e (fun i => List.range (n i)))
    (f : (i : I) → Fin (n i) → Prop)
    (hf : Test (fun z : Σ i, Fin (n i) => (e z.1, z.2.val)) (fun z => f z.1 z.2)) :
    Test e (fun i => ∀ j, f i j) := by
  classical
  have hm := Fast.rows h (fun i j => if f i j then ([] : List Bool) else [true])
    (hf.ite (.const []) (.const [true]))
  apply ((hm.comp PolyRaw.length).eq (.const 0)).iff
  intro i
  simp only [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]; simp

private theorem Fast.fixed {T : Type} (l : List T) (f : I → T → List B)
    (h : ∀ t, Fast e (fun i => f i t)) : Fast e (fun i => l.flatMap (f i)) := by
  induction l with
  | nil => exact .const []
  | cons t l ih => exact ((h t).pair ih).comp (PolyRaw.append PolyRaw.fst PolyRaw.snd)

private theorem Test.fixed {T : Type} [Finite T] (f : I → T → Prop)
    (h : ∀ t, Test e (fun i => f i t)) : Test e (fun i => ∀ t, f i t) := by
  classical
  let _ := Fintype.ofFinite T
  have hm := Fast.fixed (e := e) (Finset.univ : Finset T).toList
    (fun i t => if f i t then ([] : List Bool) else [true])
    (fun t => (h t).ite (.const []) (.const [true]))
  exact ((hm.comp PolyRaw.length).eq (.const 0)).iff fun i => by
    simp only [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
    simp

private theorem Test.each {xs : I → List B} (h : Fast e xs) (f : I → B → Prop)
    (hf : Test (fun z : I × B => (e z.1, z.2)) (fun z => f z.1 z.2)) :
    Test e (fun i => ∀ t ∈ xs i, f i t) := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨w, hw, hw'⟩ := hf
  let t (a : A) (x : B) := if w (a, x) then ([] : List Bool) else [true]
  have ht := PolyRaw.listFlatMap (f := t) hg (PolyRaw.ite hw (.const []) (.const [true]))
  refine ⟨_, ((ht.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq, fun i => ?_⟩
  simp only [decide_eq_true_eq, he, List.length_eq_zero_iff, List.flatMap_eq_nil_iff, t]
  have ht' (x : B) : w (e i, x) = true ↔ f i x := hw' (i, x)
  simp [ht']

private theorem good : Test (fun a : Source => a) MonotoneThreeSat.WellFormed := by
  let e (a : Source) := a
  let e₁ (z : Source × CNFClause) := (e z.1, z.2)
  let e₂ (z : (Source × CNFClause) × (ℕ × Bool)) := (e₁ z.1, z.2)
  have cl := (Fast.self e₁).comp PolyRaw.snd
  have nat := ((Fast.self e₂).comp PolyRaw.snd).comp PolyRaw.fst
  have sign := ((Fast.self e₂).comp PolyRaw.snd).comp PolyRaw.snd
  have bound := (((Fast.self e₂).comp PolyRaw.fst).comp PolyRaw.fst).comp PolyRaw.fst
  exact Test.each ((Fast.self e).comp PolyRaw.snd) (fun a c => c.length = 3 ∧
    (∀ l ∈ c, l.1 < a.1) ∧ ((∀ l ∈ c, l.2 = true) ∨ (∀ l ∈ c, l.2 = false)))
    (((cl.comp PolyRaw.length).eq (.const 3)).and ((Test.each cl (fun z l => l.1 < z.1.1)
      (nat.lt bound)).and ((Test.each cl (fun _ l => l.2 = true) (sign.bool true)).or
        (Test.each cl (fun _ l => l.2 = false) (sign.bool false)))))

end Scans

section Templates

variable {I A : Type} [BitstringEncoding A] {e : I → A} {a : I → Source}
    {s t : (i : I) → Site (a i)}

private structure Known (e : I → A) (a : I → Source) (s : (i : I) → Site (a i)) : Prop where
  row : Fast e (fun i => (s i).1.val)
  fixed : ∃ c, ∀ i, (s i).2 = c

private theorem Known.lit (hs : Known e a s) (ha : Fast e a) :
    Fast e (fun i => literal (a i) (s i)) := by
  obtain ⟨c, hc⟩ := hs.fixed
  have h := (((ha.comp PolyRaw.snd).get hs.row []).get (.const c.1.val) (0, false))
  have eq (i : I) : ((a i).2.getD (s i).1.val []).getD c.1.val (0, false) =
      literal (a i) (s i) := by
    simp [literal, List.getD_eq_getElem?_getD, hc i, (s i).1.isLt]
  exact funext eq ▸ h

private theorem Known.num (hs : Known e a s) : Fast e (fun i => rank (a i) (s i)) := by
  obtain ⟨c, hc⟩ := hs.fixed
  simp only [rank, hc]
  exact (((Fast.const 6).mul hs.row).add (.const (2 * c.1.val))).add (.const c.2.toNat)

private theorem Known.eq (hs : Known e a s) (ht : Known e a t) :
    Test e (fun i => s i = t i) := by
  obtain ⟨c, hc⟩ := hs.fixed
  obtain ⟨d, hd⟩ := ht.fixed
  exact ((hs.row.eq ht.row).and (.const (c = d))).iff fun i => by
    simp only [Prod.ext_iff, Fin.ext_iff, hc, hd]

private theorem Known.next (hs : Known e a s) (ht : Known e a t) (ha : Fast e a) :
    Test e (fun i => (network (a i)).var (s i) = t i) := by
  simp only [var_iff, Next]
  refine (((hs.lit ha).comp PolyRaw.fst).eq ((ht.lit ha).comp PolyRaw.fst)).and
    ((hs.eq ht).not.and ?_)
  let n (i : I) := (a i).2.length
  let J := Σ i, Fin (n i)
  let e' (j : J) := (e j.1, j.2.val)
  let a' (j : J) := a j.1
  have first := (Fast.self e').comp PolyRaw.fst
  have h₁ : Known e' a' (fun j => s j.1) :=
    ⟨hs.row.lift Sigma.fst first, hs.fixed.imp fun _ hc j => hc j.1⟩
  have h₂ : Known e' a' (fun j => t j.1) :=
    ⟨ht.row.lift Sigma.fst first, ht.fixed.imp fun _ hc j => hc j.1⟩
  have h' : Fast e' a' := ha.lift Sigma.fst first
  simp only [Site, Prod.forall]
  apply Test.rows ((ha.comp PolyRaw.snd).comp PolyRaw.rangeLength)
  apply Test.fixed
  intro k
  apply Test.fixed
  intro b
  have h₃ : Known e' a' (fun j => (j.2, k, b)) :=
    ⟨(Fast.self e').comp PolyRaw.snd, ⟨(k, b), fun _ => rfl⟩⟩
  apply Test.imp (((h₃.lit h').comp PolyRaw.fst).eq ((h₁.lit h').comp PolyRaw.fst))
  have hlt := h₁.num.lt h₂.num
  have hlo := h₁.num.lt h₃.num
  have hhi := h₃.num.lt h₂.num
  apply ((hlt.and (hlo.and hhi)).or (hlt.not.and (hlo.or hhi))).not.iff
  intro j
  split <;> tauto

private theorem Known.edge (hs : Known e a s) (ht : Known e a t) (ha : Fast e a) (r u : Role) :
    Test e (fun i => wire (network (a i)) (s i) (t i) r u) := by
  have eq := hs.eq ht
  have left := ht.next hs ha
  have right := hs.next ht ha
  have prev (b : Bool) : Test e (fun i => port (network (a i)) (s i) b = t i) := by
    cases b
    · exact left.iff fun i => by
        change _ ↔ (network (a i)).var.symm (s i) = t i
        rw [Equiv.symm_apply_eq, eq_comm]
    · exact eq
  have step : Test e (fun i => (network (a i)).step (s i) = t i) := by
    obtain ⟨c, hc⟩ := hs.fixed
    obtain ⟨d, hd⟩ := ht.fixed
    apply ((hs.row.eq ht.row).and (.const ((finRotate 3 c.1, c.2) = d))).iff
    intro i
    change ((s i).1.val = (t i).1.val ∧ _) ↔
      ((s i).1, finRotate 3 (s i).2.1, (s i).2.2) = t i
    simp only [Prod.ext_iff, Fin.ext_iff, hc, hd]
  have bad (b : Bool) : Test e (fun i => b = (network (a i)).bad (s i)) := by
    apply (((hs.lit ha).comp PolyRaw.snd).bool (!b)).iff
    intro i
    change (literal (a i) (s i)).2 = !b ↔ b = !(literal (a i) (s i)).2
    rw [Bool.eq_not_iff, Bool.eq_not_iff, ne_comm]
  cases r <;> cases u <;> simp only [wire] <;>
    first | exact Test.const False | exact eq | exact right | exact eq.or left |
      exact eq.or right | exact prev _ | exact (bad _).and step | exact (Test.const _).and eq

private theorem Known.pad {d : ℕ} (hs : Known e a s) (ht : Known e a t) (ha : Fast e a)
    (c k : Label d) : Test e (fun i => Padded (network (a i)) d (s i, c) (t i, k)) := by
  exact ((Test.const (c.2 = none)).and ((Test.const (k.2 = none)).and
    ((hs.edge ht ha c.1 k.1).or (ht.edge hs ha k.1 c.1)))).or
      ((hs.eq ht).and (Test.const (star c k)))

private theorem numbered {d : ℕ} {j : (i : I) → Fin (a i).2.length}
    (hj : Fast e (fun i => (j i).val)) (c : Column d) :
    Fast e (fun i => (index (a i) d (vertex (j i) c)).val) :=
  (Fast.const ((Fintype.equivFin (Column d)) c).val).add
    ((Fast.const (Fintype.card (Column d))).mul hj)

private theorem emit_entry {d : ℕ} (ha : Fast e a) (j k : (i : I) → Fin (a i).2.length)
    (hj : Fast e (fun i => (j i).val)) (hk : Fast e (fun i => (k i).val)) (c u : Column d) :
    Fast e (fun i => entry (a i) d (vertex (j i) c) (vertex (k i) u)) := by
  classical
  have hs : Known e a (fun i => (j i, c.1)) := ⟨hj, c.1, fun _ => rfl⟩
  have ht : Known e a (fun i => (k i, u.1)) := ⟨hk, u.1, fun _ => rfl⟩
  have h₁ := numbered (a := a) (j := j) hj c
  have h₂ := numbered (a := a) (j := k) hk u
  unfold entry
  exact ((h₁.lt h₂).and (hs.pad ht ha c.2 u.2)).ite
    ((h₁.pair h₂).comp (PolyRaw.singleton PolyRaw.id)) (.const [])

private theorem scan_vertices {d : ℕ} (ha : Fast e a)
    (f : (i : I) → Vertex (a i) d → List (ℕ × ℕ))
    (hf : ∀ c : Column d, Fast (fun z : Σ i, Fin (a i).2.length => (e z.1, z.2.val))
      (fun z => f z.1 (vertex z.2 c))) :
    Fast e (fun i => (vertices (a i) d).flatMap (f i)) := by
  simp only [vertices, List.flatMap_map, List.product, List.flatMap_assoc]
  apply Fast.rows ((ha.comp PolyRaw.snd).comp PolyRaw.rangeLength)
  exact Fast.fixed (labels d) (fun (z : Σ i, Fin (a i).2.length) c => f z.1 (vertex z.2 c)) hf

private theorem fast_graph (d : ℕ) : Fast (fun x : Source => x) (fun x => graphOf x d) := by
  let e (a : Source) := a
  have ha := Fast.self e
  refine Fast.pair (((ha.comp PolyRaw.snd).comp PolyRaw.length).mul
    (.const (Fintype.card (Column d)))) ?_
  let J := Σ x : Source, Fin x.2.length
  let e' (j : J) := (j.1, j.2.val)
  have h' := (Fast.self e').comp PolyRaw.fst
  apply scan_vertices (d := d) ha (fun x u => (vertices x d).flatMap (entry x d u))
  intro c
  apply scan_vertices (d := d) h' (fun j => entry j.1 d (vertex j.2 c))
  intro u
  let e'' (k : Σ j : J, Fin j.1.2.length) := (e' k.1, k.2.val)
  have h'' := (Fast.self e'').comp PolyRaw.fst
  exact emit_entry (h''.comp PolyRaw.fst) (fun k => k.1.2) (fun k => k.2)
    (h''.comp PolyRaw.snd) ((Fast.self e'').comp PolyRaw.snd) c u

end Templates

/-- For fixed multiplicity the graph map is polynomial time on canonical instance codes. -/
public theorem poly_output (d : ℕ) : PolyRaw (output d) := by
  classical
  obtain ⟨g, hg, he⟩ := good.ite (fast_graph d) (Fast.const reject)
  exact hg.congr he

end MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Switch
