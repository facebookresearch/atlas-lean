/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣT_i belongs to NP

Source:
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5,
Chapter 10 (the MPM flow-shop model).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardinessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# MPM flow shop with chains, unit operations and a bound on total tardiness

This module proves `mpmFlowShopTwoMachinesUnitChainsTotalTardiness_mem_NP`: the problem
`FMPM2|chains;p_ij=1|ΣT_i` belongs to NP.

The certificate lists the start time and machine of every operation, with the start times
compressed to the ranks of the occupied time slots, so all of them stay below `r n`. It also
lists every pair `(j, t)` with `d_j ≤ t < C_j`, which has `Σ_j T_j` entries, and a table of
indices for iterating over the input. The verifier needs only comparisons and list lookups.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardiness

open MPMOpenShopTwoMachinesUnitChainsLateJobs
  (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance WellFormed)
open MultipurposeFlowShopPrecedenceMakespan (IsPrecedenceSchedule completionTime)
open F3UnitChainsLateJobs (ChainsWellFormed)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed)
open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

section Helpers

/-! ## Polynomial-time tests on decoded values -/

private abbrev Bits := List Bool

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

-- Intermediate results need only decode correctly. This also covers noncanonical inputs.
private def Reads (f : A → B) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → bitDecode (r x) = some (f a)

private def Tests (P : A → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → (r x = true ↔ P a)

private theorem readsId : Reads (fun a : A => a) := by
  refine ⟨id, ?_, fun _ _ h => h⟩
  let step (_ : Unit) (b : Bool) := ((), [b])
  have e : scan step (fun _ => []) () = id := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, step, ih]
  rw [← e]
  exact polyScan _ _ _

private theorem readsConst (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem readsFst {f : A → B × C} (h : Reads f) : Reads fun a => (f a).1 := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun x a hx => (decode_pair_fields (e x a hx)).1⟩

private theorem readsSnd {f : A → B × C} (h : Reads f) : Reads fun a => (f a).2 := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun x a hx => (decode_pair_fields (e x a hx)).2⟩

private theorem readsGet {f : A → List B} {g : A → ℕ} {d : B} (h : Reads f) (k : Reads g) :
    Reads fun a => (f a).getD (g a) d := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, t⟩ := k
  refine ⟨_, polyIte (polyFrameLt hs hr) (polyFrameAt hs hr) (polyConst (bitEncode d)), ?_⟩
  intro x a hx
  have he : Computability.decodeNat (s x) = g a := Option.some.inj (t x a hx)
  simp only [frameLt_decode (e x a hx), decide_eq_true_eq, ← he]
  split
  · rename_i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact frameAt_decode (e x a hx) hi
  · rename_i hi
    simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_gt hi)]

private theorem testsAnd {P Q : A → Prop} (h : Tests P) (k : Tests Q) :
    Tests fun a => P a ∧ Q a := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, t⟩ := k
  exact ⟨_, IsPolyTime.combine Bool.and hr hs, fun x a hx => by
    simp only [Bool.and_eq_true, e x a hx, t x a hx]⟩

private theorem testsNot {P : A → Prop} (h : Tests P) : Tests fun a => ¬ P a := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, polyNotB hr, fun x a hx => by simp [← e x a hx]⟩

private theorem testsImp {P Q : A → Prop} (h : Tests P) (k : Tests Q) :
    Tests fun a => P a → Q a := by
  simpa only [not_and, not_not] using testsNot (testsAnd h (testsNot k))

private theorem testsLt {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests fun a => f a < g a := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, t⟩ := k
  refine ⟨_, polyNatLt hr hs, fun x a hx => ?_⟩
  have er : Computability.decodeNat (r x) = f a := Option.some.inj (e x a hx)
  have es : Computability.decodeNat (s x) = g a := Option.some.inj (t x a hx)
  simp only [decide_eq_true_eq, er, es]

private theorem testsEq {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Tests fun a => f a = g a := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, t⟩ := k
  refine ⟨_, polyNatEq hr hs, fun x a hx => ?_⟩
  have er : Computability.decodeNat (r x) = f a := Option.some.inj (e x a hx)
  have es : Computability.decodeNat (s x) = g a := Option.some.inj (t x a hx)
  simp only [decide_eq_true_eq, er, es]

private theorem testsBound {f : A → ℕ} {g : A → List B} (h : Reads f) (k : Reads g) :
    Tests fun a => f a < (g a).length := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, t⟩ := k
  refine ⟨_, polyFrameLt hr hs, fun x a hx => ?_⟩
  have er : Computability.decodeNat (r x) = f a := Option.some.inj (e x a hx)
  rw [frameLt_decode (t x a hx), er, decide_eq_true_eq]

private theorem testsLength {g : A → List B} {f : A → ℕ} (k : Reads g) (h : Reads f) :
    Tests fun a => (g a).length = f a := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, t⟩ := k
  refine ⟨_, polyFrameCountEq hr hs, fun x a hx => ?_⟩
  have er : Computability.decodeNat (r x) = f a := Option.some.inj (e x a hx)
  rw [frameCountEq_decode (t x a hx), er, decide_eq_true_eq]

private theorem testsAll {f : A → List B} {P : A → B → Prop} (h : Reads f)
    (k : Tests fun z : A × B => P z.1 z.2) :
    Tests fun a => ∀ b ∈ f a, P a b := by
  classical
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, t⟩ := k
  let q : Bits → Bits → Bool := fun x y => s (delimit x ++ y)
  obtain ⟨u, hu, eu⟩ := readsId (A := A)
  refine ⟨_, polyAllF (P := q) ((polyPack polyFirstFrame polyAfterFrame).comp hs) hu hr, ?_⟩
  intro x a hx
  rw [allF_decode (Q := fun b => decide (P a b)) (e x a hx) ?_]
  · simp
  intro y b hy
  have hp : bitDecode (α := A × B) (delimit (u x) ++ y) = some (a, b) := by
    change (match undelimit (delimit (u x) ++ y) with
      | none => none
      | some (l, m) => match bitDecode (α := A) l, bitDecode (α := B) m with
        | some a', some b' => some (a', b')
        | _, _ => none) = _
    rw [undelimit_delimit]
    simp [eu x a hx, hy]
  exact Bool.eq_iff_iff.mpr ((t _ _ hp).trans decide_eq_true_iff.symm)

private theorem testsEx {f : A → List B} {P : A → B → Prop} (h : Reads f)
    (k : Tests fun z : A × B => P z.1 z.2) :
    Tests fun a => ∃ b ∈ f a, P a b := by
  simpa using testsNot (testsAll (P := fun a b => ¬ P a b) h (testsNot k))

private theorem readsCons {f : A → List ℕ} (h : Reads f) :
    Reads fun a => 0 :: f a := by
  obtain ⟨r, hr, e⟩ := h
  refine ⟨_, polyPack (polyConst (bitEncode (0 : ℕ))) hr, fun x a hx => ?_⟩
  have he := e x a hx
  change (undelimitBlocks (r x)).bind (List.mapM bitDecode) = some (f a) at he
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp he
  change (undelimitBlocks (delimit (bitEncode (0 : ℕ)) ++ r x)).bind (List.mapM bitDecode) = _
  rw [blocks_decode_sound hb]
  have hd := undelimitBlocks_flatten_delimit (bitEncode (0 : ℕ) :: bs)
  rw [List.map_cons, List.flatten_cons] at hd
  rw [hd, Option.bind_some, List.mapM_cons, hm, bitDecode_bitEncode]
  rfl

private abbrev Inst := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance
private abbrev Domain := List (ℕ × List ℕ)
private abbrev Table := List (List (ℕ × ℕ))
private abbrev Cert := Domain × Table × List (ℕ × ℕ) × ℕ

-- Each entry witnesses a predecessor by its unary length.
private def indices (d : Domain) (i : Inst) : Prop :=
  (∃ e ∈ d, i.1.length = e.1) ∧
  (∃ e ∈ d, i.2.1.length = e.1) ∧
  (∃ e ∈ d, i.2.2.1.length = e.1) ∧
  ∀ e ∈ d, 0 < e.1 → ∃ b ∈ d, b.2.length = b.1 ∧ (0 :: b.2).length = e.1

private def each {X : Type} (d : Domain) (l : List X) (P : ℕ → Prop) : Prop :=
  ∀ e ∈ d, e.1 < l.length → P e.1

private theorem testsEach {d : A → Domain} {l : A → List B} {P : A → ℕ → Prop}
    (h : Reads d) (k : Reads l) (t : Tests fun z : A × (ℕ × List ℕ) => P z.1 z.2.1) :
    Tests fun a => each (d a) (l a) (P a) :=
  testsAll (P := fun a (e : ℕ × List ℕ) => e.1 < (l a).length → P a e.1) h
    (testsImp (testsBound (readsFst (readsSnd readsId)) (by
      obtain ⟨r, hr, er⟩ := k
      exact ⟨_, polyFirstFrame.comp hr, fun x a hx => er _ _ (decode_pair_fields hx).1⟩)) t)

private theorem testsMem {f : A → ℕ} {l : A → List ℕ} (h : Reads f) (k : Reads l) :
    Tests fun a => f a ∈ l a := by
  have t : Tests fun z : A × ℕ => z.2 = f z.1 := by
    apply testsEq (readsSnd readsId)
    obtain ⟨r, hr, er⟩ := h
    exact ⟨_, polyFirstFrame.comp hr, fun x a hx => er _ _ (decode_pair_fields hx).1⟩
  simpa using testsEx (P := fun a b => b = f a) k t

private def stageCheck (i : Inst) (d : Domain) : Prop :=
  0 < i.1.length ∧
  (∀ m ∈ i.1, 0 < m.length ∧ ∀ k ∈ m, k < 2) ∧
  each d i.1 fun s => each d i.1 fun t =>
    (∀ k ∈ i.1.getD s [], k ∈ i.1.getD t []) →
    (∀ k ∈ i.1.getD t [], k ∈ i.1.getD s []) → s = t

private def arcCheck (i : Inst) (d : Domain) : Prop :=
  (∀ e ∈ i.2.2.1, e.1 < i.2.1.length ∧ e.2 < i.2.1.length) ∧
  each d i.2.2.1 fun s => each d i.2.2.1 fun t =>
    ((i.2.2.1.getD s (0, 0)).1 = (i.2.2.1.getD t (0, 0)).1 → s = t) ∧
    ((i.2.2.1.getD s (0, 0)).2 = (i.2.2.1.getD t (0, 0)).2 → s = t)

private def op (T : Table) (j s : ℕ) := (T.getD j []).getD s (0, 0)

-- A time `t` with `d_j ≤ t ≤ σ j s` must appear as a pair `(j, t)` of the tardiness list.
private def localCheck (i : Inst) (w : Cert) : Prop :=
  w.2.2.1.length = w.2.2.2 ∧ ¬ i.2.2.2 < w.2.2.2 ∧
  each w.1 i.2.1 fun j => each w.1 i.1 fun s =>
    (op w.2.1 j s).2 ∈ i.1.getD s [] ∧ (∃ e ∈ w.1, (op w.2.1 j s).1 = e.1) ∧
    ∀ e ∈ w.1, ¬ e.1 < i.2.1.getD j 0 → ¬ (op w.2.1 j s).1 < e.1 →
      ∃ p ∈ w.2.2.1, p.1 = j ∧ p.2 = e.1

private def stageOrder (i : Inst) (w : Cert) : Prop :=
  each w.1 i.2.1 fun j => ∀ e ∈ w.1, ∀ b ∈ w.1, b.2.length = b.1 →
    (0 :: b.2).length = e.1 → e.1 < i.1.length → (op w.2.1 j b.1).1 < (op w.2.1 j e.1).1

private def conflicts (i : Inst) (w : Cert) : Prop :=
  each w.1 i.2.1 fun j => each w.1 i.1 fun s =>
  each w.1 i.2.1 fun k => each w.1 i.1 fun t =>
    (op w.2.1 j s).1 = (op w.2.1 k t).1 → (op w.2.1 j s).2 = (op w.2.1 k t).2 → j = k ∧ s = t

private def ordered (i : Inst) (w : Cert) : Prop :=
  ∀ e ∈ i.2.2.1, each w.1 i.1 fun s => each w.1 i.1 fun t =>
    (op w.2.1 e.1 s).1 < (op w.2.1 e.2 t).1

private def check (z : Inst × Cert) : Prop :=
  indices z.2.1 z.1 ∧ stageCheck z.1 z.2.1 ∧ arcCheck z.1 z.2.1 ∧
    localCheck z.1 z.2 ∧ stageOrder z.1 z.2 ∧ conflicts z.1 z.2 ∧ ordered z.1 z.2

set_option maxHeartbeats 2000000 in
-- The verifier expands nested loops over two jobs and two stages.
private theorem polyCheck : Tests check := by
  unfold check indices stageCheck arcCheck localCheck stageOrder conflicts ordered op
  repeat' first
    | apply testsAnd
    | apply testsEach
    | apply testsAll
    | apply testsEx
    | apply testsNot
    | apply testsImp
    | apply testsLength
    | apply testsBound
    | apply testsLt
    | apply testsEq
    | apply testsMem
    | apply readsGet
    | apply readsCons
    | apply readsFst
    | apply readsSnd
    | exact readsId
    | apply readsConst

private theorem each_iff {X : Type} {d : Domain} {i : Inst} (hi : indices d i)
    {l : List X} (hl : ∃ e ∈ d, l.length = e.1) (P : ℕ → Prop) :
    each d l P ↔ ∀ j : Fin l.length, P j.val := by
  have down (n : ℕ) (hn : ∃ e ∈ d, n = e.1) (j : ℕ) (hj : j ≤ n) :
      ∃ e ∈ d, j = e.1 := by
    induction n with
    | zero => simpa [show j = 0 by omega] using hn
    | succ n ih =>
      rcases eq_or_lt_of_le hj with rfl | h
      · exact hn
      obtain ⟨e, he, en⟩ := hn
      obtain ⟨b, hb, h₁, h₂⟩ := hi.2.2.2 e he (by omega)
      rw [List.length_cons] at h₂
      exact ih ⟨b, hb, by omega⟩ (by omega)
  constructor
  · intro h j
    obtain ⟨e, he, ej⟩ := down _ hl j j.isLt.le
    rw [ej]
    exact h e he (ej ▸ j.isLt)
  · exact fun h e _ he => h ⟨e.1, he⟩

private theorem getD_fin {X : Type} (l : List X) (j : Fin l.length) (d : X) :
    l.getD j.val d = l.get j := List.getD_eq_getElem _ _ j.isLt

private theorem stage_iff {i : Inst} {d : Domain} (hi : indices d i) :
    stageCheck i d ↔ StagesWellFormed 2 i.1 ∧ ∀ m ∈ i.1, m ≠ [] := by
  simp only [stageCheck, each_iff hi hi.1, getD_fin, StagesWellFormed,
    List.length_pos_iff, List.nodup_iff_injective_get]
  constructor
  · rintro ⟨h, hm, hu⟩
    refine ⟨⟨h, fun m h' => (hm m h').2, ?_⟩, fun m h' => (hm m h').1⟩
    intro s t he
    simp only [List.get_eq_getElem, List.getElem_map] at he
    exact Fin.ext (hu ⟨s.val, by simpa using s.isLt⟩ ⟨t.val, by simpa using t.isLt⟩
      (fun k hk => List.mem_toFinset.mp (he ▸ List.mem_toFinset.mpr hk))
      (fun k hk => List.mem_toFinset.mp (he.symm ▸ List.mem_toFinset.mpr hk)))
  · rintro ⟨⟨h, hb, hu⟩, hn⟩
    refine ⟨h, fun m hm => ⟨hn m hm, hb m hm⟩, fun s t hst hts => ?_⟩
    have he : (i.1.get s).toFinset = (i.1.get t).toFinset := by
      ext k
      simp only [List.mem_toFinset]
      exact ⟨hst k, hts k⟩
    have heq := hu (a₁ := ⟨s.val, by simp⟩) (a₂ := ⟨t.val, by simp⟩)
      (by simpa using he)
    simpa using congrArg Fin.val heq

private theorem unit_disjoint (s t : ℕ) :
    Disjoint (Finset.Ico s (s + 1)) (Finset.Ico t (t + 1)) ↔ s ≠ t := by
  simp [Nat.Ico_succ_singleton]

private theorem arc_iff {i : Inst} {d : Domain} (hi : indices d i)
    (acyclic : ∀ j, ¬ Relation.TransGen (fun j k => (j, k) ∈ i.2.2.1) j j) :
    arcCheck i d ↔ ChainsWellFormed i.2.1.length i.2.2.1 := by
  simp only [arcCheck, each_iff hi hi.2.2.1, getD_fin, ChainsWellFormed,
    List.nodup_iff_injective_get]
  constructor
  · rintro ⟨hb, hu⟩
    refine ⟨fun s t h => Fin.ext ((hu s t).1 (congrArg Prod.fst h)), hb, ?_, ?_, acyclic⟩
    · intro a ha b hb he
      obtain ⟨s, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hb
      exact congrArg _ (Fin.ext ((hu s t).1 he))
    · intro a ha b hb he
      obtain ⟨s, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hb
      exact congrArg _ (Fin.ext ((hu s t).2 he))
  · rintro ⟨hn, hb, hs, ht, -⟩
    exact ⟨hb, fun s t =>
      ⟨fun h => congrArg Fin.val (hn (hs _ (List.get_mem _ _) _ (List.get_mem _ _) h)),
       fun h => congrArg Fin.val (hn (ht _ (List.get_mem _ _) _ (List.get_mem _ _) h))⟩⟩

private theorem down {d : Domain} {i : Inst} (hi : indices d i) (n : ℕ)
    (hn : ∃ e ∈ d, n = e.1) (j : ℕ) (hj : j ≤ n) : ∃ e ∈ d, j = e.1 := by
  induction n with
  | zero => simpa [show j = 0 by omega] using hn
  | succ n ih =>
    rcases eq_or_lt_of_le hj with rfl | h
    · exact hn
    obtain ⟨e, he, en⟩ := hn
    obtain ⟨b, hb, h₁, h₂⟩ := hi.2.2.2 e he (by omega)
    rw [List.length_cons] at h₂
    exact ih ⟨b, hb, by omega⟩ (by omega)

private abbrev J (i : Inst) := Fin i.2.1.length
private abbrev S (i : Inst) := Fin i.1.length

/-- The pairs `(j, t)` with `d_j ≤ t < C_j`; there are `Σ_j T_j` of them. -/
private def tard (i : Inst) (σ : J i → S i → ℕ) : Finset (Σ _ : J i, ℕ) :=
  Finset.univ.sigma fun j => Finset.Ico (i.2.1.get j) (completionTime (fun _ _ => 1) σ j)

private theorem card_tard (i : Inst) (σ : J i → S i → ℕ) :
    (tard i σ).card = ∑ j, (completionTime (fun _ _ => 1) σ j - i.2.1.get j) := by
  simp only [tard, Finset.card_sigma, Nat.card_Ico]

private theorem lt_completion {i : Inst} {σ : J i → S i → ℕ} {j : J i} {t : ℕ} :
    t < completionTime (fun _ _ => 1) σ j ↔ ∃ s, t ≤ σ j s := by
  simp [completionTime, Finset.lt_sup_iff]

private theorem sound {i : Inst} {w : Cert} (hc : check (i, w)) :
    WellFormed i ∧ MPMFlowShopTwoMachinesUnitChainsTotalTardinessFeasible i := by
  obtain ⟨hi, hs, ha, hl, hso, hf, ho⟩ := hc
  obtain ⟨hs, hn⟩ := (stage_iff hi).mp hs
  simp only [ordered, each_iff hi hi.1] at ho
  have ac : ∀ j, ¬ Relation.TransGen (fun j k => (j, k) ∈ i.2.2.1) j j := by
    let s : S i := ⟨0, List.length_pos_iff.mpr hs.1⟩
    let f := fun j => (op w.2.1 j s).1
    have inc {j k : ℕ} (p : Relation.TransGen (fun j k => (j, k) ∈ i.2.2.1) j k) :
        f j < f k := by
      induction p with
      | single h => exact ho _ h s s
      | tail _ h ih => exact ih.trans (ho _ h s s)
    exact fun _ h => lt_irrefl _ (inc h)
  refine ⟨⟨hs, hn, (arc_iff hi ac).mp ha⟩, ?_⟩
  simp only [localCheck, conflicts, stageOrder, each_iff hi hi.1, each_iff hi hi.2.1,
    getD_fin] at hl hf hso
  obtain ⟨hl, hk, hm⟩ := hl
  let σ : J i → S i → ℕ := fun j s => (op w.2.1 j s).1
  let a : J i → S i → Fin 2 := fun j s =>
    ⟨(op w.2.1 j s).2, hs.2.1 _ (List.get_mem _ _) _ (hm j s).1⟩
  refine ⟨σ, a, ⟨⟨fun j s => (hm j s).1, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro j s hs₁
    obtain ⟨e, he, he₁⟩ := down hi _ hi.1 (s.val + 1) hs₁.le
    obtain ⟨b, hb, hb₁, hb₂⟩ := hi.2.2.2 e he (by omega)
    have h := hso j e he b hb hb₁ hb₂ (by omega)
    rw [List.length_cons] at hb₂
    have hbs : b.1 = s.val := by omega
    rw [hbs, ← he₁] at h
    exact h
  · intro j s k t h he
    apply (unit_disjoint _ _).mpr
    intro e
    obtain ⟨h₁, h₂⟩ := hf j s k t e (congrArg Fin.val he)
    exact h (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
  · intro j k h t
    exact Finset.sup_le fun s _ => ho (j.val, k.val) h s t
  · rw [← card_tard]
    have hc : (tard i σ).card ≤ w.2.2.1.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun p => (p.1.val, p.2))
      · intro p hp
        obtain ⟨-, hp⟩ := Finset.mem_sigma.mp hp
        obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hp
        obtain ⟨s, hs'⟩ := lt_completion.mp h₂
        obtain ⟨e, he, he₁⟩ := down hi _ (hm p.1 s).2.1 p.2 hs'
        obtain ⟨q, hq, hq₁, hq₂⟩ := (hm p.1 s).2.2 e he
          (by rw [← he₁]; exact not_lt.mpr h₁) (by rw [← he₁]; exact not_lt.mpr hs')
        have hpq : ((p.1.val, p.2) : ℕ × ℕ) = q := Prod.ext hq₁.symm (he₁.trans hq₂.symm)
        refine List.mem_toFinset.mpr ?_
        change (p.1.val, p.2) ∈ w.2.2.1
        rw [hpq]
        exact hq
      · intro p _ q _ h
        simp only [Prod.mk.injEq] at h
        exact Sigma.ext (Fin.ext h.1) (heq_of_eq h.2)
    exact hc.trans ((List.toFinset_card_le _).trans (hl.le.trans (not_lt.mp hk)))

/-! ## Compressing the time axis -/

private theorem compact {i : Inst}
    (h : MPMFlowShopTwoMachinesUnitChainsTotalTardinessFeasible i) :
    ∃ (σ : J i → S i → ℕ) (a : J i → S i → Fin 2),
      IsPrecedenceSchedule 2 i.1 i.2.2.1 σ a ∧
      (tard i σ).card ≤ i.2.2.2 ∧ ∀ j s, σ j s ≤ i.2.1.length * i.1.length := by
  obtain ⟨σ, a, ⟨⟨hm, hst, hd⟩, hp⟩, hl⟩ := h
  let slots := Finset.univ.image (fun p : J i × S i => σ p.1 p.2)
  let rank := fun t => (slots.filter (· < t)).card
  have mono {j k : J i} {s t : S i} (h : σ j s < σ k t) :
      rank (σ j s) < rank (σ k t) := by
    apply Finset.card_lt_card
    refine ⟨fun _ hu => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.trans h⟩, ?_⟩
    intro he
    have hmem : σ j s ∈ slots := Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨hmem, h⟩))).2
  have inj {j k : J i} {s t : S i} (h : rank (σ j s) = rank (σ k t)) :
      σ j s = σ k t := le_antisymm (not_lt.mp fun e => (mono e).ne h.symm)
        (not_lt.mp fun e => (mono e).ne h)
  have hrank (t : ℕ) : rank t ≤ t := le_trans
    (Finset.card_le_card fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
    (Finset.card_range t).le
  refine ⟨fun j s => rank (σ j s), a, ⟨⟨hm, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact fun j s hs => mono (hst j s hs)
  · exact fun j s k t h he => (unit_disjoint _ _).mpr fun e =>
      (unit_disjoint _ _).mp (hd j s k t h he) (inj e)
  · intro j k h t
    apply Finset.sup_le
    intro s hs
    apply mono
    exact Nat.succ_le_iff.mp ((Finset.le_sup (f := fun u => σ j u + 1) hs).trans (hp j k h t))
  · rw [card_tard]
    refine le_trans (Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right ?_ _) hl
    exact Finset.sup_le fun s _ => (Nat.add_le_add_right (hrank _) 1).trans
      (Finset.le_sup (f := fun u => σ j u + 1) (Finset.mem_univ s))
  · intro j s
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp [J, S]))

private def domain (n : ℕ) : Domain :=
  (List.range (n + 1)).map fun k => (k, List.replicate k 0)

private theorem domain_ok {n : ℕ} {i : Inst} (hs : i.1.length ≤ n)
    (hj : i.2.1.length ≤ n) (ha : i.2.2.1.length ≤ n) : indices (domain n) i := by
  have mem (k : ℕ) (hk : k ≤ n) : (k, List.replicate k 0) ∈ domain n :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  refine ⟨⟨_, mem _ hs, rfl⟩, ⟨_, mem _ hj, rfl⟩, ⟨_, mem _ ha, rfl⟩, ?_⟩
  intro e he hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  have hk' := List.mem_range.mp hk
  simp only at hp
  exact ⟨_, mem (k - 1) (by omega), by simp, by simp [Nat.sub_add_cancel hp]⟩

private def table {i : Inst} (σ : J i → S i → ℕ) (a : J i → S i → Fin 2) : Table :=
  List.ofFn fun j => List.ofFn fun s => (σ j s, (a j s).val)

private theorem op_table {i : Inst} (σ : J i → S i → ℕ) (a : J i → S i → Fin 2)
    (j : J i) (s : S i) : op (table σ a) j.val s.val = (σ j s, (a j s).val) := by
  simp [op, table, List.getD, j.isLt, s.isLt]

private theorem mem_domain {n k : ℕ} (hk : k ≤ n) : (k, List.replicate k 0) ∈ domain n :=
  List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩

private noncomputable def witness (n : ℕ) (i : Inst) (σ : J i → S i → ℕ)
    (a : J i → S i → Fin 2) : Cert :=
  (domain (n * n), table σ a, (tard i σ).toList.map fun p => (p.1.val, p.2), (tard i σ).card)

private theorem complete {n : ℕ} {i : Inst} (hi : indices (domain (n * n)) i)
    (hw : WellFormed i) {σ : J i → S i → ℕ} {a : J i → S i → Fin 2}
    (hs : IsPrecedenceSchedule 2 i.1 i.2.2.1 σ a) (hl : (tard i σ).card ≤ i.2.2.2)
    (hb : ∀ j s, σ j s ≤ n * n) : check (i, witness n i σ a) := by
  obtain ⟨⟨hm, hst, hd⟩, hp⟩ := hs
  refine ⟨hi, (stage_iff hi).mpr ⟨hw.1, hw.2.1⟩,
    (arc_iff hi hw.2.2.2.2.2.2).mpr hw.2.2, ?_, ?_, ?_, ?_⟩
  · simp only [witness, localCheck, each_iff hi hi.2.1, each_iff hi hi.1, op_table,
      getD_fin, List.length_map, Finset.length_toList]
    refine ⟨trivial, not_lt.mpr hl, fun j s => ⟨hm j s, ⟨_, mem_domain (hb j s), rfl⟩, ?_⟩⟩
    intro e _ h₁ h₂
    refine ⟨(j.val, e.1), List.mem_map.mpr ⟨⟨j, e.1⟩, Finset.mem_toList.mpr ?_, rfl⟩, rfl, rfl⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_Ico.mpr ⟨not_lt.mp h₁, lt_completion.mpr ⟨s, not_lt.mp h₂⟩⟩⟩
  · simp only [witness, stageOrder, each_iff hi hi.2.1]
    intro j e _ b _ hb₁ hb₂ hlt
    rw [List.length_cons] at hb₂
    have step (s t : S i) (e : t.val = s.val + 1) : σ j s < σ j t := by
      obtain ⟨t, ht⟩ := t
      simp only at e
      subst e
      exact hst j s ht
    have hbs : b.1 < i.1.length := by omega
    change (op (table σ a) j.val (⟨b.1, hbs⟩ : S i).val).1 <
      (op (table σ a) j.val (⟨e.1, hlt⟩ : S i).val).1
    rw [op_table, op_table]
    exact step _ _ (by simp only; omega)
  · simp only [witness, conflicts, each_iff hi hi.2.1, each_iff hi hi.1, op_table]
    intro j s k t he hm'
    by_contra hne
    exact (unit_disjoint _ _).mp (hd j s k t
      (fun e => hne ⟨congrArg (fun p => p.1.val) e, congrArg (fun p => p.2.val) e⟩)
      (Fin.ext hm')) he
  · simp only [witness, ordered, each_iff hi hi.1]
    intro e he s t
    obtain ⟨h₁, h₂⟩ := hw.2.2.2.1 e he
    let j : J i := ⟨e.1, h₁⟩
    let k : J i := ⟨e.2, h₂⟩
    change (op (table σ a) j.val s.val).1 < (op (table σ a) k.val t.val).1
    rw [op_table, op_table]
    exact (Finset.le_sup (f := fun u => σ j u + 1) (Finset.mem_univ s)).trans (hp j k he t)

/-! ## The certificate is short -/

private theorem len_pair (a : A) (b : B) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem len_list (l : List A) (b : ℕ) (h : ∀ a ∈ l, (bitEncode a).length ≤ b) :
    (bitEncode l).length ≤ l.length * (2 * b + 1) := by
  induction l with
  | nil =>
    change ([] : Bits).length ≤ _
    simp
  | cons a l ih =>
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    have ha := h a List.mem_cons_self
    have hl := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [List.length_append, length_delimit, List.length_cons]
    nlinarith

private theorem len_nat (k : ℕ) : (bitEncode k).length ≤ k := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem len_domain (n : ℕ) :
    (bitEncode (domain n)).length ≤ (n + 1) * (2 * (3 * n + 1) + 1) := by
  have h := len_list (domain n) (3 * n + 1) (by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hk' := List.mem_range.mp hk
    have hr := len_list (List.replicate k (0 : ℕ)) 0 (by
      intro c hc
      rw [List.eq_of_mem_replicate hc, BinaryNatEncoding.length_bitEncode]
      simp)
    have hn := len_nat k
    rw [len_pair]
    simp only [List.length_replicate] at hr
    omega)
  simpa [domain] using h

private theorem len_table {i : Inst} (σ : J i → S i → ℕ) (a : J i → S i → Fin 2) (n b : ℕ)
    (hj : i.2.1.length ≤ n) (hs : i.1.length ≤ n) (hb : ∀ j s, σ j s ≤ b) :
    (bitEncode (table σ a)).length ≤ n * (2 * (n * (2 * (2 * b + 2) + 1)) + 1) := by
  have h := len_list (table σ a) (n * (2 * (2 * b + 2) + 1)) (by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    have h := len_list (List.ofFn fun s => (σ j s, (a j s).val)) (2 * b + 2) (by
      intro e he
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp he
      have h₁ := len_nat (σ j s)
      have h₂ := len_nat (a j s).val
      have h₃ := hb j s
      have h₄ := (a j s).isLt
      rw [len_pair]
      omega)
    rw [List.length_ofFn] at h
    exact h.trans (Nat.mul_le_mul_right _ hs))
  rw [show (table σ a).length = i.2.1.length by simp [table]] at h
  exact h.trans (Nat.mul_le_mul_right _ hj)

private theorem len_tard {i : Inst} (σ : J i → S i → ℕ) (n : ℕ) (hj : i.2.1.length ≤ n)
    (hb : ∀ j s, σ j s ≤ n * n) :
    (tard i σ).card ≤ n * (n * n + 1) ∧
      (bitEncode ((tard i σ).toList.map fun p => (p.1.val, p.2))).length ≤
        n * (n * n + 1) * (2 * (2 * n + 1 + n * n) + 1) := by
  have hC (j : J i) : completionTime (fun _ _ => 1) σ j ≤ n * n + 1 :=
    Finset.sup_le fun s _ => Nat.add_le_add_right (hb j s) 1
  have hc : (tard i σ).card ≤ n * (n * n + 1) := by
    rw [card_tard]
    calc ∑ j, (completionTime (fun _ _ => 1) σ j - i.2.1.get j)
        ≤ ∑ _j : J i, (n * n + 1) := Finset.sum_le_sum fun j _ => (Nat.sub_le _ _).trans (hC j)
      _ = i.2.1.length * (n * n + 1) := by simp
      _ ≤ n * (n * n + 1) := Nat.mul_le_mul_right _ hj
  refine ⟨hc, ?_⟩
  have h := len_list ((tard i σ).toList.map fun p => (p.1.val, p.2)) (2 * n + 1 + n * n) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨-, hp⟩ := Finset.mem_sigma.mp (Finset.mem_toList.mp hp)
    have h₁ := len_nat p.1.val
    have h₂ := len_nat p.2
    have h₃ := p.1.isLt
    have h₄ := (Finset.mem_Ico.mp hp).2
    have h₅ := hC p.1
    rw [len_pair]
    omega)
  rw [List.length_map, Finset.length_toList] at h
  exact h.trans (Nat.mul_le_mul_right _ hc)

private theorem len_witness {i : Inst} (σ : J i → S i → ℕ) (a : J i → S i → Fin 2) (n : ℕ)
    (hj : i.2.1.length ≤ n) (hs : i.1.length ≤ n) (hb : ∀ j s, σ j s ≤ n * n) :
    (bitEncode (witness n i σ a)).length ≤ 1024 * (n + 1) ^ 6 := by
  have hd := len_domain (n * n)
  have ht := len_table σ a n (n * n) hj hs hb
  obtain ⟨hc, hl⟩ := len_tard σ n hj hb
  have hc' := (len_nat (tard i σ).card).trans hc
  simp only [witness, len_pair]
  nlinarith [Nat.zero_le n, Nat.zero_le (n * n), Nat.zero_le (n * n * n),
    Nat.zero_le (n * n * n * n), Nat.zero_le (n * n * n * n * n)]

/-! ## The verifier -/

private theorem decode_pack {x y : Bits} {a : A} {b : B} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (α := A × B) (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (l, m) => match bitDecode (α := A) l, bitDecode (α := B) m with
      | some a', some b' => some (a', b')
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp [hx, hy]

private theorem polyDecodableInst : PolyDecodable Inst :=
  polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat))

private theorem polyDecodableCert : PolyDecodable Cert :=
  polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_list polyDecodable_nat)))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list (polyDecodable_prod
      polyDecodable_nat polyDecodable_nat)))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat))

private theorem polyVerify {r : Bits → Bool} (hr : IsPolyTime r) :
    IsPolyTime fun q : Bits × Bits => (bitDecode (α := Inst) q.1).isSome &&
      (bitDecode (α := Cert) q.2).isSome && r (delimit q.1 ++ q.2) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have h := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and
    (polyDecodableInst _ hX) (polyDecodableCert _ hW)) ((polyPack hX hW).comp hr)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

private theorem lengths {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length := by
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
  refine ⟨decoded_fst_list_length_le (as := i.1) (b := i.2) hx, ?_⟩
  have h := decoded_fst_list_length_le (as := i.2.1) (b := i.2.2) hr
  have k := decoded_middle_list_length_le (a := i.2.1) (bs := i.2.2.1) (c := i.2.2.2) hr
  simp only [List.length_append]
  omega

end Helpers

/-- **MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣT_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mpmFlowShopTwoMachinesUnitChainsTotalTardiness_mem_NP :
    mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP
    := by
  obtain ⟨r, hr, e⟩ := polyCheck
  refine ⟨Polynomial.C 1024 * (Polynomial.X + 1) ^ 6, _, polyVerify hr, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  cases hx : bitDecode (α := Inst) x with
  | none => simp [mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec, hx]
  | some i =>
    simp only [mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec, hx, decide_eq_true_eq,
      Option.isSome_some, Bool.true_and]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨σ, a, hs, hl, hb⟩ := compact hf
      obtain ⟨h₁, h₂, h₃⟩ := lengths hx
      have hb' : ∀ j s, σ j s ≤ x.length * x.length := fun j s =>
        (hb j s).trans (Nat.mul_le_mul h₂ h₁)
      have hd : indices (domain (x.length * x.length)) i :=
        domain_ok (h₁.trans (Nat.le_mul_self _)) (h₂.trans (Nat.le_mul_self _))
          (h₃.trans (Nat.le_mul_self _))
      refine ⟨bitEncode (witness x.length i σ a), len_witness σ a x.length h₂ h₁ hb', ?_⟩
      rw [bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (e _ _ (decode_pack hx (bitDecode_bitEncode _))).mpr (complete hd hw hs hl hb')
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Cert) w with
      | none => simp [hc] at hv
      | some c =>
        rw [hc, Option.isSome_some, Bool.true_and] at hv
        exact sound ((e _ _ (decode_pack hx hc)).mp hv)

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardiness
