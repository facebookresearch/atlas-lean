/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn

/-!
# NP membership of the two-machine unit flow shop with chains and weights

Replace each start by the number of distinct earlier starts. Besides the resulting time and
machine matrices, a certificate gives upper bounds on completion times and the running cost.
Strict increase in completion along every arc witnesses acyclicity, even at weight zero.
A single list of indices supplies all three loops over jobs, stages and arcs. The verifier
checks coverage by successor closure; neither the order nor multiplicity of indices matters.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le size_le_self)
open DecodedInputTests
open Decoded.Reads (getD ltLen add le)
open MultipurposeFlowShopPrecedenceMakespan (IsPrecedenceSchedule completionTime Prec)
open MPMOpenShopTwoMachinesUnitChainsWeightedCompletion
  (MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance WellFormed)

private abbrev Word := List Bool
private abbrev Shop := MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance
private abbrev Grid := List (List ℕ)
private abbrev Ticket := List ℕ × Grid × Grid × List ℕ × List ℕ
private abbrev Input := Shop × Ticket

/-! ### Checking formulas on possibly noncanonical inputs -/

private def Covers (q : List ℕ) (n : ℕ) := ∀ i, i < n → i ∈ q

private def Loop {B : Type} (q : List ℕ) (l : List B) (r : ℕ → Prop) :=
  Covers q l.length ∧ ∀ j : Fin l.length, r j.val

section
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
  {qs : A → List ℕ} {ls : A → List B}

private theorem testSubset {xs ys : A → List ℕ} (x : Reads xs) (y : Reads ys) :
    Checks fun z => (xs z).toFinset ⊆ (ys z).toFinset := by
  simpa [Finset.subset_iff] using
    Checks.all x (p := fun z i => i ∈ ys z) (Checks.mem Reads.self.snd y.lift)

private theorem testLoop (q : Reads qs) (l : Reads ls) {r : A → ℕ → Prop}
    (body : Checks fun z : A × ℕ => r z.1 z.2) : Checks fun z => Loop (qs z) (ls z) (r z) := by
  have j : Reads (Prod.snd : A × ℕ → ℕ) := Reads.self.snd
  have k := add j (Reads.const 1)
  have h := (Checks.imp (ltLen (Reads.const 0) l) (Checks.mem (Reads.const 0) q)).and
    (Checks.all q (p := fun z i => (i + 1 < (ls z).length → i + 1 ∈ qs z) ∧
      (i < (ls z).length → r z i)) ((Checks.imp (ltLen k l.lift) (Checks.mem k q.lift)).and
        (Checks.imp (ltLen j l.lift) body)))
  convert h using 1
  funext z
  apply propext
  symm
  constructor
  · rintro ⟨base, step⟩
    have cov : Covers (qs z) (ls z).length := by
      intro i hi
      induction i with
      | zero => exact base hi
      | succ i ih => exact (step i (ih (by omega))).1 hi
    exact ⟨cov, fun i => (step i (cov i i.isLt)).2 i.isLt⟩
  · rintro ⟨cov, chk⟩
    exact ⟨cov 0, fun i _ => ⟨cov _, fun hi => chk ⟨i, hi⟩⟩⟩

private def Unique {D : Type} (q : List ℕ) (l : List B) (key : B → D) :=
  Covers q l.length ∧ (l.map key).Nodup

private theorem testUnique {D : Type} (q : Reads qs) (l : Reads ls) (d : B) (key : B → D)
    (eq : ∀ {X : Type} [BitstringEncoding X] {f g : X → B}, Reads f → Reads g →
      Checks fun x => key (f x) = key (g x)) : Checks fun z => Unique (qs z) (ls z) key := by
  have i : Reads (Prod.snd : A × ℕ → ℕ) := Reads.self.snd
  have j : Reads (Prod.snd : (A × ℕ) × ℕ → ℕ) := Reads.self.snd
  have r := getD l.lift i d
  have s := getD l.lift.lift j d
  have h := testLoop q l (r := fun z a => Loop (qs z) (ls z) fun b =>
    key ((ls z).getD a d) = key ((ls z).getD b d) → a = b)
    (testLoop q.lift l.lift (r := fun z b =>
      key ((ls z.1).getD z.2 d) = key ((ls z.1).getD b d) → z.2 = b)
      ((eq (Reads.lift r) s).imp (Checks.eq i.lift j)))
  convert h using 1
  funext z
  apply propext
  symm
  generalize ls z = t
  have e : (t.map key).Nodup ↔ ∀ i j : Fin t.length,
      key (t.getD i.val d) = key (t.getD j.val d) → i.val = j.val := by
    rw [List.nodup_iff_injective_get]
    constructor
    · intro hi i j hij
      rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] at hij
      have hij' := hi (a₁ := ⟨i, by simp⟩) (a₂ := ⟨j, by simp⟩) (by simpa using hij)
      exact congrArg (Fin.val (n := (t.map key).length)) hij'
    · intro hi i j hij
      have a : i.val < t.length := by simpa using i.isLt
      have b : j.val < t.length := by simpa using j.isLt
      exact Fin.ext (hi ⟨_, a⟩ ⟨_, b⟩ (by
        simp only [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b]
        simpa using hij))
  unfold Unique Loop
  rw [e]
  exact ⟨fun h => ⟨h.1, fun i => (h.2 i).2⟩, fun h => ⟨h.1, fun i => ⟨h.1, h.2 i⟩⟩⟩

end

/-! ### The local tests -/

private def cell (g : Grid) (j s : ℕ) := (g.getD j []).getD s 0

private def Shape (i : Shop) (c : Ticket) :=
  0 < i.1.length ∧ (∀ m ∈ i.1, 0 < m.length ∧ ∀ k ∈ m, k < 2) ∧
  Unique c.1 i.1 List.toFinset ∧ Unique c.1 i.2.2.1 Prod.fst ∧ Unique c.1 i.2.2.1 Prod.snd

private def Arcs (i : Shop) (c : Ticket) :=
  ∀ e ∈ i.2.2.1, e.1 < i.2.1.length ∧ e.2 < i.2.1.length ∧
    c.2.2.2.1.getD e.1 0 < c.2.2.2.1.getD e.2 0 ∧
    Loop c.1 i.1 fun s => c.2.2.2.1.getD e.1 0 ≤ cell c.2.1 e.2 s

private def Budget (i : Shop) (c : Ticket) :=
  Loop c.1 i.2.1 fun j =>
    c.2.2.2.2.getD j 0 + i.2.1.getD j 0 * c.2.2.2.1.getD j 0 ≤ c.2.2.2.2.getD (j + 1) 0 ∧
    c.2.2.2.2.getD (j + 1) 0 ≤ i.2.2.2

private def Slots (i : Shop) (c : Ticket) :=
  Loop c.1 i.2.1 fun j => Loop c.1 i.1 fun s =>
    cell c.2.2.1 j s ∈ i.1.getD s [] ∧ cell c.2.1 j s < c.2.2.2.1.getD j 0 ∧
    (s + 1 < i.1.length → cell c.2.1 j s < cell c.2.1 j (s + 1)) ∧
    Loop c.1 i.2.1 fun k => Loop c.1 i.1 fun t =>
      cell c.2.2.1 j s = cell c.2.2.1 k t → cell c.2.1 j s = cell c.2.1 k t → j = k ∧ s = t

private def Pass (z : Input) :=
  Shape z.1 z.2 ∧ Arcs z.1 z.2 ∧ Budget z.1 z.2 ∧ Slots z.1 z.2

private theorem readCell {A : Type} [BitstringEncoding A] {g : A → Grid} {j s : A → ℕ}
    (m : Reads g) (a : Reads j) (b : Reads s) : Reads (fun z => cell (g z) (j z) (s z)) :=
  getD (getD m a []) b 0

private theorem testPass : Checks Pass := by
  have i := (Reads.self (α := Input)).fst
  have c := (Reads.self (α := Input)).snd
  have st := i.fst
  have w := i.snd.fst
  have ar := i.snd.snd.fst
  have cap := i.snd.snd.snd
  have q := c.fst
  have time := c.snd.fst
  have mach := c.snd.snd.fst
  have fin := c.snd.snd.snd.fst
  have cost := c.snd.snd.snd.snd
  have j : Reads (Prod.snd : Input × ℕ → ℕ) := Reads.self.snd
  have s : Reads (Prod.snd : (Input × ℕ) × ℕ → ℕ) := Reads.self.snd
  unfold Pass Shape Arcs Budget Slots
  refine Checks.and ?_ (Checks.and ?_ (Checks.and ?_ ?_))
  · refine Checks.and (ltLen (Reads.const 0) st) (Checks.and ?_ (Checks.and ?_ (Checks.and ?_ ?_)))
    · apply Checks.all st
      exact Checks.and (ltLen (Reads.const 0) Reads.self.snd)
        (Checks.all Reads.self.snd (p := fun _ k => k < 2)
          (Checks.lt Reads.self.snd (Reads.const 2)))
    · apply testUnique q st []
      intro X _ f g x y
      simpa only [le_antisymm_iff] using (testSubset x y).and (testSubset y x)
    · apply testUnique q ar (0, 0)
      intro X _ f g x y
      exact Checks.eq x.fst y.fst
    · apply testUnique q ar (0, 0)
      intro X _ f g x y
      exact Checks.eq x.snd y.snd
  · apply Checks.all ar
    have e := (Reads.self (α := Input × ℕ × ℕ)).snd
    have u := getD fin.lift e.fst 0
    have v := getD fin.lift e.snd 0
    refine Checks.and (ltLen e.fst w.lift)
      (Checks.and (ltLen e.snd w.lift) ((Checks.lt u v).and ?_))
    apply testLoop q.lift st.lift
    exact le (Reads.lift u) (readCell time.lift.lift e.snd.lift Reads.self.snd)
  · apply testLoop q w
    have next := getD cost.lift (add j (Reads.const 1)) 0
    have charge : Reads (fun z : Input × ℕ =>
        z.1.1.2.1.getD z.2 0 * z.1.2.2.2.2.1.getD z.2 0) := by
      obtain ⟨_, px, hx⟩ := getD w.lift j 0
      obtain ⟨_, py, hy⟩ := getD fin.lift j 0
      refine ⟨_, polyEncodeMul px py, fun h => ?_⟩
      rw [Option.some.inj (hx _ _ h), Option.some.inj (hy _ _ h)]
      exact bitDecode_bitEncode _
    exact Checks.and (le (add (getD cost.lift j 0) charge) next) (le next cap.lift)
  · apply testLoop q w
    apply testLoop q.lift st.lift
    have g := (time.lift (γ := ℕ)).lift (γ := ℕ)
    have m := (mach.lift (γ := ℕ)).lift (γ := ℕ)
    have t₁ := readCell g j.lift s
    have m₁ := readCell m j.lift s
    have succ := add s (Reads.const 1)
    have μ := (st.lift (γ := ℕ)).lift (γ := ℕ)
    refine (Checks.mem m₁ (getD μ s [])).and
      ((Checks.lt t₁ (getD fin.lift.lift j.lift 0)).and
        ((Checks.imp (ltLen succ μ) (Checks.lt t₁ (readCell g j.lift succ))).and ?_))
    apply testLoop q.lift.lift w.lift.lift
    apply testLoop q.lift.lift.lift μ.lift
    have k : Reads (Prod.snd : ((Input × ℕ) × ℕ) × ℕ → ℕ) := Reads.self.snd
    have t₂ := readCell g.lift.lift k.lift Reads.self.snd
    have m₂ := readCell m.lift.lift k.lift Reads.self.snd
    exact (Checks.eq m₁.lift.lift m₂).imp ((Checks.eq t₁.lift.lift t₂).imp
      ((Checks.eq j.lift.lift.lift k.lift).and (Checks.eq s.lift.lift Reads.self.snd)))

/-! ### Soundness -/

private abbrev Job (i : Shop) := Fin i.2.1.length
private abbrev Stage (i : Shop) := Fin i.1.length
private abbrev finish {n r : ℕ} (σ : Fin n → Fin r → ℕ) := completionTime (fun _ _ => 1) σ

private theorem soundShape {i : Shop} {c : Ticket} (h : Shape i c) (a : Arcs i c) :
    WellFormed i := by
  obtain ⟨pos, sets, distinct, src, dst⟩ := h
  have nd := List.Nodup.of_map Prod.fst src.2
  refine ⟨⟨List.length_pos_iff_ne_nil.mp pos, fun m hm => (sets m hm).2, distinct.2⟩,
    fun m hm => List.length_pos_iff_ne_nil.mp (sets m hm).1, nd,
    fun e he => ⟨(a e he).1, (a e he).2.1⟩, (List.nodup_map_iff_inj_on nd).mp src.2,
    (List.nodup_map_iff_inj_on nd).mp dst.2, ?_⟩
  have strict {x y : ℕ} (p : Relation.TransGen (fun u v => (u, v) ∈ i.2.2.1) x y) :
      c.2.2.2.1.getD x 0 < c.2.2.2.1.getD y 0 := by
    induction p with
    | single he => exact (a _ he).2.2.1
    | tail _ he ih => exact ih.trans (a _ he).2.2.1
  exact fun _ p => (strict p).false

private theorem soundBudget {i : Shop} {c : Ticket} (h : Budget i c) :
    ∑ j : Job i, i.2.1.get j * c.2.2.2.1.getD j.val 0 ≤ i.2.2.2 := by
  let f := fun j => i.2.1.getD j 0 * c.2.2.2.1.getD j 0
  have bound (n : ℕ) (hn : n ≤ i.2.1.length) :
      (∑ j ∈ Finset.range n, f j) ≤ c.2.2.2.2.getD n 0 ∧
      (∑ j ∈ Finset.range n, f j) ≤ i.2.2.2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      obtain ⟨step, cap⟩ := h.2 ⟨n, hn⟩
      have b := (Nat.add_le_add_right (ih (by omega)).1 (f n)).trans step
      exact ⟨b, b.trans cap⟩
  have b := (bound _ le_rfl).2
  rw [Finset.sum_range] at b
  exact le_trans (Finset.sum_le_sum fun j _ => by
    dsimp only [f]
    rw [List.getD_eq_getElem _ _ j.isLt]
    exact le_rfl) b

private theorem sound {i : Shop} {c : Ticket} (h : Pass (i, c)) :
    WellFormed i ∧ MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i := by
  obtain ⟨shape, arcs, budget, slots⟩ := h
  have wf := soundShape shape arcs
  have slot (j : Job i) (s : Stage i) := ((slots.2 j).2 s)
  have allowed (j : Job i) (s : Stage i) : cell c.2.2.1 j s ∈ i.1.get s := by
    have e := (slot j s).1
    rw [List.getD_eq_getElem _ _ s.isLt] at e
    exact e
  let σ := fun (j : Job i) (s : Stage i) => cell c.2.1 j s
  let a := fun (j : Job i) (s : Stage i) =>
    (⟨cell c.2.2.1 j s, wf.1.2.1 _ (i.1.get_mem s) _ (allowed j s)⟩ : Fin 2)
  have endLe (j : Job i) : finish σ j ≤ c.2.2.2.1.getD j.val 0 :=
    Finset.sup_le fun s _ => (slot j s).2.1
  refine ⟨wf, σ, a, ⟨⟨allowed, fun j s hs => (slot j s).2.2.1 hs, ?_⟩, ?_⟩, ?_⟩
  · intro j s k t ne eq
    rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
    intro same
    obtain ⟨e, f⟩ := (((slot j s).2.2.2.2 k).2 t) (congrArg Fin.val eq) same
    exact ne (Prod.ext (Fin.ext e) (Fin.ext f))
  · intro j k e t
    exact (endLe j).trans ((arcs _ e).2.2.2.2 t)
  · exact (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (endLe j)).trans (soundBudget budget)

/-! ### Replacing start times by ranks -/

private theorem compact {i : Shop}
    (h : MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i) :
    ∃ (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin 2),
      IsPrecedenceSchedule 2 i.1 i.2.2.1 σ a ∧ ∑ j, i.2.1.get j * finish σ j ≤ i.2.2.2 ∧
      ∀ j s, σ j s ≤ i.2.1.length * i.1.length := by
  obtain ⟨σ, a, ⟨⟨allowed, flow, free⟩, prec⟩, cost⟩ := h
  let times := Finset.univ.image (fun p : Job i × Stage i => σ p.1 p.2)
  let before := fun n => times.filter (· < n)
  let τ := fun j s => (before (σ j s)).card
  have smaller (j : Job i) (s : Stage i) : τ j s ≤ σ j s := by
    apply le_trans _ (Finset.card_range (σ j s)).le
    exact Finset.card_le_card fun _ hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  have strict {j k : Job i} {s t : Stage i} (e : σ j s < σ k t) : τ j s < τ k t := by
    apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun sub => ?_⟩
    · obtain ⟨hx, lt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx, lt.trans e⟩
    · have mem : σ j s ∈ times := Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
      exact (lt_irrefl _) (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨mem, e⟩))).2
  refine ⟨τ, a, ⟨⟨allowed, fun j s hs => strict (flow j s hs), ?_⟩, ?_⟩, ?_, ?_⟩
  · intro j s k t ne eq
    have hn := free j s k t ne eq
    simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] at hn ⊢
    exact (lt_or_gt_of_ne hn).elim (fun h => (strict h).ne) (fun h => (strict h).ne')
  · intro j k e t
    exact Finset.sup_le fun s _ => strict
      ((Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ s)).trans (prec j k e t))
  · refine (Finset.sum_le_sum ?_).trans cost
    intro j _
    apply Nat.mul_le_mul_left
    exact Finset.sup_le fun s _ => (Nat.add_le_add_right (smaller j s) 1).trans
      (Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s))
  · intro j s
    refine (Finset.card_filter_le times _).trans (Finset.card_image_le.trans ?_)
    simp [Job, Stage]

/-! ### Writing an accepting ticket -/

private def matrix {n r : ℕ} (g : Fin n → Fin r → ℕ) : Grid :=
  List.ofFn fun j => List.ofFn (g j)

private theorem entry {n : ℕ} {B : Type} (f : Fin n → B) (d : B) (j : Fin n) :
    (List.ofFn f).getD j.val d = f j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem cell_matrix {n r : ℕ} (g : Fin n → Fin r → ℕ) (j : Fin n) (s : Fin r) :
    cell (matrix g) j s = g j s := by rw [cell, matrix, entry, entry]

private def charge (i : Shop) (σ : Job i → Stage i → ℕ) (j : ℕ) :=
  i.2.1.getD j 0 * (List.ofFn (finish σ)).getD j 0

private def subtotal (i : Shop) (σ : Job i → Stage i → ℕ) (k : ℕ) :=
  ∑ j ∈ Finset.range k, charge i σ j

private theorem subtotal_le {i : Shop} {σ : Job i → Stage i → ℕ}
    (h : ∑ j, i.2.1.get j * finish σ j ≤ i.2.2.2) {k : ℕ} (hk : k ≤ i.2.1.length) :
    subtotal i σ k ≤ i.2.2.2 := by
  unfold subtotal
  refine (Finset.sum_le_sum_of_subset (Finset.range_mono hk)).trans ?_
  rw [Finset.sum_range]
  refine (Finset.sum_le_sum ?_).trans h
  intro j _
  rw [charge, entry, List.getD_eq_getElem _ _ j.isLt]
  exact le_rfl

private def ticket (i : Shop) (m : ℕ) (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin 2) :
    Ticket :=
  (List.range m, matrix σ, matrix fun j s => (a j s).val, List.ofFn (finish σ),
    List.ofFn fun k : Fin (i.2.1.length + 1) => subtotal i σ k)

private theorem complete {i : Shop} {m : ℕ} {σ : Job i → Stage i → ℕ} {a : Job i → Stage i → Fin 2}
    (wf : WellFormed i) (hs : IsPrecedenceSchedule 2 i.1 i.2.2.1 σ a)
    (hc : ∑ j, i.2.1.get j * finish σ j ≤ i.2.2.2)
    (nw : i.2.1.length ≤ m) (nr : i.1.length ≤ m) (ne : i.2.2.1.length ≤ m) :
    Pass (i, ticket i m σ a) := by
  have cover {n : ℕ} (h : n ≤ m) : Covers (List.range m) n :=
    fun _ hj => List.mem_range.mpr (hj.trans_le h)
  have pos := List.length_pos_iff_ne_nil.mpr wf.1.1
  have doneBy (j : Job i) (s : Stage i) : σ j s < finish σ j :=
    Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
  obtain ⟨⟨allowed, flow, free⟩, prec⟩ := hs
  simp only [Pass, Shape, Arcs, Budget, Slots, ticket]
  refine ⟨⟨pos, fun l hl => ⟨List.length_pos_iff_ne_nil.mpr (wf.2.1 l hl), wf.1.2.1 l hl⟩,
    ⟨cover nr, wf.1.2.2⟩, ⟨cover ne, (List.nodup_map_iff_inj_on wf.2.2.1).mpr wf.2.2.2.2.1⟩,
    ⟨cover ne, (List.nodup_map_iff_inj_on wf.2.2.1).mpr wf.2.2.2.2.2.1⟩⟩, ?_,
    ⟨cover nw, ?_⟩, ⟨cover nw, fun j => ⟨cover nr, fun s => ?_⟩⟩⟩
  · intro e he
    obtain ⟨hj, hk⟩ := wf.2.2.2.1 e he
    let j : Job i := ⟨_, hj⟩
    let k : Job i := ⟨_, hk⟩
    have p := prec j k he
    refine ⟨hj, hk, ?_, cover nr, ?_⟩
    · rw [entry _ _ j, entry _ _ k]
      exact (p ⟨0, pos⟩).trans_lt (doneBy _ _)
    · intro s
      rw [entry _ _ j, cell_matrix _ k s]
      exact p s
  · intro j
    have read (k : ℕ) (hk : k ≤ i.2.1.length) :
        (List.ofFn fun t : Fin (i.2.1.length + 1) => subtotal i σ t).getD k 0 = subtotal i σ k :=
      entry _ _ ⟨k, Nat.lt_succ_of_le hk⟩
    rw [read _ j.isLt.le, read _ j.isLt]
    refine ⟨?_, subtotal_le hc j.isLt⟩
    rw [subtotal, subtotal, Finset.sum_range_succ]
    exact le_rfl
  · simp only [cell_matrix, entry, List.getD_eq_getElem _ _ s.isLt]
    refine ⟨allowed j s, doneBy j s, fun h => ?_, cover nw, fun k => ⟨cover nr, fun t => ?_⟩⟩
    · rw [cell_matrix _ j ⟨_, h⟩]
      exact flow j s h
    · simp only [cell_matrix]
      intro eq same
      by_cases p : (j, s) = (k, t)
      · cases p; exact ⟨rfl, rfl⟩
      have clash := free j s k t p (Fin.ext eq)
      simp [same] at clash

/-! ### Bit lengths -/

private theorem rowLength {n y b : ℕ} (v : Fin n → ℕ) (hn : n ≤ y)
    (h : ∀ j, (v j).size ≤ b) : (bitEncode (List.ofFn v)).length ≤ y * (2 * b + 1) := by
  refine (list_nat_encode_length_le _ b ?_).trans (Nat.mul_le_mul_right _ (by simpa using hn))
  intro t ht
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
  exact h j

private theorem gridLength {n r y b : ℕ} (g : Fin n → Fin r → ℕ) (hn : n ≤ y) (hr : r ≤ y)
    (h : ∀ j s, (g j s).size ≤ b) :
    (bitEncode (matrix g)).length ≤ y * (2 * (y * (2 * b + 1)) + 1) := by
  refine (length_bitEncode_list_le (m := y * (2 * b + 1)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [matrix] using hn))
  intro row hrow
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
  exact rowLength _ hr (h j)

private theorem inputBounds {x : Word} {i : Shop} (e : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ i.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length ∧
    i.2.2.2.size ≤ x.length + 1 := by
  refine ⟨decoded_middle_list_length_le e, decoded_fst_list_length_le e, ?_⟩
  obtain ⟨a, b, rfl, -, h⟩ := decoded_pair_parts e
  obtain ⟨d, f, rfl, -, hf⟩ := decoded_pair_parts h
  obtain ⟨g, k, rfl, hg, hk⟩ := decoded_pair_parts hf
  have arcs : i.2.2.1.length ≤ g.length := decoded_list_length_le hg
  have cap := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
  have eq : decodeNat k = i.2.2.2 := Option.some.inj hk
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, eq,
    BinaryNatEncoding.length_encodeNat] at cap
  simp only [List.length_append, length_delimit]
  omega

private theorem ticketLength {i : Shop} {x : Word} (e : bitDecode x = some i)
    {σ : Job i → Stage i → ℕ} (a : Job i → Stage i → Fin 2)
    (hc : ∑ j, i.2.1.get j * finish σ j ≤ i.2.2.2)
    (ht : ∀ j s, σ j s ≤ i.2.1.length * i.1.length) :
    (bitEncode (ticket i x.length σ a)).length ≤ 50 * (x.length + 1) ^ 4 := by
  obtain ⟨nw, nr, -, cap⟩ := inputBounds e
  let y := x.length + 1
  have hn : i.2.1.length ≤ y := nw.trans (Nat.le_succ _)
  have hr : i.1.length ≤ y := nr.trans (Nat.le_succ _)
  have small : y ≤ y ^ 2 := by unfold y; nlinarith
  have limit : i.2.1.length * i.1.length + 1 ≤ y ^ 2 := by
    unfold y
    nlinarith [Nat.mul_le_mul nw nr]
  have idx := (list_nat_encode_length_le (List.range x.length) (y ^ 2) fun k hk =>
    (size_le_self k).trans (le_trans (List.mem_range.mp hk).le ((Nat.le_succ _).trans small))).trans
      (Nat.mul_le_mul_right _ (show (List.range x.length).length ≤ y by simp [y]))
  have t := gridLength σ hn hr (b := y ^ 2) fun j s =>
    (size_le_self _).trans ((ht j s).trans (by omega))
  have m := gridLength (fun j s => (a j s).val) hn hr (b := y ^ 2) fun j s =>
    (size_le_self _).trans (by have := (a j s).isLt; omega)
  have f := rowLength (finish σ) hn (b := y ^ 2) fun j => (size_le_self _).trans
    (Finset.sup_le fun s _ => (Nat.add_le_add_right (ht j s) 1).trans limit)
  have p := rowLength (fun k : Fin (i.2.1.length + 1) => subtotal i σ k) (Nat.succ_le_succ nw)
    fun k => (Nat.size_le_size (subtotal_le hc (Nat.le_of_lt_succ k.isLt))).trans (cap.trans small)
  change (delimit (bitEncode (List.range x.length)) ++ (delimit (bitEncode (matrix σ)) ++
    (delimit (bitEncode (matrix fun j s => (a j s).val)) ++ (delimit (bitEncode (List.ofFn
      (finish σ))) ++ bitEncode (List.ofFn fun k : Fin (i.2.1.length + 1) =>
        subtotal i σ k))))).length ≤ 50 * y ^ 4
  simp only [List.length_append, length_delimit]
  have poly : 5 * (y * (2 * y ^ 2 + 1)) + 4 * (y * (2 * (y * (2 * y ^ 2 + 1)) + 1)) + 4 ≤
      50 * y ^ 4 := by
    unfold y
    linarith only [Nat.zero_le x.length, Nat.zero_le (x.length ^ 2), Nat.zero_le (x.length ^ 3),
      Nat.zero_le (x.length ^ 4)]
  change _ ≤ y * (2 * y ^ 2 + 1) at p
  omega

/-- **MPM FLOW SHOP FMPM2|chains;p_ij=1|Σw_iC_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mpmFlowShopTwoMachinesUnitChainsWeightedCompletion_mem_NP :
    mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have grid := polyDecodable_list l
  have arcs := polyDecodable_list (polyDecodable_prod n n)
  have shop : PolyDecodable Shop :=
    polyDecodable_prod grid (polyDecodable_prod l (polyDecodable_prod arcs n))
  have cert : PolyDecodable Ticket := polyDecodable_prod l
    (polyDecodable_prod grid (polyDecodable_prod grid (polyDecodable_prod l l)))
  refine mem_NP_of_checks (check := fun i c => Pass (i, c)) (good := fun i => WellFormed i ∧
      MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i)
    shop cert (Polynomial.C 50 * (Polynomial.X + 1) ^ 4) (fun x => ?_)
    testPass (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Shop) x <;>
      simp [mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec, hx]
  · obtain ⟨σ, a, hs, hc, ht⟩ := compact h.2
    obtain ⟨nw, nr, ne, -⟩ := inputBounds hx
    exact ⟨ticket i x.length σ a, complete h.1 hs hc nw nr ne,
      by simpa using ticketLength hx a hc ht⟩

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion
