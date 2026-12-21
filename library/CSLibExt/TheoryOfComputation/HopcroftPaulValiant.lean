/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Extension.Linear

/-!
# The Hopcroft–Paul–Valiant pebbling bound

`Cslib.HopcroftPaulValiantWanted.hopcroft_paul_valiant` bounds black-pebbling space by
`O(N / log N)` for fixed in-degree. The proof uses Michael C. Loui's layered partitions,
as presented in Section 6 of Jakob Nordström's *New Wine into Old Wineskins*.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.HopcroftPaulValiantWanted

/-- A black-pebbling move places one pebble with all predecessors present, or removes one. -/
def IsLegalMove {N : ℕ} (pred : Fin N → Finset (Fin N))
    (before after : Finset (Fin N)) : Prop :=
  (∃ v, v ∉ before ∧ pred v ⊆ before ∧ after = insert v before) ∨
    ∃ v, v ∈ before ∧ after = before.erase v

/-- A finite legal strategy from the empty configuration that reaches the target
and respects the space bound in every configuration. -/
def HasBlackPebblingStrategy {N : ℕ} (pred : Fin N → Finset (Fin N))
    (target : Fin N) (space : ℝ) : Prop :=
  ∃ (steps : ℕ) (config : Fin (steps + 1) → Finset (Fin N)),
    config 0 = ∅ ∧
    (∀ i : Fin steps, IsLegalMove pred (config i.castSucc) (config i.succ)) ∧
    (∃ i, target ∈ config i) ∧
    ∀ i, ((config i).card : ℝ) ≤ space

variable {N : ℕ} {pred : Fin N → Finset (Fin N)}

private def Fits (S : Finset (Fin N)) (s : ℕ) (A : Finset (Fin N)) : Prop :=
  A ⊆ S ∧ A.card ≤ s

private def BoundedMove (pred : Fin N → Finset (Fin N)) (S : Finset (Fin N)) (s : ℕ)
    (A B : Finset (Fin N)) : Prop :=
  IsLegalMove (fun v ↦ pred v ∩ S) A B ∧ Fits S s B

private def Run (pred : Fin N → Finset (Fin N)) (S : Finset (Fin N)) (s : ℕ)
    (A B : Finset (Fin N)) : Prop :=
  Fits S s A ∧ Relation.ReflTransGen (BoundedMove pred S s) A B

variable {S T A B D : Finset (Fin N)} {s t : ℕ}

private theorem Run.finish (h : Run pred S s A B) : Fits S s B := by
  rcases h with ⟨hA, h⟩
  cases h with
  | refl => exact hA
  | tail _ hm => exact hm.2

private theorem Run.refl (hA : Fits S s A) : Run pred S s A A :=
  ⟨hA, .refl⟩

private theorem Run.trans (h₁ : Run pred S s A B) (h₂ : Run pred S s B D) :
    Run pred S s A D :=
  ⟨h₁.1, h₁.2.trans h₂.2⟩

private theorem Run.step (hA : Fits S s A) (hB : Fits S s B)
    (h : IsLegalMove (fun v ↦ pred v ∩ S) A B) : Run pred S s A B :=
  ⟨hA, Relation.ReflTransGen.single ⟨h, hB⟩⟩

private theorem Run.place {v : Fin N} (hA : Fits S s A) (hB : Fits S s (insert v A))
    (hv : v ∉ A) (hp : pred v ∩ S ⊆ A) : Run pred S s A (insert v A) :=
  Run.step hA hB (Or.inl ⟨v, hv, hp, rfl⟩)

private theorem Run.erase {v : Fin N} (hA : Fits S s A) (hv : v ∈ A) :
    Run pred S s A (A.erase v) :=
  Run.step hA ⟨(Finset.erase_subset _ _).trans hA.1,
    (Finset.card_le_card (Finset.erase_subset _ _)).trans hA.2⟩ (Or.inr ⟨v, hv, rfl⟩)

private theorem Run.mono (h : Run pred S s A B) (hst : s ≤ t) : Run pred S t A B := by
  have hstep : BoundedMove pred S s ≤ BoundedMove pred S t := by
    intro X Y hm
    exact ⟨hm.1, hm.2.1, hm.2.2.trans hst⟩
  exact ⟨⟨h.1.1, h.1.2.trans hst⟩, Relation.ReflTransGen.mono hstep A B h.2⟩

private theorem Run.remove (hA : Fits S s A) (hBA : B ⊆ A) : Run pred S s A B := by
  induction A using Finset.strongInductionOn
  rename_i A ih
  by_cases heq : A = B
  · subst B
    exact Run.refl hA
  · have hss : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hBA, Ne.symm heq⟩
    obtain ⟨v, hvA, hvB⟩ := Finset.exists_of_ssubset hss
    have he := Run.erase (pred := pred) hA hvA
    exact he.trans (ih _ (Finset.erase_ssubset hvA) he.finish fun u hu ↦
      Finset.mem_erase.mpr ⟨fun e ↦ hvB (e ▸ hu), hBA hu⟩)

-- Adding a fixed set of pebbles may turn some moves into identities.
private theorem Run.withPins (h : Run pred S s A B) (hST : S ⊆ T) (hDT : D ⊆ T)
    (hpred : ∀ v ∈ S, pred v ∩ T ⊆ (pred v ∩ S) ∪ D) :
    Run pred T (s + D.card) (A ∪ D) (B ∪ D) := by
  have fit : ∀ {C : Finset (Fin N)}, Fits S s C → Fits T (s + D.card) (C ∪ D) :=
    fun hC ↦ ⟨Finset.union_subset (hC.1.trans hST) hDT,
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right hC.2 _)⟩
  obtain ⟨hA, h⟩ := h
  refine ⟨fit hA, ?_⟩
  induction h with
  | refl => exact .refl
  | @tail X Y hXY hm ih =>
    rcases hm with ⟨hm, hY⟩
    rcases hm with ⟨v, hvX, hp, rfl⟩ | ⟨v, hvX, rfl⟩
    · by_cases hvD : v ∈ D
      · have heq : insert v X ∪ D = X ∪ D := by
          rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right _ hvD)]
        rwa [heq]
      · refine ih.tail ⟨Or.inl ⟨v, ?_, ?_, Finset.insert_union _ _ _⟩, fit hY⟩
        · simp [hvX, hvD]
        · have hvS := hY.1 (Finset.mem_insert_self v X)
          exact (hpred v hvS).trans (Finset.union_subset_union hp (Finset.Subset.refl _))
    · by_cases hvD : v ∈ D
      · have heq : X.erase v ∪ D = X ∪ D := by
          ext u
          by_cases e : u = v
          · subst u
            simp [hvD]
          · simp [e]
        rwa [heq]
      · refine ih.tail ⟨Or.inr ⟨v, Finset.mem_union_left _ hvX, ?_⟩, fit hY⟩
        ext u
        by_cases e : u = v
        · subst u
          simp [hvD]
        · simp [e]

private theorem Run.widen (h : Run pred S s A B) (hST : S ⊆ T)
    (hpred : ∀ v ∈ S, pred v ∩ T ⊆ S) : Run pred T s A B := by
  simpa using h.withPins (D := ∅) hST (Finset.empty_subset _) (by
    intro v hv u hu
    simpa using Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, hpred v hv hu⟩)

private theorem gather {P : Finset (Fin N)} (hA : A ⊆ S)
    (h : ∀ v ∈ P, Run pred S s ∅ {v}) :
    Run pred S (s + A.card + P.card) A (A ∪ P) := by
  induction P using Finset.induction_on with
  | empty =>
    simpa using (Run.refl (pred := pred) (s := s + A.card) (A := A) ⟨hA, by omega⟩)
  | @insert v P hv ih =>
    have hprev := ih fun u hu ↦ h u (Finset.mem_insert_of_mem hu)
    have hnext := (h v (Finset.mem_insert_self v P)).withPins (D := A ∪ P)
      (Finset.Subset.refl S) hprev.finish.1 (fun _ _ ↦ Finset.subset_union_left)
    simp only [Finset.empty_union, Finset.singleton_union] at hnext
    rw [Finset.union_insert, Finset.card_insert_of_notMem hv]
    exact (hprev.mono (by omega)).trans
      (hnext.mono (by have := Finset.card_union_le A P; omega))

-- A run on the later part calls the earlier strategy only for immediate predecessors.
private theorem Run.joinParts {L U : Finset (Fin N)} {a b d : ℕ}
    (hlower : ∀ v ∈ L, Run pred L a ∅ {v}) (hupper : Run pred U b A B)
    (hclosed : ∀ v ∈ L, pred v ∩ (L ∪ U) ⊆ L)
    (hd : ∀ v, (pred v).card ≤ d) : Run pred (L ∪ U) (a + b + d) A B := by
  obtain ⟨hA, h⟩ := hupper
  induction h with
  | refl => exact Run.refl ⟨hA.1.trans Finset.subset_union_right, by have := hA.2; omega⟩
  | @tail X Y h hm ih =>
    obtain ⟨hm, hY⟩ := hm
    rcases hm with ⟨v, hv, hp, rfl⟩ | ⟨v, hv, rfl⟩
    · let P := pred v ∩ L
      have hP : P.card ≤ d := (Finset.card_le_card Finset.inter_subset_left).trans (hd v)
      have hX := (show Run pred U b A X from ⟨hA, h⟩).finish.2
      have hvU := hY.1 (Finset.mem_insert_self v X)
      have hvP : v ∉ P := fun h ↦ hv (hp (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1, hvU⟩))
      have hGather := gather (P := P) ih.finish.1 (fun u hu ↦
        (hlower u (Finset.mem_inter.mp hu).2).widen Finset.subset_union_left hclosed)
      have hReady := hGather.mono (show a + X.card + P.card ≤ a + b + d by omega)
      have hPlace : Run pred (L ∪ U) (a + b + d) (X ∪ P) (insert v (X ∪ P)) := by
        apply Run.place hReady.finish
        · refine ⟨Finset.insert_subset_iff.mpr
            ⟨Finset.mem_union_right _ hvU, hReady.finish.1⟩, ?_⟩
          rw [← Finset.insert_union]
          exact (Finset.card_union_le _ _).trans (by have := hY.2; omega)
        · simp [hv, hvP]
        · intro u hu
          obtain ⟨huPred, hu⟩ := Finset.mem_inter.mp hu
          rcases Finset.mem_union.mp hu with huL | huU
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨huPred, huL⟩)
          · exact Finset.mem_union_left _ (hp (Finset.mem_inter.mpr ⟨huPred, huU⟩))
      exact ih.trans (hReady.trans (hPlace.trans (Run.remove hPlace.finish
        (Finset.insert_subset_insert v Finset.subset_union_left))))
    · exact ih.trans (Run.erase ih.finish hv)

private theorem Run.toStrategy {target : Fin N} {space : ℝ}
    (h : Run pred Finset.univ s ∅ {target}) (hs : (s : ℝ) ≤ space) :
    HasBlackPebblingStrategy pred target space := by
  have sequence (C : Finset (Fin N)) (hr : Run pred Finset.univ s ∅ C) :
      ∃ (steps : ℕ) (config : Fin (steps + 1) → Finset (Fin N)),
        config 0 = ∅ ∧ config (Fin.last steps) = C ∧
        (∀ i : Fin steps, IsLegalMove pred (config i.castSucc) (config i.succ)) ∧
        ∀ i, (config i).card ≤ s := by
    obtain ⟨_, hr⟩ := hr
    induction hr with
    | refl =>
      exact ⟨0, fun _ ↦ ∅, rfl, rfl, Fin.elim0, fun _ ↦ by simp⟩
    | @tail X Y _ hm ih =>
      obtain ⟨steps, config, h0, hend, hmove, hsize⟩ := ih
      refine ⟨steps + 1, Fin.snoc config Y, by simpa using h0, Fin.snoc_last _ _, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hend,
            Finset.inter_univ] using hm.1
        · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hmove j
      · intro i
        exact Fin.lastCases (by simpa using hm.2.2) (fun j ↦ by simpa using hsize j) i
  obtain ⟨steps, config, h0, hend, hmove, hsize⟩ := sequence _ h
  refine ⟨steps, config, h0, hmove, ⟨Fin.last steps, ?_⟩, fun i ↦ ?_⟩
  · simp [hend]
  · exact le_trans (by exact_mod_cast hsize i) hs

private theorem exists_topological_order {V : Type} [Fintype V] {r : V → V → Prop} {n : ℕ}
    (hn : Fintype.card V = n) (acyclic : ∀ v, ¬ Relation.TransGen r v v) :
    ∃ rank : V ≃ Fin n, ∀ v u, r u v → rank u < rank v := by
  let : PartialOrder V :=
    { le := Relation.ReflTransGen r
      le_refl := fun _ ↦ .refl
      le_trans := fun _ _ _ ↦ Relation.ReflTransGen.trans
      le_antisymm := by
        intro u v huv hvu
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp huv with e | h
        · exact e.symm
        · exact (acyclic v (Relation.TransGen.trans_right hvu h)).elim }
  let asExtension : V ≃ LinearExtension V := Equiv.refl V
  let : Fintype (LinearExtension V) := Fintype.ofEquiv V asExtension
  let order := Fintype.orderIsoFinOfCardEq (LinearExtension V)
    ((Fintype.card_congr asExtension).symm.trans hn)
  refine ⟨asExtension.trans order.symm.toEquiv, ?_⟩
  intro v u hu
  change order.symm (toLinearExtension u) < order.symm (toLinearExtension v)
  apply order.symm.strictMono
  apply lt_of_le_of_ne (toLinearExtension.monotone (Relation.ReflTransGen.single hu))
  intro e
  have huv : u = v := congrArg asExtension.symm e
  subst u
  exact acyclic v (Relation.TransGen.single hu)

private def edges (pred : Fin N → Finset (Fin N)) (S : Finset (Fin N)) :
    Finset (Fin N × Fin N) :=
  S.biUnion fun v ↦ (pred v ∩ S).image fun u ↦ (u, v)

private theorem mem_edges {e : Fin N × Fin N} :
    e ∈ edges pred S ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ∈ pred e.2 := by
  obtain ⟨u, v⟩ := e
  simp [edges, and_comm, and_left_comm, and_assoc]

private theorem card_edges_le {d : ℕ} (hd : ∀ v, (pred v).card ≤ d) :
    (edges pred S).card ≤ S.card * d := by
  classical
  calc
    _ ≤ ∑ v ∈ S, ((pred v ∩ S).image fun u ↦ (u, v)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, d := Finset.sum_le_sum (fun v _ ↦ Finset.card_image_le.trans
      ((Finset.card_le_card Finset.inter_subset_left).trans (hd v)))
    _ = _ := by simp [Nat.mul_comm]

variable {rank : Fin N ≃ Fin N}

private def lower (rank : Fin N ≃ Fin N) (S : Finset (Fin N)) (i : ℕ) : Finset (Fin N) :=
  S.filter fun v ↦ (rank v).val < i

private def upper (rank : Fin N ≃ Fin N) (S : Finset (Fin N)) (i : ℕ) : Finset (Fin N) :=
  S.filter fun v ↦ i ≤ (rank v).val

private theorem lower_union_upper (S : Finset (Fin N)) (i : ℕ) :
    lower rank S i ∪ upper rank S i = S := by
  ext v
  by_cases hi : (rank v).val < i
  · simp [lower, upper, hi]
  · simp [lower, upper, Nat.le_of_not_gt hi]

private theorem lower_closed (hord : ∀ v u, u ∈ pred v → rank u < rank v) (i : ℕ)
    (v : Fin N) (hv : v ∈ lower rank S i) : pred v ∩ S ⊆ lower rank S i := by
  intro u hu
  obtain ⟨hp, huS⟩ := Finset.mem_inter.mp hu
  have hlt : (rank u).val < (rank v).val := hord v u hp
  exact Finset.mem_filter.mpr ⟨huS, hlt.trans (Finset.mem_filter.mp hv).2⟩

private def crossing (pred : Fin N → Finset (Fin N)) (rank : Fin N ≃ Fin N)
    (S : Finset (Fin N)) (i : ℕ) : Finset (Fin N × Fin N) :=
  (edges pred S).filter fun e ↦ (rank e.1).val < i ∧ i ≤ (rank e.2).val

private theorem split_edges_le (S : Finset (Fin N)) (i : ℕ) :
    (edges pred (lower rank S i)).card + (edges pred (upper rank S i)).card +
      (crossing pred rank S i).card ≤ (edges pred S).card := by
  have disj : Disjoint (edges pred (lower rank S i)) (edges pred (upper rank S i)) := by
    refine Finset.disjoint_left.mpr fun e eL eU ↦ ?_
    have hl := (Finset.mem_filter.mp (mem_edges.mp eL).1).2
    have hu := (Finset.mem_filter.mp (mem_edges.mp eU).1).2
    omega
  have disjCross :
      Disjoint (edges pred (lower rank S i) ∪ edges pred (upper rank S i))
        (crossing pred rank S i) := by
    refine Finset.disjoint_left.mpr fun e he hc ↦ ?_
    obtain ⟨_, hl, hu⟩ := Finset.mem_filter.mp hc
    rcases Finset.mem_union.mp he with he | he
    · have := (Finset.mem_filter.mp (mem_edges.mp he).2.1).2
      omega
    · have := (Finset.mem_filter.mp (mem_edges.mp he).1).2
      omega
  rw [← Finset.card_union_of_disjoint disj, ← Finset.card_union_of_disjoint disjCross]
  apply Finset.card_le_card
  have inside {Q : Finset (Fin N)} (hQ : Q ⊆ S) : edges pred Q ⊆ edges pred S := by
    intro e he
    obtain ⟨hu, hv, hp⟩ := mem_edges.mp he
    exact mem_edges.mpr ⟨hQ hu, hQ hv, hp⟩
  exact Finset.union_subset
    (Finset.union_subset (inside (Finset.filter_subset _ _)) (inside (Finset.filter_subset _ _)))
    (Finset.filter_subset _ _)

private theorem exists_best_cut (pred : Fin N → Finset (Fin N)) (rank : Fin N ≃ Fin N)
    (S : Finset (Fin N)) :
    ∃ i : ℕ, ∀ j : ℕ, (crossing pred rank S j).card ≤ (crossing pred rank S i).card := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.range (N + 1))
    (fun j ↦ (crossing pred rank S j).card) ⟨0, by simp⟩
  refine ⟨i, fun j ↦ ?_⟩
  by_cases hj : j ≤ N
  · exact hi j (Finset.mem_range.mpr (by omega))
  · suffices crossing pred rank S j = ∅ by simp [this]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have := (Finset.mem_filter.mp he).2.2
    have := (rank e.2).isLt
    omega

private noncomputable def bestCut (pred : Fin N → Finset (Fin N)) (rank : Fin N ≃ Fin N)
    (S : Finset (Fin N)) : ℕ :=
  (exists_best_cut pred rank S).choose

private theorem crossing_le_best (S : Finset (Fin N)) (j : ℕ) :
    (crossing pred rank S j).card ≤ (crossing pred rank S (bestCut pred rank S)).card :=
  (exists_best_cut pred rank S).choose_spec j

private def frontier (pred : Fin N → Finset (Fin N)) (rank : Fin N ≃ Fin N)
    (S : Finset (Fin N)) (i : ℕ) : Finset (Fin N) :=
  (crossing pred rank S i).image Prod.fst

private theorem mem_frontier {u : Fin N} {i : ℕ} :
    u ∈ frontier pred rank S i ↔
      u ∈ S ∧ (rank u).val < i ∧ ∃ v ∈ S, u ∈ pred v ∧ i ≤ (rank v).val := by
  constructor
  · intro hu
    obtain ⟨⟨u', v⟩, he, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hedge, hlt, hge⟩ := Finset.mem_filter.mp he
    obtain ⟨hu', hv, hp⟩ := mem_edges.mp hedge
    exact ⟨hu', hlt, v, hv, hp, hge⟩
  · rintro ⟨hu, hlt, v, hv, hp, hge⟩
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr
      ⟨mem_edges.mpr ⟨hu, hv, hp⟩, hlt, hge⟩, rfl⟩

-- Within one layer, a pebble is kept exactly while an unvisited vertex needs it.
private theorem pebble_of_cut_bound (hord : ∀ v u, u ∈ pred v → rank u < rank v)
    (hcut : ∀ i, (crossing pred rank S i).card ≤ s) (v : Fin N) (hv : v ∈ S) :
    Run pred S (s + 1) ∅ {v} := by
  have fitsFrontier (i : ℕ) : Fits S (s + 1) (frontier pred rank S i) :=
    ⟨fun _ hu ↦ (mem_frontier.mp hu).1,
      Finset.card_image_le.trans ((hcut i).trans (Nat.le_succ s))⟩
  have place (w : Fin N) (hw : w ∈ S) :
      Run pred S (s + 1) (frontier pred rank S (rank w).val)
        (insert w (frontier pred rank S (rank w).val)) := by
    apply Run.place (fitsFrontier _)
    · exact ⟨Finset.insert_subset_iff.mpr ⟨hw, (fitsFrontier _).1⟩,
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          (Finset.card_image_le.trans (hcut _)))⟩
    · exact fun h ↦ (Nat.lt_irrefl _) (mem_frontier.mp h).2.1
    · intro u hu
      obtain ⟨hp, huS⟩ := Finset.mem_inter.mp hu
      exact mem_frontier.mpr ⟨huS, hord w u hp, w, hw, hp, le_rfl⟩
  have sweep (i : ℕ) : Run pred S (s + 1) ∅ (frontier pred rank S i) := by
    induction i with
    | zero =>
      have h0 : frontier pred rank S 0 = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun _ hu ↦
          Nat.not_lt_zero _ (mem_frontier.mp hu).2.1
      rw [h0]
      exact Run.refl ⟨Finset.empty_subset _, by simp⟩
    | succ i ih =>
      by_cases hex : ∃ w ∈ S, (rank w).val = i
      · obtain ⟨w, hw, hwi⟩ := hex
        have hp := place w hw
        rw [hwi] at hp
        apply ih.trans (hp.trans (Run.remove hp.finish ?_))
        intro u hu
        obtain ⟨huS, hui, z, hz, hpred, hzr⟩ := mem_frontier.mp hu
        by_cases hlt : (rank u).val < i
        · exact Finset.mem_insert_of_mem (mem_frontier.mpr ⟨huS, hlt, z, hz, hpred, by omega⟩)
        · exact Finset.mem_insert.mpr (Or.inl (rank.injective (Fin.ext (by omega))))
      · apply ih.trans (Run.remove (fitsFrontier i) ?_)
        intro u hu
        obtain ⟨huS, hui, z, hz, hp, hzr⟩ := mem_frontier.mp hu
        have hne : (rank u).val ≠ i := fun e ↦ hex ⟨u, huS, e⟩
        exact mem_frontier.mpr ⟨huS, by omega, z, hz, hp, by omega⟩
  have hp := place v hv
  exact (sweep _).trans (hp.trans (Run.remove hp.finish
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))

-- Split every part at its best cut. At each depth, add the overlaps of the current parts.
private noncomputable def overlapAtDepth (pred : Fin N → Finset (Fin N)) (rank : Fin N ≃ Fin N) :
    ℕ → Finset (Fin N) → ℕ
  | 0, S => (crossing pred rank S (bestCut pred rank S)).card
  | k + 1, S =>
    overlapAtDepth pred rank k (lower rank S (bestCut pred rank S)) +
      overlapAtDepth pred rank k (upper rank S (bestCut pred rank S))

private theorem sum_overlapAtDepth_le (S : Finset (Fin N)) (k : ℕ) :
    (∑ i ∈ Finset.range k, overlapAtDepth pred rank i S) ≤ (edges pred S).card := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [overlapAtDepth, Finset.sum_add_distrib]
    exact (Nat.add_le_add_right (Nat.add_le_add (ih _) (ih _)) _).trans
      (split_edges_le S (bestCut pred rank S))

private def layerOverhead (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * layerOverhead d k + d

private theorem layerOverhead_add (d k : ℕ) :
    layerOverhead d k + d = (d + 1) * 2 ^ k := by
  induction k with
  | zero => simp [layerOverhead, Nat.add_comm]
  | succ k ih =>
    simp only [layerOverhead, pow_succ, ← Nat.mul_assoc, ← ih]
    omega

private theorem pebble_at_depth {d : ℕ} (hord : ∀ v u, u ∈ pred v → rank u < rank v)
    (hd : ∀ v, (pred v).card ≤ d) (k : ℕ) {S : Finset (Fin N)} (v : Fin N) (hv : v ∈ S) :
    Run pred S (overlapAtDepth pred rank k S + layerOverhead d k) ∅ {v} := by
  induction k generalizing S v with
  | zero => exact pebble_of_cut_bound hord (crossing_le_best S) v hv
  | succ k ih =>
    let j := bestCut pred rank S
    let L := lower rank S j
    let U := upper rank S j
    have hs : L ∪ U = S := lower_union_upper S j
    have hclosed : ∀ w ∈ L, pred w ∩ (L ∪ U) ⊆ L := by
      rw [hs]
      exact lower_closed hord j
    have hcost : (overlapAtDepth pred rank k L + layerOverhead d k) +
        (overlapAtDepth pred rank k U + layerOverhead d k) + d =
        overlapAtDepth pred rank (k + 1) S + layerOverhead d (k + 1) := by
      change _ = overlapAtDepth pred rank k L + overlapAtDepth pred rank k U +
        (2 * layerOverhead d k + d)
      omega
    rw [← hs] at hv
    rcases Finset.mem_union.mp hv with hvL | hvU
    · have run := ((ih v hvL).widen Finset.subset_union_left hclosed).mono
        ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hcost.le))
      rwa [hs] at run
    · have run := Run.joinParts (fun w hw ↦ ih w hw) (ih v hvU) hclosed hd
      rwa [hcost, hs] at run

private theorem log_le_twice_depth (hN : 2 ≤ N) :
    Real.log (N : ℝ) ≤ 2 * ((Nat.log 2 N / 2 + 1 : ℕ) : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : N ≤ 2 ^ (Nat.log 2 N + 1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hl : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hd : Nat.log 2 N + 1 ≤ 2 * (Nat.log 2 N / 2 + 1) := by omega
  calc
    Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 N + 1)) :=
      Real.log_le_log hn (by exact_mod_cast hp)
    _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact_mod_cast hd

private theorem pow_mul_depth_le (hN : 2 ≤ N) {i : ℕ} (hi : i < Nat.log 2 N / 2 + 1) :
    2 ^ i * (Nat.log 2 N / 2 + 1) ≤ N := by
  have succ_le_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  let m := Nat.log 2 N / 2
  have him : i ≤ m := Nat.le_of_lt_succ hi
  calc
    2 ^ i * (m + 1) ≤ 2 ^ m * 2 ^ m :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) him) (succ_le_pow m)
    _ = 2 ^ (m + m) := (pow_add _ _ _).symm
    _ ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega)
    _ ≤ N := Nat.pow_log_le_self _ (by omega)

/-- The Hopcroft–Paul–Valiant black-pebbling bound: for every fixed in-degree bound `d`,
every sufficiently large finite DAG on `N` vertices admits a strategy reaching any prescribed
vertex with at most `C * N / log N` simultaneous pebbles. The constant and size threshold
depend only on `d`. Vertices are `Fin N`, and `u ∈ pred v` is the directed edge from `u` to
`v`. The threshold is at least two to avoid the exceptional values of the logarithm.

Source: John E. Hopcroft, Wolfgang J. Paul, and Leslie G. Valiant,
"On Time Versus Space", Journal of the ACM 24(2) (1977), pp. 332–337. -/
public theorem hopcroft_paul_valiant (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ (N : ℕ) (hN : N₀ ≤ N) (pred : Fin N → Finset (Fin N))
        (acyclic : ∀ v, ¬ Relation.TransGen (fun u v => u ∈ pred v) v v)
        (indegree : ∀ v, (pred v).card ≤ d) (target : Fin N),
        HasBlackPebblingStrategy pred target (C * (N : ℝ) / Real.log (N : ℝ)) := by
  refine ⟨2 * (d : ℝ) + 2 * ((d : ℝ) + 1), by positivity, 2, le_rfl, ?_⟩
  intro N hN pred acyclic indegree target
  obtain ⟨rank, hord⟩ := exists_topological_order (Fintype.card_fin N) acyclic
  let k := Nat.log 2 N / 2 + 1
  let f := fun i ↦ overlapAtDepth pred rank i Finset.univ
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range k) f
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hsum : k * f i ≤ N * d := calc
    _ = ∑ _j ∈ Finset.range k, f i := by simp
    _ ≤ ∑ j ∈ Finset.range k, f j := Finset.sum_le_sum hmin
    _ ≤ (edges pred Finset.univ).card := sum_overlapAtDepth_le _ _
    _ ≤ N * d := by simpa using card_edges_le (S := Finset.univ) indegree
  have hlog := log_le_twice_depth hN
  have hpos : 0 < Real.log (N : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < N by omega))
  have hf : (f i : ℝ) * Real.log (N : ℝ) ≤ 2 * N * d := calc
    _ ≤ (f i : ℝ) * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ = 2 * ((k : ℝ) * f i) := by ring
    _ ≤ 2 * ((N : ℝ) * d) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (by norm_num)
    _ = _ := by ring
  have hpow : (2 : ℝ) ^ i * Real.log (N : ℝ) ≤ 2 * N := calc
    _ ≤ (2 : ℝ) ^ i * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 2 * ((2 : ℝ) ^ i * k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by exact_mod_cast pow_mul_depth_le hN (Finset.mem_range.mp hi)) (by norm_num)
  have overhead : layerOverhead d i ≤ (d + 1) * 2 ^ i := by
    rw [← layerOverhead_add]
    exact Nat.le_add_right _ _
  apply ((pebble_at_depth hord indegree i target (Finset.mem_univ _)).mono
    (Nat.add_le_add_left overhead (f i))).toStrategy
  apply (le_div_iff₀ hpos).2
  push_cast
  calc
    _ = (f i : ℝ) * Real.log (N : ℝ) +
          ((d : ℝ) + 1) * ((2 : ℝ) ^ i * Real.log (N : ℝ)) := by
        change ((f i : ℝ) + _) * _ = _
        ring
    _ ≤ 2 * N * d + ((d : ℝ) + 1) * (2 * N) :=
      add_le_add hf (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ = _ := by ring

end Cslib.HopcroftPaulValiantWanted
