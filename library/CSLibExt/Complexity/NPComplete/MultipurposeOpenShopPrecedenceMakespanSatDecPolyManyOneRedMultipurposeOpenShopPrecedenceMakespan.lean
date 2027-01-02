/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespanDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.RangeTabulate
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to multipurpose open shop with precedence and unit times

The reduction maps SAT through CLIQUE to a single-stage open shop with makespan bound three.
Precedence forces three groups of auxiliary jobs into successive time slots. The remaining
capacity in the first slot selects the vertices of a clique, and the second slot must then
accommodate enough edges between those vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespan

open MultipurposeFlowShopPrecedenceMakespan (MultipurposeFlowShopPrecedenceMakespanInstance
  WellFormed Job Stage Prec completionTime StagesWellFormed PrecedenceWellFormed)
open Finset BitstringEncoding ComplexityTheory

private abbrev shop (m J : ℕ) (prs : List (ℕ × ℕ)) :
    MultipurposeFlowShopPrecedenceMakespanInstance :=
  (m, [List.range m], List.replicate J [1], prs, 3)

private def Slot (J : ℕ) (t : ℕ → ℕ) (s : ℕ) := (range J).filter (fun j => t j = s)

open scoped Classical in
private theorem shop_feasible {m J : ℕ} {prs : List (ℕ × ℕ)}
    (hb : ∀ p ∈ prs, p.1 < J ∧ p.2 < J) :
    MultipurposeOpenShopPrecedenceMakespanFeasible (shop m J prs) ↔
      ∃ t : ℕ → ℕ, (∀ j < J, t j < 3) ∧ (∀ p ∈ prs, t p.1 < t p.2) ∧
        ∀ s, (Slot J t s).card ≤ m := by
  have jobs : (shop m J prs).2.2.1.length = J := List.length_replicate
  have job_lt (j : Job (shop m J prs)) : j.val < J := by
    simpa only [shop, List.length_replicate] using j.isLt
  let jx (j : Fin J) : Job (shop m J prs) := Fin.cast jobs.symm j
  let z : Stage (shop m J prs) := 0
  have stage (s : Stage (shop m J prs)) : s = z := Fin.eq_zero s
  have ct (σ : Job (shop m J prs) → Stage (shop m J prs) → ℕ)
      (j : Job (shop m J prs)) : completionTime (fun _ _ => 1) σ j = σ j z + 1 := by
    simp [completionTime, z]
  have sep (x y : ℕ) :
      Disjoint (Ico x (x + 1)) (Ico y (y + 1)) ↔ x ≠ y := by
    rw [show Ico x (x + 1) = {x} by ext i; simp,
      show Ico y (y + 1) = {y} by ext i; simp]
    simp
  constructor
  · rintro ⟨σ, a, hs, hd⟩
    let t (j : ℕ) := if h : j < J then σ (jx ⟨j, h⟩) z else 0
    refine ⟨t, ?_, ?_, fun s => ?_⟩
    · intro j hj
      have eq : t j = σ (jx ⟨j, hj⟩) z := dite_eq_left hj
      rw [eq, Nat.lt_iff_add_one_le]
      simpa only [ct] using hd (jx ⟨j, hj⟩)
    · intro p hp
      obtain ⟨h0, h1⟩ := hb p hp
      have h := hs.2 (jx ⟨p.1, h0⟩) (jx ⟨p.2, h1⟩) hp z
      have eq₀ : t p.1 = σ (jx ⟨p.1, h0⟩) z := dite_eq_left h0
      have eq₁ : t p.2 = σ (jx ⟨p.2, h1⟩) z := dite_eq_left h1
      rw [eq₀, eq₁, Nat.lt_iff_add_one_le]
      simpa only [ct] using h
    · let f (j : Slot J t s) := a (jx ⟨j.val, (mem_range.mp (mem_filter.mp j.2).1)⟩) z
      have hf : Function.Injective f := by
        intro i j he
        by_contra hne
        have hi := mem_filter.mp i.2
        have hj := mem_filter.mp j.2
        have hne' : (jx ⟨i.val, mem_range.mp hi.1⟩, z) ≠
            (jx ⟨j.val, mem_range.mp hj.1⟩, z) := by
          intro h
          exact hne (Subtype.ext (congrArg (fun p => p.1.val) h))
        have h := (sep _ _).mp (hs.1.2.2 _ _ _ _ hne' he)
        exact h ((by simpa [t, mem_range.mp hi.1] using hi.2 : σ _ z = s).trans
          (by simpa [t, mem_range.mp hj.1] using hj.2 : σ _ z = s).symm)
      simpa using Fintype.card_le_of_injective f hf
  · rintro ⟨t, ht, hp, hc⟩
    let σ (j : Job (shop m J prs)) (_ : Stage (shop m J prs)) := t j.val
    let a (j : Job (shop m J prs)) (_ : Stage (shop m J prs)) : Fin m :=
      Fin.castLE (hc (t j.val)) ((Slot J t (t j.val)).equivFin
        ⟨j.val, mem_filter.mpr ⟨mem_range.mpr (job_lt j), rfl⟩⟩)
    refine ⟨σ, a, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro j s
      rw [stage s]
      exact List.mem_range.mpr (a j z).isLt
    · intro j s r h
      exact (h ((stage s).trans (stage r).symm)).elim
    · intro i s j r hne ha
      apply (sep _ _).mpr
      intro he
      have hval : t i.val = t j.val := he
      have hjobs : ∀ (u v : Job (shop m J prs)), t u.val = t v.val → a u z = a v z → u = v := by
        intro u v huv hauv
        let machine (s : ℕ) (j : Slot J t s) :=
          Fin.castLE (hc s) ((Slot J t s).equivFin j)
        have hi (s : ℕ) : Function.Injective (machine s) := by
          intro x y h
          apply (Slot J t s).equivFin.injective
          apply Fin.ext
          exact congrArg (fun v : Fin m => v.val) h
        have hmem (j : Job (shop m J prs)) : j.val ∈ Slot J t (t j.val) :=
          mem_filter.mpr ⟨mem_range.mpr (job_lt j), rfl⟩
        have eq : machine (t u.val) ⟨u.val, hmem u⟩ =
            machine (t u.val) ⟨v.val, huv.symm ▸ hmem v⟩ := by
          have h (q : ℕ) (hq : q = t v.val) :
              machine q ⟨v.val, hq.symm ▸ hmem v⟩ = a v z := by subst q; rfl
          rw [h _ huv]
          exact hauv
        exact Fin.ext (congrArg Subtype.val (hi _ eq))
      exact hne (Prod.ext (hjobs i j hval (by simpa only [stage s, stage r] using ha))
        ((stage s).trans (stage r).symm))
    · intro i j h s
      rw [ct]
      exact hp (i.val, j.val) h
    · intro j
      rw [ct]
      exact ht j.val (job_lt j)

private def cutoff₁ (m n e k : ℕ) := n + e + m - k
private def cutoff₂ (m e d : ℕ) := e + 2 * m - d

private def arc (m n k d : ℕ) (es : List (ℕ × ℕ)) (i j : ℕ) : Prop :=
  let e := es.length
  let u := cutoff₁ m n e k
  let v := cutoff₂ m e d
  (e ≤ i ∧ i < n + e ∧
    ((j < e ∧ (i = e + (es.getD j (0, 0)).1 ∨ i = e + (es.getD j (0, 0)).2)) ∨ v ≤ j)) ∨
    (n + e ≤ i ∧ i < u ∧ u ≤ j) ∨
    (u ≤ i ∧ i < v ∧ v ≤ j)

open scoped Classical in
private noncomputable def arcs (m n k d : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range (3 * m)).flatMap fun i =>
    ((List.range (3 * m)).filter fun j => decide (arc m n k d es i j)).map (i, ·)

private theorem mem_arcs {m n k d : ℕ} {es : List (ℕ × ℕ)} {i j : ℕ} :
    (i, j) ∈ arcs m n k d es ↔ i < 3 * m ∧ j < 3 * m ∧ arc m n k d es i j := by
  classical
  simp [arcs, and_assoc]

private theorem shop_wellFormed {m n k d : ℕ} {es : List (ℕ × ℕ)}
    (hm : n + es.length < m) (hk : k ≤ n) (hd : d ≤ es.length) :
    WellFormed (shop m (3 * m) (arcs m n k d es)) := by
  have hpos : 0 < m := by omega
  have hne : List.range m ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  refine ⟨⟨by simp, by simp, by simp⟩, ?_, ?_, ?_⟩
  · simpa [shop] using hne
  · intro job hj
    have he : job = [1] := (List.mem_replicate.mp hj).2
    subst job
    simp
  change PrecedenceWellFormed (List.replicate (3 * m) ([1] : List ℕ)).length _
  rw [List.length_replicate]
  refine ⟨?_, { irrefl := ?_, trans := ?_ }⟩
  · rintro ⟨i, j⟩ h
    exact ⟨(mem_arcs.mp h).1, (mem_arcs.mp h).2.1⟩
  · intro i hi
    have h := (mem_arcs.mp hi).2.2
    simp only [arc, cutoff₁, cutoff₂] at h
    omega
  · intro i j l hij hjl
    obtain ⟨hi, -, h₁⟩ := mem_arcs.mp hij
    obtain ⟨-, hl, h₂⟩ := mem_arcs.mp hjl
    refine mem_arcs.mpr ⟨hi, hl, ?_⟩
    simp only [arc, cutoff₁, cutoff₂] at h₁ h₂ ⊢
    omega

open DensestKSubgraph (DensestKSubgraphFeasible)

private theorem edge_indices {n k d : ℕ} {es : List (ℕ × ℕ)} (hnd : es.Nodup) :
    DensestKSubgraphFeasible (n, es, k, d) ↔
      ∃ V E : Finset ℕ, V ⊆ range n ∧ E ⊆ range es.length ∧ V.card = k ∧ E.card = d ∧
        ∀ j ∈ E, (es.getD j (0, 0)).1 ∈ V ∧ (es.getD j (0, 0)).2 ∈ V := by
  classical
  have hget (j : ℕ) (hj : j ∈ range es.length) : es.getD j (0, 0) ∈ es := by
    rw [List.getD_eq_getElem _ _ (mem_range.mp hj)]
    exact List.getElem_mem _
  have hinj : (range es.length : Set ℕ).InjOn (fun j => es.getD j (0, 0)) := by
    intro i hi j hj h
    change es.getD i (0, 0) = es.getD j (0, 0) at h
    rw [List.getD_eq_getElem _ _ (mem_range.mp hi),
      List.getD_eq_getElem _ _ (mem_range.mp hj)] at h
    exact (List.Nodup.getElem_inj_iff hnd).mp h
  constructor
  · rintro ⟨V, hv, hvcard, ys, hy, hdy, hends⟩
    let U := (range es.length).filter (fun j => es.getD j (0, 0) ∈ ys)
    have hs : ys.toFinset ⊆ U.image (fun j => es.getD j (0, 0)) := by
      intro e he
      have hem := List.mem_toFinset.mp he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hy.subset hem)
      exact mem_image.mpr ⟨j, by simp [U, hj, hem],
        List.getD_eq_getElem _ _ hj⟩
    have hcard := (card_le_card hs).trans card_image_le
    rw [List.toFinset_card_of_nodup (hnd.sublist hy)] at hcard
    obtain ⟨E, hE, he⟩ := exists_subset_card_eq (hdy.trans hcard)
    refine ⟨V, E, fun i hi => mem_range.mpr (hv i hi), hE.trans (filter_subset _ _),
      hvcard, he, fun j hj => ?_⟩
    exact hends _ (mem_filter.mp (hE hj)).2
  · rintro ⟨V, E, hv, he, hc, hd, hends⟩
    let T := E.image (fun j => es.getD j (0, 0))
    let ys := es.filter (fun e => e ∈ T)
    have hys : ys.toFinset = T := by
      ext e
      simp only [ys, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun ht => ⟨by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
        exact hget j (he hj), ht⟩⟩
    have hcard := card_image_of_injOn (s := E) (fun _ hi _ hj h => hinj (he hi) (he hj) h)
    have hy : ys.Sublist es := List.filter_sublist
    refine ⟨V, fun i hi => mem_range.mp (hv hi), hc, ys, hy, ?_, ?_⟩
    · rw [← List.toFinset_card_of_nodup (hnd.sublist hy), hys, hcard, hd]
    · intro e h
      have hem : e ∈ T := by rw [← hys]; exact List.mem_toFinset.mpr h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hem
      exact hends j hj

private def vertexJobs (n e : ℕ) := Ico e (n + e)
private def earlyJobs (m n e k : ℕ) := Ico (n + e) (cutoff₁ m n e k)
private def middleJobs (m n e k d : ℕ) := Ico (cutoff₁ m n e k) (cutoff₂ m e d)
private def lateJobs (m e d : ℕ) := Ico (cutoff₂ m e d) (3 * m)

private theorem slot_counts {m n e k d : ℕ} {t : ℕ → ℕ}
    (hm : n + e < m) (hk : k ≤ n) (hd : d ≤ e)
    (hV : ∀ j ∈ vertexJobs n e, t j = 0 ∨ t j = 1)
    (hE : ∀ j ∈ range e, t j = 1 ∨ t j = 2)
    (h0 : ∀ j ∈ earlyJobs m n e k, t j = 0)
    (h1 : ∀ j ∈ middleJobs m n e k d, t j = 1)
    (h2 : ∀ j ∈ lateJobs m e d, t j = 2) :
    let a := ((vertexJobs n e).filter (fun j => t j = 0)).card
    let b := ((range e).filter (fun j => t j = 1)).card
    (Slot (3 * m) t 0).card = m - k + a ∧
    (Slot (3 * m) t 1).card = m - (n - k + d) + (n - a) + b ∧
    (Slot (3 * m) t 2).card = m - (e - d) + (e - b) := by
  let V := vertexJobs n e
  let E := range e
  let A := earlyJobs m n e k
  let B := middleJobs m n e k d
  let C := lateJobs m e d
  let V₀ := V.filter (fun j => t j = 0)
  let V₁ := V.filter (fun j => t j ≠ 0)
  let E₁ := E.filter (fun j => t j = 1)
  let E₂ := E.filter (fun j => t j ≠ 1)
  have hcV : V.card = n := by simp [V, vertexJobs, Nat.card_Ico]
  have hcE : E.card = e := card_range _
  have hcA : A.card = m - k := by simp [A, earlyJobs, Nat.card_Ico, cutoff₁]; omega
  have hcB : B.card = m - (n - k + d) := by
    simp [B, middleJobs, Nat.card_Ico, cutoff₁, cutoff₂]; omega
  have hcC : C.card = m - (e - d) := by simp [C, lateJobs, Nat.card_Ico, cutoff₂]; omega
  have hcV₁ : V₁.card = n - V₀.card := by
    have h := card_filter_add_card_filter_not (s := V) (fun j => t j = 0)
    change V₀.card + V₁.card = V.card at h
    omega
  have hcE₂ : E₂.card = e - E₁.card := by
    have h := card_filter_add_card_filter_not (s := E) (fun j => t j = 1)
    change E₁.card + E₂.card = E.card at h
    omega
  have parts (j : ℕ) : j < 3 * m ↔ j ∈ E ∨ j ∈ V ∨ j ∈ A ∨ j ∈ B ∨ j ∈ C := by
    simp [E, V, A, B, C, vertexJobs, earlyJobs, middleJobs, lateJobs, cutoff₁, cutoff₂]
    omega
  have none₀ : Disjoint A V₀ := by
    rw [disjoint_left]
    simp only [A, V₀, V, earlyJobs, vertexJobs, mem_filter, mem_Ico]
    omega
  have none₁ : Disjoint B V₁ := by
    rw [disjoint_left]
    simp only [B, V₁, V, middleJobs, vertexJobs, mem_filter, mem_Ico, cutoff₁]
    omega
  have none₂ : Disjoint (B ∪ V₁) E₁ := by
    rw [disjoint_left]
    simp only [B, V₁, V, E₁, E, middleJobs, vertexJobs, mem_filter, mem_Ico,
      mem_range, mem_union, cutoff₁]
    omega
  have none₃ : Disjoint C E₂ := by
    rw [disjoint_left]
    simp only [C, E₂, E, lateJobs, mem_filter, mem_Ico, mem_range, cutoff₂]
    omega
  have part₀ : Slot (3 * m) t 0 = A ∪ V₀ := by
    ext j
    simp only [Slot, mem_filter, mem_range, parts, mem_union, V₀]
    constructor
    · rintro ⟨h | h | h | h | h, ht⟩
      · obtain h' | h' := hE j h <;> omega
      · exact Or.inr ⟨h, ht⟩
      · exact Or.inl h
      · have := h1 j h; omega
      · have := h2 j h; omega
    · rintro (h | ⟨h, ht⟩)
      · exact ⟨Or.inr (Or.inr (Or.inl h)), h0 j h⟩
      · exact ⟨Or.inr (Or.inl h), ht⟩
  have part₁ : Slot (3 * m) t 1 = B ∪ V₁ ∪ E₁ := by
    ext j
    simp only [Slot, mem_filter, mem_range, parts, mem_union, V₁, E₁]
    constructor
    · rintro ⟨h | h | h | h | h, ht⟩
      · exact Or.inr ⟨h, ht⟩
      · exact Or.inl (Or.inr ⟨h, by omega⟩)
      · have := h0 j h; omega
      · exact Or.inl (Or.inl h)
      · have := h2 j h; omega
    · rintro ((h | ⟨h, ht⟩) | ⟨h, ht⟩)
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl h))), h1 j h⟩
      · exact ⟨Or.inr (Or.inl h), (hV j h).resolve_left ht⟩
      · exact ⟨Or.inl h, ht⟩
  have part₂ : Slot (3 * m) t 2 = C ∪ E₂ := by
    ext j
    simp only [Slot, mem_filter, mem_range, parts, mem_union, E₂]
    constructor
    · rintro ⟨h | h | h | h | h, ht⟩
      · exact Or.inr ⟨h, by omega⟩
      · obtain h' | h' := hV j h <;> omega
      · have := h0 j h; omega
      · have := h1 j h; omega
      · exact Or.inl h
    · rintro (h | ⟨h, ht⟩)
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr h))), h2 j h⟩
      · exact ⟨Or.inl h, (hE j h).resolve_left ht⟩
  rw [part₀, part₁, part₂, card_union_of_disjoint none₀, card_union_of_disjoint none₂,
    card_union_of_disjoint none₁, card_union_of_disjoint none₃, hcA, hcB, hcC, hcV₁, hcE₂]
  exact ⟨rfl, rfl, rfl⟩

private theorem gadget_correct {m n k d : ℕ} {es : List (ℕ × ℕ)}
    (hm : n + es.length < m) (hk : k ≤ n) (hd : d ≤ es.length)
    (hnd : es.Nodup) (hends : ∀ p ∈ es, p.1 < n ∧ p.2 < n) :
    MultipurposeOpenShopPrecedenceMakespanFeasible (shop m (3 * m) (arcs m n k d es)) ↔
      DensestKSubgraphFeasible (n, es, k, d) := by
  classical
  let e := es.length
  let u := cutoff₁ m n e k
  let v := cutoff₂ m e d
  have hu : n + e < u := by dsimp [u, cutoff₁]; omega
  have hv : u < v := by dsimp [u, v, cutoff₁, cutoff₂]; omega
  have hw : v < 3 * m := by dsimp [v, cutoff₂]; omega
  rw [shop_feasible (by rintro ⟨i, j⟩ h; exact ⟨(mem_arcs.mp h).1, (mem_arcs.mp h).2.1⟩),
    edge_indices hnd]
  have arcAt {i j : ℕ} (hi : i < 3 * m) (hj : j < 3 * m)
      (ha : arc m n k d es i j) : (i, j) ∈ arcs m n k d es := mem_arcs.mpr ⟨hi, hj, ha⟩
  have edgeEnd (j : ℕ) (hj : j < e) :
      (es.getD j (0, 0)).1 < n ∧ (es.getD j (0, 0)).2 < n := by
    rw [List.getD_eq_getElem _ _ hj]
    exact hends _ (List.getElem_mem _)
  let shift : ℕ ↪ ℕ := ⟨(e + ·), by
    intro a b h
    exact Nat.add_left_cancel h⟩
  have imageShift (V : Finset ℕ) (hV : V ⊆ range n) :
      V.map shift ⊆ vertexJobs n e := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    have hi' := mem_range.mp (hV hi)
    change e + i ∈ Ico e (n + e)
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  constructor
  · rintro ⟨t, ht, hp, hc⟩
    have precedes {i j : ℕ} (hi : i < 3 * m) (hj : j < 3 * m)
        (ha : arc m n k d es i j) : t i < t j :=
      hp (i, j) (arcAt hi hj ha)
    have time0 (j : ℕ) (hj : j ∈ earlyJobs m n e k) : t j = 0 := by
      obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
      have hju : t j < t u := precedes (by omega) (by omega)
        (Or.inr (Or.inl ⟨hj₁, hj₂, le_rfl⟩))
      have huv : t u < t v := precedes (by omega) hw
        (Or.inr (Or.inr ⟨le_rfl, hv, le_rfl⟩))
      have := ht v hw
      omega
    have time1 (j : ℕ) (hj : j ∈ middleJobs m n e k d) : t j = 1 := by
      obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
      have hlj : t (n + e) < t j := precedes (by omega) (by omega)
        (Or.inr (Or.inl ⟨le_rfl, hu, hj₁⟩))
      have hjv : t j < t v := precedes (by omega) hw
        (Or.inr (Or.inr ⟨hj₁, hj₂, le_rfl⟩))
      have := ht v hw
      omega
    have time2 (j : ℕ) (hj : j ∈ lateJobs m e d) : t j = 2 := by
      obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
      have huj : t u < t j := precedes (by omega) hj₂
        (Or.inr (Or.inr ⟨le_rfl, hv, hj₁⟩))
      have := time1 u (mem_Ico.mpr ⟨le_rfl, hv⟩)
      have := ht j hj₂
      omega
    have timeV (j : ℕ) (hj : j ∈ vertexJobs n e) : t j = 0 ∨ t j = 1 := by
      obtain ⟨hl, hr⟩ := mem_Ico.mp hj
      have := precedes (by omega) hw (Or.inl ⟨hl, hr, Or.inr le_rfl⟩)
      have := time2 v (mem_Ico.mpr ⟨le_rfl, hw⟩)
      omega
    have timeE (j : ℕ) (hj : j ∈ range e) : t j = 1 ∨ t j = 2 := by
      have hj' := mem_range.mp hj
      have h := (edgeEnd j hj').1
      have := precedes (i := e + (es.getD j (0, 0)).1) (j := j) (by omega) (by omega)
        (Or.inl ⟨by omega, by omega, Or.inl ⟨hj', Or.inl rfl⟩⟩)
      have := ht j (by omega)
      omega
    obtain ⟨c0, c1, c2⟩ := slot_counts hm hk hd timeV timeE time0 time1 time2
    let V := (range n).filter (fun i => t (e + i) = 0)
    let E := (range e).filter (fun i => t i = 1)
    have hV : V.map shift = (vertexJobs n e).filter (fun i => t i = 0) := by
      ext j
      constructor
      · intro hj
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
        exact mem_filter.mpr ⟨imageShift V (filter_subset _ _) hj, (mem_filter.mp hi).2⟩
      · intro hj
        obtain ⟨hvj, hz⟩ := mem_filter.mp hj
        obtain ⟨hl, hr⟩ := mem_Ico.mp hvj
        exact mem_map.mpr ⟨j - e, mem_filter.mpr ⟨mem_range.mpr (by omega),
          by rwa [Nat.add_sub_of_le hl]⟩, Nat.add_sub_of_le hl⟩
    have hcard := congrArg card hV
    rw [card_map] at hcard
    rw [← hcard] at c0 c1
    have hcV : V.card ≤ n := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
    have hcE : E.card ≤ e := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
    change _ = _ + E.card at c1
    change _ = _ + (e - E.card) at c2
    have hC0 := hc 0
    have hC1 := hc 1
    have hC2 := hc 2
    refine ⟨V, E, filter_subset _ _, filter_subset _ _, by omega, by omega, ?_⟩
    intro j hj
    obtain ⟨hj', htj⟩ := mem_filter.mp hj
    have hb := mem_range.mp hj'
    obtain ⟨ha, hb'⟩ := edgeEnd j hb
    constructor
    · refine mem_filter.mpr ⟨mem_range.mpr ha, ?_⟩
      have := precedes (i := e + (es.getD j (0, 0)).1) (j := j) (by omega) (by omega)
        (Or.inl ⟨by omega, by omega, Or.inl ⟨hb, Or.inl rfl⟩⟩)
      omega
    · refine mem_filter.mpr ⟨mem_range.mpr hb', ?_⟩
      have := precedes (i := e + (es.getD j (0, 0)).2) (j := j) (by omega) (by omega)
        (Or.inl ⟨by omega, by omega, Or.inl ⟨hb, Or.inr rfl⟩⟩)
      omega
  · rintro ⟨V, E, hV, hE, hVc, hEc, hgood⟩
    let t (j : ℕ) :=
      if j < e then (if j ∈ E then 1 else 2)
      else if j < n + e then (if j - e ∈ V then 0 else 1)
      else if j < u then 0 else if j < v then 1 else 2
    have time0 (j : ℕ) (hj : j ∈ earlyJobs m n e k) : t j = 0 := by
      obtain ⟨a, b⟩ := mem_Ico.mp hj
      change j < u at b
      simp [t, show ¬j < e by omega, show ¬j < n + e by omega, b]
    have time1 (j : ℕ) (hj : j ∈ middleJobs m n e k d) : t j = 1 := by
      obtain ⟨a, b⟩ := mem_Ico.mp hj
      change j < v at b
      simp [t, show ¬j < e by omega, show ¬j < n + e by omega, show ¬j < u by omega, b]
    have time2 (j : ℕ) (hj : j ∈ lateJobs m e d) : t j = 2 := by
      obtain ⟨a, _⟩ := mem_Ico.mp hj
      simp [t, show ¬j < e by omega, show ¬j < n + e by omega, show ¬j < u by omega,
        show ¬j < v by omega]
    have timeV (j : ℕ) (hj : j ∈ vertexJobs n e) :
        t j = (if j - e ∈ V then 0 else 1) := by
      obtain ⟨a, b⟩ := mem_Ico.mp hj
      simp [t, show ¬j < e by omega, b]
    have timeE (j : ℕ) (hj : j ∈ range e) : t j = (if j ∈ E then 1 else 2) := by
      simp [t, mem_range.mp hj]
    have ht (j : ℕ) : t j < 3 := by dsimp [t]; split_ifs <;> decide
    refine ⟨t, fun j _ => ht j, ?_, ?_⟩
    · rintro ⟨i, j⟩ hp
      obtain ⟨hi, hj, (⟨hil, hir, he | hl⟩ | ⟨hil, hir, hjl⟩ | ⟨hil, hir, hjl⟩)⟩ :=
        mem_arcs.mp hp
      · obtain ⟨hje, hEq⟩ := he
        rw [timeV i (mem_Ico.mpr ⟨hil, hir⟩), timeE j (mem_range.mpr hje)]
        by_cases h : j ∈ E
        · have hsel : i - e ∈ V := by
            obtain he | he := hEq
            · simpa [he, e] using (hgood j h).1
            · simpa [he, e] using (hgood j h).2
          simp [h, hsel]
        · rw [ite_eq_right h]; split <;> decide
      · rw [timeV i (mem_Ico.mpr ⟨hil, hir⟩), time2 j (mem_Ico.mpr ⟨hl, hj⟩)]
        split <;> decide
      · rw [time0 i (mem_Ico.mpr ⟨hil, hir⟩)]
        by_cases h : j < v
        · rw [time1 j (mem_Ico.mpr ⟨hjl, h⟩)]; decide
        · rw [time2 j (mem_Ico.mpr ⟨by omega, hj⟩)]; decide
      · rw [time1 i (mem_Ico.mpr ⟨hil, hir⟩), time2 j (mem_Ico.mpr ⟨hjl, hj⟩)]
        decide
    · have h₀ : (vertexJobs n e).filter (fun i => t i = 0) = V.map shift := by
        ext i
        constructor
        · intro h
          obtain ⟨hi, ht'⟩ := mem_filter.mp h
          have hil := (mem_Ico.mp hi).1
          exact mem_map.mpr ⟨i - e, by simpa [timeV i hi] using ht', Nat.add_sub_of_le hil⟩
        · intro h
          have hi := imageShift V hV h
          obtain ⟨j, hj, rfl⟩ := mem_map.mp h
          refine mem_filter.mpr ⟨hi, ?_⟩
          rw [timeV _ hi]
          change (if e + j - e ∈ V then 0 else 1) = 0
          simp [hj]
      have h₁ : (range e).filter (fun j => t j = 1) = E := by
        ext j
        refine ⟨fun h => ?_, fun h => mem_filter.mpr ⟨hE h, by simp [timeE j (hE h), h]⟩⟩
        obtain ⟨hj, h⟩ := mem_filter.mp h
        simpa [timeE j hj] using h
      obtain ⟨c0, c1, c2⟩ := slot_counts hm hk hd
        (fun j hj => by rw [timeV j hj]; split <;> simp)
        (fun j hj => by rw [timeE j hj]; split <;> simp) time0 time1 time2
      rw [h₀, card_map, hVc] at c0 c1
      rw [h₁, hEc] at c1 c2
      intro s
      by_cases hs : s < 3
      · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs' with rfl | rfl | rfl <;> omega
      · have hz : Slot (3 * m) t s = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro j hj
          have he := (mem_filter.mp hj).2
          have := ht j
          omega
        simp [hz]

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open StreamScan FrameLoop Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private abbrev Bits := List Bool

private theorem polyCopies {α : Type} [BitstringEncoding α] (item : α) :
    IsPolyTime (fun x : Bits => bitEncode (List.replicate x.length item)) := by
  refine PolyTime.of_eq (polyRange (f := fun _ _ => delimit (bitEncode item))
    (PolyTime.const _) PolyTime.polyId PolyTime.polyId) ?_
  intro x
  simp only [bitEncode_eq_flatMap, List.flatMap_def, List.map_const', List.length_range,
    List.map_replicate]

private def rawArc (row column : Bits) : Bool :=
  let ctx := firstFrame row
  let fields := afterFrame (firstFrame ctx)
  let limits := afterFrame fields
  let endpoint := frameAt column (firstFrame fields)
  let i := decodeNat (afterFrame row)
  let j := decodeNat column
  let e := decodeNat (firstFrame (afterFrame ctx))
  let m := (afterFrame (afterFrame ctx)).length
  let k := decodeNat (firstFrame limits)
  let d := decodeNat (afterFrame limits)
  let verticesEnd := decodeNat (firstFrame (firstFrame ctx)) + e
  let vertex := !decide (i < e) && decide (i < verticesEnd)
  let incident := decide (i = e + decodeNat (firstFrame endpoint)) ||
    decide (i = e + decodeNat (afterFrame endpoint))
  let early := decide (i + k < verticesEnd + m)
  let middle := decide (i + d < e + (m + m))
  let late := !decide (j + d < e + (m + m))
  (vertex && ((decide (j < e) && incident) || late)) ||
    ((!decide (i < verticesEnd) && early) && !decide (j + k < verticesEnd + m)) ||
    ((!early && middle) && late)

private theorem polyRawArc : IsPolyTime (fun x => rawArc (firstFrame x) (afterFrame x)) := by
  let row := polyFirstFrame
  let j := polyAfterFrame
  let ctx := row.comp polyFirstFrame
  let i := row.comp polyAfterFrame
  let data := ctx.comp polyFirstFrame
  let aft := data.comp polyAfterFrame
  let aft₂ := aft.comp polyAfterFrame
  let es := aft.comp polyFirstFrame
  let n := data.comp polyFirstFrame
  let k := aft₂.comp polyFirstFrame
  let d := aft₂.comp polyAfterFrame
  let e := (ctx.comp polyAfterFrame).comp polyFirstFrame
  let m := ((ctx.comp polyAfterFrame).comp polyAfterFrame).comp polyLength
  let p := polyFrameAt j es
  let ne := polyEncodeAdd n e
  let u := polyEncodeAdd ne m
  let v := polyEncodeAdd e (polyEncodeAdd m m)
  let ik := polyNatLt (polyEncodeAdd i k) u
  let id' := polyNatLt (polyEncodeAdd i d) v
  let jd := polyNotB (polyNatLt (polyEncodeAdd j d) v)
  let tail := IsPolyTime.combine Bool.or (IsPolyTime.combine Bool.and (polyNatLt j e)
    (IsPolyTime.combine Bool.or (polyNatEq i (polyEncodeAdd e (p.comp polyFirstFrame)))
      (polyNatEq i (polyEncodeAdd e (p.comp polyAfterFrame))))) jd
  have result := IsPolyTime.combine Bool.or (IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (polyNotB (polyNatLt i e)) (polyNatLt i ne)) tail)
    (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (polyNotB (polyNatLt i ne)) ik)
      (polyNotB (polyNatLt (polyEncodeAdd j k) u))))
    (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (polyNotB ik) id') jd)
  convert result using 2 with x
  simp only [rawArc, Function.comp_apply, decode_encodeNat]

private def emitArc (x : Bits) : Bits :=
  if rawArc (firstFrame x) (afterFrame x) then
    delimit (delimit (afterFrame (firstFrame x)) ++ afterFrame x) else []

private theorem polyEmitArc : IsPolyTime emitArc :=
  polyIte polyRawArc
    ((polyPack (polyFirstFrame.comp polyAfterFrame) polyAfterFrame).comp polyDelimit)
    (PolyTime.const [])

private def clockOf (ctx : Bits) := afterFrame (afterFrame ctx)
private def triple (x : Bits) := x ++ (x ++ x)

private def emitPrecedence (ctx : Bits) (J : ℕ) :=
  (List.range J).flatMap fun i => (List.range J).flatMap fun j =>
    emitArc (delimit (delimit ctx ++ encodeNat i) ++ encodeNat j)

private def emitShop (ctx : Bits) :=
  let clock := clockOf ctx
  let J := (triple clock).length
  let ms := bitEncode (List.range clock.length)
  let js := bitEncode (List.replicate J ([1] : List ℕ))
  delimit (encodeNat clock.length) ++
    (delimit (delimit ms) ++ (delimit js ++ (delimit (emitPrecedence ctx J) ++ encodeNat 3)))

private theorem polyEmitShop : IsPolyTime emitShop := by
  have hclock : IsPolyTime clockOf := polyAfterFrame.comp polyAfterFrame
  have htr := polyAppend hclock (polyAppend hclock hclock)
  have hms : IsPolyTime (fun ctx => bitEncode (List.range (clockOf ctx).length)) := by
    simp only [bitEncode_eq_flatMap, BinaryNatEncoding.bitEncode_nat]
    exact polyRange (f := fun _ i => delimit (encodeNat i))
      ((polyAfterFrame.comp polyLength).comp polyDelimit) PolyTime.polyId hclock
  have hjs := htr.comp (polyCopies ([1] : List ℕ))
  have hps : IsPolyTime (fun ctx => emitPrecedence ctx (triple (clockOf ctx)).length) := by
    refine polyGrid htr htr (f := fun c i j =>
      emitArc (delimit (delimit c ++ encodeNat i) ++ encodeNat j)) ?_
    intro c i j hc hi hj
    exact (polyPack (polyPack hc (hi.comp polyLength)) (hj.comp polyLength)).comp polyEmitArc
  exact polyPack (hclock.comp polyLength)
    (polyPack (hms.comp polyDelimit) (polyPack hjs (polyPack hps (PolyTime.const _))))

private def context (x : Bits) (n k d : ℕ) (es : List (ℕ × ℕ)) :=
  delimit (bitEncode (n, es, k, d)) ++ (delimit (encodeNat es.length) ++ x)

open scoped Classical in
private theorem emitArc_spec {x : Bits} {n k d : ℕ} {es : List (ℕ × ℕ)} {i j : ℕ}
    (hm : n + es.length < x.length) (hk : k ≤ n) (hd : d ≤ es.length) :
    emitArc (delimit (delimit (context x n k d es) ++ encodeNat i) ++ encodeNat j) =
    if arc x.length n k d es i j then delimit (bitEncode (i, j)) else [] := by
  classical
  have e₁ : firstFrame (bitEncode (n, es, k, d)) = encodeNat n := firstFrame_delimit _ _
  have e₂ : firstFrame (afterFrame (bitEncode (n, es, k, d))) = bitEncode es := by
    change firstFrame (afterFrame (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat d)))) = _
    simp
  have e₃ : firstFrame (afterFrame (afterFrame (bitEncode (n, es, k, d)))) = encodeNat k := by
    change firstFrame (afterFrame (afterFrame (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat d))))) = _
    simp
  have e₄ : afterFrame (afterFrame (afterFrame (bitEncode (n, es, k, d)))) = encodeNat d := by
    change afterFrame (afterFrame (afterFrame (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat d))))) = _
    simp
  have flag : rawArc (delimit (context x n k d es) ++ encodeNat i) (encodeNat j) =
      decide (arc x.length n k d es i j) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp only [rawArc, context, firstFrame_delimit, afterFrame_delimit, e₁, e₂, e₃, e₄,
      decode_encodeNat, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, not_lt, arc, cutoff₁, cutoff₂]
    by_cases hj : j < es.length
    · have he : bitDecode (α := ℕ × ℕ) (frameAt (encodeNat j) (bitEncode es)) =
          some (es.getD j (0, 0)) := by
        rw [List.getD_eq_getElem _ _ hj]
        simpa only [decode_encodeNat] using
          (frameAt_decode (bitDecode_bitEncode es) (j := encodeNat j)
            (by simpa only [decode_encodeNat] using hj))
      obtain ⟨h₁, h₂⟩ := decode_pair_fields he
      have hval₁ : decodeNat (firstFrame (frameAt (encodeNat j) (bitEncode es))) =
          (es.getD j (0, 0)).1 := by
        exact Option.some.inj h₁
      have hval₂ : decodeNat (afterFrame (frameAt (encodeNat j) (bitEncode es))) =
          (es.getD j (0, 0)).2 := by
        exact Option.some.inj h₂
      rw [hval₁, hval₂]
      omega
    · omega
  simp only [emitArc, flag, firstFrame_delimit, afterFrame_delimit, decide_eq_true_eq]
  rfl

open scoped Classical in
private theorem flatMap_emitArc {x : Bits} {n k d : ℕ} {es : List (ℕ × ℕ)}
    (hm : n + es.length < x.length) (hk : k ≤ n) (hd : d ≤ es.length) (i : ℕ) (l : List ℕ) :
    l.flatMap (fun j => emitArc (delimit (delimit (context x n k d es) ++ encodeNat i) ++
      encodeNat j)) =
    (l.filter fun j => decide (arc x.length n k d es i j)).flatMap
      (fun j => delimit (bitEncode (i, j))) := by
  induction l with
  | nil => simp only [List.flatMap_nil, List.filter_nil]
  | cons j l ih =>
    rw [List.flatMap_cons, emitArc_spec hm hk hd, ih, List.filter_cons]
    by_cases h : arc x.length n k d es i j
    · simp only [h, decide_true, ite_true, List.flatMap_cons]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, List.nil_append]

private theorem emitPrecedence_spec {x : Bits} {n k d : ℕ} {es : List (ℕ × ℕ)}
    (hm : n + es.length < x.length) (hk : k ≤ n) (hd : d ≤ es.length) :
    emitPrecedence (context x n k d es) (3 * x.length) = bitEncode (arcs x.length n k d es) := by
  simp only [emitPrecedence, bitEncode_eq_flatMap, arcs, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  rw [List.flatMap_map]
  exact flatMap_emitArc hm hk hd i (List.range (3 * x.length))

private theorem emitShop_spec {x : Bits} {n k d : ℕ} {es : List (ℕ × ℕ)}
    (hm : n + es.length < x.length) (hk : k ≤ n) (hd : d ≤ es.length) :
    emitShop (context x n k d es) =
      bitEncode (shop x.length (3 * x.length) (arcs x.length n k d es)) := by
  have hx : clockOf (context x n k d es) = x := by simp [clockOf, context]
  have hr : (triple x).length = 3 * x.length := by simp [triple]; omega
  have hs : bitEncode [List.range x.length] = delimit (bitEncode (List.range x.length)) := by
    rw [bitEncode_eq_flatMap, List.flatMap_singleton]
  simp only [emitShop, hx, hr, emitPrecedence_spec hm hk hd, shop, PolyTime.bitEncode_pair,
    BinaryNatEncoding.bitEncode_nat, hs]

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)

private def graphContext (source graph : Bits) : Bits :=
  let tally := marks [false] (firstFrame (afterFrame graph))
  delimit graph ++ (delimit (encodeNat tally.length) ++ (false :: (source ++ tally)))

private theorem polyFromCliqueContext :
    IsPolyTime (fun x => graphContext x (cliqueToDensest x)) := by
  have edges := (isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame
  have tally := edges.comp (polyBlocks [] (fun _ => []) (fun _ => [false]))
  exact polyPack isPolyTime_cliqueToDensest (polyPack (tally.comp polyLength)
    (polyAppend (PolyTime.const [false]) (polyAppend PolyTime.polyId tally)))

private def checkedShop (ctx : Bits) : Bits :=
  let graph := firstFrame ctx
  let limits := afterFrame (afterFrame graph)
  if graph.isEmpty then [] else
    if decide (decodeNat (firstFrame graph) < decodeNat (firstFrame limits)) ||
        decide (decodeNat (firstFrame (afterFrame ctx)) < decodeNat (afterFrame limits))
    then [] else emitShop ctx

private theorem polyCheckedShop : IsPolyTime checkedShop := by
  have limits := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  have vertices := polyNatLt (polyFirstFrame.comp polyFirstFrame) (limits.comp polyFirstFrame)
  have edges := polyNatLt (polyAfterFrame.comp polyFirstFrame) (limits.comp polyAfterFrame)
  exact polyIte (polyFirstFrame.comp polyIsEmpty) (PolyTime.const [])
    (polyIte (IsPolyTime.combine Bool.or vertices edges) (PolyTime.const []) polyEmitShop)

private theorem checkedShop_context (x : Bits) (n k d : ℕ) (es : List (ℕ × ℕ)) :
    checkedShop (context x n k d es) =
      if n < k ∨ es.length < d then [] else emitShop (context x n k d es) := by
  let graph := delimit (encodeNat n) ++ (delimit (bitEncode es) ++
    (delimit (encodeNat k) ++ encodeNat d))
  have encoded : bitEncode (n, es, k, d) = graph := rfl
  have nonempty : graph.isEmpty = false := by
    cases h : encodeNat n <;> simp [graph, h, delimit]
  simp only [checkedShop, context, encoded, firstFrame_delimit, afterFrame_delimit, nonempty,
    Bool.false_eq_true, ite_false]
  simp only [graph, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
    Bool.or_eq_true, decide_eq_true_eq]

private theorem graphContext_encoded (x : Bits) (n k d : ℕ) (es : List (ℕ × ℕ)) :
    graphContext x (bitEncode (n, es, k, d)) =
      context (false :: (x ++ List.replicate es.length false)) n k d es := by
  have hmarks : marks [false] (bitEncode es) = List.replicate es.length false := by
    rw [show bitEncode es = ((es.map bitEncode).map delimit).flatten from rfl, marks_frames]
    simp
  have hfield : firstFrame (afterFrame (bitEncode (n, es, k, d))) = bitEncode es := by
    change firstFrame (afterFrame (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat d)))) = _
    simp
  simp [graphContext, hfield, hmarks, context]

private theorem fromClique_bad {x : Bits} (h : cliqueToDensest x = []) :
    checkedShop (graphContext x (cliqueToDensest x)) = [] := by
  simp [checkedShop, graphContext, h]

private theorem accept_empty : multipurposeOpenShopPrecedenceMakespanDec [] = false := rfl

private theorem clique_correct (x : Bits) :
    cliqueDec x = multipurposeOpenShopPrecedenceMakespanDec
      (checkedShop (graphContext x (cliqueToDensest x))) := by
  cases hx : decodeKG x with
  | none =>
    rw [fromClique_bad (by simp [cliqueToDensest, hx]), accept_empty]
    exact kgDec_of_decodeKG_eq_none hx
  | some z =>
    obtain ⟨k, n, bits⟩ := z
    obtain rfl := decodeKG_eq_some_iff.mp hx
    by_cases hb : bits.length = (pairs n).length
    · let es := edgesOfBits n bits
      let d := k.choose 2
      let x := encodeKG k n bits
      let clock := false :: (x ++ List.replicate es.length false)
      have hg : cliqueToDensest x = bitEncode (n, es, k, d) := by
        simp [cliqueToDensest, x, hb, es, d]
      have ctx : graphContext x (cliqueToDensest x) = context clock n k d es := by
        rw [hg, graphContext_encoded]
      have hm : n + es.length < clock.length := by
        simp [clock, x, encodeKG]
        omega
      have equiv : cliqueDec x = true ↔ DensestKSubgraphFeasible (n, es, k, d) := by
        change kgDec _ _ = true ↔ _
        rw [kgDec_encodeKG_eq_true, ← feasible_edges_iff hb]
        simp [hb, es, d]
      change cliqueDec x = multipurposeOpenShopPrecedenceMakespanDec
        (checkedShop (graphContext x (cliqueToDensest x)))
      by_cases h : n < k ∨ es.length < d
      · rw [ctx, checkedShop_context, ite_eq_left h, accept_empty]
        apply Bool.eq_false_iff.mpr
        intro ha
        obtain ⟨V, hV, hc, t, ht, hlen, _⟩ := equiv.mp ha
        have hv : V.card ≤ n :=
          (card_le_card (show V ⊆ range n from fun j hj => mem_range.mpr (hV j hj))).trans_eq
            (card_range n)
        have he : t.length ≤ es.length := ht.length_le
        change V.card = k at hc
        change d ≤ t.length at hlen
        omega
      · have hk : k ≤ n := by omega
        have hd : d ≤ es.length := by omega
        have sub : es.Sublist (pairs n) := by
          have filterZip (l : List ((ℕ × ℕ) × Bool)) :
              l.filterMap (fun p => if p.2 then some p.1 else none) =
                (l.filter Prod.snd).map Prod.fst := by
            induction l with
            | nil => rfl
            | cons p l ih => cases h : p.2 <;> simp [h, ih]
          unfold es edgesOfBits markedEdges
          rw [filterZip]
          have hsub := (List.filter_sublist (p := Prod.snd) (l := (pairs n).zip bits)).map Prod.fst
          rwa [List.map_fst_zip (by omega : (pairs n).length ≤ bits.length)] at hsub
        have hends (p : ℕ × ℕ) (hp : p ∈ es) : p.1 < n ∧ p.2 < n := by
          obtain ⟨i, j⟩ := p
          obtain ⟨h₁, h₂⟩ := mem_pairs.mp (sub.subset hp)
          exact ⟨h₁.trans h₂, h₂⟩
        rw [ctx, checkedShop_context, ite_eq_right h, emitShop_spec hm hk hd]
        apply Bool.eq_iff_iff.mpr
        rw [equiv]
        simp only [multipurposeOpenShopPrecedenceMakespanDec, bitDecode_bitEncode,
          decide_eq_true_eq, shop_wellFormed hm hk hd, true_and]
        exact (gadget_correct hm hk hd ((pairs_nodup n).sublist sub) hends).symm
    · rw [fromClique_bad (by simp [cliqueToDensest, hb]), accept_empty]
      apply Bool.eq_false_iff.mpr
      change ¬kgDec _ _ = true
      simp [kgDec_encodeKG_eq_true, hb]

/-- **SAT reduces to `OMPM|prec; p_ij = 1|C_max`.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Brucker (2007), Chapter 10 and Table 5.3; Ullman (1975);
Brucker and Knust, *Complexity results for scheduling problems* (Timkovsky 2003). -/
public theorem satDec_polyManyOneRed_multipurposeOpenShopPrecedenceMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeOpenShopPrecedenceMakespanDec
    := by
  exact ⟨fun x => checkedShop (graphContext (reduceClique x) (cliqueToDensest (reduceClique x))),
    (isPolyTime_reduceClique.comp polyFromCliqueContext).comp polyCheckedShop,
    fun x => (satDec_eq_cliqueDec_reduceClique x).trans (clique_correct (reduceClique x))⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespan
