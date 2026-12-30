/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.LoopInstance
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-!
# Linear instances from a port permutation

If two pairs of graphs correspond under an injection, and every extremity outside its range has no
partner in either graph of the larger pair, then at each finite cutoff twice the score of the larger
pair is twice the score of the smaller one plus the number of added extremities.

This turns the circular instance of a port permutation into a linear one with the same costs. Each
switch becomes two genes joined by one singular adjacency, so every chromosome of either genome has
two genes. The four copies of the two outer ends of a switch have no partner in either genome, and
the score they add balances the added gene.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance.Internal

open SimpleGraph
open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
  (IsCycleComponent IsOddPathComponent)

/-- `A'` and `B'` are `A` and `B`, moved along `f`, with isolated extremities added. -/
private structure Padded {n n' : ℕ} (A B : SimpleGraph (Fin (2 * n)))
    (A' B' : SimpleGraph (Fin (2 * n')))
    (f : Fin (2 * n) → Fin (2 * n')) : Prop where
  inj : Function.Injective f
  left : ∀ u v, A'.Adj (f u) (f v) ↔ A.Adj u v
  right : ∀ u v, B'.Adj (f u) (f v) ↔ B.Adj u v
  range_left : ∀ x y, A'.Adj x y → ∃ u, f u = x
  range_right : ∀ x y, B'.Adj x y → ∃ u, f u = x

namespace Padded

variable {n n' : ℕ} {A B : SimpleGraph (Fin (2 * n))} {A' B' : SimpleGraph (Fin (2 * n'))}
  {f : Fin (2 * n) → Fin (2 * n')}

private theorem reach (h : Padded A B A' B' f) {x y : Fin (2 * n')} (hr : (A' ⊔ B').Reachable x y) :
    x = y ∨ ∃ u v, f u = x ∧ f v = y ∧ (A ⊔ B).Reachable u v := by
  induction (reachable_iff_reflTransGen x y).mp hr with
  | refl => exact .inl rfl
  | @tail y z _ hyz ih =>
    have hz : ∃ v w, f v = y ∧ f w = z ∧ (A ⊔ B).Adj v w := by
      rcases hyz with ha | hb
      · obtain ⟨v, rfl⟩ := h.range_left _ _ ha
        obtain ⟨w, rfl⟩ := h.range_left _ _ ha.symm
        exact ⟨v, w, rfl, rfl, .inl ((h.left v w).mp ha)⟩
      · obtain ⟨v, rfl⟩ := h.range_right _ _ hb
        obtain ⟨w, rfl⟩ := h.range_right _ _ hb.symm
        exact ⟨v, w, rfl, rfl, .inr ((h.right v w).mp hb)⟩
    obtain ⟨v, w, hv, hw, hvw⟩ := hz
    right
    rcases ih ((reachable_iff_reflTransGen _ _).mpr ‹_›) with rfl | ⟨u, v', hu, hv', huv⟩
    · exact ⟨v, w, hv, hw, hvw.reachable⟩
    · have : v' = v := h.inj (hv'.trans hv.symm)
      subst this
      exact ⟨u, w, hu, hw, huv.trans hvw.reachable⟩

/-- The map `f` as a homomorphism of `A ⊔ B` into `A' ⊔ B'`. -/
private def hom (h : Padded A B A' B' f) : (A ⊔ B) →g (A' ⊔ B') where
  toFun := f
  map_rel' := by
    intro u v huv
    rcases huv with ha | hb
    · exact .inl ((h.left u v).mpr ha)
    · exact .inr ((h.right u v).mpr hb)

private theorem mk_eq_iff (h : Padded A B A' B' f) (u v : Fin (2 * n)) :
    (A' ⊔ B').connectedComponentMk (f u) = (A' ⊔ B').connectedComponentMk (f v) ↔
      (A ⊔ B).connectedComponentMk u = (A ⊔ B).connectedComponentMk v := by
  rw [ConnectedComponent.eq, ConnectedComponent.eq]
  constructor
  · intro hr
    rcases h.reach hr with he | ⟨u', v', hu, hv, hr'⟩
    · rw [h.inj he]
    · rw [← h.inj hu, ← h.inj hv]; exact hr'
  · intro hr
    exact hr.map h.hom

/-- The components of `A' ⊔ B'`: those of `A ⊔ B`, and one for each added extremity. -/
private def comp (h : Padded A B A' B' f) :
    (A ⊔ B).ConnectedComponent ⊕ {y : Fin (2 * n') // ¬ ∃ u, f u = y} →
      (A' ⊔ B').ConnectedComponent :=
  Sum.elim (ConnectedComponent.map h.hom) fun y => (A' ⊔ B').connectedComponentMk y.1

private theorem comp_mk (h : Padded A B A' B' f) (u : Fin (2 * n)) :
    h.comp (.inl ((A ⊔ B).connectedComponentMk u)) = (A' ⊔ B').connectedComponentMk (f u) := rfl

private theorem mk_out (h : Padded A B A' B' f) {y : Fin (2 * n')} (hy : ¬ ∃ u, f u = y)
    {x : Fin (2 * n')}
    (hx : (A' ⊔ B').connectedComponentMk x = (A' ⊔ B').connectedComponentMk y) : x = y := by
  rcases h.reach (ConnectedComponent.exact hx) with he | ⟨u, v, hu, hv, -⟩
  · exact he
  · exact absurd ⟨v, hv⟩ hy

private theorem comp_bijective (h : Padded A B A' B' f) : Function.Bijective h.comp := by
  constructor
  · rintro (K | y) (K' | y') he
    · induction K using ConnectedComponent.ind with
      | h u =>
        induction K' using ConnectedComponent.ind with
        | h v => rw [comp_mk, comp_mk, h.mk_eq_iff] at he; rw [he]
    · induction K using ConnectedComponent.ind with
      | h u => exact absurd ⟨u, h.mk_out y'.2 he⟩ y'.2
    · induction K' using ConnectedComponent.ind with
      | h u => exact absurd ⟨u, h.mk_out y.2 he.symm⟩ y.2
    · exact congrArg Sum.inr (Subtype.ext (h.mk_out y'.2 he))
  · intro K
    induction K using ConnectedComponent.ind with
    | h y =>
      by_cases hy : ∃ u, f u = y
      · obtain ⟨u, rfl⟩ := hy
        exact ⟨.inl ((A ⊔ B).connectedComponentMk u), rfl⟩
      · exact ⟨.inr ⟨y, hy⟩, rfl⟩

private theorem size_left (h : Padded A B A' B' f) (K : (A ⊔ B).ConnectedComponent) :
    Nat.card {v // (A' ⊔ B').connectedComponentMk v = h.comp (.inl K)} =
      Nat.card {v // (A ⊔ B).connectedComponentMk v = K} := by
  induction K using ConnectedComponent.ind with
  | h u =>
    symm
    refine Nat.card_eq_of_bijective (fun v => ⟨f v.1, by
      rw [comp_mk, h.mk_eq_iff]; exact v.2⟩) ⟨?_, ?_⟩
    · intro v w he
      exact Subtype.ext (h.inj (congrArg Subtype.val he))
    · rintro ⟨y, hy⟩
      rw [comp_mk] at hy
      rcases h.reach (ConnectedComponent.exact hy) with he | ⟨v, w, hv, hw, hr⟩
      · exact ⟨⟨u, rfl⟩, Subtype.ext he.symm⟩
      · refine ⟨⟨v, ?_⟩, Subtype.ext hv⟩
        rw [← h.inj hw]; exact ConnectedComponent.sound hr

private theorem size_right (h : Padded A B A' B' f) (y : {y : Fin (2 * n') // ¬ ∃ u, f u = y}) :
    Nat.card {v // (A' ⊔ B').connectedComponentMk v = h.comp (.inr y)} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨y.1, rfl⟩⟩⟩
  rw [h.mk_out y.2 a.2, h.mk_out y.2 b.2]

private theorem cycle_left (h : Padded A B A' B' f) (K : (A ⊔ B).ConnectedComponent) :
    IsCycleComponent A' B' (h.comp (.inl K)) ↔ IsCycleComponent A B K := by
  induction K using ConnectedComponent.ind with
  | h u =>
    constructor
    · intro hc v hv
      obtain ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩ := hc (f v) (by rw [comp_mk, h.mk_eq_iff]; exact hv)
      obtain ⟨x, rfl⟩ := h.range_left _ _ hw.symm
      obtain ⟨x', rfl⟩ := h.range_right _ _ hw'.symm
      exact ⟨⟨x, (h.left _ _).mp hw⟩, ⟨x', (h.right _ _).mp hw'⟩⟩
    · intro hc y hy
      rw [comp_mk] at hy
      have hyr : ∃ v, f v = y ∧
          (A ⊔ B).connectedComponentMk v = (A ⊔ B).connectedComponentMk u := by
        rcases h.reach (ConnectedComponent.exact hy) with he | ⟨v, w, hv, hw, hr⟩
        · exact ⟨u, he.symm, rfl⟩
        · refine ⟨v, hv, ?_⟩
          rw [← h.inj hw]; exact ConnectedComponent.sound hr
      obtain ⟨v, rfl, hv⟩ := hyr
      obtain ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩ := hc v hv
      exact ⟨⟨_, (h.left _ _).mpr hw⟩, ⟨_, (h.right _ _).mpr hw'⟩⟩

private theorem cycle_right (h : Padded A B A' B' f) (y : {y : Fin (2 * n') // ¬ ∃ u, f u = y}) :
    ¬ IsCycleComponent A' B' (h.comp (.inr y)) := by
  intro hc
  obtain ⟨⟨w, hw⟩, -⟩ := hc y.1 rfl
  exact y.2 (h.range_left _ _ hw)

/-- **Twice the score grows by the number of added extremities**, at every finite cutoff, when
isolated extremities are added to two graphs. -/
private theorem twiceScore_eq (h : Padded A B A' B' f) (r : ℕ) :
    twiceScore (.finite r) A' B' = twiceScore (.finite r) A B + (2 * n' - 2 * n) := by
  classical
  have key (P : (A' ⊔ B').ConnectedComponent → Prop) :
      Nat.card {K // P K} = Nat.card {K // P (h.comp (.inl K))} +
        Nat.card {y // P (h.comp (.inr y))} := by
    rw [← Nat.card_sum, ← Nat.card_congr (Equiv.subtypeSum (p := fun s => P (h.comp s)))]
    exact (Nat.card_congr
      ((Equiv.ofBijective _ h.comp_bijective).subtypeEquiv fun s => Iff.rfl)).symm
  have hout : Nat.card {y : Fin (2 * n') // ¬ ∃ u, f u = y} = 2 * n' - 2 * n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype, show (Finset.univ.filter fun y => ∃ u, f u = y) =
      Finset.univ.image f by ext y; simp, Finset.card_image_of_injective _ h.inj,
      Finset.card_univ, Fintype.card_fin]
  unfold twiceScore
  simp only
  rw [key (fun K => IsCycleComponent A' B' K ∧ _), key (fun K => IsOddPathComponent A' B' K ∧ _)]
  have h1 : Nat.card {y : {y : Fin (2 * n') // ¬ ∃ u, f u = y} //
      IsCycleComponent A' B' (h.comp (.inr y)) ∧ (Cutoff.finite r).allowsCycle
        (Nat.card {v // (A' ⊔ B').connectedComponentMk v = h.comp (.inr y)})} = 0 := by
    rw [Nat.card_eq_zero]
    exact .inl ⟨fun y => h.cycle_right _ y.2.1⟩
  have h2 : Nat.card {y : {y : Fin (2 * n') // ¬ ∃ u, f u = y} //
      IsOddPathComponent A' B' (h.comp (.inr y)) ∧ (Cutoff.finite r).allowsPath
        (Nat.card {v // (A' ⊔ B').connectedComponentMk v = h.comp (.inr y)} - 1)} =
      2 * n' - 2 * n := by
    rw [← hout]
    refine Nat.card_congr (Equiv.subtypeUnivEquiv fun y => ?_)
    refine ⟨⟨h.cycle_right y, ?_⟩, ?_⟩
    · rw [h.size_right]; exact odd_one
    · rw [h.size_right]; exact Nat.zero_le _
  rw [h1, h2]
  simp only [h.size_left, h.cycle_left, IsOddPathComponent]
  omega

end Padded

/-! ### Cutting each switch into two genes -/

/-- The extremity of the linear instance for the even port `(q, c)`: an end of copy `c` of the gene
`2 q`. -/
def linA (q c : ℕ) : ℕ := 8 * q + 2 * c + 1

/-- The extremity of the linear instance for the odd port `(q, c)`: an end of copy `c` of the gene
`2 q + 1`. -/
def linB (q c : ℕ) : ℕ := 8 * q + 2 * c + 4

/-- The duplicated adjacency list of the linear instance. -/
def linPortList (n : ℕ) (nx : ℕ → ℕ → ℕ × ℕ) : List (ℕ × ℕ) :=
  pairList n linB fun q c => linA (nx q c).1 (nx q c).2

/-- The singular adjacency list of the linear instance: it joins the genes `2 q` and `2 q + 1`. -/
def linLoopList (n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun q => (4 * q + 1, 4 * q + 2)

/-- The linear instance of a map `nx` from the odd to the even ports of `n` switches. -/
def linInstance (n : ℕ) (nx : ℕ → ℕ → ℕ × ℕ) : InstanceData :=
  (List.replicate (2 * n) true, linLoopList n, linPortList n nx)

private theorem familyCount_linInstance (n : ℕ) (nx : ℕ → ℕ → ℕ × ℕ) :
    familyCount (linInstance n nx) = 2 * n := by
  simp [familyCount, linInstance]

section Instance

variable {n : ℕ} {nx pv : ℕ → ℕ → ℕ × ℕ}

local notation "I" => portInstance n nx

local notation "J" => linInstance n nx

variable (n nx) in
/-- The extremity of the linear instance for an extremity of the circular one. -/
private def linMap (x : Fin (2 * (2 * familyCount I))) :
    Fin (2 * (2 * familyCount J)) :=
  ⟨8 * (x.val / 4) + 2 * (x.val / 2 % 2) + 1 + 3 * (x.val % 2), by
    have := x.isLt
    have := familyCount_portInstance n nx
    have := familyCount_linInstance n nx
    omega⟩

private theorem linMap_val (x : Fin (2 * (2 * familyCount I))) : (linMap n nx x).val =
    8 * (x.val / 4) + 2 * (x.val / 2 % 2) + 1 + 3 * (x.val % 2) := rfl

private theorem linMap_injective : Function.Injective (linMap n nx) := by
  intro x y h
  have := congrArg Fin.val h
  rw [linMap_val, linMap_val] at this
  apply Fin.ext
  omega

private theorem lin_dup_adj_iff (x y : Fin (2 * (2 * familyCount J))) : (duplicated J).Adj x y ↔
    ∃ q < n, ∃ c < 2, (x.val = linB q c ∧ y.val = linA (nx q c).1 (nx q c).2) ∨
      (y.val = linB q c ∧ x.val = linA (nx q c).1 (nx q c).2) := by
  unfold duplicated
  exact pairList_adj (fun q c _ _ => by unfold linB linA; omega) x y

private theorem lin_dup_adj_map (hP : PortPerm n nx pv) (x y : Fin (2 * (2 * familyCount I))) :
    (duplicated J).Adj (linMap n nx x) (linMap n nx y) ↔ (duplicated I).Adj x y := by
  rw [dup_adj_iff, lin_dup_adj_iff]
  refine exists_congr fun q => and_congr_right fun hq => exists_congr fun c =>
    and_congr_right fun hc => ?_
  have h := hP.lt q c hq hc
  rw [linMap_val, linMap_val]
  unfold linA linB oddIdx evenIdx
  omega

private theorem lin_dup_range (hP : PortPerm n nx pv) (x y : Fin (2 * (2 * familyCount J)))
    (h : (duplicated J).Adj x y) : ∃ u, linMap n nx u = x := by
  have h1 := familyCount_portInstance n nx
  obtain ⟨q, hq, c, hc, ⟨hx, -⟩ | ⟨-, hx⟩⟩ := (lin_dup_adj_iff x y).mp h
  · refine ⟨⟨4 * q + 2 * c + 1, by omega⟩, Fin.ext ?_⟩
    rw [linMap_val, hx]; unfold linB; simp only; omega
  · have h2 := hP.lt q c hq hc
    refine ⟨⟨4 * (nx q c).1 + 2 * (nx q c).2, by omega⟩, Fin.ext ?_⟩
    rw [linMap_val, hx]; unfold linA; simp only; omega

private theorem lin_singular_adj (x y : Fin (2 * familyCount J)) : (singular J).Adj x y ↔
    x.val / 4 = y.val / 4 ∧
      ((x.val % 4 = 1 ∧ y.val % 4 = 2) ∨ (x.val % 4 = 2 ∧ y.val % 4 = 1)) := by
  have hx := x.isLt
  have hf := familyCount_linInstance n nx
  simp only [singular, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, ne_eq, Fin.ext_iff]
  rw [show (J).2.1 = linLoopList n from rfl]
  simp only [linLoopList, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨-, ⟨q, -, h1, h2⟩ | ⟨q, -, h1, h2⟩⟩ <;> omega
  · rintro ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨by omega, .inl ⟨x.val / 4, by omega, by omega, by omega⟩⟩
    · exact ⟨by omega, .inr ⟨x.val / 4, by omega, by omega, by omega⟩⟩

/-- The states of the switches under a choice on the singular adjacencies of the linear instance. -/
private def linState (c : Resolution (familyCount J)) (q : Fin (familyCount I)) : Bool :=
  c s(⟨4 * q.val + 1, by
      have := q.isLt; have := familyCount_portInstance n nx
      have := familyCount_linInstance n nx; omega⟩,
    ⟨4 * q.val + 2, by
      have := q.isLt; have := familyCount_portInstance n nx
      have := familyCount_linInstance n nx; omega⟩)

private theorem lin_forget (x : Fin (2 * (2 * familyCount I))) :
    (forgetCopy (linMap n nx x)).val = 4 * (x.val / 4) + 1 + x.val % 2 := by
  simp only [forgetCopy, forgetCopyIndex, linMap_val]
  rcases Nat.mod_two_eq_zero_or_one x.val with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (x.val / 2) with h' | h' <;> rw [h, h'] <;> omega

private theorem lin_copy (x : Fin (2 * (2 * familyCount I))) :
    copyLabel (linMap n nx x) = copyLabel x := by
  rw [copyLabel_eq, copyLabel_eq, linMap_val]
  congr 1
  apply propext
  rcases Nat.mod_two_eq_zero_or_one x.val with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (x.val / 2) with h' | h' <;> rw [h, h'] <;> omega

private theorem lin_resolved_map (c : Resolution (familyCount J))
    (x y : Fin (2 * (2 * familyCount I))) :
    (resolved (singular J) c).Adj (linMap n nx x) (linMap n nx y) ↔
      (loopRes (linState c)).Adj x y := by
  simp only [resolved, loopRes_adj]
  rw [lin_singular_adj, lin_forget, lin_forget, lin_copy, lin_copy]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hq : x.val / 4 = y.val / 4 := by omega
    refine ⟨hq, by omega, ?_⟩
    rw [h3]
    unfold linState sq
    congr 1
    rcases Nat.mod_two_eq_zero_or_one x.val with h | h
    · apply Sym2.eq_iff.mpr; left
      constructor <;> apply Fin.ext <;> rw [lin_forget] <;> simp only <;> omega
    · apply Sym2.eq_iff.mpr; right
      constructor <;> apply Fin.ext <;> rw [lin_forget] <;> simp only <;> omega
  · rintro ⟨hq, hs, h3⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [h3]
    unfold linState sq
    congr 1
    rcases Nat.mod_two_eq_zero_or_one x.val with h | h
    · apply Sym2.eq_iff.mpr; left
      constructor <;> apply Fin.ext <;> rw [lin_forget] <;> simp only <;> omega
    · apply Sym2.eq_iff.mpr; right
      constructor <;> apply Fin.ext <;> rw [lin_forget] <;> simp only <;> omega

private theorem lin_resolved_range (c : Resolution (familyCount J))
    (x y : Fin (2 * (2 * familyCount J)))
    (h : (resolved (singular J) c).Adj x y) : ∃ u, linMap n nx u = x := by
  have h1 := familyCount_portInstance n nx
  have h2 := familyCount_linInstance n nx
  have hx := x.isLt
  have h3 := ((lin_singular_adj _ _).mp h.1).2
  simp only [forgetCopy, forgetCopyIndex] at h3
  refine ⟨⟨4 * (x.val / 8) + 2 * (x.val / 2 % 2) + (1 - x.val % 2), by omega⟩, Fin.ext ?_⟩
  rw [linMap_val]
  simp only
  omega

/-- For a port permutation, the matchings of the linear instance are those of the circular one with
isolated extremities added. -/
private theorem lin_padded (hP : PortPerm n nx pv) (c : Resolution (familyCount J)) :
    Padded (loopRes (linState c)) (duplicated I) (resolved (singular J) c) (duplicated J)
      (linMap n nx) where
  inj := linMap_injective
  left := lin_resolved_map c
  right := lin_dup_adj_map hP
  range_left := lin_resolved_range c
  range_right := lin_dup_range hP

private theorem exists_linResolution (σ : Fin (familyCount I) → Bool) :
    ∃ c : Resolution (familyCount J), linState c = σ := by
  have h1 := familyCount_portInstance n nx
  have h2 := familyCount_linInstance n nx
  refine ⟨Sym2.lift ⟨fun a b => σ ⟨min a.val b.val / 4, by have := a.isLt; omega⟩, fun a b => by
    simp [min_comm]⟩, ?_⟩
  funext q
  simp only [linState, Sym2.lift_mk]
  congr 1
  apply Fin.ext
  simp only
  omega

/-- **The linear and the circular instance have the same costs.** For a port permutation, some
resolution of the linear instance costs at most `b` at a finite cutoff exactly when some resolution
of the circular one does. -/
theorem lin_cost_iff (hP : PortPerm n nx pv) (r : ℕ) (b : ℤ) :
    (∃ c, resolutionCost (.finite r) J c ≤ b) ↔ ∃ c, resolutionCost (.finite r) I c ≤ b := by
  have h1 := familyCount_portInstance n nx
  have h2 := familyCount_linInstance n nx
  have key (c : Resolution (familyCount J)) (c' : Resolution (familyCount I))
      (h : linState c = stateOf c') :
      resolutionCost (.finite r) J c = resolutionCost (.finite r) I c' := by
    unfold resolutionCost
    rw [(lin_padded hP c).twiceScore_eq r, h, resolved_loop I (by rw [h1]; rfl) c']
    push_cast
    omega
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨c', hc'⟩ := exists_resolution (linState c)
    exact ⟨c', by rw [← key c c' hc'.symm]; exact hc⟩
  · rintro ⟨c', hc'⟩
    obtain ⟨c, hc⟩ := exists_linResolution (nx := nx) (stateOf c')
    exact ⟨c, by rw [key c c' hc]; exact hc'⟩

/-- A genome in which each gene has a telomere among its two ends has a linear layout. -/
private theorem hasLayout_linear {n : ℕ} {G : SimpleGraph (Fin (2 * n))}
    (h : ∀ u v : Fin (2 * n), u.val / 2 = v.val / 2 → u ≠ v → IsTelomere G u ∨ IsTelomere G v) :
    HasLayout .linear G := by
  intro u
  have hu := u.isLt
  let v : Fin (2 * n) := ⟨if u.val % 2 = 0 then u.val + 1 else u.val - 1, by split_ifs <;> omega⟩
  have hv : v.val = if u.val % 2 = 0 then u.val + 1 else u.val - 1 := rfl
  have h2 : u.val / 2 = v.val / 2 := by rw [hv]; split_ifs <;> omega
  have hne : u ≠ v := by
    intro he
    have := congrArg Fin.val he
    rw [hv] at this
    split_ifs at this <;> omega
  rcases h u v h2 hne with ht | ht
  · exact ⟨u, ht, Reachable.refl u⟩
  · refine ⟨v, ht, Adj.reachable (.inr ?_)⟩
    rw [geneLinks, fromRel_adj]
    exact ⟨hne, .inl h2⟩

/-- **The linear instance of a port permutation is well formed with linear layout.** -/
theorem wellFormed_linInstance (hP : PortPerm n nx pv) : WellFormed .linear J := by
  have hf := familyCount_linInstance n nx
  have hnd : (linPortList n nx).Nodup := nodup_pairList (p := 0)
    (fun _ _ => by unfold linB; omega) (fun _ _ => by unfold linA; omega)
    (fun _ _ _ _ _ _ h => by unfold linB at h; omega)
  refine ⟨fun b hb => List.eq_of_mem_replicate hb, ⟨?_, ?_⟩, ⟨hnd, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact List.Nodup.map (fun a b h => by simp only [Prod.mk.injEq] at h; omega) List.nodup_range
  · intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    rw [List.mem_range] at hq
    constructor <;> simp only <;> omega
  · intro e he
    obtain ⟨q, hq, c, hc, rfl⟩ := mem_pairList.mp he
    have := hP.lt q c hq hc
    simp only [linB, linA]
    constructor <;> omega
  · intro u v w hv hw
    rw [lin_singular_adj] at hv hw
    apply Fin.ext
    omega
  · intro u v w hv hw
    obtain ⟨u', rfl⟩ := lin_dup_range hP _ _ hv
    obtain ⟨v', rfl⟩ := lin_dup_range hP _ _ hv.symm
    obtain ⟨w', rfl⟩ := lin_dup_range hP _ _ hw.symm
    rw [lin_dup_adj_map hP] at hv hw
    rw [(alternating_portInstance hP).genome _ _ _ hv hw]
  · refine hasLayout_linear fun u v huv hne => ?_
    have hne' := Fin.val_ne_of_ne hne
    by_cases h : u.val % 4 = 0 ∨ u.val % 4 = 3
    · left; rintro ⟨w, hw⟩
      rw [lin_singular_adj] at hw; omega
    · right; rintro ⟨w, hw⟩
      rw [lin_singular_adj] at hw; omega
  · refine hasLayout_linear fun u v huv hne => ?_
    have hne' := Fin.val_ne_of_ne hne
    have key (x : Fin (2 * (2 * familyCount J))) (hx : ¬ IsTelomere (duplicated J) x) :
        x.val % 8 = 1 ∨ x.val % 8 = 3 ∨ x.val % 8 = 4 ∨ x.val % 8 = 6 := by
      unfold IsTelomere at hx
      rw [not_not] at hx
      obtain ⟨w, hw⟩ := hx
      obtain ⟨q, hq, c, hc, ⟨h1, -⟩ | ⟨-, h1⟩⟩ := (lin_dup_adj_iff x w).mp hw
      · unfold linB at h1; omega
      · have := hP.lt q c hq hc
        unfold linA at h1; omega
    by_contra hcon
    rw [not_or] at hcon
    have h1 := key u hcon.1
    have h2 := key v hcon.2
    omega

end Instance

end Cslib.Bioinformatics.SigmaKDoubleDistance.Internal
