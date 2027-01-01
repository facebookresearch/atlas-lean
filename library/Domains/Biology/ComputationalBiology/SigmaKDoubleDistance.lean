/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Rearrangement.DCJDistance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Breakpoint double distance

At cutoff two, the only components that score are shared edges and isolated vertices.
The two copies of either end of a singular adjacency allow at most two matching edges in
its square. If there are two, they force the same choice, so one resolution realises
all the available matches at once.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance

open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)
open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
  (IsCycleComponent IsOddPathComponent numCycles numOddPaths)

/-- A finite cutoff is indexed by $r$, meaning $k = 2(r + 1)$. The unbounded cutoff
is the double-cut-and-join case. -/
inductive Cutoff
  | finite (r : ℕ)
  | unbounded

/-- Restrictions on both inputs. The unrestricted case allows any mixture of linear and
circular chromosomes, including either pure case. -/
inductive Layout
  | linear
  | circular
  | unrestricted

/-- The family count in unary, then the undirected adjacency lists of the singular and the
duplicated genome. Family $g$ has extremities $2g$ and $2g+1$; the duplicated alphabet
uses gene indices $2g$ and $2g+1$ for its two copies. -/
abbrev InstanceData := List Bool × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- The number of families in the singular genome, including genes with no adjacencies. -/
def familyCount (i : InstanceData) : ℕ := i.1.length

/-- The matching of the singular input. -/
def singular (i : InstanceData) : SimpleGraph (Fin (2 * familyCount i)) :=
  Cslib.Complexity.Karp.edgeGraph _ i.2.1

/-- The matching of the labeled duplicated input. -/
def duplicated (i : InstanceData) : SimpleGraph (Fin (2 * (2 * familyCount i))) :=
  Cslib.Complexity.Karp.edgeGraph _ i.2.2

/-- Join the head and tail of each gene. Chromosomes are the components after adding
these gene links to the adjacency matching. -/
def geneLinks (n : ℕ) : SimpleGraph (Fin (2 * n)) :=
  SimpleGraph.fromRel fun u v => u.val / 2 = v.val / 2

/-- An extremity without an incident adjacency is a telomere. -/
def IsTelomere {V : Type*} (G : SimpleGraph V) (v : V) : Prop := ¬ ∃ w, G.Adj v w

/-- A circular genome has no telomeres. In a linear genome each chromosome contains a
telomere. Neither condition requires any graph component to have more than one gene. -/
def HasLayout {n : ℕ} (layout : Layout) (G : SimpleGraph (Fin (2 * n))) : Prop :=
  match layout with
  | .linear => ∀ u, ∃ v, IsTelomere G v ∧ (G ⊔ geneLinks n).Reachable u v
  | .circular => ∀ u, ¬ IsTelomere G u
  | .unrestricted => True

/-- Each edge is listed in increasing order and at most once, with endpoints in range.
The list order is otherwise arbitrary. -/
def IsAdjacencyList (vertices : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < e.2 ∧ e.2 < vertices

/-- The lists encode two genuine matchings in the specified chromosome class. -/
def WellFormed (layout : Layout) (i : InstanceData) : Prop :=
  (∀ b ∈ i.1, b = true) ∧
  IsAdjacencyList (2 * familyCount i) i.2.1 ∧
  IsAdjacencyList (4 * familyCount i) i.2.2 ∧
  IsGenome (singular i) ∧ IsGenome (duplicated i) ∧
  HasLayout layout (singular i) ∧ HasLayout layout (duplicated i)

/-- Forget the copy index of a raw extremity number, retaining its family and end. -/
def forgetCopyIndex (index : ℕ) : ℕ := 2 * (index / 4) + index % 2

/-- Forget the copy index, preserving the family and the head/tail index. -/
def forgetCopy {n : ℕ} (v : Fin (2 * (2 * n))) : Fin (2 * n) :=
  ⟨forgetCopyIndex v.val, by unfold forgetCopyIndex; have := v.isLt; omega⟩

/-- The two copies of a gene are consecutive in the labeled alphabet. Return `true`
for an extremity of the second copy. -/
def copyLabel {n : ℕ} (v : Fin (2 * (2 * n))) : Bool := v.val / 2 % 2 == 1

/-- A resolution chooses the parallel (`false`) or switched (`true`) pair of edges
of each lifted adjacency square. Choices at nonedges have no effect. -/
abbrev Resolution (n : ℕ) := Sym2 (Fin (2 * n)) → Bool

/-- Lift each singular adjacency to two disjoint edges according to the square's choice.
The definition does not link, or otherwise consume, copies of singular telomeres. -/
def resolved {n : ℕ} (G : SimpleGraph (Fin (2 * n))) (choose : Resolution n) :
    SimpleGraph (Fin (2 * (2 * n))) where
  Adj u v := G.Adj (forgetCopy u) (forgetCopy v) ∧
    (copyLabel u != copyLabel v) = choose s(forgetCopy u, forgetCopy v)
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    rw [← Sym2.eq_swap (a := forgetCopy u) (b := forgetCopy v)]
    have hcomm : (copyLabel v != copyLabel u) = (copyLabel u != copyLabel v) := by
      cases copyLabel u <;> cases copyLabel v <;> rfl
    exact hcomm.trans h.2⟩
  loopless := ⟨fun u h => G.loopless.irrefl (forgetCopy u) h.1⟩

/-- The cutoff for cycle lengths, without bound in the double-cut-and-join case. -/
def Cutoff.allowsCycle (k : Cutoff) (length : ℕ) : Prop :=
  match k with
  | .finite r => length ≤ 2 * (r + 1)
  | .unbounded => True

/-- The length bound on paths already known to have even edge count. At finite $k$,
the longest admitted path has length $k-2$. -/
def Cutoff.allowsPath (k : Cutoff) (length : ℕ) : Prop :=
  match k with
  | .finite r => length ≤ 2 * r
  | .unbounded => True

/-- Twice the sigma-k score of the alternating breakpoint graph of two matchings.
Use the existing DCJ component classes: a shared adjacency is a two-edge cycle;
a noncycle with an odd number of vertices is a path with an even number of edges.
This includes isolated common telomeres as paths of length zero. -/
noncomputable def twiceScore {n : ℕ} (k : Cutoff) (A B : SimpleGraph (Fin (2 * n))) : ℕ :=
  match k with
  | .unbounded => 2 * numCycles A B + numOddPaths A B
  | .finite r =>
    let vertices (K : (A ⊔ B).ConnectedComponent) :=
      Nat.card {v // (A ⊔ B).connectedComponentMk v = K}
    2 * Nat.card {K : (A ⊔ B).ConnectedComponent // IsCycleComponent A B K ∧
      (Cutoff.finite r).allowsCycle (vertices K)} +
    Nat.card {K : (A ⊔ B).ConnectedComponent // IsOddPathComponent A B K ∧
      (Cutoff.finite r).allowsPath (vertices K - 1)}

/-- Twice the distance for a chosen resolution. There are twice as many genes after
whole-genome duplication. Using integers here avoids truncating a subtraction. -/
noncomputable def resolutionCost (k : Cutoff) (i : InstanceData)
    (choose : Resolution (familyCount i)) : ℤ :=
  4 * (familyCount i : ℤ) - twiceScore k (resolved (singular i) choose) (duplicated i)

/-- An optimal doubled distance is the cost of a resolution that is no worse than every
other resolution. This describes the value problem, not a decision language. -/
def IsOptimum (k : Cutoff) (i : InstanceData) (d : ℤ) : Prop :=
  (∃ choose, resolutionCost k i choose = d) ∧ ∀ choose, d ≤ resolutionCost k i choose

open Classical in
/-- Twice the breakpoint double-distance formula: subtract twice the common adjacency
multiplicity and the common telomere multiplicity from $4n$, where $n$ is the number of
families. The original adjacency of the singular input has multiplicity two; the
duplicated input is counted after forgetting labels. Each labeled telomere of the latter
contributes exactly when its unlabeled extremity is a telomere of the singular input. -/
noncomputable def twiceBreakpointFormula (i : InstanceData) : ℤ :=
  let unlabel (e : ℕ × ℕ) :=
    let a := forgetCopyIndex e.1
    let b := forgetCopyIndex e.2
    (min a b, max a b)
  let edges := i.2.2.map unlabel
  let adjacencies := (i.2.1.map fun e => min 2 (edges.count e)).sum
  let telomeres := Nat.card {v : Fin (2 * (2 * familyCount i)) //
    IsTelomere (singular i) (forgetCopy v) ∧ IsTelomere (duplicated i) v}
  4 * (familyCount i : ℤ) - 2 * (adjacencies : ℤ) - (telomeres : ℤ)

open SimpleGraph Finset

section Components

variable {n : ℕ} {A B : SimpleGraph (Fin (2 * n))}

private abbrev Shared (A B : SimpleGraph (Fin (2 * n))) :=
  {p : Fin (2 * n) × Fin (2 * n) // p.1 < p.2 ∧ A.Adj p.1 p.2 ∧ B.Adj p.1 p.2}

private noncomputable def size {G : SimpleGraph (Fin (2 * n))} (K : G.ConnectedComponent) : ℕ :=
  Nat.card {v // G.connectedComponentMk v = K}

-- A property preserved across edges holds on the entire component of a starting vertex.
private lemma propagate {G : SimpleGraph (Fin (2 * n))} {u v : Fin (2 * n)}
    (h : G.connectedComponentMk v = G.connectedComponentMk u) {P : Fin (2 * n) → Prop}
    (hu : P u) (step : ∀ x y, P x → G.Adj x y → P y) : P v := by
  have hr := (reachable_iff_reflTransGen u v).mp (ConnectedComponent.exact h.symm)
  clear h
  induction hr with
  | refl => exact hu
  | tail _ a ih => exact step _ _ ih a

private lemma shared_component (hA : IsGenome A) (hB : IsGenome B)
    {u v : Fin (2 * n)} (ha : A.Adj u v) (hb : B.Adj u v) {x : Fin (2 * n)}
    (hx : (A ⊔ B).connectedComponentMk x = (A ⊔ B).connectedComponentMk u) :
    x = u ∨ x = v := by
  refine propagate hx (P := fun y => y = u ∨ y = v) (.inl rfl) ?_
  rintro _ y (rfl | rfl) hy
  · exact .inr ((sup_adj _ _ _ _ |>.mp hy).elim (fun h => hA _ _ _ h ha) (fun h => hB _ _ _ h hb))
  · exact .inl ((sup_adj _ _ _ _ |>.mp hy).elim (fun h => hA _ _ _ h ha.symm)
      (fun h => hB _ _ _ h hb.symm))

private lemma shared_cycle (hA : IsGenome A) (hB : IsGenome B) (p : Shared A B) :
    IsCycleComponent A B ((A ⊔ B).connectedComponentMk p.val.1) ∧
      size ((A ⊔ B).connectedComponentMk p.val.1) ≤ 2 := by
  classical
  obtain ⟨⟨u, v⟩, _, ha, hb⟩ := p
  have ht := @shared_component _ A B hA hB u v ha hb
  constructor
  · intro x hx
    rcases ht hx with rfl | rfl
    · exact ⟨⟨_, ha⟩, _, hb⟩
    · exact ⟨⟨_, ha.symm⟩, _, hb.symm⟩
  · rw [size, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (card_le_card (t := {u, v}) ?_).trans card_le_two
    intro x hx
    simpa only [mem_insert, mem_singleton] using ht (mem_filter.mp hx).2

private lemma cycles_eq_shared (hA : IsGenome A) (hB : IsGenome B) :
    Nat.card {K : (A ⊔ B).ConnectedComponent // IsCycleComponent A B K ∧ size K ≤ 2} =
      Nat.card (Shared A B) := by
  classical
  symm
  refine Nat.card_eq_of_bijective
    (fun p => ⟨(A ⊔ B).connectedComponentMk p.val.1, shared_cycle hA hB p⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨u, v⟩, huv, ha, hb⟩ ⟨⟨x, y⟩, hxy, hc, _⟩ he
    dsimp only at huv hxy hc ha hb
    have hx : (A ⊔ B).connectedComponentMk x = (A ⊔ B).connectedComponentMk u :=
      (congrArg Subtype.val he).symm
    rcases shared_component hA hB ha hb hx with rfl | rfl
    · exact Subtype.ext (Prod.ext rfl (hA _ _ _ ha hc))
    · rw [hA _ _ _ hc ha.symm] at hxy
      exact (lt_asymm huv hxy).elim
  · rintro ⟨K, hK, hs⟩
    obtain ⟨u, hu⟩ := K.nonempty_supp
    rw [ConnectedComponent.mem_supp_iff] at hu
    obtain ⟨⟨v, ha⟩, w, hb⟩ := hK u hu
    have hv := (ConnectedComponent.connectedComponentMk_eq_of_adj
      (show (A ⊔ B).Adj u v from Or.inl ha)).symm.trans hu
    have hw := (ConnectedComponent.connectedComponentMk_eq_of_adj
      (show (A ⊔ B).Adj u w from Or.inr hb)).symm.trans hu
    have hvw : v = w := by
      by_contra h
      rw [size, Nat.card_eq_fintype_card, Fintype.card_subtype] at hs
      exact hs.not_gt (two_lt_card_iff.mpr ⟨u, v, w, mem_filter.mpr ⟨mem_univ _, hu⟩,
        mem_filter.mpr ⟨mem_univ _, hv⟩, mem_filter.mpr ⟨mem_univ _, hw⟩, ha.ne, hb.ne, h⟩)
    subst w
    rcases ha.ne.lt_or_gt with h | h
    · exact ⟨⟨(u, v), h, ha, hb⟩, Subtype.ext hu⟩
    · exact ⟨⟨(v, u), h, ha.symm, hb.symm⟩, Subtype.ext hv⟩

private lemma isolated_component {u x : Fin (2 * n)} (ha : IsTelomere A u)
    (hb : IsTelomere B u)
    (hx : (A ⊔ B).connectedComponentMk x = (A ⊔ B).connectedComponentMk u) : x = u := by
  refine propagate hx (P := fun y => y = u) rfl ?_
  rintro _ y rfl h
  exact ((sup_adj _ _ _ _ |>.mp h).elim (fun a => ha ⟨y, a⟩) (fun b => hb ⟨y, b⟩)).elim

private lemma singleton_path {u : Fin (2 * n)} (ha : IsTelomere A u) (hb : IsTelomere B u) :
    IsOddPathComponent A B ((A ⊔ B).connectedComponentMk u) ∧
      size ((A ⊔ B).connectedComponentMk u) ≤ 1 := by
  classical
  have hs : size ((A ⊔ B).connectedComponentMk u) = 1 := by
    rw [size, Nat.card_eq_fintype_card, Fintype.card_subtype, card_eq_one]
    refine ⟨u, ?_⟩
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨isolated_component ha hb, fun h => congrArg _ h⟩
  unfold size at hs
  exact ⟨⟨fun hc => ha (hc _ rfl).1, hs.symm ▸ odd_one⟩, hs.le⟩

private lemma paths_eq_telomeres (A B : SimpleGraph (Fin (2 * n))) :
    Nat.card {K : (A ⊔ B).ConnectedComponent // IsOddPathComponent A B K ∧ size K ≤ 1} =
      Nat.card {v // IsTelomere A v ∧ IsTelomere B v} := by
  classical
  symm
  refine Nat.card_eq_of_bijective
    (fun v => ⟨(A ⊔ B).connectedComponentMk v.val, singleton_path v.property.1 v.property.2⟩)
    ⟨fun _ v h => Subtype.ext (isolated_component v.property.1 v.property.2
      (congrArg Subtype.val h)), ?_⟩
  rintro ⟨K, _, hs⟩
  obtain ⟨u, hu⟩ := K.nonempty_supp
  rw [ConnectedComponent.mem_supp_iff] at hu
  rw [size, Nat.card_eq_fintype_card, Fintype.card_subtype, card_le_one_iff] at hs
  have ht (v) (h : (A ⊔ B).Adj u v) : False :=
    h.ne (hs (mem_filter.mpr ⟨mem_univ _, hu⟩) (mem_filter.mpr ⟨mem_univ _,
      (ConnectedComponent.connectedComponentMk_eq_of_adj h).symm.trans hu⟩))
  exact ⟨⟨u, fun ⟨v, h⟩ => ht v (.inl h), fun ⟨v, h⟩ => ht v (.inr h)⟩, Subtype.ext hu⟩

private lemma score_two (hA : IsGenome A) (hB : IsGenome B) :
    twiceScore (.finite 0) A B = 2 * Nat.card (Shared A B) +
      Nat.card {v // IsTelomere A v ∧ IsTelomere B v} := by
  rw [← cycles_eq_shared hA hB, ← paths_eq_telomeres]
  unfold twiceScore Cutoff.allowsPath Cutoff.allowsCycle size
  simp only [Nat.mul_zero, Nat.le_zero, Nat.sub_eq_zero_iff_le, zero_add, mul_one]

end Components

section Copies

variable {n : ℕ} {G : SimpleGraph (Fin (2 * n))} {B : SimpleGraph (Fin (2 * (2 * n)))}

private lemma copy_ext {u v : Fin (2 * (2 * n))} (hf : forgetCopy u = forgetCopy v)
    (hc : copyLabel u = copyLabel v) : u = v := by
  have h := congrArg Fin.val hf
  simp only [forgetCopy, forgetCopyIndex] at h
  rw [copyLabel, copyLabel, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq] at hc
  omega

private lemma copy_exists (u : Fin (2 * n)) (b : Bool) :
    ∃ v : Fin (2 * (2 * n)), forgetCopy v = u ∧ copyLabel v = b := by
  refine ⟨⟨4 * (u.val / 2) + 2 * b.toNat + u.val % 2, by cases b <;> simp <;> omega⟩, ?_, ?_⟩
  · apply Fin.ext
    cases b <;> simp [forgetCopy, forgetCopyIndex] <;> omega
  · cases b <;> simp [copyLabel] <;> omega

private lemma resolved_genome (hG : IsGenome G) (c : Resolution n) : IsGenome (resolved G c) := by
  rintro u v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
  have h := hG _ _ _ hv hw
  rw [h] at hv'
  apply copy_ext h
  have he := hv'.trans hw'.symm
  revert he
  cases copyLabel u <;> simp

private lemma resolved_telomere (c : Resolution n) (u : Fin (2 * (2 * n))) :
    IsTelomere (resolved G c) u ↔ IsTelomere G (forgetCopy u) := by
  constructor
  · rintro h ⟨v, hv⟩
    obtain ⟨w, hw, hc⟩ := copy_exists v (copyLabel u ^^ c s(forgetCopy u, v))
    apply h
    refine ⟨w, ?_, ?_⟩
    · rwa [hw]
    · rw [hw, hc, Bool.bne_eq_xor]
      simp
  · rintro h ⟨v, hv⟩
    exact h ⟨_, hv.1⟩

-- In one square, sharing either endpoint forces two edges of B to be identical.
-- Otherwise both labels change, which also preserves the switch bit.
private lemma same_switch (hB : IsGenome B) {u v x y : Fin (2 * (2 * n))}
    (hu : B.Adj u v) (hx : B.Adj x y) (h₁ : forgetCopy u = forgetCopy x)
    (h₂ : forgetCopy v = forgetCopy y) :
    (copyLabel u != copyLabel v) = (copyLabel x != copyLabel y) := by
  by_cases h : copyLabel u = copyLabel x
  · obtain rfl := copy_ext h₁ h
    rw [hB _ _ _ hu hx]
  by_cases k : copyLabel v = copyLabel y
  · obtain rfl := copy_ext h₂ k
    rw [hB _ _ _ hu.symm hx.symm]
  revert h k
  cases copyLabel u <;> cases copyLabel v <;> cases copyLabel x <;> cases copyLabel y <;> decide

open Classical in
private noncomputable def preferred (B : SimpleGraph (Fin (2 * (2 * n)))) : Resolution n :=
  fun e => decide (∃ x y, B.Adj x y ∧ s(forgetCopy x, forgetCopy y) = e ∧ copyLabel x ≠ copyLabel y)

private lemma preferred_adj (hB : IsGenome B) {u v : Fin (2 * (2 * n))}
    (h : B.Adj u v) (hg : G.Adj (forgetCopy u) (forgetCopy v)) :
    (resolved G (preferred B)).Adj u v := by
  classical
  refine ⟨hg, ?_⟩
  rw [preferred, Bool.eq_iff_iff, decide_eq_true_eq, bne_iff_ne]
  refine ⟨fun hn => ⟨u, v, h, rfl, hn⟩, ?_⟩
  rintro ⟨x, y, hxy, he, hn⟩
  apply bne_iff_ne.mp
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [← same_switch hB hxy h h₁ h₂]
    exact bne_iff_ne.mpr hn
  · rw [← same_switch hB hxy.symm h h₂ h₁]
    exact bne_iff_ne.mpr hn.symm

end Copies

private def ordered (a b : ℕ) := (min a b, max a b)

private def project (e : ℕ × ℕ) := ordered (forgetCopyIndex e.1) (forgetCopyIndex e.2)

-- Only duplicated edges whose projections occur in the singular list can score.
private def eligible (i : InstanceData) : Finset (ℕ × ℕ) :=
  i.2.2.toFinset.filter fun e => project e ∈ i.2.1

private lemma mem_eligible {i : InstanceData} {e : ℕ × ℕ} :
    e ∈ eligible i ↔ e ∈ i.2.2 ∧ project e ∈ i.2.1 := by
  simp [eligible]

private lemma ordered_adj {m : ℕ} {es : List (ℕ × ℕ)} (hs : IsAdjacencyList m es)
    (u v : Fin m) : (Cslib.Complexity.Karp.edgeGraph m es).Adj u v ↔
      ordered u.val v.val ∈ es := by
  rw [Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · have ht := (hs.2 _ h).1.le
      rwa [ordered, min_eq_left ht, max_eq_right ht]
    · have ht := (hs.2 _ h).1.le
      rwa [ordered, min_eq_right ht, max_eq_left ht]
  · intro h
    have ht := (hs.2 _ h).1
    unfold ordered at h ht
    simp only at ht
    refine ⟨by omega, ?_⟩
    rcases le_total u.val v.val with hl | hl
    · left
      rwa [min_eq_left hl, max_eq_right hl] at h
    · right
      rwa [min_eq_right hl, max_eq_left hl] at h

variable {i : InstanceData}

private lemma endpoints (hi : WellFormed .unrestricted i) {e : ℕ × ℕ} (he : e ∈ i.2.2) :
    ∃ u v, u < v ∧ (duplicated i).Adj u v ∧ (u.val, v.val) = e := by
  obtain ⟨hlt, hb⟩ := hi.2.2.1.2 _ he
  refine ⟨⟨e.1, by omega⟩, ⟨e.2, by omega⟩, hlt, ⟨?_, Or.inl he⟩, rfl⟩
  exact ne_of_lt (show (⟨e.1, by omega⟩ : Fin (2 * (2 * familyCount i))) < ⟨e.2, by omega⟩ from hlt)

-- Orient an edge by its projection, not by its raw endpoints: forgetting the copy
-- index can reverse the order of the two ends of a gene.
private def firstCopy (e : ℕ × ℕ) : Bool :=
  let a := if forgetCopyIndex e.1 ≤ forgetCopyIndex e.2 then e.1 else e.2
  a / 2 % 2 == 1

private lemma orient (hi : WellFormed .unrestricted i) {e : ℕ × ℕ} (he : e ∈ i.2.2) :
    ∃ u v, (duplicated i).Adj u v ∧ (forgetCopy u).val = (project e).1 ∧
      copyLabel u = firstCopy e ∧ ordered u.val v.val = e := by
  obtain ⟨u, v, huv, h, rfl⟩ := endpoints hi he
  have ht : u.val ≤ v.val := huv.le
  by_cases hle : forgetCopyIndex u.val ≤ forgetCopyIndex v.val
  · refine ⟨u, v, h, ?_⟩
    simp [project, ordered, forgetCopy, copyLabel, firstCopy, hle, min_eq_left ht, max_eq_right ht]
  · refine ⟨v, u, h.symm, ?_⟩
    simp [project, ordered, forgetCopy, copyLabel, firstCopy, hle, min_eq_right (le_of_not_ge hle),
      min_eq_right ht, max_eq_left ht]

private lemma fiber_bound (hi : WellFormed .unrestricted i) (p : ℕ × ℕ) :
    #{e ∈ i.2.2.toFinset | project e = p} ≤ 2 := by
  have hB := hi.2.2.2.2.1
  rw [← Fintype.card_bool, ← card_univ]
  refine card_le_card_of_injOn firstCopy (fun _ _ => mem_univ _) ?_
  intro e he f hf h
  obtain ⟨he, hp⟩ := mem_filter.mp he
  obtain ⟨hf, hq⟩ := mem_filter.mp hf
  obtain ⟨u, v, ha, hu, hc, heq⟩ := orient hi (List.mem_toFinset.mp he)
  obtain ⟨x, y, hb, hx, hd, hfe⟩ := orient hi (List.mem_toFinset.mp hf)
  rw [hp] at hu
  rw [hq] at hx
  obtain rfl := copy_ext (Fin.ext (hu.trans hx.symm)) (hc.trans (h.trans hd.symm))
  rw [← heq, ← hfe, hB _ _ _ ha hb]

private lemma eligible_card (hi : WellFormed .unrestricted i) :
    (eligible i).card = (i.2.1.map fun p => min 2 ((i.2.2.map project).count p)).sum := by
  have hm : Set.MapsTo project (eligible i) i.2.1.toFinset :=
    fun _ h => List.mem_toFinset.mpr (mem_eligible.mp h).2
  rw [card_eq_sum_card_fiberwise hm, ← List.sum_toFinset _ hi.2.1.1]
  refine sum_congr rfl fun p hp => ?_
  have hf : {e ∈ eligible i | project e = p} = {e ∈ i.2.2.toFinset | project e = p} := by
    ext e
    simp only [mem_filter, mem_eligible, List.mem_toFinset]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ List.mem_toFinset.mp hp⟩, h.2⟩⟩
  have hc : (i.2.2.map project).count p = #{e ∈ i.2.2.toFinset | project e = p} := by
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hi.2.2.1.1.filter _), List.toFinset_filter]
    simp only [Function.comp_apply, beq_iff_eq]
  rw [hf, hc, min_eq_right (fiber_bound hi p)]

private abbrev Matches (i : InstanceData) (c : Resolution (familyCount i)) :=
  Shared (resolved (singular i) c) (duplicated i)

private def toEligible (hi : WellFormed .unrestricted i) (c : Resolution (familyCount i))
    (p : Matches i c) : ↥(eligible i) := by
  obtain ⟨⟨u, v⟩, huv, ha, hb⟩ := p
  refine ⟨(u.val, v.val), mem_eligible.mpr ⟨?_, ?_⟩⟩
  · have hs : IsAdjacencyList (2 * (2 * familyCount i)) i.2.2 := by
      rw [show 2 * (2 * familyCount i) = 4 * familyCount i by omega]
      exact hi.2.2.1
    have hm := (ordered_adj hs u v).mp hb
    have h : u.val ≤ v.val := huv.le
    rwa [ordered, min_eq_left h, max_eq_right h] at hm
  · exact (ordered_adj hi.2.1 (forgetCopy u) (forgetCopy v)).mp ha.1

private lemma toEligible_injective (hi : WellFormed .unrestricted i)
    (c : Resolution (familyCount i)) : Function.Injective (toEligible hi c) := by
  rintro ⟨⟨u, v⟩, _⟩ ⟨⟨x, y⟩, _⟩ h
  have he : (u.val, v.val) = (x.val, y.val) := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he)))

private lemma preferred_surjective (hi : WellFormed .unrestricted i) :
    Function.Surjective (toEligible hi (preferred (duplicated i))) := by
  rintro ⟨e, he⟩
  obtain ⟨hm, hp⟩ := mem_eligible.mp he
  obtain ⟨u, v, huv, hb, rfl⟩ := endpoints hi hm
  have hg : (singular i).Adj (forgetCopy u) (forgetCopy v) :=
    (ordered_adj hi.2.1 _ _).mpr hp
  exact ⟨⟨(u, v), huv, preferred_adj hi.2.2.2.2.1 hb hg, hb⟩, rfl⟩

private lemma cost_eq (hi : WellFormed .unrestricted i) (c : Resolution (familyCount i)) :
    resolutionCost (.finite 0) i c = 4 * (familyCount i : ℤ) - 2 * (Nat.card (Matches i c) : ℤ) -
      (Nat.card {v // IsTelomere (singular i) (forgetCopy v) ∧
        IsTelomere (duplicated i) v} : ℤ) := by
  have ht : Nat.card {v // IsTelomere (resolved (singular i) c) v ∧ IsTelomere (duplicated i) v} =
      Nat.card {v // IsTelomere (singular i) (forgetCopy v) ∧ IsTelomere (duplicated i) v} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_congr_left' (resolved_telomere c _))
  rw [resolutionCost, score_two (resolved_genome hi.2.2.2.1 c) hi.2.2.2.2.1, ht]
  simp only [Matches, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sub_sub]

/-- **Breakpoint double distance.** Suppose the singular and duplicated genomes in `i` are
well formed (`WellFormed .unrestricted i`), with no restriction on chromosome layout.
The family count $n$ is encoded by $n$ true bits, and each adjacency list describes a
matching with distinct, in-range edges written smaller endpoint first.

At cutoff $k = 2$, some resolution attains `twiceBreakpointFormula i` and none costs less.
This value is already twice the minimum distance: $4n - 2a - t$. After forgetting copy labels,
$a$ counts duplicated adjacencies that occur in the singular genome (at most two per singular
adjacency), and $t$ counts duplicated telomeres that remain telomeres in the singular genome.

Source: Cunha et al., arXiv:2411.01691, Section 2.2 (breakpoint double distance). -/
theorem breakpoint_formula (i : InstanceData) (hi : WellFormed .unrestricted i) :
    IsOptimum (.finite 0) i (twiceBreakpointFormula i) := by
  have hcard : Nat.card ↥(eligible i) =
      (i.2.1.map fun p => min 2 ((i.2.2.map project).count p)).sum := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, eligible_card hi]
  unfold IsOptimum twiceBreakpointFormula
  dsimp only
  constructor
  · refine ⟨preferred (duplicated i), ?_⟩
    rw [cost_eq hi, Nat.card_eq_of_bijective (toEligible hi (preferred (duplicated i)))
      ⟨toEligible_injective hi _, preferred_surjective hi⟩, hcard]
    rfl
  · intro c
    have h := Nat.card_le_card_of_injective _ (toEligible_injective hi c)
    rw [hcard] at h
    rw [cost_eq hi]
    unfold project ordered at h
    omega

end Cslib.Bioinformatics.SigmaKDoubleDistance
