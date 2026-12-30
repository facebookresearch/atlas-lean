/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Scores from vertex labels

Let `A` and `B` be graphs on the `2 n` extremities of `n` genes. A labelling of the extremities that
is constant along the edges of both splits them into unions of components of `A ⊔ B`. Count `2` for
each class of at most `2 (r + 1)` extremities that all have partners in both graphs, and `1` for
each other class with an odd number, at most `2 r + 1`, of extremities. If `A` is a genome, this
gives at most twice the score of `A` and `B` at cutoff `.finite r`. For any `A` and `B`, some
labelling gives at least twice the score.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance.Internal

open SimpleGraph Finset
open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)
open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
  (IsCycleComponent IsOddPathComponent)

variable {n : ℕ} {A B : SimpleGraph (Fin (2 * n))} {r : ℕ}

/-- The extremities with label `t`. -/
def labelClass (c : Fin (2 * n) → ℕ) (t : ℕ) : Finset (Fin (2 * n)) := univ.filter fun v => c v = t

/-- The class of `t` counts as a cycle: it is not empty, it has at most `2 (r + 1)` extremities, and
all of them have partners in both graphs. -/
def ClassCycle (A B : SimpleGraph (Fin (2 * n))) (r : ℕ) (c : Fin (2 * n) → ℕ) (t : ℕ) : Prop :=
  (labelClass c t).Nonempty ∧ (labelClass c t).card ≤ 2 * (r + 1) ∧
    ∀ v ∈ labelClass c t, (∃ w, A.Adj v w) ∧ ∃ w, B.Adj v w

/-- The class of `t` counts as a path: it has an odd number of extremities, at most `2 r + 1`. -/
def ClassOdd (r : ℕ) (c : Fin (2 * n) → ℕ) (t : ℕ) : Prop :=
  Odd (labelClass c t).card ∧ (labelClass c t).card ≤ 2 * r + 1

open Classical in
/-- The value of a class: `2` if it counts as a cycle, otherwise `1` if it counts as a path, and `0`
if it counts as neither. -/
noncomputable def classValue (A B : SimpleGraph (Fin (2 * n))) (r : ℕ) (c : Fin (2 * n) → ℕ)
    (t : ℕ) : ℕ := if ClassCycle A B r c t then 2 else if ClassOdd r c t then 1 else 0

/-- The class of `t` consists of the extremities with label `t`. -/
theorem mem_labelClass {c : Fin (2 * n) → ℕ} {t : ℕ} {v : Fin (2 * n)} :
    v ∈ labelClass c t ↔ c v = t := by simp [labelClass]

/-- A labelling that is constant along the edges of `A` and `B` is constant on each component. -/
private theorem label_eq {c : Fin (2 * n) → ℕ} (hc : ∀ u v, (A ⊔ B).Adj u v → c u = c v)
    {u v : Fin (2 * n)}
    (h : (A ⊔ B).connectedComponentMk u = (A ⊔ B).connectedComponentMk v) : c u = c v :=
  Relation.reflTransGen_le_of_equivalence_of_le (Setoid.ker c).iseqv hc u v
    ((reachable_iff_reflTransGen u v).mp (ConnectedComponent.exact h))

/-- The extremities of a component. -/
private noncomputable def compVerts (K : (A ⊔ B).ConnectedComponent) : Finset (Fin (2 * n)) := by
  classical exact univ.filter fun v => (A ⊔ B).connectedComponentMk v = K

private theorem mem_compVerts {K : (A ⊔ B).ConnectedComponent} {v : Fin (2 * n)} :
    v ∈ compVerts K ↔ (A ⊔ B).connectedComponentMk v = K := by simp [compVerts]

private theorem natCard_compVerts (K : (A ⊔ B).ConnectedComponent) :
    Nat.card {v // (A ⊔ B).connectedComponentMk v = K} = (compVerts K).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1

/-- If `A` is a genome, a component whose extremities all have partners in both graphs has an even
number of extremities. -/
private theorem even_of_cycle (hA : IsGenome A) {K : (A ⊔ B).ConnectedComponent}
    (hK : IsCycleComponent A B K) : Even (compVerts K).card := by
  classical
  have hp : ∀ v ∈ compVerts K, ∃ w, A.Adj v w := fun v hv => (hK v (mem_compVerts.mp hv)).1
  let g : ∀ v ∈ compVerts K, Fin (2 * n) := fun v hv => Classical.choose (hp v hv)
  have hg : ∀ v hv, A.Adj v (g v hv) := fun v hv => Classical.choose_spec (hp v hv)
  have hgm : ∀ v hv, g v hv ∈ compVerts K := fun v hv => by
    have ha := hg v hv
    rw [mem_compVerts] at hv ⊢
    rw [← hv]
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj (Or.inl ha)).symm
  have h := Finset.sum_involution (s := compVerts K) (f := fun _ => (1 : ZMod 2)) g
    (fun _ _ => by decide) (fun v hv _ => (hg v hv).ne') hgm
    (fun v hv => hA _ _ _ (hg _ (hgm v hv)) (hg v hv).symm)
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).mp h

/-- **Class values are a lower bound for twice the score.** If `A` is a genome and the labelling is
constant along the edges of `A` and `B`, the values of any finite set of classes add up to at most
twice the score of `A` and `B` at cutoff `.finite r`. -/
theorem sum_classValue_le (hA : IsGenome A) {c : Fin (2 * n) → ℕ}
    (hc : ∀ u v, (A ⊔ B).Adj u v → c u = c v) (T : Finset ℕ) :
    ∑ t ∈ T, classValue A B r c t ≤ twiceScore (.finite r) A B := by
  classical
  have hsub (K : (A ⊔ B).ConnectedComponent) (t : ℕ) (v : Fin (2 * n))
      (hv : (A ⊔ B).connectedComponentMk v = K) (ht : c v = t) :
      compVerts K ⊆ labelClass c t := by
    intro w hw
    rw [mem_compVerts] at hw
    rw [mem_labelClass, ← ht]
    exact label_eq hc (hw.trans hv.symm)
  -- cycles
  have h1 : (T.filter fun t => ClassCycle A B r c t).card ≤
      Nat.card {K : (A ⊔ B).ConnectedComponent // IsCycleComponent A B K ∧
        (Cutoff.finite r).allowsCycle (Nat.card {v // (A ⊔ B).connectedComponentMk v = K})} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    have hex : ∀ t : ↥(T.filter fun t => ClassCycle A B r c t), ∃ v, c v = t.1 := by
      intro t
      obtain ⟨v, hv⟩ := (mem_filter.mp t.2).2.1
      exact ⟨v, mem_labelClass.mp hv⟩
    refine Nat.card_le_card_of_injective (fun t => ⟨(A ⊔ B).connectedComponentMk
      (Classical.choose (hex t)), ?_, ?_⟩) ?_
    · intro v hv
      obtain ⟨-, -, h⟩ := (mem_filter.mp t.2).2
      refine h v (mem_labelClass.mpr ?_)
      rw [label_eq hc hv]; exact Classical.choose_spec (hex t)
    · obtain ⟨-, h, -⟩ := (mem_filter.mp t.2).2
      rw [natCard_compVerts]
      exact (card_le_card (hsub _ _ _ rfl (Classical.choose_spec (hex t)))).trans h
    · intro t t' h
      have := label_eq hc (congrArg Subtype.val h)
      rw [Classical.choose_spec (hex t), Classical.choose_spec (hex t')] at this
      exact Subtype.ext this
  -- paths
  have h2 : (T.filter fun t => ClassOdd r c t).card ≤
      Nat.card {K : (A ⊔ B).ConnectedComponent // IsOddPathComponent A B K ∧
        (Cutoff.finite r).allowsPath (Nat.card {v // (A ⊔ B).connectedComponentMk v = K} - 1)} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    have hex : ∀ t : ↥(T.filter fun t => ClassOdd r c t), ∃ v, c v = t.1 ∧
        Odd (compVerts ((A ⊔ B).connectedComponentMk v)).card := by
      intro t
      obtain ⟨hodd, -⟩ := (mem_filter.mp t.2).2
      by_contra hcon
      push Not at hcon
      apply Nat.not_even_iff_odd.mpr hodd
      rw [card_eq_sum_card_image (fun v => (A ⊔ B).connectedComponentMk v)]
      refine Finset.even_sum _ fun K hK => ?_
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hK
      have hcv := mem_labelClass.mp hv
      have : (labelClass c t.1).filter (fun w => (A ⊔ B).connectedComponentMk w =
          (A ⊔ B).connectedComponentMk v) = compVerts ((A ⊔ B).connectedComponentMk v) := by
        ext w
        simp only [mem_filter, mem_compVerts, and_iff_right_iff_imp]
        intro hw
        rw [mem_labelClass, ← hcv]; exact label_eq hc hw
      rw [this]
      exact hcon v hcv
    refine Nat.card_le_card_of_injective (fun t => ⟨(A ⊔ B).connectedComponentMk
      (Classical.choose (hex t)), ⟨?_, ?_⟩, ?_⟩) ?_
    · intro hcyc
      exact (Nat.not_even_iff_odd.mpr (Classical.choose_spec (hex t)).2) (even_of_cycle hA hcyc)
    · rw [natCard_compVerts]; exact (Classical.choose_spec (hex t)).2
    · obtain ⟨-, h⟩ := (mem_filter.mp t.2).2
      rw [natCard_compVerts]
      have := card_le_card (hsub _ _ _ rfl (Classical.choose_spec (hex t)).1)
      simp only [Cutoff.allowsPath]
      omega
    · intro t t' h
      have := label_eq hc (congrArg Subtype.val h)
      rw [(Classical.choose_spec (hex t)).1, (Classical.choose_spec (hex t')).1] at this
      exact Subtype.ext this
  have h3 : ∑ t ∈ T, classValue A B r c t ≤ 2 * (T.filter fun t => ClassCycle A B r c t).card +
      (T.filter fun t => ClassOdd r c t).card := by
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    unfold classValue
    split_ifs <;> simp
  unfold twiceScore
  simp only
  omega

/-- **Some labelling attains the score.** For any graphs `A` and `B`, some labelling with labels
less than `2 n`, constant along the edges of both, has class values that add up to at least twice
their score at cutoff `.finite r`. -/
theorem exists_label : ∃ c : Fin (2 * n) → ℕ, (∀ v, c v < 2 * n) ∧
    (∀ u v, (A ⊔ B).Adj u v → c u = c v) ∧
    twiceScore (.finite r) A B ≤ ∑ t ∈ range (2 * n), classValue A B r c t := by
  classical
  let rep : (A ⊔ B).ConnectedComponent → Fin (2 * n) := Quot.out
  have hrep (K : (A ⊔ B).ConnectedComponent) : (A ⊔ B).connectedComponentMk (rep K) = K :=
    Quot.out_eq K
  let c : Fin (2 * n) → ℕ := fun v => (rep ((A ⊔ B).connectedComponentMk v)).val
  have hcls (K : (A ⊔ B).ConnectedComponent) : labelClass c (rep K).val = compVerts K := by
    ext v
    rw [mem_labelClass, mem_compVerts]
    constructor
    · intro h
      have := Fin.ext h
      rw [← hrep ((A ⊔ B).connectedComponentMk v), this, hrep]
    · intro h
      simp only [c, h]
  have hinj : Function.Injective fun K => (rep K).val := by
    intro K K' h
    rw [← hrep K, ← hrep K', Fin.ext h]
  refine ⟨c, fun v => (rep _).isLt, fun u v h => ?_, ?_⟩
  · simp only [c, ConnectedComponent.connectedComponentMk_eq_of_adj h]
  have h1 : Nat.card {K : (A ⊔ B).ConnectedComponent // IsCycleComponent A B K ∧
        (Cutoff.finite r).allowsCycle (Nat.card {v // (A ⊔ B).connectedComponentMk v = K})} ≤
      ((range (2 * n)).filter fun t => ClassCycle A B r c t).card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun K => ⟨(rep K.1).val, mem_filter.mpr
      ⟨mem_range.mpr (rep K.1).isLt, ?_, ?_, ?_⟩⟩) fun K K' h => Subtype.ext (hinj
        (congrArg Subtype.val h))
    · exact ⟨rep K.1, mem_labelClass.mpr (by simp only [c, hrep])⟩
    · have := K.2.2
      rw [natCard_compVerts] at this
      rw [hcls]; exact this
    · intro v hv
      rw [hcls, mem_compVerts] at hv
      exact K.2.1 v hv
  have h2 : Nat.card {K : (A ⊔ B).ConnectedComponent // IsOddPathComponent A B K ∧
        (Cutoff.finite r).allowsPath (Nat.card {v // (A ⊔ B).connectedComponentMk v = K} - 1)} ≤
      ((range (2 * n)).filter fun t => ¬ ClassCycle A B r c t ∧ ClassOdd r c t).card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun K => ⟨(rep K.1).val, mem_filter.mpr
      ⟨mem_range.mpr (rep K.1).isLt, ?_, ?_, ?_⟩⟩) fun K K' h => Subtype.ext (hinj
        (congrArg Subtype.val h))
    · rintro ⟨-, -, h⟩
      exact K.2.1.1 fun v hv => h v (by rw [hcls, mem_compVerts]; exact hv)
    · have := K.2.1.2
      rw [natCard_compVerts] at this
      rw [hcls]; exact this
    · have h3 := K.2.2
      rw [natCard_compVerts] at h3
      simp only [Cutoff.allowsPath] at h3
      rw [hcls]; omega
  have h3 : ∑ t ∈ range (2 * n), classValue A B r c t =
      2 * ((range (2 * n)).filter fun t => ClassCycle A B r c t).card +
      ((range (2 * n)).filter fun t => ¬ ClassCycle A B r c t ∧ ClassOdd r c t).card := by
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    unfold classValue
    split_ifs <;> simp_all
  unfold twiceScore
  simp only
  omega

end Cslib.Bioinformatics.SigmaKDoubleDistance.Internal
