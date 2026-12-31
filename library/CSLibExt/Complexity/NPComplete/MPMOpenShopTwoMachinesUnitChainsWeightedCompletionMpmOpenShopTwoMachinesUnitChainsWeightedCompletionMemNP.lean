/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsWeightedCompletionDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Count

/-!
# Two-machine multipurpose open-shop schedules belong to NP

`mpmOpenShopTwoMachinesUnitChainsWeightedCompletion_mem_NP` uses a schedule with compressed
start times and one bound on the completion time of each job as the certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsWeightedCompletion

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

open Cslib.Complexity.PolyTimeKit (size_le_self)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopPrecedenceSchedule)

private abbrev Instance := MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance
-- One entry per job: an upper bound on its completion time, and the start time and machine of its
-- operation at each stage.
private abbrev Certificate := List (ℕ × List (ℕ × ℕ))

private theorem unit_disjoint (x y : ℕ) :
    Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1)) ↔ x ≠ y := by
  simp only [Finset.disjoint_left, Finset.mem_Ico]
  exact ⟨fun h e => h (a := x) (by omega) (by omega), fun h z _ _ => by omega⟩

/-- Rank occupied start times in increasing order. This preserves strict comparisons between
occupied slots, eliminates idle slots, and can only lower each completion time. -/
private theorem compress {i : Instance}
    {σ : Fin i.2.1.length → Fin i.1.length → ℕ}
    {a : Fin i.2.1.length → Fin i.1.length → Fin 2}
    (hs : IsMPMOpenShopPrecedenceSchedule 2 i.1 i.2.2.1 σ a) :
    ∃ τ : Fin i.2.1.length → Fin i.1.length → ℕ,
      IsMPMOpenShopPrecedenceSchedule 2 i.1 i.2.2.1 τ a ∧
      (∀ j s, τ j s < i.2.1.length * i.1.length) ∧
      ∀ j, completionTime (fun _ _ => 1) τ j ≤ completionTime (fun _ _ => 1) σ j := by
  classical
  let occ (t : ℕ) : Prop := ∃ p : Fin i.2.1.length × Fin i.1.length, σ p.1 p.2 = t
  have hocc (j) (s) : occ (σ j s) := ⟨(j, s), rfl⟩
  have hfin : (Set.ofPred occ).Finite := Set.finite_range fun p : _ × _ => σ p.1 p.2
  have hne {j k : Fin i.2.1.length} {s u : Fin i.1.length} (h : σ j s ≠ σ k u) :
      Nat.count occ (σ j s) ≠ Nat.count occ (σ k u) :=
    fun e => h (Nat.count_injective (hocc j s) (hocc k u) e)
  refine ⟨fun j s => Nat.count occ (σ j s), ⟨⟨hs.1.1, fun j s u h => ?_, fun j s k u h ha => ?_⟩,
    fun j k hjk u => Finset.sup_le fun s _ => ?_⟩, fun j s => ?_, fun j => ?_⟩
  · exact (unit_disjoint _ _).mpr (hne ((unit_disjoint _ _).mp (hs.1.2.1 j s u h)))
  · exact (unit_disjoint _ _).mpr (hne ((unit_disjoint _ _).mp (hs.1.2.2 j s k u h ha)))
  · exact Nat.count_strict_mono (hocc j s)
      ((Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ s)).trans (hs.2 j k hjk u))
  · refine (Nat.count_lt_card hfin (hocc j s)).trans_le ?_
    have h : hfin.toFinset = Finset.univ.image fun p : _ × _ => σ p.1 p.2 := by
      ext t
      simp [occ]
    rw [h]
    exact Finset.card_image_le.trans_eq (by simp)
  · exact Finset.sup_mono_fun fun s _ => Nat.add_le_add_right (Nat.count_le _) 1

private def bound (c : Certificate) (j : ℕ) : ℕ := (c.getD j (0, [])).1

private def op (c : Certificate) (j s : ℕ) : ℕ × ℕ := (c.getD j (0, [])).2.getD s (0, 0)

/-- The test that the two lists have different sets of entries. -/
private def differ (M N : List ℕ) : Bool :=
  !((M.all fun k => decide (k ∈ N)) && N.all fun k => decide (k ∈ M))

private theorem differ_iff (M N : List ℕ) : differ M N = true ↔ M.toFinset ≠ N.toFinset := by
  simp only [differ, ne_eq, Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset,
    Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

/-- The conditions of `WellFormed`, except that the arcs have no cycle. -/
private def wellFormedCheck (i : Instance) : Bool :=
  (!i.1.isEmpty && (i.1.all fun M => !M.isEmpty && M.all fun k => decide (k < 2)) &&
    decide (i.1.Pairwise fun M N => differ M N = true)) &&
  (decide (i.2.2.1.dedup = i.2.2.1) && i.2.2.1.all fun a =>
    decide (a.1 < i.2.1.length) && decide (a.2 < i.2.1.length) && i.2.2.1.all fun b =>
      (!decide (a.1 = b.1) && !decide (a.2 = b.2)) || decide (a = b))

/-- The operations read from the certificate `z.2` run on machines of their stages and start before
the bound of their job; two of them with equal start times and the same job or machine are the same
operation; no operation of a job starts before the bound of an immediate predecessor; and the
weighted sum of the bounds is at most the budget. -/
private def scheduleCheck (z : Instance × Certificate) : Bool :=
  ((List.range z.1.2.1.length).all fun j => (List.range z.1.1.length).all fun s =>
    decide ((op z.2 j s).2 ∈ z.1.1.getD s []) && decide ((op z.2 j s).1 < bound z.2 j) &&
    (List.range z.1.2.1.length).all fun k => (List.range z.1.1.length).all fun t =>
      !decide ((op z.2 j s).1 = (op z.2 k t).1) ||
      (!decide (j = k) && !decide ((op z.2 j s).2 = (op z.2 k t).2)) || decide ((j, s) = (k, t))) &&
  (z.1.2.2.1.all fun a => (List.range z.1.1.length).all fun s =>
    decide (bound z.2 a.1 ≤ (op z.2 a.2 s).1)) &&
  decide (((List.range z.1.2.1.length).map fun j => z.1.2.1.getD j 0 * bound z.2 j).sum ≤
    z.1.2.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.listPairwise

private theorem polyRaw_check :
    PolyRaw fun z : Instance × Certificate => wellFormedCheck z.1 && scheduleCheck z := by
  unfold wellFormedCheck scheduleCheck differ bound op
  fun_prop

private theorem wellFormedCheck_iff (i : Instance) : wellFormedCheck i = true ↔
    (i.1 ≠ [] ∧ (∀ M ∈ i.1, ∀ k ∈ M, k < 2) ∧ (i.1.map List.toFinset).Nodup) ∧
      (∀ M ∈ i.1, M ≠ []) ∧ i.2.2.1.Nodup ∧
      (∀ a ∈ i.2.2.1, a.1 < i.2.1.length ∧ a.2 < i.2.1.length) ∧
      (∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.1 = b.1 → a = b) ∧
      ∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.2 = b.2 → a = b := by
  rw [List.Nodup, List.pairwise_map]
  simp only [wellFormedCheck, differ_iff, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, List.isEmpty_eq_false_iff,
    List.dedup_eq_self]
  grind

private theorem all_range {n : ℕ} {p : ℕ → Bool} :
    (List.range n).all p = true ↔ ∀ j : Fin n, p j = true := by
  simp [Fin.forall_iff]

private theorem scheduleCheck_iff (i : Instance) (c : Certificate) : scheduleCheck (i, c) = true ↔
    (∀ (j : Fin i.2.1.length) (s : Fin i.1.length),
      ((op c j s).2 ∈ i.1.get s ∧ (op c j s).1 < bound c j) ∧
      ∀ (k : Fin i.2.1.length) (t : Fin i.1.length), (op c j s).1 = (op c k t).1 →
        j = k ∨ (op c j s).2 = (op c k t).2 → (j, s) = (k, t)) ∧
    (∀ a ∈ i.2.2.1, ∀ s : Fin i.1.length, bound c a.1 ≤ (op c a.2 s).1) ∧
    ∑ j : Fin i.2.1.length, i.2.1.get j * bound c j ≤ i.2.2.2 := by
  have hsum : ((List.range i.2.1.length).map fun j => i.2.1.getD j 0 * bound c j).sum =
      ∑ j : Fin i.2.1.length, i.2.1.get j * bound c j :=
    (Finset.sum_range fun j => i.2.1.getD j 0 * bound c j).trans <|
      Finset.sum_congr rfl fun j _ => by simp
  simp only [scheduleCheck, Bool.and_eq_true, all_range, List.all_eq_true (l := i.2.2.1),
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, hsum, and_assoc,
    List.getD_eq_getElem _ _ (Fin.isLt _), Prod.mk.injEq, Fin.ext_iff, List.get_eq_getElem]
  grind

private theorem check_sound {i : Instance} {c : Certificate}
    (h : (wellFormedCheck i && scheduleCheck (i, c)) = true) :
    WellFormed i ∧ MPMOpenShopTwoMachinesUnitChainsWeightedCompletionFeasible i := by
  rw [Bool.and_eq_true, wellFormedCheck_iff, scheduleCheck_iff] at h
  obtain ⟨⟨hst, hne, hnd, hlt, hsrc, hdst⟩, hop, hprec, hsum⟩ := h
  have hc (j : Fin i.2.1.length) :
      completionTime (fun _ _ => 1) (fun j s : Fin _ => (op c j s).1) j ≤ bound c j :=
    Finset.sup_le fun s _ => (hop j s).1.2
  refine ⟨⟨hst, hne, hnd, hlt, hsrc, hdst, fun j hj => ?_⟩, fun j s => (op c j s).1,
    fun j s => ⟨(op c j s).2, hst.2.1 _ (List.get_mem _ _) _ (hop j s).1.1⟩,
    ⟨⟨fun j s => (hop j s).1.1, fun j s t hne => ?_, fun j s k t hne hm => ?_⟩,
      fun j k hjk s => (hc j).trans (hprec _ hjk s)⟩,
    (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j)).trans hsum⟩
  · -- An arc strictly increases the bound, so the arcs have no cycle.
    let s : Fin i.1.length := ⟨0, List.length_pos_iff.mpr hst.1⟩
    have h := hj.lift (p := (· < ·)) (bound c) fun a b hab =>
      (hprec _ hab s).trans_lt (hop ⟨b, (hlt _ hab).2⟩ s).1.2
    rw [Relation.transGen_eq_self] at h
    exact lt_irrefl _ h
  · exact (unit_disjoint _ _).mpr fun e => hne (congrArg Prod.snd ((hop j s).2 j t e (.inl rfl)))
  · exact (unit_disjoint _ _).mpr fun e => hne ((hop j s).2 k t e (.inr (congrArg Fin.val hm)))

private def certificateOf {n r : ℕ} (σ : Fin n → Fin r → ℕ) (a : Fin n → Fin r → Fin 2) :
    Certificate :=
  List.ofFn fun j => (completionTime (fun _ _ => 1) σ j, List.ofFn fun s => (σ j s, (a j s).val))

private theorem certificate_check {i : Instance} {σ : Fin i.2.1.length → Fin i.1.length → ℕ}
    {a : Fin i.2.1.length → Fin i.1.length → Fin 2}
    (hwf : WellFormed i) (hs : IsMPMOpenShopPrecedenceSchedule 2 i.1 i.2.2.1 σ a)
    (hb : ∑ j, i.2.1.get j * completionTime (fun _ _ => 1) σ j ≤ i.2.2.2) :
    (wellFormedCheck i && scheduleCheck (i, certificateOf σ a)) = true := by
  have hop (j : Fin i.2.1.length) (s : Fin i.1.length) :
      op (certificateOf σ a) j s = (σ j s, (a j s).val) := by simp [op, certificateOf]
  have hbd (j : Fin i.2.1.length) :
      bound (certificateOf σ a) j = completionTime (fun _ _ => 1) σ j := by
    simp [bound, certificateOf]
  rw [Bool.and_eq_true, wellFormedCheck_iff, scheduleCheck_iff]
  simp only [hop, hbd]
  refine ⟨⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1⟩,
    fun j s => ⟨⟨hs.1.1 j s, Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ s)⟩,
      fun k t e h => ?_⟩, fun e he s => ?_, hb⟩
  · by_contra hn
    rcases h with rfl | h
    · exact (unit_disjoint _ _).mp (hs.1.2.1 j s t fun h => hn (h ▸ rfl)) e
    · exact (unit_disjoint _ _).mp (hs.1.2.2 j s k t hn (Fin.ext h)) e
  · obtain ⟨h₁, h₂⟩ := hwf.2.2.2.1 e he
    exact (hbd ⟨e.1, h₁⟩).trans_le ((hs.2 ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ he s).trans_eq
      (congrArg Prod.fst (hop ⟨e.2, h₂⟩ s)).symm)

/-- If `n` and `r` are at most `B` and every start time `σ j s` is below `n * r`, then the encoding
of the certificate that `certificateOf` builds has at most the stated number of bits, a polynomial
in `B`. -/
private theorem certificate_length {n r B : ℕ} (hn : n ≤ B) (hr : r ≤ B) (σ : Fin n → Fin r → ℕ)
    (a : Fin n → Fin r → Fin 2) (ht : ∀ j s, σ j s < n * r) :
    (bitEncode (certificateOf σ a)).length ≤
      B * (2 * (2 * B ^ 2 + 1 + B * (2 * (2 * B ^ 2 + 2) + 1)) + 1) := by
  have hnr : n * r ≤ B ^ 2 := (Nat.mul_le_mul hn hr).trans_eq (sq B).symm
  refine (PolyRaw.length_encode_list_le _ _ fun x hx => ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [certificateOf] using hn))
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  have hrow := (PolyRaw.length_encode_list_le (List.ofFn fun s => (σ j s, (a j s).val))
    (2 * B ^ 2 + 2) fun x hx => by
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hx
      have h₁ := size_le_self (σ j s)
      have h₂ := size_le_self (a j s).val
      have h₃ := ht j s
      have h₄ := (a j s).isLt
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega).trans (Nat.mul_le_mul_right _ (by simpa using hr))
  have hc : completionTime (fun _ _ => 1) σ j ≤ n * r := Finset.sup_le fun s _ => ht j s
  have h₅ := size_le_self (completionTime (fun _ _ => 1) σ j)
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

end Helpers

/-- **MPM OPEN SHOP OMPM2|chains;p_ij=1|Σw_iC_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mpmOpenShopTwoMachinesUnitChainsWeightedCompletion_mem_NP :
    mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := Instance) (β := Certificate)
    (P := fun i => WellFormed i ∧ MPMOpenShopTwoMachinesUnitChainsWeightedCompletionFeasible i)
    ?_ ?_ ?_ ?_ (fun x => ?_) polyRaw_check (fun _ _ => check_sound)
    (.X * (2 * (2 * .X ^ 2 + 1 + .X * (2 * (2 * .X ^ 2 + 2) + 1)) + 1))
    fun i ⟨hw, σ, a, hs, hb⟩ => ?_
  iterate 2
    · repeat' first | exact polyCanonical_nat | apply polyCanonical_list | apply polyCanonical_prod
    · repeat' first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  · cases h : bitDecode (α := Instance) x <;>
      simp [mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec, h]
  · obtain ⟨τ, hτ, hlt, hc⟩ := compress hs
    refine ⟨certificateOf τ a, certificate_check hw hτ
      ((Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j)).trans hb), ?_⟩
    have h := certificate_length
      ((PolyRaw.length_le_encode_list i.2.1).trans
        ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)))
      ((PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)) τ a hlt
    simpa using h

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsWeightedCompletion
