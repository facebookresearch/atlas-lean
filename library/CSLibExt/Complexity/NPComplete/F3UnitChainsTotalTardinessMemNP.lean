/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.F3UnitChainsTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange

/-!
# Membership in NP for three-machine unit flow shops with chains and total tardiness

The verifier reads one triple of start times per job and sums the tardiness directly.
Distinct start times in each column prevent machine conflicts. Distinct sources and distinct
destinations prevent branching, and strict increase in start time along arcs rules out cycles.
For each well-formed instance admitting a schedule within the tardiness bound, we rank the
occupied start times to construct an accepted table. If the canonical instance encoding has
length $L$, the encoding of this table uses at most $L(30L + 5)$ bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsTotalTardiness

open BitstringEncoding
open F3UnitChainsLateJobs (IsSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := F3UnitChainsTotalTardinessInstance
private abbrev Table := List (ℕ × ℕ × ℕ)

private def verify (i : Instance) (w : Table) : Bool :=
  decide (w.length = i.1.length) &&
  w.all (fun t => decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) &&
  decide (w.map Prod.fst).Nodup &&
  decide (w.map fun t => t.2.1).Nodup &&
  decide (w.map fun t => t.2.2).Nodup &&
  decide (i.2.1.map Prod.fst).Nodup && decide (i.2.1.map Prod.snd).Nodup &&
  i.2.1.all (fun e => decide (e.1 < i.1.length ∧ e.2 < i.1.length ∧
    (w.getD e.1 (0, 0, 0)).2.2 < (w.getD e.2 (0, 0, 0)).1)) &&
  decide (((w.zip i.1).map fun p => p.1.2.2 + 1 - p.2).sum ≤ i.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

private theorem polyVerify : PolyRaw (fun p : Instance × Table => verify p.1 p.2) := by
  have hd (l : List ℕ) : decide l.Nodup = decide (l.dedup = l) := by
    simp [List.dedup_eq_self]
  simp only [verify, hd]
  fun_prop

private def table {n : ℕ} (S : Fin n → Fin 3 → ℕ) : Table :=
  List.ofFn fun j => (S j 0, S j 1, S j 2)

private theorem verify_table (i : Instance) (S : Fin i.1.length → Fin 3 → ℕ) :
    verify i (table S) = true ↔ WellFormed i ∧ IsSchedule i.1.length i.2.1 S ∧
      (∑ j, (S j 2 + 1 - i.1.get j)) ≤ i.2.2 := by
  have total : (((table S).zip i.1).map fun p => p.1.2.2 + 1 - p.2).sum =
      ∑ j, (S j 2 + 1 - i.1.get j) := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp [table])
    intro j _ _
    simp [table, List.getElem_zip, List.get_eq_getElem]
  have row (j : ℕ) (hj : j < i.1.length) : (table S).getD j (0, 0, 0) =
      (S ⟨j, hj⟩ 0, S ⟨j, hj⟩ 1, S ⟨j, hj⟩ 2) := by
    rw [List.getD_eq_getElem _ _ (by simpa only [table, List.length_ofFn] using hj)]
    exact List.getElem_ofFn _
  simp only [verify, total, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  simp only [table, List.length_ofFn, true_and, List.forall_mem_ofFn_iff, List.map_ofFn,
    List.nodup_ofFn, Function.comp_def] at row ⊢
  constructor
  · rintro ⟨jobs, h₀, h₁, h₂, hout, hin, edges, hb⟩
    have increases {a b : ℕ} (p : Relation.TransGen (fun u v => (u, v) ∈ i.2.1) a b) :
        ((table S).getD a (0, 0, 0)).1 < ((table S).getD b (0, 0, 0)).1 := by
      induction p using Relation.TransGen.trans_induction_on with
      | single h =>
        obtain ⟨ha, _, he⟩ := edges _ h
        refine lt_trans ?_ he
        simp only [table, row _ ha]
        exact (jobs ⟨_, ha⟩).1.trans (jobs ⟨_, ha⟩).2
      | trans _ _ h₁ h₂ => exact h₁.trans h₂
    refine ⟨⟨hout.of_map _, fun e he => ⟨(edges e he).1, (edges e he).2.1⟩,
      List.inj_on_of_nodup_map hout, List.inj_on_of_nodup_map hin,
      fun _ p => lt_irrefl _ (increases p)⟩, ⟨jobs, ?_, ?_⟩, hb⟩
    · intro k a b hab
      fin_cases k
      · exact lt_or_gt_of_ne (h₀.ne hab)
      · exact lt_or_gt_of_ne (h₁.ne hab)
      · exact lt_or_gt_of_ne (h₂.ne hab)
    · intro a b hab
      change S a 2 < S b 0
      simpa only [row _ a.isLt, row _ b.isLt] using (edges _ hab).2.2
  · rintro ⟨⟨hnd, bounds, hout, hin, _⟩, hs, hb⟩
    have column (k : Fin 3) : Function.Injective (fun j => S j k) := by
      intro a b he
      by_contra hne
      exact (hs.2.1 k a b hne).elim (fun h => Nat.ne_of_lt h he) (fun h => Nat.ne_of_lt h he.symm)
    refine ⟨hs.1, column 0, column 1, column 2, hnd.map_on hout, hnd.map_on hin, ?_, hb⟩
    intro e he
    obtain ⟨ha, hb'⟩ := bounds e he
    refine ⟨ha, hb', ?_⟩
    rw [row _ ha, row _ hb']
    exact hs.2.2 ⟨_, ha⟩ ⟨_, hb'⟩ he

private theorem sound (i : Instance) (w : Table) (h : verify i w = true) :
    WellFormed i ∧ F3UnitChainsTotalTardinessFeasible i := by
  have len : w.length = i.1.length := by
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    exact h.1
  let S (j : Fin i.1.length) : Fin 3 → ℕ :=
    let t := w.getD j (0, 0, 0)
    ![t.1, t.2.1, t.2.2]
  have hw : table S = w := by
    apply List.ext_getElem (by simp [table, len])
    intro j _ hj
    simp [table, S, List.getElem?_eq_getElem hj]
  obtain ⟨wf, hs, hb⟩ := (verify_table i S).mp (hw.symm ▸ h)
  exact ⟨wf, S, hs, hb⟩

variable {i : Instance}

private theorem compress (hf : F3UnitChainsTotalTardinessFeasible i) :
    ∃ S : Fin i.1.length → Fin 3 → ℕ, IsSchedule i.1.length i.2.1 S ∧
      (∑ j, (S j 2 + 1 - i.1.get j)) ≤ i.2.2 ∧ ∀ j k, S j k ≤ 3 * i.1.length := by
  obtain ⟨S, hs, hb⟩ := hf
  let times := Finset.univ.image (fun p : Fin i.1.length × Fin 3 => S p.1 p.2)
  let rank (t : ℕ) := (times.filter (· < t)).card
  have strict {j k t} (hlt : S j k < t) : rank (S j k) < rank t := by
    apply Finset.card_lt_card
    refine ⟨fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,
      (Finset.mem_filter.mp ha).2.trans hlt⟩, fun h => ?_⟩
    have hm : S j k ∈ times := Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, rfl⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hm, hlt⟩))).2
  refine ⟨fun j k => rank (S j k), ⟨fun j => ⟨strict (hs.1 j).1, strict (hs.1 j).2⟩,
    fun k j l h => (hs.2.1 k j l h).imp strict strict, fun j l h => strict (hs.2.2 j l h)⟩,
    le_trans (Finset.sum_le_sum ?_) hb, ?_⟩
  · intro j _
    have hr : rank (S j 2) ≤ S j 2 := by
      apply le_trans _ (Finset.card_range (S j 2)).le
      apply Finset.card_le_card
      exact fun t ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    exact Nat.sub_le_sub_right (Nat.succ_le_succ hr) _
  · intro j k
    exact (Finset.card_filter_le times _).trans (Finset.card_image_le.trans (by
      simp [Fintype.card_prod, Nat.mul_comm]))

private theorem table_length (S : Fin i.1.length → Fin 3 → ℕ)
    (hS : ∀ j k, S j k ≤ 3 * i.1.length) :
    (bitEncode (table S)).length ≤ (bitEncode i).length * (30 * (bitEncode i).length + 5) := by
  have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  refine (PolyRaw.length_encode_list_le _ (15 * (bitEncode i).length + 2) ?_).trans ?_
  · rw [table, List.forall_mem_ofFn_iff]
    intro j
    have hs (k) := (Cslib.Complexity.PolyTimeKit.size_le_self (S j k)).trans (hS j k)
    conv_lhs => simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    have h₀ := hs 0
    have h₁ := hs 1
    have h₂ := hs 2
    omega
  · rw [table, List.length_ofFn]
    exact Nat.mul_le_mul hn (by omega)

/-- **FLOW SHOP `F3|p_ij=1;chains|ΣT_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem f3UnitChainsTotalTardiness_mem_NP :
    f3UnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  open Polynomial in
    refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ F3UnitChainsTotalTardinessFeasible i)
      (polyCanonical_prod (polyCanonical_list hc)
        (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc hc)) hc))
      (polyDecodable_prod (polyDecodable_list hd)
        (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd hd)) hd))
      (polyCanonical_list (polyCanonical_prod hc (polyCanonical_prod hc hc)))
      (polyDecodable_list (polyDecodable_prod hd (polyDecodable_prod hd hd)))
      ?_ polyVerify sound (X * (30 * X + 5)) ?_
  · intro x
    cases hx : bitDecode (α := Instance) x <;> simp [f3UnitChainsTotalTardinessDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨S, hs, hb, hS⟩ := compress hf
    exact ⟨table S, (verify_table i S).mpr ⟨hw, hs, hb⟩, by simpa using table_length S hS⟩

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsTotalTardiness
