/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# `FMPM|prec; p_ij = 1|C_max` belongs to NP

The certificate gives every operation a start time and a machine; the verifier checks that the
instance is well formed and that the schedule meets the machine, stage, precedence and makespan
conditions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespan

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := MultipurposeFlowShopPrecedenceMakespanInstance

-- The start times and machines of the operations, one row per job and one entry per stage.
private abbrev Cert := List (List (ℕ × ℕ))

-- The `(start time, machine)` entry of operation `(j, s)`; a missing entry reads as `(0, 0)`.
private def entry (T : Cert) (j s : ℕ) : ℕ × ℕ := (T.getD j []).getD s (0, 0)

/-! ### The verifier -/

/-- The test that `i` is well formed: there is at least one stage; the machine sets are nonempty,
list machines of `i` and differ pairwise as sets; every job lists one processing time per stage, all
equal to `1`; and the listed pairs name jobs and form an irreflexive and transitive relation on the
jobs. -/
private def shape (i : Inst) : Bool :=
  let jobs := List.range i.2.2.1.length
  let A := i.2.2.2.1
  !i.2.1.isEmpty && (i.2.1.all fun M => M.all fun k => decide (k < i.1)) &&
    decide (i.2.1.Pairwise fun M N =>
      (!((M.all fun k => decide (k ∈ N)) && N.all fun k => decide (k ∈ M))) = true) &&
    (i.2.1.all fun M => !M.isEmpty) &&
    (i.2.2.1.all fun job =>
      decide (job.length = i.2.1.length) && job.all fun p => decide (p = 1)) &&
    (A.all fun q => decide (q.1 < i.2.2.1.length) && decide (q.2 < i.2.2.1.length)) &&
    (jobs.all fun a => !decide ((a, a) ∈ A)) &&
    jobs.all fun a => jobs.all fun b => jobs.all fun c =>
      !decide ((a, b) ∈ A) || (!decide ((b, c) ∈ A) || decide ((a, c) ∈ A))

/-- The test that `p j s` holds for every operation `(j, s)` of `i`. -/
private def ops (i : Inst) (p : ℕ → ℕ → Bool) : Bool :=
  (List.range i.2.2.1.length).all fun j => (List.range i.2.1.length).all (p j)

/-- The test that the start times and machines in `T`, with missing entries read as `(0, 0)`, give a
schedule of the unit-time jobs of `i` that meets the bound: every operation runs on a machine of `i`
in the machine set of its stage, starts before the bound and starts before the next operation of its
job; two operations with the same start time and machine are equal; and every operation starts
before each operation of a job that its own job precedes. -/
private def fits (i : Inst) (T : Cert) : Bool :=
  ops i fun j s =>
    decide ((entry T j s).2 < i.1) && decide ((entry T j s).2 ∈ i.2.1.getD s []) &&
    decide ((entry T j s).1 < i.2.2.2.2) &&
    (!decide (s + 1 < i.2.1.length) || decide ((entry T j s).1 < (entry T j (s + 1)).1)) &&
    ops i fun j' s' =>
      (!decide (entry T j s = entry T j' s') || decide (j = j') && decide (s = s')) &&
      (!decide ((j, j') ∈ i.2.2.2.1) || decide ((entry T j s).1 < (entry T j' s').1))

/-- The verifier: the instance `z.1` passes `shape` and the certificate `z.2` passes `fits`. -/
private def check (z : Inst × Cert) : Bool := shape z.1 && fits z.1 z.2

attribute [local fun_prop] PolyRaw.listPairwise in
private theorem polyRaw_check : PolyRaw check := by
  unfold check shape fits ops entry
  fun_prop

private theorem all_range {n : ℕ} {p : ℕ → Bool} :
    (List.range n).all p = true ↔ ∀ j : Fin n, p j = true := by
  simp [Fin.forall_iff]

private theorem shape_iff {i : Inst} : shape i = true ↔ WellFormed i := by
  have hd : (i.2.1.map List.toFinset).Nodup ↔ i.2.1.Pairwise fun M N =>
      (!((M.all fun k => decide (k ∈ N)) && N.all fun k => decide (k ∈ M))) = true := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.iff fun M N => ?_
    rw [Bool.not_eq_true', ← Bool.not_eq_true]
    simp [List.toFinset.ext_iff, iff_iff_implies_and_implies, forall_and]
  rw [WellFormed, StagesWellFormed, PrecedenceWellFormed, hd]
  simp only [shape, Bool.and_eq_true, all_range]
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.or_eq_true, decide_eq_false_iff_not, List.isEmpty_eq_false_iff, ← imp_iff_not_or,
    and_assoc]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h⟩
    exact ⟨a, b, c, d, e, f, { irrefl := g, trans := h }⟩
  · rintro ⟨a, b, c, d, e, f, g⟩
    exact ⟨a, b, c, d, e, f, g.irrefl, g.trans⟩

-- If `T` holds the start times `σ` and the machines `a`, then `fits i T` says that `σ` and `a` form
-- a schedule that obeys the precedence constraints and meets the bound of `i`.
private theorem fits_iff {i : Inst} {T : Cert} {σ : Job i → Stage i → ℕ}
    {a : Job i → Stage i → Fin i.1}
    (h : ∀ (j : Job i) (s : Stage i), entry T j s = (σ j s, (a j s : ℕ))) :
    fits i T = true ↔ IsPrecedenceSchedule i.1 i.2.1 i.2.2.2.1 σ a ∧
      ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.2.2.2 := by
  have ico (t : ℕ) : Finset.Ico t (t + 1) = {t} := Nat.Ico_succ_singleton t
  simp only [IsPrecedenceSchedule, IsMPMFlowShopSchedule, completionTime, Prec, ico,
    Finset.disjoint_singleton, Finset.sup_le_iff, Finset.mem_univ, true_imp_iff]
  simp only [fits, ops, all_range, Bool.and_eq_true, h, List.getD_eq_get]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, ← imp_iff_not_or, Fin.is_lt, true_and, Prod.mk.injEq, Fin.val_inj,
    and_assoc]
  have hnext (j : Job i) (s : Stage i) (hs : (s : ℕ) + 1 < i.2.1.length) :
      (entry T j (s + 1)).1 = σ j ⟨s + 1, hs⟩ := congrArg Prod.fst (h j ⟨s + 1, hs⟩)
  constructor
  · intro H
    exact ⟨fun j s => (H j s).1, fun j s hs => hnext j s hs ▸ (H j s).2.2.1 hs,
      fun j s j' s' hne ha hσ => hne (Prod.ext_iff.mpr (((H j s).2.2.2 j' s').1 ⟨hσ, ha⟩)),
      fun j j' hj s s' => ((H j s').2.2.2 j' s).2 hj, fun j s => (H j s).2.1⟩
  · rintro ⟨hin, hch, hdj, hpr, hK⟩ j s
    exact ⟨hin j s, hK j s, fun hs => (hnext j s hs).symm ▸ hch j s hs, fun j' s' =>
      ⟨fun he => Prod.ext_iff.mp (by_contra fun hne => hdj j s j' s' hne he.2 he.1),
        fun hj => hpr j j' hj s' s⟩⟩

/-! ### Soundness and completeness -/

private theorem sound (i : Inst) (T : Cert) (h : check (i, T) = true) :
    WellFormed i ∧ MultipurposeFlowShopPrecedenceMakespanFeasible i := by
  simp only [check, Bool.and_eq_true] at h
  have hm (j : Job i) (s : Stage i) : (entry T j s).2 < i.1 := by
    have h' := h.2
    simp only [fits, ops, all_range, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact (h' j s).1.1.1.1
  exact ⟨shape_iff.mp h.1, fun j s => (entry T j s).1, fun j s => ⟨(entry T j s).2, hm j s⟩,
    (fits_iff fun _ _ => rfl).mp h.2⟩

open PolyRaw Polynomial in
-- A yes-instance has an accepted certificate of encoded length at most `N (2 N (6 N + 3) + 1)`,
-- where `N` is the length of the encoding of the instance.
private theorem complete (i : Inst)
    (h : WellFormed i ∧ MultipurposeFlowShopPrecedenceMakespanFeasible i) :
    ∃ T, check (i, T) = true ∧ (bitEncode T).length ≤
      (X * (C 2 * (X * (C 6 * X + C 3)) + 1) : ℕ[X]).eval (bitEncode i).length := by
  obtain ⟨hw, σ, a, hs, hK⟩ := h
  have tab {α : Type} [BitstringEncoding α] {n N B : ℕ} (f : Fin n → α) (hn : n ≤ N)
      (hf : ∀ j, (bitEncode (f j)).length ≤ B) :
      (bitEncode (List.ofFn f)).length ≤ N * (2 * B + 1) :=
    (length_encode_list_le _ B (List.forall_mem_ofFn_iff.mpr hf)).trans
      (Nat.mul_le_mul_right _ (List.length_ofFn.trans_le hn))
  refine ⟨List.ofFn fun j => List.ofFn fun s => (σ j s, (a j s : ℕ)), ?_, ?_⟩
  · rw [check, Bool.and_eq_true]
    refine ⟨shape_iff.mpr hw, (fits_iff fun j s => ?_).mpr ⟨hs, hK⟩⟩
    simp [entry, List.getD_eq_getElem?_getD]
  · have hN := length_encode_prod i
    have hμ := length_encode_prod i.2
    have hP := length_encode_prod i.2.2
    have hA := length_encode_prod i.2.2.2
    have hr := length_le_encode_list i.2.1
    have hn := length_le_encode_list i.2.2.1
    simp only [eval_add, eval_mul, eval_X, eval_C, eval_one]
    refine tab _ (by omega) fun j => (tab _ (N := (bitEncode i).length)
      (B := 3 * (bitEncode i).length + 1) (by omega) fun s => ?_).trans_eq (by ring)
    have hσ : σ j s ≤ i.2.2.2.2 := (Nat.le_succ _).trans
      ((Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)).trans (hK j))
    have h₁ := length_encode_nat_mono hσ
    have h₂ := length_encode_nat_mono (a j s).isLt.le
    rw [length_encode_prod]
    dsimp only
    omega

/-! ### Membership -/

/-- **`FMPM|prec; p_ij = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeFlowShopPrecedenceMakespan_mem_NP :
    multipurposeFlowShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP := by
  have pc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have pd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have lc := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have ld := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod lc
      (polyCanonical_prod lc (polyCanonical_prod (polyCanonical_list pc) polyCanonical_nat))))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod ld
      (polyDecodable_prod ld (polyDecodable_prod (polyDecodable_list pd) polyDecodable_nat))))
    (polyCanonical_list (polyCanonical_list pc)) (polyDecodable_list (polyDecodable_list pd))
    (fun x => ?_) polyRaw_check sound _ complete
  cases h : bitDecode (α := Inst) x <;> simp [multipurposeFlowShopPrecedenceMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespan
