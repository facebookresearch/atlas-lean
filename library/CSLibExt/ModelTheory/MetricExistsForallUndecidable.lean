/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Logics.FirstOrder.MetricExistsForall
import Mathlib.Computability.Halting
import MathlibExt.NumberTheory.DPRM

/-!
# Undecidability of existential-universal validity in metric spaces

`Cslib.Logic.MetricExistsForall.not_tm2Decidable_validCodes_of_integerLine_mem` proves
undecidability for every class of nonempty metric spaces containing the integer line.
-/

@[expose] public section

namespace Cslib.Logic.MetricExistsForall

section Helpers

variable {X : Type*} [MetricSpace X]

private theorem polynomial_support {α : Type} {p : (α → ℕ) → ℤ} (hp : IsPoly p) :
    ∃ S : Finset α, ∀ {v w : α → ℕ}, (∀ i ∈ S, v i = w i) → p v = p w := by
  classical
  induction hp with
  | proj i => exact ⟨{i}, fun h ↦ congrArg Int.ofNat (h i (Finset.mem_singleton_self i))⟩
  | const c => exact ⟨∅, fun _ ↦ rfl⟩
  | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
    obtain ⟨S, hS⟩ := ih₁
    obtain ⟨T, hT⟩ := ih₂
    refine ⟨S ∪ T, fun h ↦ ?_⟩
    dsimp only
    rw [hS (fun i hi ↦ h i (Finset.mem_union_left T hi)),
      hT (fun i hi ↦ h i (Finset.mem_union_right S hi))]

-- A polynomial uses finitely many variables even when its ambient index type is infinite.
private theorem finite_diophantine {q : ℕ → Prop} (hq : REPred q) :
    ∃ (m : ℕ) (p : Poly (Unit ⊕ Fin m)), ∀ n, q n ↔ ∃ t, p (Sum.elim (fun _ ↦ n) t) = 0 := by
  classical
  obtain ⟨β, P, hP⟩ :=
    (MathlibExt.NumberTheory.DPRMWanted.dprm_theorem {n | q n}).mp hq
  obtain ⟨S, hS⟩ := polynomial_support P.isPoly
  let D := S.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective)
  let e := Fintype.equivFin D
  let σ : Unit ⊕ β → Unit ⊕ Fin (Fintype.card D) :=
    Sum.elim Sum.inl fun b ↦ if h : b ∈ D then Sum.inr (e ⟨b, h⟩) else Sum.inl ()
  refine ⟨_, P.map σ, fun n ↦ ?_⟩
  have h := hP (fun _ ↦ n)
  change q n ↔ _ at h
  rw [h]
  simp only [Poly.map_apply]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun j ↦ t (e.symm j), ?_⟩
    rw [← ht]
    apply hS
    rintro (u | b) hb
    · rfl
    · have h : b ∈ D := Finset.mem_preimage.mpr hb
      simp [σ, h]
  · rintro ⟨t, ht⟩
    refine ⟨fun b ↦ Sum.elim (fun _ ↦ n) t (σ (.inr b)), ?_⟩
    rw [← ht]
    congr 1
    funext i
    cases i <;> rfl

private def originIndex (m : ℕ) : Fin ((2 + m) + 1) :=
  Fin.castAdd 1 (Fin.castAdd m (0 : Fin 2))

private def predecessorIndex (m : ℕ) : Fin ((2 + m) + 1) :=
  Fin.castAdd 1 (Fin.castAdd m (1 : Fin 2))

private def witnessIndex {m : ℕ} (i : Fin m) : Fin ((2 + m) + 1) :=
  Fin.castAdd 1 (Fin.natAdd 2 i)

private def successorIndex (m : ℕ) : Fin ((2 + m) + 1) :=
  Fin.natAdd (2 + m) (0 : Fin 1)

private theorem polynomial_term {m : ℕ} (P : Poly (Unit ⊕ Fin m)) :
    ∃ t : Term 1 ((2 + m) + 1), ∀ {X : Type} [MetricSpace X]
      (v : Fin 1 → ℝ) (w : Fin ((2 + m) + 1) → X) (n : ℕ) (z : Fin m → ℕ),
      v 0 = n → (∀ i, dist (w (originIndex m)) (w (witnessIndex i)) = z i) →
      t.eval v w = (P (Sum.elim (fun _ ↦ n) z) : ℝ) := by
  induction P using Poly.induction with
  | H1 i =>
    cases i with
    | inl i =>
      exact ⟨.scalar 0, fun v w n z hv _ ↦ by simpa [Term.eval] using hv⟩
    | inr i =>
      exact ⟨.distance (originIndex m) (witnessIndex i),
        fun v w n z _ hw ↦ by simpa [Term.eval] using hw i⟩
  | H2 c => exact ⟨.rat (c : ℚ), fun v w n z _ _ ↦ by simp [Term.eval]⟩
  | H3 f g ihf ihg =>
    obtain ⟨t, ht⟩ := ihf
    obtain ⟨u, hu⟩ := ihg
    exact ⟨.plus t (.neg u), fun v w n z hv hw ↦ by
      simp [Term.eval, ht v w n z hv hw, hu v w n z hv hw, sub_eq_add_neg]⟩
  | H4 f g ihf ihg =>
    obtain ⟨t, ht⟩ := ihf
    obtain ⟨u, hu⟩ := ihg
    exact ⟨.times t u, fun v w n z hv hw ↦ by
      simp [Term.eval, ht v w n z hv hw, hu v w n z hv hw]⟩

private def numeral {s p : ℕ} : ℕ → Term s p
  | 0 => .rat 0
  | n + 1 => .plus (numeral n) (.rat 1)

@[simp] private theorem eval_numeral {s p : ℕ} (n : ℕ)
    (v : Fin s → ℝ) (w : Fin p → X) : (numeral n : Term s p).eval v w = n := by
  induction n with
  | zero => simp [numeral, Term.eval]
  | succ n ih => simp [numeral, Term.eval, ih]

private def gap (m : ℕ) : QF 1 ((2 + m) + 1) :=
  .neg (.scalarEq (.distance (originIndex m) (successorIndex m))
    (.plus (.distance (originIndex m) (predecessorIndex m)) (.rat 1)))

-- The universal point challenges the claimed gap. If it fills the gap, the
-- existential distance witnesses must satisfy the polynomial equation.
private def reduction {m : ℕ} (t : Term 1 ((2 + m) + 1)) (n : ℕ) : Sentence where
  es := 1
  ep := 2 + m
  us := 0
  up := 1
  matrix := .conj (.scalarEq (.scalar 0) (numeral n))
    (.neg (.conj (.neg (gap m)) (.neg (.scalarEq t (.rat 0)))))

private theorem realize_reduction {m : ℕ} (t : Term 1 ((2 + m) + 1)) (n : ℕ)
    (v : Fin 1 → ℝ) (w : Fin ((2 + m) + 1) → X) :
    (reduction t n).matrix.Realize v w ↔ v 0 = n ∧
      (dist (w (originIndex m)) (w (successorIndex m)) ≠
        dist (w (originIndex m)) (w (predecessorIndex m)) + 1 ∨ t.eval v w = 0) := by
  classical
  simp only [reduction, QF.Realize, Term.eval, eval_numeral, gap, Rat.cast_one, Rat.cast_zero,
    not_and_or, not_not]

private theorem int_dist_nat (a b : ℤ) : dist a b = ((a - b).natAbs : ℝ) := by
  rw [dist_eq_norm, Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private theorem int_dist_exists (a : ℤ) (n : ℕ) : ∃ b : ℤ, dist a b = n := by
  refine ⟨a - n, ?_⟩
  simp [dist_eq_norm, Int.norm_eq_abs]

private theorem exists_dist_nat {a : X}
    (h : ∀ b : X, ∃ c : X, dist a c = dist a b + 1) (n : ℕ) : ∃ b, dist a b = n := by
  induction n with
  | zero => exact ⟨a, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := h b
    exact ⟨c, by simpa [hb] using hc⟩

private theorem valid_reduction {m : ℕ} {P : Poly (Unit ⊕ Fin m)}
    {t : Term 1 ((2 + m) + 1)}
    (ht : ∀ {X : Type} [MetricSpace X] (v : Fin 1 → ℝ) (w : Fin ((2 + m) + 1) → X)
      (n : ℕ) (z : Fin m → ℕ), v 0 = n →
      (∀ i, dist (w (originIndex m)) (w (witnessIndex i)) = z i) →
      t.eval v w = (P (Sum.elim (fun _ ↦ n) z) : ℝ))
    {K : Set Space} (hK : integerLine ∈ K) (n : ℕ) :
    (reduction t n).code ∈ ValidCodes K ↔ ∃ z, P (Sum.elim (fun _ ↦ n) z) = 0 := by
  classical
  rw [code_mem_validCodes]
  constructor
  · intro h
    obtain ⟨x, y, h⟩ := h integerLine hK
    change Fin (2 + m) → ℤ at y
    let a := y (Fin.castAdd m (0 : Fin 2))
    let b := y (Fin.castAdd m (1 : Fin 2))
    obtain ⟨c, hc⟩ := int_dist_exists a ((a - b).natAbs + 1)
    have hstep : dist a c = dist a b + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one, int_dist_nat a b] using hc
    let z : Fin m → ℕ := fun i ↦ (a - y (Fin.natAdd 2 i)).natAbs
    let v := Fin.append x Fin.elim0
    let w := Fin.append y (fun _ : Fin 1 ↦ c)
    obtain ⟨hv, hg | hzero⟩ := (realize_reduction t n v w).mp (h Fin.elim0 (fun _ ↦ c))
    · exact (hg (by simpa [w, originIndex, predecessorIndex, successorIndex, a, b]
        using hstep)).elim
    · refine ⟨z, ?_⟩
      have hval := ht v w n z hv (fun i ↦ by
        simp only [w, originIndex, witnessIndex, Fin.append_left, int_dist_nat, z, a])
      have : (P (Sum.elim (fun _ ↦ n) z) : ℝ) = 0 := hval.symm.trans hzero
      exact_mod_cast this
  · rintro ⟨z, hz⟩ M _
    -- Successor closure gives all natural distances from the chosen origin.
    let a : M.carrier := Classical.choice inferInstance
    by_cases hs : ∀ b : M.carrier, ∃ c : M.carrier, dist a c = dist a b + 1
    · choose y hy using fun i ↦ exists_dist_nat hs (z i)
      refine ⟨fun _ ↦ n, Fin.append ![a, a] y, ?_⟩
      intro u w
      change Fin 0 → ℝ at u
      change Fin 1 → M.carrier at w
      let v := Fin.append (fun _ : Fin 1 ↦ (n : ℝ)) u
      let points := Fin.append (Fin.append ![a, a] y) w
      have hv : v 0 = n := Fin.append_left _ _ (0 : Fin 1)
      refine (realize_reduction t n v points).mpr ⟨hv, Or.inr ?_⟩
      rw [ht v points n z hv (fun i ↦ by simpa [points, originIndex, witnessIndex] using hy i), hz]
      simp
    · push Not at hs
      obtain ⟨b, hb⟩ := hs
      refine ⟨fun _ ↦ n, Fin.append ![a, b] (fun _ ↦ a), ?_⟩
      intro u w
      change Fin 0 → ℝ at u
      change Fin 1 → M.carrier at w
      let points := Fin.append (Fin.append ![a, b] (fun _ : Fin m ↦ a)) w
      refine (realize_reduction t n _ points).mpr ⟨Fin.append_left _ _ (0 : Fin 1), Or.inl ?_⟩
      simpa [points, originIndex, predecessorIndex, successorIndex] using hb (w 0)

private theorem primrec_pair {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun n ↦ Nat.pair (f n) (g n)) :=
  Primrec.nat_iff.mpr ((Primrec.nat_iff.mp hf).pair (Primrec.nat_iff.mp hg))

private theorem primrec_numeral_code (s p : ℕ) :
    Primrec (fun n ↦ (numeral n : Term s p).code) := by
  let oneCode := (Term.rat 1 : Term s p).code
  have h : Nat.Primrec (fun k ↦ Nat.pair 3 (Nat.pair k.unpair.2 oneCode)) :=
    .pair (.const 3) (.pair .right (.const oneCode))
  refine Primrec.nat_iff.mpr ((Nat.Primrec.prec1 ((Term.rat 0 : Term s p).code) h).of_eq ?_)
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.pair 3 (Nat.pair (Nat.unpair (Nat.pair n _)).2 oneCode) =
      Nat.pair 3 (Nat.pair (numeral (s := s) (p := p) n).code oneCode)
    rw [Nat.unpair_pair, ih]

private theorem primrec_reduction_code {m : ℕ} (t : Term 1 ((2 + m) + 1)) :
    Primrec (fun n ↦ (reduction t n).code) := by
  simp only [reduction, Sentence.code]
  unfold QF.code
  exact primrec_pair (Primrec.const _) (primrec_pair (Primrec.const _)
    (primrec_pair (Primrec.const _) (primrec_pair (Primrec.const _)
      (primrec_pair (Primrec.const _) (primrec_pair (primrec_pair (Primrec.const _)
        (primrec_pair (Primrec.const _) (primrec_numeral_code _ _)))
          (Primrec.const (((gap m).neg.conj (QF.scalarEq t (Term.rat 0)).neg).neg.code)))))))

end Helpers

/-- For every class of nonempty metric spaces containing the integer line, its valid
existential-universal sentences form an undecidable set. R. M. Solovay, R. D. Arthan and
J. Harrison, *Some new results on decidability for elementary algebra and geometry*, Ann. Pure
Appl. Logic 163(12) (2012) 1765–1802, doi:10.1016/j.apal.2012.04.003; numbering of
arXiv:0904.3482v3, Theorem 9, p. 34 (not read; unverified). -/
public theorem not_tm2Decidable_validCodes_of_integerLine_mem :
  ∀ (K : Set Space), integerLine ∈ K → ¬ Cslib.Decidability.TM2Decidable (· ∈ ValidCodes K)
    := by
  intro K hK h
  let q : ℕ → Prop := fun n ↦ ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom
  have hq : REPred q :=
    (ComputablePred.halting_problem_re 0).comp (Computable.ofNat Nat.Partrec.Code)
  obtain ⟨m, P, hP⟩ := finite_diophantine hq
  obtain ⟨t, ht⟩ := polynomial_term P
  have hred : ∀ n, q n ↔ (reduction t n).code ∈ ValidCodes K :=
    fun n ↦ (hP n).trans (valid_reduction ht hK n).symm
  have hc := Cslib.Decidability.tm2Decidable_iff_computablePred.mp h
  obtain ⟨g, hg, hchar⟩ := ComputablePred.computable_iff.mp hc
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr
    ⟨fun c ↦ g ((reduction t (Encodable.encode c)).code),
      (hg.comp (primrec_reduction_code t).to_comp).comp Computable.encode, ?_⟩
  funext c
  rw [← congrFun hchar]
  simp [← hred, q, Denumerable.ofNat_encode]

end Cslib.Logic.MetricExistsForall
