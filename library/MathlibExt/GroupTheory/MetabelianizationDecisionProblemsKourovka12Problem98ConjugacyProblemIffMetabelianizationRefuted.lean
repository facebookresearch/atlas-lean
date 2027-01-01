/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Computability.Halting
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Reduce
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# A counterexample to the conjugacy equivalence in Kourovka Problem 12.98(b)

The kernel of a map from the free group of rank five gives a recursively enumerable normal
subgroup `R`. In the quotient by `R`, conjugacy is decidable by a bounded search, but deciding
whether one element is a power of another would solve the halting problem. Two generators in
the kernel reduce this power problem to conjugacy modulo `⁅R, R⁆`. This proves
`conjugacyProblemIffMetabelianization_refuted`.

## Attribution

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 12.98 (V. E.
Shpil'rain). UnsolvedMath record UM-00700915 (`KOU-12.98`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98Wanted

/-- **Kourovka Problem 12.98(b) (V. E. Shpil'rain).** The statement that for every natural
number $n$ and every recursively enumerable normal subgroup $R$ of the free group $F$ on $n$
generators, with commutator subgroup $[R, R]$, the conjugacy problem for $F / R$ is solvable if and
only if the conjugacy problem for $F / [R, R]$ is solvable. -/
def conjugacyProblemIffMetabelianization : Prop :=
  ∀ (n : ℕ) (R : Subgroup (FreeGroup (Fin n))), R.Normal → IsRecursivelyEnumerable R →
    (ConjugacyProblemSolvable R ↔ ConjugacyProblemSolvable ⁅R, R⁆)

open scoped commutatorElement SemidirectProduct

private abbrev SignedWord (n : ℕ) := List (Fin n × Bool)

section CyclicMembership

variable {n : ℕ} {G : Type*} [Group G]

private def baseCoset (H : Subgroup G) : G ⧸ H := QuotientGroup.mk 1

private theorem smul_baseCoset_iff (H : Subgroup G) (g : G) :
    g • baseCoset H = baseCoset H ↔ g ∈ H := by
  rw [baseCoset, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
  simp

-- Record a signed count of visits to each coset when the word crosses a marker.
-- The count lives in an abelian group, so the map kills commutators of kernel elements.
private abbrev CosetExtension (H : Subgroup G) :=
  (G ⧸ H → Multiplicative ℤ) ⋊[mulAutArrow] G

open scoped Classical in
private noncomputable def lampAt (H : Subgroup G) : G ⧸ H → Multiplicative ℤ :=
  fun v => if v = baseCoset H then Multiplicative.ofAdd 1 else 1

open scoped Classical in
private noncomputable def recordMarker (π : FreeGroup (Fin n) →* G) (H : Subgroup G)
    (i : Fin n) : FreeGroup (Fin n) →* CosetExtension H :=
  FreeGroup.lift fun j => ⟨if j = i then lampAt H else 1, π (FreeGroup.of j)⟩

private theorem recordMarker_right (π : FreeGroup (Fin n) →* G) (H : Subgroup G)
    (i : Fin n) (w : FreeGroup (Fin n)) : (recordMarker π H i w).right = π w := by
  have h : SemidirectProduct.rightHom.comp (recordMarker π H i) = π := by
    apply FreeGroup.ext_hom
    intro j
    simp [recordMarker, SemidirectProduct.rightHom_eq_right]
  exact DFunLike.congr_fun h w

private theorem recordMarker_of (π : FreeGroup (Fin n) →* G) (H : Subgroup G)
    (i : Fin n) (hi : π (FreeGroup.of i) = 1) :
    recordMarker π H i (FreeGroup.of i) = SemidirectProduct.inl (lampAt H) := by
  have he : (if i = i then lampAt H else 1) = lampAt H := by simp
  rw [recordMarker, FreeGroup.lift_apply_of, he, hi]
  rfl

private theorem recordMarker_other (π : FreeGroup (Fin n) →* G) (H : Subgroup G)
    {i j : Fin n} (h : j ≠ i) :
    recordMarker π H i (FreeGroup.of j) = SemidirectProduct.inr (π (FreeGroup.of j)) := by
  rw [recordMarker, FreeGroup.lift_apply_of, ite_eq_right (fun e => (h e).elim)]
  rfl

private theorem recordMarker_word (π : FreeGroup (Fin n) →* G) (H : Subgroup G)
    (i : Fin n) (w : SignedWord n) (hw : ∀ a ∈ w, a.1 ≠ i) :
    recordMarker π H i (FreeGroup.mk w) = SemidirectProduct.inr (π (FreeGroup.mk w)) := by
  induction w with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons a w ih =>
    have ha := recordMarker_other π H (hw a List.mem_cons_self)
    have ht := ih (fun b hb => hw b (List.mem_cons_of_mem a hb))
    obtain ⟨i, ε⟩ := a
    change recordMarker π H _ (FreeGroup.mk [(i, ε)] * FreeGroup.mk w) =
      SemidirectProduct.inr (π (FreeGroup.mk [(i, ε)] * FreeGroup.mk w))
    cases ε <;> simp only [FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of, map_mul, map_inv, ha, ht]

private theorem derived_le_ker_recordMarker (π : FreeGroup (Fin n) →* G)
    (H : Subgroup G) (i : Fin n) : ⁅π.ker, π.ker⁆ ≤ (recordMarker π H i).ker := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  have ha' : (recordMarker π H i a).right = 1 :=
    (recordMarker_right π H i a).trans (MonoidHom.mem_ker.mp ha)
  have hb' : (recordMarker π H i b).right = 1 :=
    (recordMarker_right π H i b).trans (MonoidHom.mem_ker.mp hb)
  ext <;> simp [SemidirectProduct.mul_left, ha', hb', mul_comm]

private theorem marker_equation (H : Subgroup G) (r s t : G)
    (ht : t ∈ H) (c : CosetExtension H) (hc : c.right = r)
    (h : c * (SemidirectProduct.inl (lampAt H) * SemidirectProduct.inr t) =
      (SemidirectProduct.inr s * SemidirectProduct.inl (lampAt H) *
        (SemidirectProduct.inr s)⁻¹ * SemidirectProduct.inr t) * c) :
    r ∈ H ↔ s ∈ H := by
  classical
  have hfix : t⁻¹ • baseCoset H = baseCoset H :=
    (smul_baseCoset_iff H t⁻¹).mpr (H.inv_mem ht)
  have e := congrArg (fun d : CosetExtension H => d.left (baseCoset H)) h
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
    SemidirectProduct.right_inr, ← map_inv, Pi.mul_apply,
    mulAutArrow_apply_apply, map_one, mul_one, one_mul, hc,
    mul_inv_cancel] at e
  change c.left (baseCoset H) * lampAt H (r⁻¹ • baseCoset H) =
    lampAt H (s⁻¹ • baseCoset H) * c.left (t⁻¹ • baseCoset H) at e
  rw [hfix] at e
  have he : lampAt H (r⁻¹ • baseCoset H) = lampAt H (s⁻¹ • baseCoset H) := by
    apply mul_left_cancel (a := c.left (baseCoset H))
    exact e.trans (mul_comm ..)
  simp only [lampAt, smul_baseCoset_iff, inv_mem_iff] at he
  have hne : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := by decide
  by_cases hr : r ∈ H <;> by_cases hs : s ∈ H <;> simp_all [Ne.symm hne]

-- The two markers force the conjugator and the second word into the same cyclic subgroup.
private theorem cyclicMembership_iff_markerConjugacy (π : FreeGroup (Fin n) →* G)
    {i j : Fin n} (hij : i ≠ j) (hi : π (FreeGroup.of i) = 1) (hj : π (FreeGroup.of j) = 1)
    (x y : SignedWord n)
    (hx : ∀ a ∈ x, a.1 ≠ i ∧ a.1 ≠ j) (hy : ∀ a ∈ y, a.1 ≠ i ∧ a.1 ≠ j) :
    π (FreeGroup.mk y) ∈ Subgroup.zpowers (π (FreeGroup.mk x)) ↔
      ∃ u : FreeGroup (Fin n),
        u * (FreeGroup.of i * (FreeGroup.of j * FreeGroup.mk x)) * u⁻¹ *
          (FreeGroup.mk y * FreeGroup.of i * (FreeGroup.mk y)⁻¹ *
            (FreeGroup.of j * FreeGroup.mk x))⁻¹ ∈ ⁅π.ker, π.ker⁆ := by
  let a := FreeGroup.of i
  let b := FreeGroup.of j
  let v := FreeGroup.mk x
  let w := FreeGroup.mk y
  let H := Subgroup.zpowers (π v)
  constructor
  · intro hw
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hw
    let u := (b * v) ^ k
    let Q := QuotientGroup.mk' ⁅π.ker, π.ker⁆
    have hs : π u = π w := by
      simpa [u, b, hj] using hk
    have hcomm : Commute (Q (w⁻¹ * u)) (Q a) := by
      apply commutatorElement_eq_one_iff_mul_comm.mp
      rw [← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.commutator_mem_commutator (by simp [MonoidHom.mem_ker, hs]) hi)
    refine ⟨u, (QuotientGroup.eq_one_iff _).mp ?_⟩
    have hconj : Q u * Q a * (Q u)⁻¹ = Q w * Q a * (Q w)⁻¹ := by
      simp only [map_mul, map_inv] at hcomm
      calc
        _ = Q w * (((Q w)⁻¹ * Q u) * Q a) * (Q u)⁻¹ := by group
        _ = Q w * (Q a * ((Q w)⁻¹ * Q u)) * (Q u)⁻¹ := by rw [hcomm.eq]
        _ = _ := by group
    have hcentral : Commute (Q u) (Q (b * v)) := by
      rw [show Q u = Q (b * v) ^ k from map_zpow Q (b * v) k]
      exact (Commute.refl _).zpow_left _
    suffices e : Q u * Q (a * (b * v)) = Q (w * a * w⁻¹ * (b * v)) * Q u by
      change Q (u * (a * (b * v)) * u⁻¹ * (w * a * w⁻¹ * (b * v))⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, e]
      group
    calc
      _ = (Q u * Q a * (Q u)⁻¹) * (Q u * Q (b * v)) := by
        rw [map_mul Q a]
        group
      _ = (Q w * Q a * (Q w)⁻¹) * (Q (b * v) * Q u) := by rw [hconj, hcentral.eq]
      _ = _ := by simp [mul_assoc]
  · rintro ⟨u, hu⟩
    have eqn (m : Fin n) :
        recordMarker π H m u * recordMarker π H m (a * (b * v)) =
        recordMarker π H m (w * a * w⁻¹ * (b * v)) * recordMarker π H m u := by
      have e := (MonoidHom.mem_ker.mp (derived_le_ker_recordMarker π H m hu))
      rw [map_mul, map_mul, map_mul, map_inv, map_inv] at e
      exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e)
    have hv : π v ∈ H := Subgroup.mem_zpowers _
    have hwj := recordMarker_word π H j y fun l hl => (hy l hl).2
    have hxj := recordMarker_word π H j x fun l hl => (hx l hl).2
    have eu := eqn j
    simp only [map_mul, map_inv, a, b, v, w, hwj, hxj,
      recordMarker_other π H hij, hi, map_one, one_mul, recordMarker_of π H j hj,
      mul_one, mul_inv_cancel] at eu
    have hfirst := marker_equation H (π u) 1 (π v) hv _ (recordMarker_right π H j u)
    have huH : π u ∈ H := (hfirst (by simpa only [map_one, one_mul, mul_one, inv_one] using eu)).mpr
      (H.one_mem)
    have e := eqn i
    simp only [map_mul, map_inv, a, b, v, w, recordMarker_of π H i hi,
      recordMarker_other π H hij.symm, hj, map_one, one_mul,
      recordMarker_word π H i x (fun l hl => (hx l hl).1),
      recordMarker_word π H i y (fun l hl => (hy l hl).1)] at e
    exact (marker_equation H (π u) (π w) (π v) hv _ (recordMarker_right π H i u) e).mp huH

end CyclicMembership

noncomputable section

section Counterexample

open LaurentPolynomial

private abbrev Laurent := LaurentPolynomial ℤ
private abbrev RationalLamps := ℕ →₀ ℚ

private def running (n t : ℕ) : Bool :=
  ((Denumerable.ofNat Nat.Partrec.Code n).evaln t 0).isSome

private def halts (n : ℕ) : Prop := ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom

private theorem halts_iff (n : ℕ) : halts n ↔ ∃ t, running n t = true := by
  unfold halts running
  rw [Nat.Partrec.Code.eval_eq_rfindOpt, Nat.rfindOpt_dom]
  simp only [Option.isSome_iff_exists, Option.mem_def]

private theorem halts_not_computable : ¬ ComputablePred halts := by
  intro h
  apply ComputablePred.halting_problem 0
  exact ComputablePred.computable_of_manyOneReducible
    ⟨Encodable.encode, Primrec.encode.to_comp, fun c => by simp [halts]⟩ h

-- A halt within t steps makes 4^t vanish in coordinate n. Without a halt the
-- coordinate stays a copy of ℚ. The nested subgroups make these relations additive.
private def multiplesAt (n : ℕ) : AddSubgroup ℚ where
  carrier := {r | r = 0 ∨ ∃ t, running n t = true ∧ r ∈ AddSubgroup.zmultiples ((4 : ℚ) ^ t)}
  zero_mem' := Or.inl rfl
  add_mem' {r s} hr hs := by
    rcases hr with rfl | ⟨t, ht, hr⟩
    · simpa using hs
    rcases hs with rfl | ⟨u, hu, hs⟩
    · simpa using Or.inr ⟨t, ht, hr⟩
    have incl {a b : ℕ} (h : a ≤ b) :
        AddSubgroup.zmultiples ((4 : ℚ) ^ b) ≤ AddSubgroup.zmultiples ((4 : ℚ) ^ a) := by
      apply AddSubgroup.zmultiples_le.mpr
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(4 ^ (b - a) : ℕ), ?_⟩
      rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
      congr 1
      omega
    rcases le_total t u with h | h
    · exact Or.inr ⟨t, ht, (AddSubgroup.zmultiples _).add_mem hr (incl h hs)⟩
    · exact Or.inr ⟨u, hu, (AddSubgroup.zmultiples _).add_mem (incl h hr) hs⟩
  neg_mem' {r} hr := by
    rcases hr with rfl | ⟨t, ht, hr⟩
    · exact Or.inl neg_zero
    · exact Or.inr ⟨t, ht, (AddSubgroup.zmultiples _).neg_mem hr⟩

private def lampRelations : AddSubgroup RationalLamps where
  carrier := {f | ∀ n, f n ∈ multiplesAt n}
  zero_mem' := fun n => (multiplesAt n).zero_mem
  add_mem' hf hg n := (multiplesAt n).add_mem (hf n) (hg n)
  neg_mem' hf n := (multiplesAt n).neg_mem (hf n)

private abbrev LampQuotient := RationalLamps ⧸ lampRelations

private abbrev Label := ℕ × ℕ × ℕ

-- Encode a coordinate and denominator at arbitrarily isolated Laurent exponents.
-- The third entry varies the spacing without changing the value at the chosen exponent.
private def labelPosition (p : Label) : ℕ := 2 ^ Encodable.encode p

private def positionIndex (i : ℤ) : Option ℕ :=
  if i < 0 then none else (List.range (i.toNat + 1)).find? fun k => 2 ^ k == i.toNat

private noncomputable def labelValue (p : Label) : RationalLamps :=
  Finsupp.single p.1 (1 / (p.2.1 + 1))

private noncomputable def centreLabel (i : ℤ) : RationalLamps :=
  (positionIndex i).elim 0 fun k => labelValue (Denumerable.ofNat Label k)

private theorem positionIndex_eq_some {i : ℤ} {k : ℕ} :
    positionIndex i = some k ↔ i = ((2 ^ k : ℕ) : ℤ) := by
  have strict : StrictMono (fun j : ℕ => (2 : ℕ) ^ j) :=
    fun _ _ h => pow_lt_pow_right₀ (by decide) h
  unfold positionIndex
  split
  · simp only [reduceCtorEq, false_iff]
    have h : 0 ≤ (((2 ^ k : ℕ) : ℤ)) := Int.natCast_nonneg _
    omega
  · rename_i hi
    have hn : 0 ≤ i := le_of_not_gt hi
    constructor
    · intro h
      have he := List.find?_some h
      simp only [beq_iff_eq] at he
      omega
    · intro h
      subst i
      have he : ((List.range (2 ^ k + 1)).find? fun j => 2 ^ j == 2 ^ k).isSome := by
        apply List.find?_isSome.mpr
        refine ⟨k, List.mem_range.mpr ?_, by simp⟩
        exact Nat.lt_succ_of_le (Nat.lt_two_pow_self.le)
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp he
      have hj' := List.find?_some hj
      simp only [beq_iff_eq] at hj'
      simpa only [Int.toNat_natCast, strict.injective hj'] using hj

private theorem centreLabel_position (p : Label) :
    centreLabel (labelPosition p) = labelValue p := by
  rw [centreLabel, positionIndex_eq_some.mpr (rfl : (labelPosition p : ℤ) = _)]
  change labelValue (Denumerable.ofNat Label (Encodable.encode p)) = labelValue p
  rw [Denumerable.ofNat_encode]

private theorem centreLabel_isolated (n d bound : ℕ) :
    ∃ k : ℕ, ∀ z : ℤ, z ≠ 0 → z.natAbs ≤ bound →
      centreLabel ((labelPosition (n, d, k) : ℤ) + z) = 0 := by
  refine ⟨bound + 2, ?_⟩
  intro z hne hb
  let e := Encodable.encode (n, d, bound + 2)
  have hl : bound + 2 ≤ e := (Nat.right_le_pair d (bound + 2)).trans (Nat.right_le_pair ..)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  change centreLabel (((2 ^ e : ℕ) : ℤ) + z) = 0
  cases heq : positionIndex (((2 ^ e : ℕ) : ℤ) + z) with
  | none => rw [centreLabel, heq]; rfl
  | some j =>
    have h := positionIndex_eq_some.mp heq
    have hpow : bound < 2 ^ r := (show bound ≤ r by omega).trans_lt Nat.lt_two_pow_self
    rcases lt_trichotomy j e with hj | rfl | hj
    · have hle : 2 ^ j ≤ (2 : ℕ) ^ r :=
        pow_le_pow_right₀ (by decide) (show j ≤ r by omega)
      rw [hr, pow_succ] at h
      omega
    · omega
    · have hle : 2 ^ (e + 1) ≤ (2 : ℕ) ^ j := pow_le_pow_right₀ (by decide) hj
      rw [pow_succ] at hle
      have hrep : 2 ^ e = 2 ^ r * 2 := by rw [hr, pow_succ]
      omega

private theorem monomial_eq_single (i m : ℤ) :
    C m * T i = (AddMonoidAlgebra.single i m : Laurent) := by
  change AddMonoidAlgebra.single 0 m * AddMonoidAlgebra.single i 1 = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

private noncomputable def labelHom : Laurent →+ RationalLamps :=
  (Finsupp.liftAddHom fun i => zmultiplesHom _ (centreLabel i)).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

@[local simp] private theorem labelHom_monomial (i : ℤ) (m : ℤ) :
    labelHom (C m * T i) = m • centreLabel i := by
  rw [monomial_eq_single]
  change Finsupp.liftAddHom (fun j => zmultiplesHom _ (centreLabel j)) (Finsupp.single i m) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

private noncomputable def centralMap : Laurent →+ LampQuotient :=
  (QuotientAddGroup.mk' lampRelations).comp labelHom

private theorem labelHom_mul_monomial (f : Laurent) (i : ℤ) (m : ℤ) :
    labelHom (f * (C m * T i)) =
      f.coeff.sum (fun j b => (b * m) • centreLabel (j + i)) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    rw [add_mul, map_add, hf, hg]
    change _ = (f.coeff + g.coeff).sum _
    exact (Finsupp.sum_add_index' (by simp) (by intros; rw [add_mul, add_zsmul])).symm
  | C_mul_T j b =>
    rw [mul_mul_mul_comm, ← map_mul, ← T_add, labelHom_monomial, monomial_eq_single]
    change _ = (Finsupp.single j b).sum _
    simp [Finsupp.sum_single_index]

-- A nonzero Laurent polynomial can pair with another polynomial to give any rational lamp.
private theorem labelHom_pair_surjective (f : Laurent) (hf : f ≠ 0) :
    Function.Surjective (fun g : Laurent => labelHom (f * g)) := by
  classical
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (by simpa using hf : f.coeff ≠ 0)
  have hi' : f.coeff i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let bound := f.coeff.support.sup (fun j => (j - i).natAbs)
  suffices aux : ∀ n (q : ℚ), ∃ g : Laurent, labelHom (f * g) = Finsupp.single n q by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      change labelHom (f * a) = x at ha
      change labelHom (f * b) = y at hb
      exact ⟨a + b, by change labelHom (f * (a + b)) = _; rw [mul_add, map_add, ha, hb]⟩
    | single n q => exact aux n q
  intro n q
  let u := q / (f.coeff i : ℚ)
  obtain ⟨k, hk⟩ := centreLabel_isolated n (u.den - 1) bound
  let p : Label := (n, u.den - 1, k)
  let j : ℤ := (labelPosition p : ℤ) - i
  refine ⟨C u.num * T j, ?_⟩
  rw [labelHom_mul_monomial, Finsupp.sum,
    Finset.sum_eq_single i (fun l hl hli => ?_) (fun h => (h hi).elim)]
  · have he : i + j = (labelPosition p : ℤ) := by dsimp [j]; omega
    rw [he, centreLabel_position]
    have hd : ((u.den - 1 : ℕ) : ℚ) + 1 = u.den := by
      exact_mod_cast (show u.den - 1 + 1 = u.den by have := u.den_pos; omega)
    have hh : (f.coeff i * u.num : ℤ) • (1 / (((u.den - 1 : ℕ) : ℚ) + 1)) = q := by
      rw [hd, zsmul_eq_mul, Int.cast_mul, mul_assoc, mul_one_div, Rat.num_div_den]
      dsimp [u]
      exact mul_div_cancel₀ _ (by exact_mod_cast hi')
    ext a
    by_cases ha : n = a
    · subst a
      simpa [labelValue, p] using hh
    · simp [labelValue, p, Finsupp.single_eq_of_ne (Ne.symm ha)]
  · have he : l + j = (labelPosition p : ℤ) + (l - i) := by dsimp [j]; omega
    rw [he, hk _ (sub_ne_zero.mpr hli) (Finset.le_sup (f := fun j => (j - i).natAbs) hl), smul_zero]

private theorem centralMap_pair_surjective (f : Laurent) (hf : f ≠ 0) :
    Function.Surjective (fun g : Laurent => centralMap (f * g)) :=
  (QuotientAddGroup.mk'_surjective lampRelations).comp (labelHom_pair_surjective f hf)

private def translate (t : ℤ) (f : Laurent) : Laurent := T t * f

@[local simp] private lemma translate_zero (x : Laurent) : translate 0 x = x := by
  simp [translate]

@[local simp] private lemma translate_add (t : ℤ) (x y : Laurent) :
    translate t (x + y) = translate t x + translate t y := by
  simp [translate, mul_add]

@[local simp] private lemma translate_zero' (t : ℤ) : translate t 0 = 0 := by
  simp [translate]

@[local simp] private lemma translate_translate (s t : ℤ) (x : Laurent) :
    translate s (translate t x) = translate (s + t) x := by
  rw [translate, translate, ← mul_assoc, ← T_add]
  rfl

@[local simp] private lemma translate_neg (t : ℤ) (x : Laurent) :
    translate t (-x) = -translate t x := by
  simp [translate]

@[local simp] private lemma translate_pair (t : ℤ) (x y : Laurent) :
    translate t x * translate (-t) y = x * y := by
  simp only [translate]
  rw [mul_mul_mul_comm, ← T_add, add_neg_cancel, T_zero, one_mul]

-- Height acts on the two Laurent polynomials by opposite shifts, preserving their
-- product. Its image under centralMap supplies the central term in multiplication.
private structure ShiftGroup where
  left : Laurent
  right : Laurent
  centre : LampQuotient
  height : ℤ

private theorem shiftGroup_ext {a b : ShiftGroup} (h₁ : a.left = b.left)
    (h₂ : a.right = b.right) (h₃ : a.centre = b.centre) (h₄ : a.height = b.height) : a = b := by
  cases a
  cases b
  simp_all

private instance extensionMul : Mul (ShiftGroup) :=
  ⟨fun a b => ⟨a.left + translate a.height b.left, a.right + translate (-a.height) b.right,
    a.centre + b.centre + centralMap (a.left * translate (-a.height) b.right), a.height + b.height⟩⟩

private instance extensionOne : One (ShiftGroup) := ⟨⟨0, 0, 0, 0⟩⟩

private instance extensionInv : Inv (ShiftGroup) :=
  ⟨fun a => ⟨translate (-a.height) (-a.left), translate a.height (-a.right),
    centralMap (a.left * a.right) - a.centre, -a.height⟩⟩

@[local simp] private theorem ext_mul_left (a b : ShiftGroup) :
    (a * b).left = a.left + translate a.height b.left := rfl

@[local simp] private theorem ext_mul_right (a b : ShiftGroup) :
    (a * b).right = a.right + translate (-a.height) b.right := rfl

@[local simp] private theorem ext_mul_centre (a b : ShiftGroup) :
    (a * b).centre = a.centre + b.centre + centralMap (a.left * translate (-a.height) b.right) :=
  rfl

@[local simp] private theorem ext_mul_height (a b : ShiftGroup) :
    (a * b).height = a.height + b.height := rfl

@[local simp] private theorem ext_one_left : (1 : ShiftGroup).left = 0 := rfl
@[local simp] private theorem ext_one_right : (1 : ShiftGroup).right = 0 := rfl
@[local simp] private theorem ext_one_centre : (1 : ShiftGroup).centre = 0 := rfl
@[local simp] private theorem ext_one_height : (1 : ShiftGroup).height = 0 := rfl

@[local simp] private theorem ext_inv_left (a : ShiftGroup) :
    a⁻¹.left = translate (-a.height) (-a.left) := rfl

@[local simp] private theorem ext_inv_right (a : ShiftGroup) :
    a⁻¹.right = translate a.height (-a.right) := rfl

@[local simp] private theorem ext_inv_centre (a : ShiftGroup) :
    a⁻¹.centre = centralMap (a.left * a.right) - a.centre := rfl

@[local simp] private theorem ext_inv_height (a : ShiftGroup) : a⁻¹.height = -a.height := rfl

private instance extensionGroup : Group (ShiftGroup) where
  __ := extensionOne
  __ := extensionMul
  __ := extensionInv
  mul_assoc a b c := by
    have h :
        translate a.height b.left * translate (-(a.height + b.height)) c.right =
          b.left * translate (-b.height) c.right := by
      rw [neg_add, ← translate_translate (-a.height) (-b.height), translate_pair]
    apply shiftGroup_ext
    · simp [add_assoc]
    · simp [add_assoc, add_comm (-b.height) (-a.height)]
    · simp only [ext_mul_centre, ext_mul_left, ext_mul_height, ext_mul_right, add_mul, mul_add,
        translate_add, translate_translate, map_add, h]
      simp only [neg_add]
      abel
    · simp [add_assoc]
  one_mul a := by apply shiftGroup_ext <;> simp
  mul_one a := by apply shiftGroup_ext <;> simp
  inv_mul_cancel a := by
    apply shiftGroup_ext
    · simp
    · simp
    · have h := translate_pair (-a.height) a.left a.right
      rw [neg_neg] at h
      simp [h]
    · simp

private def shiftElt (t : ℤ) : ShiftGroup := ⟨0, 0, 0, t⟩

private def leftLamp (f : Laurent) : ShiftGroup := ⟨f, 0, 0, 0⟩

private def rightLamp (f : Laurent) : ShiftGroup := ⟨0, f, 0, 0⟩

private def centralLamp (z : LampQuotient) : ShiftGroup := ⟨0, 0, z, 0⟩

private def transHom : Multiplicative ℤ →* ShiftGroup where
  toFun t := shiftElt t.toAdd
  map_one' := rfl
  map_mul' _ _ := by apply shiftGroup_ext <;> simp [shiftElt]

private def centralHom : Multiplicative LampQuotient →* ShiftGroup where
  toFun z := centralLamp z.toAdd
  map_one' := rfl
  map_mul' _ _ := by apply shiftGroup_ext <;> simp [centralLamp]

private theorem central_commute (z : LampQuotient) (a : ShiftGroup) :
    Commute (centralLamp z) a := by
  apply shiftGroup_ext <;> simp [centralLamp, add_comm]

private theorem trans_left (t : ℤ) (f : Laurent) :
    (shiftElt t : ShiftGroup) * leftLamp f * (shiftElt t)⁻¹ = leftLamp (translate t f) := by
  apply shiftGroup_ext <;> simp [shiftElt, leftLamp]

private theorem trans_right (t : ℤ) (f : Laurent) :
    (shiftElt t : ShiftGroup) * rightLamp f * (shiftElt t)⁻¹ = rightLamp (translate (-t) f) := by
  apply shiftGroup_ext <;> simp [shiftElt, rightLamp]

private theorem lamps_commutator (f g : Laurent) :
    ⁅(leftLamp f : ShiftGroup), rightLamp g⁆ = centralLamp (centralMap (f * g)) := by
  apply shiftGroup_ext <;> simp [commutatorElement_def, leftLamp, rightLamp, centralLamp]

private def chosenGen (i : Fin 5) : ShiftGroup :=
  if i = 2 then shiftElt 1 else if i = 3 then leftLamp 1 else if i = 4 then rightLamp 1 else 1

private def evaluate : FreeGroup (Fin 5) →* ShiftGroup := FreeGroup.lift chosenGen

private theorem eval_of (i : Fin 5) : evaluate (FreeGroup.of i) = chosenGen i :=
  FreeGroup.lift_apply_of

private def shiftWord (t : ℕ) (positive : Bool) : SignedWord 5 := List.replicate t (2, positive)

private def powersWord (l : SignedWord 5) (copies : ℕ) : SignedWord 5 :=
  (List.replicate copies l).flatten

private theorem evaluate_powers (l : SignedWord 5) (copies : ℕ) :
    evaluate (FreeGroup.mk (powersWord l copies)) =
      (evaluate (FreeGroup.mk l)) ^ copies := by
  induction copies with
  | zero => simp [powersWord, ← FreeGroup.one_eq_mk]
  | succ k ih => simp only [powersWord, List.replicate_succ, List.flatten_cons,
      ← FreeGroup.mul_mk, map_mul, pow_succ' (n := k), ← ih, powersWord]

private theorem evaluate_shiftWord (t : ℕ) (positive : Bool) :
    evaluate (FreeGroup.mk (shiftWord t positive)) =
      shiftElt (if positive then (t : ℤ) else -(t : ℤ)) := by
  rw [show shiftWord t positive = powersWord [(2, positive)] t by
    induction t <;> simp [shiftWord, powersWord, List.replicate_succ, *]]
  rw [evaluate_powers]
  cases positive
  · rw [FreeGroup.mk_eq_inv_of, map_inv, eval_of]
    change ((transHom (Multiplicative.ofAdd 1))⁻¹) ^ t = _
    rw [← map_inv, ← map_pow]
    change shiftElt (t • (-1 : ℤ)) = _
    simp
  · rw [FreeGroup.mk_eq_of, eval_of]
    change (transHom (Multiplicative.ofAdd 1)) ^ t = _
    rw [← map_pow]
    change shiftElt (t • (1 : ℤ)) = _
    simp

private def probeWord (n : ℕ) : SignedWord 5 :=
  let t := labelPosition (n, 0, 0)
  let l := shiftWord t false ++ [(4, true)] ++ shiftWord t true
  [(3, true)] ++ l ++ [(3, false)] ++ FreeGroup.invRev l

private theorem evaluate_probeWord (n : ℕ) :
    evaluate (FreeGroup.mk (probeWord n)) =
      centralLamp (QuotientAddGroup.mk' lampRelations (Finsupp.single n 1)) := by
  let t := labelPosition (n, 0, 0)
  let l := shiftWord t false ++ [(4, true)] ++ shiftWord t true
  have hl : evaluate (FreeGroup.mk l) = rightLamp (T t) := by
    change evaluate (FreeGroup.mk ((shiftWord t false ++ [(4, true)]) ++ shiftWord t true)) = _
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, FreeGroup.mk_eq_of, eval_of,
      evaluate_shiftWord, evaluate_shiftWord]
    have he : (shiftElt ((t : ℤ))) = (shiftElt (-(t : ℤ)))⁻¹ := by
      apply shiftGroup_ext <;> simp [shiftElt]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [show chosenGen 4 = rightLamp 1 by simp [chosenGen], he, trans_right]
    simp [translate]
  change evaluate (FreeGroup.mk ([(3, true)] ++ l ++ [(3, false)] ++ FreeGroup.invRev l)) = _
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  simp only [map_mul, map_inv, hl, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of, eval_of]
  have hgen : chosenGen 3 = leftLamp 1 := by simp [chosenGen]
  rw [hgen, ← commutatorElement_def, lamps_commutator, one_mul]
  have hlabel : labelHom (T t) = Finsupp.single n 1 := by
    calc
      _ = labelHom (C 1 * T (t : ℤ)) := by simp
      _ = centreLabel t := by rw [labelHom_monomial, one_zsmul]
      _ = _ := by rw [show (t : ℤ) = labelPosition (n, 0, 0) from rfl, centreLabel_position]
                  simp [labelValue]
  rw [show centralMap (T t) = (QuotientAddGroup.mk' lampRelations) (labelHom (T t)) from rfl,
    hlabel]

-- The probe represents the unit vector e at n. It belongs to the subgroup generated
-- by 3e exactly when some (3k - 1)e vanishes. A halt supplies 3k - 1 = -4^t.
private theorem probeWord_iff_halts (n : ℕ) :
    evaluate (FreeGroup.mk (probeWord n)) ∈
      Subgroup.zpowers (evaluate (FreeGroup.mk (powersWord (probeWord n) 3))) ↔ halts n := by
  rw [evaluate_powers, evaluate_probeWord, Subgroup.mem_zpowers_iff]
  let q := QuotientAddGroup.mk' lampRelations
  let e : RationalLamps := Finsupp.single n 1
  have he (k : ℤ) :
      (centralLamp (q e) ^ (3 : ℕ)) ^ k = centralLamp (q ((k * 3) • e)) := by
    change ((centralHom (Multiplicative.ofAdd (q e))) ^ (3 : ℕ)) ^ k = _
    rw [← map_pow, ← map_zpow]
    change centralLamp (k • (3 : ℕ) • q e) = centralLamp (q ((k * 3) • e))
    rw [← natCast_zsmul, Nat.cast_ofNat, map_zsmul, mul_zsmul]
  change (∃ k : ℤ, (centralLamp (q e) ^ (3 : ℕ)) ^ k = centralLamp (q e)) ↔ halts n
  constructor
  · rintro ⟨k, hk⟩
    rw [he] at hk
    have hh : (k * 3 - 1 : ℤ) • e ∈ lampRelations := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change q ((k * 3 - 1 : ℤ) • e) = 0
      rw [sub_smul, map_sub, one_smul]
      exact sub_eq_zero.mpr (congrArg ShiftGroup.centre hk)
    have hₙ : ((k * 3 - 1 : ℤ) : ℚ) ∈ multiplesAt n := by
      change ∀ i, (((k * 3 - 1 : ℤ) • e) : RationalLamps) i ∈ multiplesAt i at hh
      simpa [e, zsmul_eq_mul] using hh n
    rcases hₙ with hz | ⟨t, ht, -⟩
    · have hz' : (k * 3 - 1 : ℤ) = 0 := by exact_mod_cast hz
      omega
    · exact (halts_iff _).mpr ⟨t, ht⟩
  · intro h
    obtain ⟨t, ht⟩ := (halts_iff _).mp h
    have hm (s : ℕ) : (4 : ℤ) ^ s % 3 = 1 := by
      induction s with
      | zero => decide
      | succ s ih =>
        rw [pow_succ, Int.mul_emod, ih]
        decide
    let k : ℤ := ((4 : ℤ) ^ t) / 3
    have hneg : (-k * 3 - 1 : ℤ) = -((4 : ℤ) ^ t) := by
      have := hm t
      omega
    refine ⟨-k, ?_⟩
    rw [he]
    congr 1
    apply sub_eq_zero.mp
    rw [← map_sub]
    have hd : (-k * 3) • e - e = (-((4 : ℤ) ^ t)) • e := by
      rw [← hneg, sub_smul, one_smul]
    rw [hd]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    change ∀ m, (_ : RationalLamps) m ∈ multiplesAt m
    intro m
    by_cases hm : m = n
    · subst m
      simp only [e, Finsupp.smul_apply, Finsupp.single_eq_same, zsmul_eq_mul, mul_one]
      refine Or.inr ⟨t, ht, AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, ?_⟩⟩
      simp
    · simp [e, Finsupp.single_eq_of_ne hm, (multiplesAt m).zero_mem]

-- Code integers as differences of naturals and polynomials as lists of signed monomials.
-- A state stores the height, both Laurent coordinates and a polynomial lifting the centre.
private abbrev IntCode := ℕ × ℕ
private abbrev TermCode := IntCode × Bool
private abbrev PolyCode := List TermCode
private abbrev StateCode := IntCode × PolyCode × PolyCode × PolyCode

private def intVal (a : IntCode) : ℤ := (a.1 : ℤ) - a.2
private def intAdd (a b : IntCode) : IntCode := (a.1 + b.1, a.2 + b.2)
private def intNeg (a : IntCode) : IntCode := (a.2, a.1)
private def intMulNat (n : ℕ) (a : IntCode) : IntCode := (n * a.1, n * a.2)
private def intAbs (a : IntCode) : ℕ := (a.1 - a.2) + (a.2 - a.1)
private def intEqual (a b : IntCode) : Bool := a.1 + b.2 == a.2 + b.1
private def intZero (a : IntCode) : Bool := a.1 == a.2
private def signCode (b : Bool) : IntCode := cond b (1, 0) (0, 1)

@[local simp] private lemma intVal_add (a b : IntCode) :
    intVal (intAdd a b) = intVal a + intVal b := by simp [intVal, intAdd]; ring

@[local simp] private lemma intVal_neg (a : IntCode) : intVal (intNeg a) = -intVal a := by
  simp [intVal, intNeg]

@[local simp] private lemma intVal_mulNat (n : ℕ) (a : IntCode) :
    intVal (intMulNat n a) = (n : ℤ) * intVal a := by simp [intVal, intMulNat]; ring

private lemma intAbs_eq (a : IntCode) : intAbs a = (intVal a).natAbs := by
  obtain ⟨a, b⟩ := a
  simp only [intAbs, intVal]
  omega

private lemma intEqual_iff (a b : IntCode) : intEqual a b = true ↔ intVal a = intVal b := by
  simp only [intEqual, beq_iff_eq, intVal]
  omega

private lemma intZero_iff (a : IntCode) : intZero a = true ↔ intVal a = 0 := by
  simp only [intZero, beq_iff_eq, intVal]
  omega

private def monomial (a : TermCode) : Laurent := C (intVal (signCode a.2)) * T (intVal a.1)
private def polyVal (l : PolyCode) : Laurent := (l.map monomial).sum
private def polyNeg (l : PolyCode) : PolyCode := l.map fun a => (a.1, !a.2)
private def polyShift (t : IntCode) (l : PolyCode) : PolyCode :=
  l.map fun a => (intAdd t a.1, a.2)

private def polyMul (l r : PolyCode) : PolyCode :=
  l.flatMap fun a => r.map fun b => (intAdd a.1 b.1, a.2 == b.2)

@[local simp] private lemma polyVal_nil : polyVal [] = 0 := rfl

@[local simp] private lemma polyVal_cons (a : TermCode) (l : PolyCode) :
    polyVal (a :: l) = monomial a + polyVal l := rfl

@[local simp] private lemma polyVal_append (l r : PolyCode) :
    polyVal (l ++ r) = polyVal l + polyVal r := by simp [polyVal]

@[local simp] private lemma polyVal_neg (l : PolyCode) :
    polyVal (polyNeg l) = -polyVal l := by
  induction l with
  | nil => simp [polyNeg]
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    change monomial (a, !b) + polyVal (polyNeg l) = -(monomial (a, b) + polyVal l)
    rw [ih]
    cases b <;> simp [monomial, signCode, intVal, add_comm]

@[local simp] private lemma polyVal_shift (t : IntCode) (l : PolyCode) :
    polyVal (polyShift t l) = translate (intVal t) (polyVal l) := by
  induction l with
  | nil => simp [polyShift]
  | cons a l ih =>
    simp only [polyShift, List.map_cons, polyVal_cons, translate_add]
    rw [← polyShift, ih]
    congr 1
    simp only [monomial, intVal_add, T_add, translate]
    ring

@[local simp] private lemma polyVal_mul (l r : PolyCode) :
    polyVal (polyMul l r) = polyVal l * polyVal r := by
  induction l with
  | nil => simp [polyMul]
  | cons a l ih =>
    change polyVal ((r.map fun b => (intAdd a.1 b.1, a.2 == b.2)) ++ polyMul l r) = _
    rw [polyVal_append, ih, polyVal_cons, add_mul]
    congr 1
    clear ih l
    induction r with
    | nil => simp
    | cons b r ih =>
      simp only [List.map_cons, polyVal_cons, mul_add, ih]
      congr 1
      obtain ⟨a, x⟩ := a
      obtain ⟨b, y⟩ := b
      cases x <;> cases y <;>
        simp [monomial, signCode, intVal, -T_mul, ← T_add, intAdd] <;> congr 1 <;> ring

private def stateMul (a b : StateCode) : StateCode :=
  let y := polyShift (intNeg a.1) b.2.2.1
  (intAdd a.1 b.1, a.2.1 ++ polyShift a.1 b.2.1, a.2.2.1 ++ y,
    a.2.2.2 ++ b.2.2.2 ++ polyMul a.2.1 y)

private def stateVal (s : StateCode) : ShiftGroup :=
  ⟨polyVal s.2.1, polyVal s.2.2.1, centralMap (polyVal s.2.2.2), intVal s.1⟩

private def stateOne : StateCode := ((0, 0), [], [], [])

private def stateLetter (a : Fin 5 × Bool) : StateCode :=
  let f : PolyCode := [((0, 0), a.2)]
  if a.1 = 2 then (signCode a.2, [], [], [])
  else if a.1 = 3 then ((0, 0), f, [], [])
  else if a.1 = 4 then ((0, 0), [], f, [])
  else stateOne

private def stateOfWord (w : SignedWord 5) : StateCode :=
  w.foldr (fun a s => stateMul (stateLetter a) s) stateOne

@[local simp] private lemma stateVal_mul (a b : StateCode) :
    stateVal (stateMul a b) = stateVal a * stateVal b := by
  apply shiftGroup_ext <;> simp [stateVal, stateMul, add_assoc]

private lemma stateVal_letter (a : Fin 5 × Bool) :
    stateVal (stateLetter a) = evaluate (FreeGroup.mk [a]) := by
  obtain ⟨i, b⟩ := a
  fin_cases i <;> cases b <;> apply shiftGroup_ext <;>
    simp [stateVal, stateLetter, stateOne, monomial, intVal, signCode, FreeGroup.mk_eq_of,
      FreeGroup.mk_eq_inv_of, eval_of, chosenGen, shiftElt, leftLamp, rightLamp]

private lemma stateVal_word (w : SignedWord 5) :
    stateVal (stateOfWord w) = evaluate (FreeGroup.mk w) := by
  induction w with
  | nil => simp only [← FreeGroup.one_eq_mk, map_one]; rfl
  | cons a w ih =>
    change stateVal (stateMul (stateLetter a) (stateOfWord w)) =
      evaluate (FreeGroup.mk [a] * FreeGroup.mk w)
    rw [stateVal_mul, stateVal_letter, ih, map_mul]

private def coefficient (i : IntCode) (l : PolyCode) : IntCode :=
  l.foldr (fun a s => if intEqual a.1 i then intAdd (signCode a.2) s else s) (0, 0)

private def polyZero (l : PolyCode) : Bool := l.all fun a => intZero (coefficient a.1 l)

private lemma coeff_monomial (a : TermCode) (i : ℤ) :
    (monomial a).coeff i = if intVal a.1 = i then intVal (signCode a.2) else 0 := by
  rw [monomial, monomial_eq_single]
  exact Finsupp.single_apply

private lemma coefficient_val (i : IntCode) (l : PolyCode) :
    intVal (coefficient i l) = (polyVal l).coeff (intVal i) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change intVal (if intEqual a.1 i then intAdd (signCode a.2) (coefficient i l)
      else coefficient i l) = (monomial a).coeff (intVal i) + (polyVal l).coeff (intVal i)
    rw [coeff_monomial, ← ih]
    by_cases h : intEqual a.1 i = true
    · simp [h, (intEqual_iff ..).mp h]
    · have he : intVal a.1 ≠ intVal i := fun e => h ((intEqual_iff ..).mpr e)
      simp [h, he]

private lemma coeff_off (l : PolyCode) (i : ℤ) (h : ∀ a ∈ l, intVal a.1 ≠ i) :
    (polyVal l).coeff i = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (monomial a).coeff i + (polyVal l).coeff i = 0
    simp [coeff_monomial, h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private lemma polyZero_iff (l : PolyCode) : polyZero l = true ↔ polyVal l = 0 := by
  simp only [polyZero, List.all_eq_true, intZero_iff, coefficient_val]
  constructor
  · intro h
    apply LaurentPolynomial.ext
    intro i
    by_cases hi : ∃ a ∈ l, intVal a.1 = i
    · obtain ⟨a, ha, rfl⟩ := hi
      simpa using h a ha
    · simpa using coeff_off l i (fun a ha he => hi ⟨a, ha, he⟩)
  · intro h a _
    simp [h]

private def bound (l : PolyCode) : ℕ := (l.map (fun a => intAbs a.1)).sum

private lemma le_bound (l : PolyCode) (a : TermCode) (ha : a ∈ l) :
    (intVal a.1).natAbs ≤ bound l := by
  rw [← intAbs_eq]
  exact List.le_sum_of_mem (List.mem_map_of_mem ha)

private lemma coeff_eq_zero_of_lt_bound (l : PolyCode) {i : ℤ} (hi : bound l < i.natAbs) :
    (polyVal l).coeff i = 0 :=
  coeff_off l i (fun a ha he => (not_lt_of_ge (he ▸ le_bound l a ha)) hi)

private abbrev FracCode := IntCode × ℕ

private def fracAdd (a b : FracCode) : FracCode :=
  (intAdd (intMulNat b.2 a.1) (intMulNat a.2 b.1), a.2 * b.2)

private def fracVal (a : FracCode) : ℚ := (intVal a.1 : ℚ) / a.2

private lemma fracVal_add {a b : FracCode} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    fracVal (fracAdd a b) = fracVal a + fracVal b := by
  simp [fracVal, fracAdd]
  field_simp

private def labelCode (a : IntCode) : Option Label :=
  if a.1 < a.2 then none else
    ((List.range (a.1 - a.2 + 1)).find? fun k => 2 ^ k == a.1 - a.2).map
      (Denumerable.ofNat Label)

private lemma labelCode_eq (a : IntCode) :
    labelCode a = (positionIndex (intVal a)).map (Denumerable.ofNat Label) := by
  simp only [labelCode, positionIndex, intVal]
  have h₁ : ((a.1 : ℤ) - a.2 < 0) ↔ a.1 < a.2 := by omega
  have h₂ : ((a.1 : ℤ) - a.2).toNat = a.1 - a.2 := by omega
  simp [h₁, h₂]
  split <;> rfl

private def labelTerm (n : ℕ) (a : TermCode) : FracCode :=
  match labelCode a.1 with
  | none => ((0, 0), 1)
  | some p => if p.1 = n then (signCode a.2, p.2.1 + 1) else ((0, 0), 1)

private lemma labelTerm_den (n : ℕ) (a : TermCode) : (labelTerm n a).2 ≠ 0 := by
  unfold labelTerm
  split <;> simp_all
  split <;> simp_all

private lemma labelTerm_val (n : ℕ) (a : TermCode) :
    fracVal (labelTerm n a) = labelHom (monomial a) n := by
  rw [monomial, labelHom_monomial, labelTerm, labelCode_eq, centreLabel]
  cases positionIndex (intVal a.1) with
  | none => simp [fracVal, intVal]
  | some k =>
    simp only [Option.map_some, Option.elim_some]
    split
    · simp_all [fracVal, labelValue, zsmul_eq_mul, div_eq_mul_inv]
    · rename_i h
      have hh : (Nat.unpair k).1 ≠ n := h
      simp [fracVal, labelValue, intVal, Ne.symm hh]

private def centreCoeff (n : ℕ) (p : PolyCode) : FracCode :=
  p.foldr (fun a r => fracAdd (labelTerm n a) r) ((0, 0), 1)

private lemma centreCoeff_den (n : ℕ) (p : PolyCode) : (centreCoeff n p).2 ≠ 0 := by
  induction p with
  | nil => change (1 : ℕ) ≠ 0; decide
  | cons a p ih => exact mul_ne_zero (labelTerm_den n a) ih

private lemma centreCoeff_val (n : ℕ) (p : PolyCode) :
    fracVal (centreCoeff n p) = labelHom (polyVal p) n := by
  induction p with
  | nil => simp [centreCoeff, fracVal, intVal]
  | cons a p ih =>
    change fracVal (fracAdd (labelTerm n a) (centreCoeff n p)) = _
    rw [fracVal_add (labelTerm_den n a) (centreCoeff_den n p), labelTerm_val, ih]
    simp

-- For a nonzero fraction to vanish, the denominator times 4^t must divide the numerator.
-- Its absolute value therefore bounds the number of simulation steps we need to check.
private def killedCoeff (n : ℕ) (f : FracCode) : Bool :=
  intZero f.1 || (List.range (intAbs f.1 + 1)).any fun t =>
    running n t && (intAbs f.1 % (f.2 * 4 ^ t) == 0)

private lemma killedCoeff_iff (n : ℕ) (f : FracCode) (hf : f.2 ≠ 0) :
    killedCoeff n f = true ↔ fracVal f ∈ multiplesAt n := by
  rw [show fracVal f ∈ multiplesAt n ↔ fracVal f = 0 ∨
      ∃ t, running n t = true ∧ fracVal f ∈ AddSubgroup.zmultiples ((4 : ℚ) ^ t) from Iff.rfl]
  by_cases hz : intVal f.1 = 0
  · simp [(intZero_iff f.1).mpr hz, killedCoeff, fracVal, hz]
  have hzero : fracVal f ≠ 0 := by simp [fracVal, hz, hf]
  have hdiv (t : ℕ) : fracVal f ∈ AddSubgroup.zmultiples ((4 : ℚ) ^ t) ↔
      f.2 * 4 ^ t ∣ intAbs f.1 := by
    rw [intAbs_eq, ← Int.natAbs_natCast (f.2 * 4 ^ t), Int.natAbs_dvd_natAbs,
      AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩
      rw [zsmul_eq_mul, fracVal, eq_div_iff (by exact_mod_cast hf)] at hk
      refine ⟨k, ?_⟩
      exact_mod_cast hk.symm.trans (by push_cast; ring :
        ((k : ℚ) * 4 ^ t) * (f.2 : ℚ) = ((f.2 * 4 ^ t : ℕ) : ℚ) * k)
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul, fracVal, eq_div_iff (by exact_mod_cast hf)]
      push_cast at hk
      rw [hk]
      push_cast
      ring
  simp only [killedCoeff, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    intZero_iff, hz, false_or, hzero, beq_iff_eq, Nat.dvd_iff_mod_eq_zero, hdiv]
  constructor
  · rintro ⟨t, -, ht, hm⟩
    exact ⟨t, ht, hm⟩
  · rintro ⟨t, ht, hm⟩
    refine ⟨t, Nat.lt_succ_of_le ?_, ht, hm⟩
    have hpos : 0 < intAbs f.1 := by simp [intAbs_eq, hz, Int.natAbs_pos]
    have hle := Nat.le_of_dvd hpos (Nat.dvd_iff_mod_eq_zero.mpr hm)
    have hpow : t < 4 ^ t := Nat.lt_pow_self (by decide)
    have hm' : 4 ^ t ≤ f.2 * 4 ^ t := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hf)
    omega

private def centreZero (p : PolyCode) : Bool :=
  (List.range (bound p + 1)).all fun n => killedCoeff n (centreCoeff n p)

private lemma centreZero_iff (p : PolyCode) : centreZero p = true ↔ centralMap (polyVal p) = 0 := by
  change centreZero p = true ↔ QuotientAddGroup.mk' lampRelations (labelHom (polyVal p)) = 0
  have hq : (QuotientAddGroup.mk' lampRelations) (labelHom (polyVal p)) = 0 ↔
      labelHom (polyVal p) ∈ lampRelations := QuotientAddGroup.eq_zero_iff _
  rw [hq]
  simp only [centreZero, List.all_eq_true, List.mem_range,
    fun n => killedCoeff_iff n (centreCoeff n p) (centreCoeff_den n p), centreCoeff_val]
  change (∀ n < bound p + 1, labelHom (polyVal p) n ∈ multiplesAt n) ↔
    ∀ n, labelHom (polyVal p) n ∈ multiplesAt n
  refine ⟨fun h n => ?_, fun h n _ => h n⟩
  by_cases hn : n < bound p + 1
  · exact h n hn
  · suffices hzero : ∀ l : PolyCode, (∀ a ∈ l, (intVal a.1).natAbs < n) →
        labelHom (polyVal l) n = 0 by
      rw [hzero p (fun a ha => lt_of_le_of_lt (le_bound p a ha) (by omega))]
      exact (multiplesAt n).zero_mem
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [polyVal_cons, map_add, Finsupp.add_apply,
        ih (fun b hb => hl b (List.mem_cons_of_mem a hb)),
        add_zero, monomial, labelHom_monomial, centreLabel]
      cases he : positionIndex (intVal a.1) with
      | none => simp
      | some k =>
        have hk := positionIndex_eq_some.mp he
        let xyz := Denumerable.ofNat Label k
        have henc : Encodable.encode xyz = k := Denumerable.encode_ofNat _
        have h₁ : xyz.1 ≤ k := by rw [← henc]; exact Nat.left_le_pair ..
        have h₂ : k < (intVal a.1).natAbs := by
          simpa [hk] using (Nat.lt_two_pow_self (n := k))
        have h₃ := hl a List.mem_cons_self
        have hout : n ≠ (Nat.unpair k).1 := (show n ≠ xyz.1 by omega)
        simp [labelValue, hout]

section PrimrecCodes

open Primrec

private theorem prim_find {X Y : Type*} [Primcodable X] [Primcodable Y]
    {l : X → List Y} {p : X → Y → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun x => (l x).find? (p x) := by
  have he (x : X) (ys : List Y) : ys.foldr
      (fun y (r : Option Y) => if p x y then some y else r) none = ys.find? (p x) := by
    induction ys with
    | nil => rfl
    | cons y ys ih => cases e : p x y <;> simp [ih, e]
  have hr : Primrec₂ (fun x (a : Y × Option Y) => if p x a.1 then some a.1 else a.2) := by
    exact (Primrec.cond (hp.comp fst (fst.comp snd)) (Primrec.option_some.comp (fst.comp snd))
      (snd.comp snd)).of_eq fun _ => Bool.cond_eq_ite ..
  exact (list_foldr hl (const none) hr).of_eq (fun x => he x (l x))

private theorem prim_pow (d : ℕ) : Primrec fun n : ℕ => d ^ n :=
  (nat_rec₁ (α := ℕ) 1 (f := fun _ m => m * d) (nat_mul.comp snd (const d))).of_eq
    fun n => by induction n with | zero => rfl | succ n ih => simp only [pow_succ, ih]

private theorem prim_intAdd : Primrec₂ intAdd :=
  (nat_add.comp (fst.comp fst) (fst.comp snd)).pair
    (nat_add.comp (snd.comp fst) (snd.comp snd))

private theorem prim_intNeg : Primrec intNeg := snd.pair fst

private theorem prim_intMulNat : Primrec₂ intMulNat :=
  (nat_mul.comp fst (fst.comp snd)).pair (nat_mul.comp fst (snd.comp snd))

private theorem prim_intAbs : Primrec intAbs := nat_add.comp (nat_sub.comp fst snd)
  (nat_sub.comp snd fst)

private theorem prim_intEqual : Primrec₂ intEqual :=
  Primrec.beq.comp (nat_add.comp (fst.comp fst) (snd.comp snd))
    (nat_add.comp (snd.comp fst) (fst.comp snd))

private theorem prim_intZero : Primrec intZero := Primrec.beq.comp fst snd

private theorem prim_sign : Primrec signCode := dom_bool _

private theorem prim_polyNeg : Primrec polyNeg :=
  list_map .id ((fst.pair (Primrec.not.comp snd)).comp₂ Primrec₂.right)

private theorem prim_polyShift : Primrec₂ polyShift :=
  list_map snd ((prim_intAdd.comp (fst.comp fst) (fst.comp snd)).pair (snd.comp snd)).to₂

private theorem prim_polyMul : Primrec₂ polyMul := by
  refine list_flatMap fst ?_
  change Primrec fun p : (PolyCode × PolyCode) × TermCode =>
    p.1.2.map fun b => (intAdd p.2.1 b.1, p.2.2 == b.2)
  refine list_map (snd.comp fst) ?_
  exact ((prim_intAdd.comp (fst.comp (snd.comp fst)) (fst.comp snd)).pair
    (Primrec.beq.comp (snd.comp (snd.comp fst)) (snd.comp snd))).to₂

private theorem prim_stateMul : Primrec₂ stateMul := by
  have h₁ : Primrec fun p : StateCode × StateCode => intAdd p.1.1 p.2.1 :=
    prim_intAdd.comp (fst.comp fst) (fst.comp snd)
  have ax : Primrec fun p : StateCode × StateCode => p.1.2.1 := fst.comp (snd.comp fst)
  have ay : Primrec fun p : StateCode × StateCode => p.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp fst))
  have az : Primrec fun p : StateCode × StateCode => p.1.2.2.2 :=
    snd.comp (snd.comp (snd.comp fst))
  have bx : Primrec fun p : StateCode × StateCode => p.2.2.1 := fst.comp (snd.comp snd)
  have by' : Primrec fun p : StateCode × StateCode => p.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp snd))
  have bz : Primrec fun p : StateCode × StateCode => p.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp snd))
  have r := prim_polyShift.comp (prim_intNeg.comp (fst.comp fst)) by'
  exact h₁.pair ((list_append.comp ax (prim_polyShift.comp (fst.comp fst) bx)).pair
    ((list_append.comp ay r).pair (list_append.comp (list_append.comp az bz)
      (prim_polyMul.comp ax r))))

private theorem prim_stateOfWord : Primrec stateOfWord :=
  list_foldr .id (const stateOne)
    ((prim_stateMul.comp (dom_finite stateLetter |>.comp (fst.comp snd)) (snd.comp snd)).to₂)

private theorem prim_coefficient : Primrec₂ coefficient := by
  have step : Primrec₂ (fun p : IntCode × PolyCode => fun a : TermCode × IntCode =>
      if intEqual a.1.1 p.1 then intAdd (signCode a.1.2) a.2 else a.2) :=
    (Primrec.cond (prim_intEqual.comp (fst.comp (fst.comp snd)) (fst.comp fst))
      (prim_intAdd.comp (prim_sign.comp (snd.comp (fst.comp snd))) (snd.comp snd))
      (snd.comp snd)).of_eq fun _ => Bool.cond_eq_ite ..
  exact list_foldr snd (const (0, 0)) step

private theorem prim_polyZero : Primrec polyZero :=
  list_all (Primrec.id (α := PolyCode))
    ((prim_intZero.comp (prim_coefficient.comp (fst.comp snd) fst)).to₂)

private theorem prim_bound : Primrec bound :=
  list_sum (list_map .id ((prim_intAbs.comp fst).comp₂ Primrec₂.right))

private theorem prim_fracAdd : Primrec₂ fracAdd :=
  (prim_intAdd.comp (prim_intMulNat.comp (snd.comp snd) (fst.comp fst))
    (prim_intMulNat.comp (snd.comp fst) (fst.comp snd))).pair
    (nat_mul.comp (snd.comp fst) (snd.comp snd))

private theorem prim_labelCode : Primrec labelCode := by
  have e : Primrec (fun a : IntCode => a.1 - a.2) := nat_sub.comp fst snd
  have h : Primrec fun a : IntCode =>
      (List.range (a.1 - a.2 + 1)).find? (fun k => (2 : ℕ) ^ k == a.1 - a.2) :=
    prim_find (list_range.comp (succ.comp e))
      ((Primrec.beq.comp ((prim_pow 2).comp snd) (e.comp fst)).to₂)
  exact ite (nat_lt.comp fst snd) (const none)
    (option_map h ((Primrec.ofNat Label).comp₂ Primrec₂.right))

private theorem prim_labelTerm : Primrec₂ labelTerm := by
  have hc : Primrec fun p : ℕ × TermCode => labelCode p.2.1 :=
    prim_labelCode.comp (fst.comp snd)
  have step : Primrec₂ (fun p : ℕ × TermCode => fun i : Label =>
      if i.1 = p.1 then (signCode p.2.2, i.2.1 + 1) else ((0, 0), 1)) :=
    ite (Primrec.eq.comp (fst.comp snd) (fst.comp fst))
      ((prim_sign.comp (snd.comp (snd.comp fst))).pair (succ.comp (fst.comp (snd.comp snd))))
      (const ((0, 0), 1))
  apply (option_casesOn hc (const ((0, 0), 1)) step).of_eq
  intro p
  dsimp only [labelTerm]
  cases labelCode p.2.1 <;> rfl

private theorem prim_centreCoeff : Primrec₂ centreCoeff :=
  list_foldr snd (const ((0, 0), 1))
    ((prim_fracAdd.comp (prim_labelTerm.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂)

private theorem prim_running : Primrec₂ running :=
  option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
    ((snd.pair ((Primrec.ofNat Nat.Partrec.Code).comp fst)).pair (const 0)))

private theorem prim_killedCoeff : Primrec₂ killedCoeff := by
  have ab : Primrec (fun p : ℕ × FracCode => intAbs p.2.1) :=
    prim_intAbs.comp (fst.comp snd)
  refine Primrec.or.comp (prim_intZero.comp (fst.comp snd)) (list_any
    (list_range.comp (succ.comp ab)) ?_)
  change Primrec fun p : (ℕ × FracCode) × ℕ =>
    running p.1.1 p.2 && (intAbs p.1.2.1 % (p.1.2.2 * 4 ^ p.2) == 0)
  exact Primrec.and.comp (prim_running.comp (fst.comp fst) snd)
    (Primrec.beq.comp (nat_mod.comp (ab.comp fst) (nat_mul.comp (snd.comp (snd.comp fst))
      ((prim_pow 4).comp snd))) (const 0))

private theorem prim_centreZero : Primrec centreZero :=
  list_all (list_range.comp (succ.comp prim_bound))
    ((prim_killedCoeff.comp snd prim_centreCoeff.swap).to₂)

private theorem prim_powersWord : Primrec₂ powersWord := by
  have p : Primrec fun a : SignedWord 5 × ℕ => List.replicate a.2 a.1 := by
    simpa using list_map (list_range.comp snd) (fst.comp₂ Primrec₂.left)
  exact (list_flatMap p Primrec₂.right).of_eq (fun a => by simp [powersWord])

private theorem prim_shiftWord : Primrec₂ shiftWord := by
  change Primrec (fun a : ℕ × Bool => List.replicate a.1 ((2 : Fin 5), a.2))
  simpa using list_map (list_range.comp fst)
    (((const (2 : Fin 5)).pair snd).comp₂ Primrec₂.left)

private theorem prim_inverse {f : ℕ → SignedWord 5} (hf : Primrec f) :
    Primrec fun n => FreeGroup.invRev (f n) :=
  list_reverse.comp (list_map hf ((dom_finite (fun a : Fin 5 × Bool => (a.1, !a.2))).comp₂
    Primrec₂.right))

private theorem prim_probeWord : Primrec probeWord := by
  have ht : Primrec fun n : ℕ => labelPosition (n, 0, 0) :=
    (prim_pow 2).comp (Primrec.encode.comp (Primrec.id.pair (const (0, 0))))
  have hl : Primrec fun n : ℕ => shiftWord (labelPosition (n, 0, 0)) false ++ [(4, true)] ++
      shiftWord (labelPosition (n, 0, 0)) true :=
    list_append.comp (list_append.comp (prim_shiftWord.comp ht (const false)) (const [(4, true)]))
      (prim_shiftWord.comp ht (const true))
  exact list_append.comp (list_append.comp (list_append.comp (const [(3, true)]) hl)
    (const [(3, false)])) (prim_inverse hl)

end PrimrecCodes

private def leftHom : Multiplicative Laurent →* ShiftGroup where
  toFun z := leftLamp z.toAdd
  map_one' := rfl
  map_mul' _ _ := by apply shiftGroup_ext <;> simp [leftLamp]

private def rightHom : Multiplicative Laurent →* ShiftGroup where
  toFun z := rightLamp z.toAdd
  map_one' := rfl
  map_mul' _ _ := by apply shiftGroup_ext <;> simp [rightLamp]

private theorem shift_mem_range (i : ℤ) : shiftElt i ∈ evaluate.range := by
  have h : evaluate (FreeGroup.of 2) = transHom (Multiplicative.ofAdd 1) := by
    rw [eval_of]
    rfl
  have e : shiftElt i = transHom (Multiplicative.ofAdd 1) ^ i := by
    rw [← map_zpow]
    change shiftElt i = shiftElt (i • (1 : ℤ))
    simp
  rw [e, ← h]
  exact evaluate.range.zpow_mem ⟨_, rfl⟩ i

private theorem lamp_mem_range (left : Bool) (f : Laurent) :
    (if left then leftLamp f else rightLamp f) ∈ evaluate.range := by
  let H := if left then leftHom else rightHom
  suffices H (Multiplicative.ofAdd f) ∈ evaluate.range by
    cases left <;> exact this
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    change H (Multiplicative.ofAdd p * Multiplicative.ofAdd q) ∈ evaluate.range
    rw [map_mul]
    exact evaluate.range.mul_mem hp hq
  | C_mul_T i m =>
    have h : H (Multiplicative.ofAdd (T i)) ∈ evaluate.range := by
      cases left
      · change rightLamp (T i) ∈ evaluate.range
        have ht := shift_mem_range (-i)
        have hg : rightLamp 1 ∈ evaluate.range := ⟨FreeGroup.of 4, by
          rw [eval_of]; simp [chosenGen]⟩
        have e := trans_right (-i) 1
        simp only [translate, neg_neg, mul_one] at e
        rw [← e]
        exact evaluate.range.mul_mem (evaluate.range.mul_mem ht hg) (evaluate.range.inv_mem ht)
      · change leftLamp (T i) ∈ evaluate.range
        have ht := shift_mem_range i
        have hg : leftLamp 1 ∈ evaluate.range := ⟨FreeGroup.of 3, by
          rw [eval_of]; simp [chosenGen]⟩
        have e := trans_left i 1
        simp only [translate, mul_one] at e
        rw [← e]
        exact evaluate.range.mul_mem (evaluate.range.mul_mem ht hg) (evaluate.range.inv_mem ht)
    have he : ((Multiplicative.ofAdd (T i : Laurent)) ^ m).toAdd = C m * T i := by
      change m • (T i : Laurent) = C m * T i
      simp [zsmul_eq_mul]
    rw [← he]
    change H ((Multiplicative.ofAdd (T i : Laurent)) ^ m) ∈ evaluate.range
    rw [map_zpow]
    exact evaluate.range.zpow_mem h m

private theorem evaluate_surjective : Function.Surjective evaluate := by
  intro a
  have hl : leftLamp a.left ∈ evaluate.range := lamp_mem_range true _
  have hr : rightLamp a.right ∈ evaluate.range := lamp_mem_range false _
  have hc : centralLamp a.centre ∈ evaluate.range := by
    obtain ⟨b, hb⟩ := centralMap_pair_surjective 1 one_ne_zero a.centre
    rw [← hb, ← lamps_commutator]
    exact evaluate.range.mul_mem
      (evaluate.range.mul_mem
        (evaluate.range.mul_mem (lamp_mem_range true _) (lamp_mem_range false _))
        (evaluate.range.inv_mem (lamp_mem_range true _)))
      (evaluate.range.inv_mem (lamp_mem_range false _))
  suffices a = rightLamp a.right * leftLamp a.left * shiftElt a.height * centralLamp a.centre by
    rw [this]
    exact evaluate.range.mul_mem (evaluate.range.mul_mem (evaluate.range.mul_mem hr hl)
      (shift_mem_range _)) hc
  apply shiftGroup_ext <;> simp [rightLamp, leftLamp, shiftElt, centralLamp]

private theorem translate_coeff (t i : ℤ) (f : Laurent) :
    (translate t f).coeff i = f.coeff (i - t) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | C_mul_T j m =>
    have e : translate t (C m * T j) = C m * T (t + j) := by
      rw [translate, T_add]
      ring
    rw [e, monomial_eq_single, monomial_eq_single]
    have he : t + j = i ↔ j = i - t := by omega
    change (Finsupp.single (t + j) m : ℤ →₀ ℤ) i = (Finsupp.single j m : ℤ →₀ ℤ) (i - t)
    simp only [Finsupp.single_apply, he]

private theorem support_of_difference (t : ℤ) (ht : t ≠ 0) (p : PolyCode) (f : Laurent)
    (he : f - translate t f = polyVal p) :
    ∀ i : ℤ, bound p < i.natAbs → f.coeff i = 0 := by
  classical
  have diff (i : ℤ) : f.coeff i - f.coeff (i - t) = (polyVal p).coeff i := by
    have h := congrArg (fun g : Laurent => g.coeff i) he
    simpa [translate_coeff] using h
  intro i hi
  by_contra h
  have hs : i ∈ f.coeff.support := Finsupp.mem_support_iff.mpr h
  have hn : f.coeff.support.Nonempty := ⟨i, hs⟩
  by_cases hip : 0 ≤ i
  · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image f.coeff.support id hn
    have hj' : f.coeff j ≠ 0 := Finsupp.mem_support_iff.mp hj
    have hij : i ≤ j := hmax i hs
    by_cases ht' : 0 < t
    · have hzero : f.coeff (j + t) = 0 := by
        by_contra hh
        have := hmax (j + t) (Finsupp.mem_support_iff.mpr hh)
        dsimp at this
        omega
      have e := diff (j + t)
      rw [hzero, add_sub_cancel_right, coeff_eq_zero_of_lt_bound p (by omega)] at e
      omega
    · have hzero : f.coeff (j - t) = 0 := by
        by_contra hh
        have := hmax (j - t) (Finsupp.mem_support_iff.mpr hh)
        dsimp at this
        omega
      have e := diff j
      rw [hzero, sub_zero, coeff_eq_zero_of_lt_bound p (by omega)] at e
      exact hj' e
  · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image f.coeff.support id hn
    have hj' : f.coeff j ≠ 0 := Finsupp.mem_support_iff.mp hj
    have hji : j ≤ i := hmin i hs
    by_cases ht' : 0 < t
    · have hzero : f.coeff (j - t) = 0 := by
        by_contra hh
        have := hmin (j - t) (Finsupp.mem_support_iff.mpr hh)
        dsimp at this
        omega
      have e := diff j
      rw [hzero, sub_zero, coeff_eq_zero_of_lt_bound p (by omega)] at e
      exact hj' e
    · have hzero : f.coeff (j + t) = 0 := by
        by_contra hh
        have := hmin (j + t) (Finsupp.mem_support_iff.mpr hh)
        dsimp at this
        omega
      have e := diff (j + t)
      rw [hzero, add_sub_cancel_right, coeff_eq_zero_of_lt_bound p (by omega)] at e
      omega

private def truncate (b : ℕ) (p : PolyCode) : PolyCode :=
  p.foldr (fun a r => if intAbs a.1 ≤ b then a :: r else r) []

private lemma truncate_coeff (b : ℕ) (p : PolyCode) (i : ℤ) :
    (polyVal (truncate b p)).coeff i = if i.natAbs ≤ b then (polyVal p).coeff i else 0 := by
  induction p with
  | nil => simp [truncate]
  | cons a p ih =>
    change (polyVal (if intAbs a.1 ≤ b then a :: truncate b p else truncate b p)).coeff i = _
    by_cases ha : (intVal a.1).natAbs ≤ b
    · rw [intAbs_eq, ite_eq_left ha]
      change (monomial a).coeff i + (polyVal (truncate b p)).coeff i =
        (if i.natAbs ≤ b then (monomial a).coeff i + (polyVal p).coeff i else 0)
      rw [ih, coeff_monomial]
      by_cases hb : i.natAbs ≤ b
      · simp only [ite_eq_left hb]
      · have h : intVal a.1 ≠ i := fun e => hb (e ▸ ha)
        simp [hb, h]
    · rw [intAbs_eq, ite_eq_right ha, ih]
      by_cases hb : i.natAbs ≤ b
      · have h : intVal a.1 ≠ i := fun e => ha (e.symm ▸ hb)
        simp [hb, polyVal_cons, coeff_monomial, h]
      · simp [hb]

private def series (t : IntCode) (p : PolyCode) : ℕ → PolyCode
  | 0 => []
  | k + 1 => p ++ polyShift t (series t p k)

-- If p = f - T^t f, summing k successive shifts gives f - T^(kt) f. For t ≠ 0,
-- taking k larger than the width of the support interval lets us truncate away the tail.
private def inverseDifference (t : IntCode) (p : PolyCode) : PolyCode :=
  truncate (bound p) (series t p (2 * bound p + 1))

private theorem inverseDifference_correct (t : IntCode) (ht : intVal t ≠ 0)
    (p : PolyCode) (f : Laurent) (h : f - translate (intVal t) f = polyVal p) :
    polyVal (inverseDifference t p) = f := by
  have diff (k : ℕ) (i : ℤ) :
      (polyVal (series t p k)).coeff i = f.coeff i - f.coeff (i - (k : ℤ) * intVal t) := by
    induction k generalizing i with
    | zero => simp [series]
    | succ k ih =>
      rw [series, polyVal_append, polyVal_shift]
      change (polyVal p).coeff i + (translate (intVal t) (polyVal (series t p k))).coeff i = _
      rw [translate_coeff, ih, ← h]
      change f.coeff i - (translate (intVal t) f).coeff i + _ = _
      rw [translate_coeff]
      rw [show i - intVal t - (k : ℤ) * intVal t =
        i - ((k + 1 : ℕ) : ℤ) * intVal t by push_cast; ring]
      abel
  have hsup := support_of_difference (intVal t) ht p f h
  apply LaurentPolynomial.ext
  intro i
  rw [inverseDifference, truncate_coeff, diff]
  split
  · rename_i hb
    have hbig : bound p < (i - ((2 * bound p + 1 : ℕ) : ℤ) * intVal t).natAbs := by
      have hk : 0 ≤ ((2 * bound p + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
      rcases lt_trichotomy (intVal t) 0 with hl | he | hl
      · have hm := mul_le_mul_of_nonneg_left (show intVal t ≤ -1 by omega) hk
        rw [mul_neg_one] at hm
        omega
      · exact (ht he).elim
      · have hm := mul_le_mul_of_nonneg_left (show 1 ≤ intVal t by omega) hk
        rw [mul_one] at hm
        omega
    rw [hsup _ hbig, sub_zero]
  · rename_i hb
    exact (hsup _ (lt_of_not_ge hb)).symm

private def polySub (a b : PolyCode) : PolyCode := a ++ polyNeg b

@[local simp] private lemma polyVal_sub (a b : PolyCode) :
    polyVal (polySub a b) = polyVal a - polyVal b := by simp [polySub, sub_eq_add_neg]

private def heightHom : ShiftGroup →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd a.height
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem height_zpow (a : ShiftGroup) (k : ℤ) :
    (a ^ k).height = k * a.height := by
  have h := map_zpow heightHom a k
  exact congrArg Multiplicative.toAdd h

private theorem reduce_conjugator_height {a b u : ShiftGroup} (ha : a.height ≠ 0)
    (e : u * a = b * u) : ∃ v : ShiftGroup, v * a = b * v ∧ v.height.natAbs < a.height.natAbs := by
  let v := u * a ^ (-(u.height / a.height))
  refine ⟨v, ?_, ?_⟩
  · have h : Commute (a ^ (-(u.height / a.height))) a := (Commute.refl a).zpow_left _
    dsimp only [v]
    rw [mul_assoc, h.eq, ← mul_assoc, e, mul_assoc]
  · have hv : v.height = u.height % a.height := by
      dsimp only [v]
      rw [ext_mul_height, height_zpow, neg_mul]
      rw [Int.emod_def, sub_eq_add_neg, mul_comm (u.height / a.height)]
    rw [hv]
    have h₁ := Int.emod_nonneg u.height ha
    have h₂ := Int.emod_lt u.height ha
    omega

private theorem height_of_comm {a b u : ShiftGroup} (e : u * a = b * u) :
    a.height = b.height := by
  have h := congrArg ShiftGroup.height e
  simp only [ext_mul_height] at h
  omega

private theorem central_of_zero {a : ShiftGroup} (ht : a.height = 0)
    (hx : a.left = 0) (hy : a.right = 0) (u : ShiftGroup) : Commute u a := by
  apply shiftGroup_ext <;> simp [ht, hx, hy, add_comm]

private theorem shift_from_coeff_bound (v w : PolyCode) (t : ℤ)
    (hv : polyVal v ≠ 0) (e : translate t (polyVal v) = polyVal w) :
    t.natAbs ≤ bound v + bound w := by
  classical
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
    (by simpa using hv : (polyVal v).coeff ≠ 0)
  have hn : (polyVal v).coeff i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have he : (polyVal w).coeff (i + t) = (polyVal v).coeff i := by
    rw [← e, translate_coeff, add_sub_cancel_right]
  have h₁ : i.natAbs ≤ bound v := by
    contrapose! hn
    exact coeff_eq_zero_of_lt_bound v hn
  have h₂ : (i + t).natAbs ≤ bound w := by
    by_contra! hh
    exact hn (he.symm.trans (coeff_eq_zero_of_lt_bound w hh))
  omega

private theorem lift_height_zero_conjugacy {a b : ShiftGroup} (t : ℤ)
    (ha : a.height = 0) (hb : b.height = 0)
    (hx : translate t a.left = b.left) (hy : translate (-t) a.right = b.right)
    (hn : a.left ≠ 0 ∨ a.right ≠ 0) :
    ∃ u : ShiftGroup, u * a = b * u := by
  have hk (x y : Laurent)
      (he : a.centre + centralMap (x * b.right) = b.centre + centralMap (b.left * y)) :
      (⟨x, y, 0, t⟩ : ShiftGroup) * a = b * ⟨x, y, 0, t⟩ := by
    apply shiftGroup_ext
    · simp [hb, hx, add_comm]
    · simp [hb, hy, add_comm]
    · simpa [ha, hb, hy] using he
    · simp [ha, hb]
  rcases hn with hn | hn
  · have h : b.left ≠ 0 := by
      intro hz
      have h' := congrArg (translate (-t)) (hx.trans hz)
      exact hn (by simpa using h')
    obtain ⟨y, hy'⟩ := centralMap_pair_surjective b.left h (a.centre - b.centre)
    change centralMap (b.left * y) = _ at hy'
    exact ⟨_, hk 0 y (by rw [hy']; simp)⟩
  · have h : b.right ≠ 0 := by
      intro hz
      have h' := congrArg (translate t) (hy.trans hz)
      exact hn (by simpa using h')
    obtain ⟨x, hx'⟩ := centralMap_pair_surjective b.right h (b.centre - a.centre)
    change centralMap (b.right * x) = _ at hx'
    exact ⟨_, hk x 0 (by rw [mul_comm x, hx']; simp)⟩

private def sameCore (v w : StateCode) : Bool :=
  intEqual v.1 w.1 && polyZero (polySub v.2.1 w.2.1) &&
    polyZero (polySub v.2.2.1 w.2.2.1)

private def sameState (v w : StateCode) : Bool :=
  sameCore v w && centreZero (polySub v.2.2.2 w.2.2.2)

private theorem sameCore_iff (v w : StateCode) :
    sameCore v w = true ↔ (stateVal v).height = (stateVal w).height ∧
      (stateVal v).left = (stateVal w).left ∧ (stateVal v).right = (stateVal w).right := by
  simp [sameCore, stateVal, intEqual_iff, polyZero_iff, sub_eq_zero, and_assoc]

private theorem sameState_iff (v w : StateCode) :
    sameState v w = true ↔ stateVal v = stateVal w := by
  simp only [sameState, Bool.and_eq_true, sameCore_iff, centreZero_iff, polyVal_sub,
    map_sub, sub_eq_zero]
  exact ⟨fun ⟨⟨hh, hx, hy⟩, hz⟩ => shiftGroup_ext hx hy hz hh,
    fun e => ⟨⟨congrArg ShiftGroup.height e, congrArg ShiftGroup.left e,
      congrArg ShiftGroup.right e⟩,
      congrArg ShiftGroup.centre e⟩⟩

private def offCentre (v : StateCode) : Bool := !(polyZero v.2.1 && polyZero v.2.2.1)

private lemma offCentre_iff (v : StateCode) :
    offCentre v = true ↔ (stateVal v).left ≠ 0 ∨ (stateVal v).right ≠ 0 := by
  simp [offCentre, ← Bool.not_eq_true, polyZero_iff, stateVal]

private def justShift (t : IntCode) : StateCode := (t, [], [], [])

private def buildConjugator (v w : StateCode) (t : IntCode) : StateCode :=
  (t, inverseDifference v.1 (polySub w.2.1 (polyShift t v.2.1)),
    inverseDifference (intNeg v.1) (polySub w.2.2.1 (polyShift (intNeg t) v.2.2.1)), [])

-- For noncentral elements of height zero, a matching shift suffices because the
-- surjective pairing can correct the central coordinate. At nonzero height the
-- difference equations determine both Laurent coordinates of a possible conjugator.
private def checkShift (v w : StateCode) (t : IntCode) : Bool :=
  if intZero v.1 then
    let s := justShift t
    sameCore (stateMul s v) (stateMul w s)
  else
    let s := buildConjugator v w t
    sameState (stateMul s v) (stateMul w s)

private def searchBound (v w : StateCode) : ℕ :=
  intAbs v.1 + bound v.2.1 + bound w.2.1 + bound v.2.2.1 + bound w.2.2.1

private def decideConjugacy (v w : StateCode) : Bool :=
  if intZero v.1 && !(offCentre v) then sameState v w else
    let b := searchBound v w
    (List.range (2 * b + 1)).any fun k => checkShift v w (k, b)

private theorem decideConjugacy_iff (v w : StateCode) :
    decideConjugacy v w = true ↔ ∃ u : ShiftGroup, u * stateVal v = stateVal w * u := by
  let a := stateVal v
  let b := stateVal w
  let B := searchBound v w
  have hB : B = a.height.natAbs + bound v.2.1 + bound w.2.1 +
      bound v.2.2.1 + bound w.2.2.1 := by simp [B, searchBound, a, stateVal, intAbs_eq]
  have hcase : (intZero v.1 && !offCentre v) = true ↔
      a.height = 0 ∧ a.left = 0 ∧ a.right = 0 := by
    simp [offCentre, a, stateVal, intZero_iff, polyZero_iff]
  unfold decideConjugacy
  split
  · rename_i h
    obtain ⟨ht, hx, hy⟩ := hcase.mp h
    rw [sameState_iff]
    exact ⟨fun e => ⟨1, by simp [e]⟩, fun ⟨u, hu⟩ =>
      mul_right_cancel ((central_of_zero ht hx hy u).eq.symm.trans hu)⟩
  · rename_i h
    simp only [List.any_eq_true, List.mem_range]
    change (∃ k < 2 * B + 1, checkShift v w (k, B) = true) ↔ _
    have getShift {t : ℤ} (ht : t.natAbs ≤ B) :
        ∃ k < 2 * B + 1, intVal (k, B) = t := by
      refine ⟨(t + (B : ℤ)).toNat, by omega, ?_⟩
      unfold intVal
      omega
    constructor
    · rintro ⟨k, -, hk⟩
      simp only [checkShift] at hk
      split at hk
      · rename_i ht
        have ht' : a.height = 0 := (intZero_iff v.1).mp ht
        have hn : a.left ≠ 0 ∨ a.right ≠ 0 := by
          by_contra! hn
          exact h (hcase.mpr ⟨ht', hn.1, hn.2⟩)
        have E := (sameCore_iff ..).mp hk
        simp only [stateVal_mul, ext_mul_height, ext_mul_left, ext_mul_right] at E
        change intVal (k, B) + a.height = b.height + intVal (k, B) ∧
          0 + translate (intVal (k, B)) a.left = b.left + translate b.height 0 ∧
          0 + translate (-intVal (k, B)) a.right = b.right + translate (-b.height) 0 at E
        have hh := E.1
        rw [ht', add_zero] at hh
        have hb : b.height = 0 := add_right_cancel (hh.symm.trans (zero_add _).symm)
        exact lift_height_zero_conjugacy _ ht' hb
          (by simpa using E.2.1) (by simpa using E.2.2) hn
      · exact ⟨stateVal (buildConjugator v w (k, B)), by
          simpa only [stateVal_mul] using (sameState_iff ..).mp hk⟩
    · rintro ⟨u, hu⟩
      have hh : a.height = b.height := height_of_comm hu
      change u * a = b * u at hu
      by_cases ha : a.height = 0
      · have hb : b.height = 0 := hh ▸ ha
        have hx : translate u.height a.left = b.left := by
          have e := congrArg ShiftGroup.left hu
          simp only [ext_mul_left, hb, translate_zero] at e
          exact add_left_cancel (e.trans (add_comm ..))
        have hy : translate (-u.height) a.right = b.right := by
          have e := congrArg ShiftGroup.right hu
          simp only [ext_mul_right, hb, neg_zero, translate_zero] at e
          exact add_left_cancel (e.trans (add_comm ..))
        have hn : a.left ≠ 0 ∨ a.right ≠ 0 := by
          by_contra! hn
          exact h (hcase.mpr ⟨ha, hn.1, hn.2⟩)
        have huB : u.height.natAbs ≤ B := by
          rcases hn with h₁ | h₂
          · have := shift_from_coeff_bound v.2.1 w.2.1 _ h₁ hx
            omega
          · have := shift_from_coeff_bound v.2.2.1 w.2.2.1 _ h₂ hy
            rw [Int.natAbs_neg] at this
            omega
        obtain ⟨k, hk, he⟩ := getShift huB
        refine ⟨k, hk, ?_⟩
        have hz : intZero v.1 = true := (intZero_iff _).mpr ha
        rw [checkShift, ite_eq_left hz, sameCore_iff, stateVal_mul, stateVal_mul]
        change intVal (k, B) + a.height = b.height + intVal (k, B) ∧
          0 + translate (intVal (k, B)) a.left = b.left + translate b.height 0 ∧
          0 + translate (-intVal (k, B)) a.right = b.right + translate (-b.height) 0
        simp [ha, hb, he, hx, hy]
      · obtain ⟨u, hu, hlt⟩ := reduce_conjugator_height ha hu
        obtain ⟨k, hk, he⟩ := getShift (by omega : u.height.natAbs ≤ B)
        let t : IntCode := (k, B)
        have hx : u.left = polyVal (inverseDifference v.1
            (polySub w.2.1 (polyShift t v.2.1))) := by
          apply Eq.symm
          apply inverseDifference_correct _ ha
          have e := congrArg ShiftGroup.left hu
          simp only [ext_mul_left] at e
          change u.left - translate a.height u.left =
            polyVal (polySub w.2.1 (polyShift t v.2.1))
          simp only [polyVal_sub, polyVal_shift]
          change u.left - translate a.height u.left = b.left - translate (intVal t) a.left
          rw [show intVal t = u.height from he, hh]
          exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using e)
        have hy : u.right = polyVal (inverseDifference (intNeg v.1)
            (polySub w.2.2.1 (polyShift (intNeg t) v.2.2.1))) := by
          apply Eq.symm
          have hz : intVal (intNeg v.1) ≠ 0 := by
            rw [intVal_neg]
            exact neg_ne_zero.mpr ha
          apply inverseDifference_correct _ hz
          have e := congrArg ShiftGroup.right hu
          simp only [ext_mul_right] at e
          simp only [polyVal_sub, polyVal_shift, intVal_neg]
          change u.right - translate (-a.height) u.right = b.right -
            translate (-intVal t) a.right
          rw [show intVal t = u.height from he, hh]
          exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using e)
        refine ⟨k, hk, ?_⟩
        have heval : stateVal (buildConjugator v w t) = ⟨u.left, u.right, 0, u.height⟩ := by
          exact shiftGroup_ext hx.symm hy.symm (by simp [buildConjugator, stateVal]) he
        have hz : ¬intZero v.1 = true := fun ht => ha ((intZero_iff _).mp ht)
        rw [checkShift, ite_eq_right hz, sameState_iff, stateVal_mul, stateVal_mul]
        change stateVal (buildConjugator v w t) * a = b * stateVal (buildConjugator v w t)
        rw [heval]
        apply shiftGroup_ext
        · have e := congrArg ShiftGroup.left hu
          exact e
        · have e := congrArg ShiftGroup.right hu
          exact e
        · have e := congrArg ShiftGroup.centre hu
          simp only [ext_mul_centre, add_assoc] at e ⊢
          simp only [zero_add]
          apply add_left_cancel (a := u.centre)
          simpa [add_assoc, add_left_comm] using e
        · have e := congrArg ShiftGroup.height hu
          exact e

section Computability

open Primrec

private theorem prim_polySub : Primrec₂ polySub := list_append.comp fst (prim_polyNeg.comp snd)

private theorem prim_sameCore : Primrec₂ sameCore := by
  have hx : Primrec fun p : StateCode × StateCode => polySub p.1.2.1 p.2.2.1 :=
    prim_polySub.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd))
  have hy : Primrec fun p : StateCode × StateCode => polySub p.1.2.2.1 p.2.2.2.1 :=
    prim_polySub.comp (fst.comp (snd.comp (snd.comp fst))) (fst.comp (snd.comp (snd.comp snd)))
  exact Primrec.and.comp
    (Primrec.and.comp (prim_intEqual.comp (fst.comp fst) (fst.comp snd)) (prim_polyZero.comp hx))
    (prim_polyZero.comp hy)

private theorem prim_sameState : Primrec₂ sameState :=
  Primrec.and.comp prim_sameCore (prim_centreZero.comp
    (prim_polySub.comp (snd.comp (snd.comp (snd.comp fst))) (snd.comp (snd.comp (snd.comp snd)))))

private theorem prim_offCentre : Primrec offCentre :=
  Primrec.not.comp (Primrec.and.comp (prim_polyZero.comp (fst.comp snd))
    (prim_polyZero.comp (fst.comp (snd.comp snd))))

private theorem prim_truncate : Primrec₂ truncate := by
  have step : Primrec₂ (fun p : ℕ × PolyCode => fun a : TermCode × PolyCode =>
      if intAbs a.1.1 ≤ p.1 then a.1 :: a.2 else a.2) :=
    ite (nat_le.comp (prim_intAbs.comp (fst.comp (fst.comp snd))) (fst.comp fst))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)
  exact list_foldr snd (const []) step

private theorem prim_series : Primrec (fun p : (IntCode × PolyCode) × ℕ =>
    series p.1.1 p.1.2 p.2) := by
  have step : Primrec₂ (fun p : IntCode × PolyCode => fun l : PolyCode =>
      p.2 ++ polyShift p.1 l) :=
    list_append.comp (snd.comp fst) (prim_polyShift.comp (fst.comp fst) snd)
  apply (Primrec.nat_iterate snd (const []) (step.comp (fst.comp fst) snd).to₂).of_eq
  rintro ⟨⟨t, p⟩, k⟩
  change (fun l => p ++ polyShift t l)^[k] [] = series t p k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, series]

private theorem prim_inverseDifference : Primrec₂ inverseDifference :=
  prim_truncate.comp (prim_bound.comp snd)
    (prim_series.comp (Primrec.id.pair (succ.comp (nat_mul.comp (const 2) (prim_bound.comp snd)))))

private theorem prim_buildConjugator : Primrec (fun p : (StateCode × StateCode) × IntCode =>
    buildConjugator p.1.1 p.1.2 p.2) := by
  have lt : Primrec fun p : (StateCode × StateCode) × IntCode => p.1.1.1 :=
    fst.comp (fst.comp fst)
  have lx : Primrec fun p : (StateCode × StateCode) × IntCode => p.1.1.2.1 :=
    fst.comp (snd.comp (fst.comp fst))
  have ly : Primrec fun p : (StateCode × StateCode) × IntCode => p.1.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp (fst.comp fst)))
  have rx : Primrec fun p : (StateCode × StateCode) × IntCode => p.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp fst))
  have ry : Primrec fun p : (StateCode × StateCode) × IntCode => p.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  exact snd.pair ((prim_inverseDifference.comp lt
    (prim_polySub.comp rx (prim_polyShift.comp snd lx))).pair
    ((prim_inverseDifference.comp (prim_intNeg.comp lt) (prim_polySub.comp ry
      (prim_polyShift.comp (prim_intNeg.comp snd) ly))).pair (const [])))

private theorem prim_checkShift : Primrec (fun p : (StateCode × StateCode) × IntCode =>
    checkShift p.1.1 p.1.2 p.2) := by
  have hs : Primrec fun p : (StateCode × StateCode) × IntCode => justShift p.2 :=
    snd.pair (const ([], [], []))
  exact (Primrec.cond (prim_intZero.comp (fst.comp (fst.comp fst)))
    (prim_sameCore.comp (prim_stateMul.comp hs (fst.comp fst))
      (prim_stateMul.comp (snd.comp fst) hs))
    (prim_sameState.comp (prim_stateMul.comp prim_buildConjugator (fst.comp fst))
      (prim_stateMul.comp (snd.comp fst) prim_buildConjugator))).of_eq
    fun p => by cases h : intZero p.1.1.1 <;> simp [checkShift, h]

private theorem prim_searchBound : Primrec₂ searchBound := by
  have h₁ : Primrec fun p : StateCode × StateCode => intAbs p.1.1 :=
    prim_intAbs.comp (fst.comp fst)
  have h₂ : Primrec fun p : StateCode × StateCode => bound p.1.2.1 :=
    prim_bound.comp (fst.comp (snd.comp fst))
  have h₃ : Primrec fun p : StateCode × StateCode => bound p.2.2.1 :=
    prim_bound.comp (fst.comp (snd.comp snd))
  have h₄ : Primrec fun p : StateCode × StateCode => bound p.1.2.2.1 :=
    prim_bound.comp (fst.comp (snd.comp (snd.comp fst)))
  have h₅ : Primrec fun p : StateCode × StateCode => bound p.2.2.2.1 :=
    prim_bound.comp (fst.comp (snd.comp (snd.comp snd)))
  exact nat_add.comp (nat_add.comp (nat_add.comp (nat_add.comp h₁ h₂) h₃) h₄) h₅

private theorem prim_decideConjugacy : Primrec₂ decideConjugacy := by
  have hcheck : Primrec₂ (fun p : StateCode × StateCode => fun k : ℕ =>
      checkShift p.1 p.2 (k, searchBound p.1 p.2)) :=
    (prim_checkShift.comp (fst.pair
      (snd.pair (prim_searchBound.comp (fst.comp fst) (snd.comp fst))))).to₂
  have interval : Primrec fun p : StateCode × StateCode =>
      List.range (2 * searchBound p.1 p.2 + 1) :=
    list_range.comp (succ.comp (nat_mul.comp (const 2) (prim_searchBound.comp fst snd)))
  exact (Primrec.cond (Primrec.and.comp (prim_intZero.comp (fst.comp fst))
    (Primrec.not.comp (prim_offCentre.comp fst))) (prim_sameState.comp fst snd)
    (list_any interval hcheck)).of_eq fun _ => Bool.cond_eq_ite ..

private theorem computable_base_conjugacy : ConjugacyProblemSolvable evaluate.ker := by
  unfold ConjugacyProblemSolvable
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun uv : SignedWord 5 × SignedWord 5 =>
      decideConjugacy (stateOfWord uv.1) (stateOfWord uv.2),
    (prim_decideConjugacy.comp (prim_stateOfWord.comp fst) (prim_stateOfWord.comp snd)).to_comp,
    ?_⟩
  funext uv
  apply propext
  rw [decideConjugacy_iff, stateVal_word, stateVal_word]
  symm
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨u, rfl⟩ := evaluate_surjective g
    refine ⟨u, MonoidHom.mem_ker.mpr ?_⟩
    simp only [map_mul, map_inv]
    exact mul_inv_eq_one.mpr (mul_inv_eq_iff_eq_mul.mpr hg)
  · rintro ⟨u, hu⟩
    refine ⟨evaluate u, ?_⟩
    have h := MonoidHom.mem_ker.mp hu
    simp only [map_mul, map_inv] at h
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)

private theorem re_base : IsRecursivelyEnumerable evaluate.ker := by
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp computable_base_conjugacy
  apply ComputablePred.to_re
  refine ComputablePred.computable_iff.mpr ⟨fun w : SignedWord 5 => f (w, []),
    hf.comp ((Computable.id (α := SignedWord 5)).pair (Computable.const [])), ?_⟩
  funext w
  apply propext
  rw [← congrFun he (w, [])]
  change FreeGroup.mk w ∈ evaluate.ker ↔
    ∃ u, u * FreeGroup.mk w * u⁻¹ * (FreeGroup.mk [])⁻¹ ∈ evaluate.ker
  simp [← FreeGroup.one_eq_mk, MonoidHom.mem_ker]

private def query (n : ℕ) : SignedWord 5 × SignedWord 5 :=
  let y := probeWord n
  let x := powersWord y 3
  ([(0, true), (1, true)] ++ x,
    y ++ [(0, true)] ++ FreeGroup.invRev y ++ [(1, true)] ++ x)

private theorem prim_query : Primrec query := by
  have px : Primrec fun n : ℕ => powersWord (probeWord n) 3 :=
    prim_powersWord.comp prim_probeWord (const 3)
  have l : Primrec (fun _ : ℕ => [(0, true)] : ℕ → SignedWord 5) := const _
  have r : Primrec (fun _ : ℕ => [(1, true)] : ℕ → SignedWord 5) := const _
  exact (list_append.comp (const [(0, true), (1, true)]) px).pair
    (list_append.comp (list_append.comp (list_append.comp (list_append.comp prim_probeWord l)
      (prim_inverse prim_probeWord)) r) px)

private theorem marker_free_probe (n : ℕ) (a : Fin 5 × Bool) (ha : a ∈ probeWord n) :
    a.1 ≠ 0 ∧ a.1 ≠ 1 := by
  have inv (l : SignedWord 5) :
      (∀ b ∈ l, b.1 ≠ (0 : Fin 5) ∧ b.1 ≠ (1 : Fin 5)) →
      ∀ b ∈ FreeGroup.invRev l, b.1 ≠ (0 : Fin 5) ∧ b.1 ≠ (1 : Fin 5) := by
    intro h b hb
    simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hb
    obtain ⟨d, hd, rfl⟩ := hb
    exact h d hd
  let l := shiftWord (labelPosition (n, 0, 0)) false ++ [(4, true)] ++
    shiftWord (labelPosition (n, 0, 0)) true
  have hl : ∀ b ∈ l, b.1 ≠ (0 : Fin 5) ∧ b.1 ≠ (1 : Fin 5) := by
    intro b hb
    simp only [l, shiftWord, List.mem_append, List.mem_replicate, List.mem_singleton] at hb
    rcases hb with ((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) <;> decide
  change a ∈ [(3, true)] ++ l ++ [(3, false)] ++ FreeGroup.invRev l at ha
  simp only [List.mem_append, List.mem_singleton] at ha
  rcases ha with (((rfl | ha) | rfl) | ha)
  · decide
  · exact hl a ha
  · decide
  · exact inv l hl a ha

private theorem query_iff (n : ℕ) : halts n ↔ ∃ u : FreeGroup (Fin 5),
    u * FreeGroup.mk (query n).1 * u⁻¹ * (FreeGroup.mk (query n).2)⁻¹ ∈
      ⁅evaluate.ker, evaluate.ker⁆ := by
  let y := probeWord n
  let x := powersWord y 3
  have hx : ∀ a ∈ x, a.1 ≠ (0 : Fin 5) ∧ a.1 ≠ (1 : Fin 5) := by
    intro a h
    obtain ⟨v, hv, ha⟩ := List.mem_flatten.mp h
    have e := (List.mem_replicate.mp hv).2
    subst v
    exact marker_free_probe n a ha
  have hi : evaluate (FreeGroup.of 0) = 1 := by rw [eval_of]; simp [chosenGen]
  have hj : evaluate (FreeGroup.of 1) = 1 := by rw [eval_of]; simp [chosenGen]
  have h := cyclicMembership_iff_markerConjugacy evaluate (by decide : (0 : Fin 5) ≠ 1)
    hi hj x y hx (marker_free_probe n)
  rw [← probeWord_iff_halts n]
  change _ ↔ ∃ u : FreeGroup (Fin 5),
    u * FreeGroup.mk ([(0, true), (1, true)] ++ x) * u⁻¹ *
      (FreeGroup.mk (y ++ [(0, true)] ++ FreeGroup.invRev y ++ [(1, true)] ++ x))⁻¹ ∈ _
  have ew : FreeGroup.mk ([(0, true), (1, true)] ++ x) =
      FreeGroup.of 0 * (FreeGroup.of 1 * FreeGroup.mk x) := rfl
  have ev : FreeGroup.mk (y ++ [(0, true)] ++ FreeGroup.invRev y ++ [(1, true)] ++ x) =
      FreeGroup.mk y * FreeGroup.of 0 * (FreeGroup.mk y)⁻¹ *
        (FreeGroup.of 1 * FreeGroup.mk x) := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_eq_of, mul_assoc]
  rw [ew, ev]
  exact h

private theorem not_computable_derived_conjugacy :
    ¬ConjugacyProblemSolvable ⁅evaluate.ker, evaluate.ker⁆ := by
  intro h
  exact halts_not_computable
    (ComputablePred.computable_of_manyOneReducible ⟨query, prim_query.to_comp, query_iff⟩ h)

end Computability

end Counterexample

/--
**Negation of Kourovka Problem 12.98(b).**
The statement that it is not the case that for every natural number $n$ and every recursively
enumerable normal subgroup $R$ of the free group $F$ on $n$ generators, with commutator subgroup
$[R, R]$, the conjugacy problem for $F / R$ is solvable if and only if the conjugacy problem for
$F / [R, R]$ is solvable: for some such $n$ and $R$, exactly one of these two conjugacy problems is
solvable.

As of 7 December 2026, `conjugacyProblemIffMetabelianization_refuted` is proved in M. I. Anokhin, On
the word problem and the conjugacy problem for groups of the form F/V(R), Math. Notes 61 (1997), no.
1, 3–8, abstract.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 12.98 (V. E.
Shpil'rain); resolution: M. I. Anokhin, Math. Notes 61 (1997), no. 1, 3-8, Kourovka Archive,
Problem 12.98: a) Yes, it is; b) No, it is not; c) No, it is not.
-/
public theorem conjugacyProblemIffMetabelianization_refuted :
    ¬ conjugacyProblemIffMetabelianization
    := by
  intro h
  exact not_computable_derived_conjugacy
    ((h 5 evaluate.ker inferInstance re_base).mp computable_base_conjugacy)

end

end MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98Wanted
