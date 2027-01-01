/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.WilkiesConjecture.Definitions
public import Mathlib.ModelTheory.Algebra.Ring.Definability
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Exponential polynomials and the counting bound
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Filter Topology IntermediateField

variable {n : ℕ}

-- A point lies in the algebraic part of `X` exactly when it lies in a connected, infinite,
-- semialgebraic subset of `X`.
theorem mem_algPart_iff {X : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ algPart X ↔ ∃ Y : Set (Fin n → ℝ), Y ⊆ X ∧ IsSemialgebraic Y ∧ Y.Infinite ∧
      IsConnected Y ∧ x ∈ Y := by
  unfold algPart
  rw [Set.sSup_eq_sUnion, Set.mem_sUnion]
  constructor
  · rintro ⟨Y, ⟨h1, h2, h3, h4⟩, hx⟩
    exact ⟨Y, h1, h2, h3, h4, hx⟩
  · rintro ⟨Y, h1, h2, h3, h4, hx⟩
    exact ⟨Y, ⟨h1, h2, h3, h4⟩, hx⟩

-- For some `c` and `d` and all `g` and `H`, the points of degree at most `g` and height at most `H`
-- in the transcendental part are finite in number, at most `c * ((1 + g) * (1 + log H)) ^ d`.
def PolylogBound (X : Set (Fin n → ℝ)) : Prop :=
  ∃ (c : ℝ) (d : ℕ), ∀ g H : ℕ, (degreeHeightLE (transPart X) g H).Finite ∧
    (Nat.card (degreeHeightLE (transPart X) g H) : ℝ) ≤ c * ((1 + g) * (1 + Real.log H)) ^ d

-- On nonnegative arguments, a real polynomial in two variables is bounded by the sum of the
-- absolute values of its coefficients times `((1 + a) * (1 + b)) ^ d`, where `d` is its total
-- degree.
private theorem eval_le_of_nonneg (f : MvPolynomial (Fin 2) ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    f.eval ![a, b] ≤ (∑ s ∈ f.support, |f.coeff s|) * ((1 + a) * (1 + b)) ^ f.totalDegree := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine Finset.sum_le_sum fun s hs => ?_
  have hdeg : s 0 + s 1 ≤ f.totalDegree := by
    have := MvPolynomial.le_totalDegree hs
    rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 : a ^ s 0 ≤ (1 + a) ^ f.totalDegree :=
    (pow_le_pow_left₀ ha (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have h2 : b ^ s 1 ≤ (1 + b) ^ f.totalDegree :=
    (pow_le_pow_left₀ hb (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have hp : 0 ≤ a ^ s 0 * b ^ s 1 := by positivity
  calc f.coeff s * (a ^ s 0 * b ^ s 1) ≤ |f.coeff s| * (a ^ s 0 * b ^ s 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hp
    _ ≤ |f.coeff s| * ((1 + a) ^ f.totalDegree * (1 + b) ^ f.totalDegree) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
          (abs_nonneg _)
    _ = |f.coeff s| * ((1 + a) * (1 + b)) ^ f.totalDegree := by rw [mul_pow]

-- `PolylogBound X` is equivalent to finiteness together with a bound by a real polynomial in `g`
-- and `log H`.
private theorem polylogBound_iff (X : Set (Fin n → ℝ)) : PolylogBound X ↔
    ∃ f : MvPolynomial (Fin 2) ℝ, ∀ (g H : ℕ),
      (degreeHeightLE (transPart X) g H).Finite ∧
        Nat.card (degreeHeightLE (transPart X) g H) ≤ f.eval ![(g : ℝ), Real.log H] := by
  constructor
  · rintro ⟨c, d, h⟩
    refine ⟨MvPolynomial.C c * ((1 + MvPolynomial.X 0) * (1 + MvPolynomial.X 1)) ^ d,
      fun g H => ⟨(h g H).1, ?_⟩⟩
    simpa using (h g H).2
  · rintro ⟨f, hf⟩
    refine ⟨∑ s ∈ f.support, |f.coeff s|, f.totalDegree, fun g H => ⟨(hf g H).1, ?_⟩⟩
    exact (hf g H).2.trans (eval_le_of_nonneg f (Nat.cast_nonneg g) (Real.log_natCast_nonneg H))

-- `PolylogBound X` gives finiteness and a bound by a real polynomial in `g` and `log H`.
theorem corollary_1_of_polylogBound (X : Set (Fin n → ℝ)) (hX : PolylogBound X) :
    ∃ f : MvPolynomial (Fin 2) ℝ, ∀ (g H : ℕ),
      (degreeHeightLE (transPart X) g H).Finite ∧
        Nat.card (degreeHeightLE (transPart X) g H) ≤ f.eval ![(g : ℝ), Real.log H] :=
  (polylogBound_iff X).1 hX

-- For `a < b`, the open interval `(a, b)`, as a subset of `ℝ¹`, is semialgebraic.
theorem isSemialgebraic_Ioo_fin_one {a b : ℝ} (hab : a < b) :
    IsSemialgebraic {y : Fin 1 → ℝ | y 0 ∈ Set.Ioo a b} := by
  classical
  let P : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ :=
    (MvPolynomial.X (Sum.inl 0) - MvPolynomial.C a) *
      (MvPolynomial.C b - MvPolynomial.X (Sum.inl 0)) * MvPolynomial.X (Sum.inr 0) ^ 2 - 1
  have hdef : Set.Definable (Set.univ : Set ℝ) FirstOrder.Language.ring
      (MvPolynomial.zeroLocus ℝ
        (Ideal.span ((({P} : Finset (MvPolynomial (Fin 1 ⊕ Fin 1) ℝ)) :
          Set (MvPolynomial (Fin 1 ⊕ Fin 1) ℝ))))) :=
    (FirstOrder.Ring.mvPolynomial_zeroLocus_definable (K := ℝ) {P}).mono (Set.subset_univ _)
  have hex := hdef.exists_of_finite
  unfold IsSemialgebraic
  convert hex using 1
  ext y
  simp only [Finset.coe_singleton, MvPolynomial.zeroLocus_span, Set.mem_singleton_iff,
    forall_eq, Set.mem_ofPred_eq, Set.mem_Ioo]
  simp only [P, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_one,
    Sum.elim_inl, Sum.elim_inr, Algebra.algebraMap_self, RingHom.id_apply]
  constructor
  · rintro ⟨h1, h2⟩
    set t := (y 0 - a) * (b - y 0) with ht
    have htpos : 0 < t := mul_pos (by linarith) (by linarith)
    refine ⟨fun _ => 1 / Real.sqrt t, ?_⟩
    have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
    have hs0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 htpos).ne'
    field_simp
    linarith
  · rintro ⟨u, hu⟩
    have hprod : (y 0 - a) * (b - y 0) * u 0 ^ 2 = 1 := by linarith
    have hsq : 0 ≤ u 0 ^ 2 := sq_nonneg _
    have hpos : 0 < (y 0 - a) * (b - y 0) := by
      by_contra hcon
      push Not at hcon
      nlinarith
    constructor
    · by_contra hcon
      push Not at hcon
      nlinarith
    · by_contra hcon
      push Not at hcon
      nlinarith

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set Topology

-- The value at `z` of a real polynomial in the variables `z i` and `exp (z i)`.
noncomputable def expPolyEval {ι : Type*} (P : MvPolynomial (ι ⊕ ι) ℝ) (z : ι → ℝ) : ℝ :=
  MvPolynomial.eval (Sum.elim z fun i => Real.exp (z i)) P

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open FirstOrder Language Set

-- Renaming of the variables of an exponential polynomial along a map.
noncomputable def renameExp {ι ι' : Type*} (φ : ι → ι') (P : MvPolynomial (ι ⊕ ι) ℝ) :
    MvPolynomial (ι' ⊕ ι') ℝ :=
  MvPolynomial.rename (Sum.map φ φ) P

-- Evaluating a renamed exponential polynomial is evaluating it at the composed point (Mathlib's
-- `MvPolynomial.eval_rename`).
theorem expPolyEval_renameExp {ι ι' : Type*} (φ : ι → ι') (P : MvPolynomial (ι ⊕ ι) ℝ)
    (z : ι' → ℝ) : expPolyEval (renameExp φ P) z = expPolyEval P (z ∘ φ) := by
  unfold expPolyEval renameExp
  rw [MvPolynomial.eval_rename]
  have e : (Sum.elim z fun i => Real.exp (z i)) ∘ Sum.map φ φ =
      Sum.elim (z ∘ φ) fun i => Real.exp ((z ∘ φ) i) := by
    funext v; cases v <;> rfl
  rw [e]

section evalLemmas

variable {ι : Type*} (z : ι → ℝ)

-- An ordinary variable evaluates to its coordinate (`MvPolynomial.eval_X`).
@[simp] theorem expPolyEval_X_inl (i : ι) :
    expPolyEval (MvPolynomial.X (Sum.inl i)) z = z i := by
  simp [expPolyEval]

-- An exponential variable evaluates to the exponential of its coordinate (`MvPolynomial.eval_X`).
@[simp] theorem expPolyEval_X_inr (i : ι) :
    expPolyEval (MvPolynomial.X (Sum.inr i)) z = Real.exp (z i) := by
  simp [expPolyEval]

-- A constant polynomial evaluates to that constant (`MvPolynomial.eval_C`).
@[simp] theorem expPolyEval_C (c : ℝ) :
    expPolyEval (MvPolynomial.C c : MvPolynomial (ι ⊕ ι) ℝ) z = c := by
  simp [expPolyEval]

-- The zero polynomial evaluates to zero (`RingHom.map_zero`).
@[simp] theorem expPolyEval_zero : expPolyEval (0 : MvPolynomial (ι ⊕ ι) ℝ) z = 0 := by
  simp [expPolyEval]

-- The unit polynomial evaluates to one (`RingHom.map_one`).
@[simp] theorem expPolyEval_one : expPolyEval (1 : MvPolynomial (ι ⊕ ι) ℝ) z = 1 := by
  simp [expPolyEval]

-- Exponential evaluation respects addition (`MvPolynomial.eval_add`).
@[simp] theorem expPolyEval_add (P Q : MvPolynomial (ι ⊕ ι) ℝ) :
    expPolyEval (P + Q) z = expPolyEval P z + expPolyEval Q z := by
  simp [expPolyEval]

-- Exponential evaluation respects subtraction (`RingHom.map_sub`).
@[simp] theorem expPolyEval_sub (P Q : MvPolynomial (ι ⊕ ι) ℝ) :
    expPolyEval (P - Q) z = expPolyEval P z - expPolyEval Q z := by
  simp [expPolyEval]

-- Exponential evaluation respects multiplication (`MvPolynomial.eval_mul`).
@[simp] theorem expPolyEval_mul (P Q : MvPolynomial (ι ⊕ ι) ℝ) :
    expPolyEval (P * Q) z = expPolyEval P z * expPolyEval Q z := by
  simp [expPolyEval]

@[simp] private theorem expPolyEval_neg (P : MvPolynomial (ι ⊕ ι) ℝ) :
    expPolyEval (-P) z = -expPolyEval P z := by
  simp [expPolyEval]

-- Exponential evaluation respects natural powers (`MvPolynomial.eval_pow`).
@[simp] theorem expPolyEval_pow (P : MvPolynomial (ι ⊕ ι) ℝ) (k : ℕ) :
    expPolyEval (P ^ k) z = expPolyEval P z ^ k := by
  simp [expPolyEval]

end evalLemmas

-- A set `X ⊆ ℝ^ι` is exp-existential if it is the projection of the zero set of an exponential
-- polynomial in the coordinates of `ι` and finitely many further variables.
def IsExpExistential {ι : Type} (X : Set (ι → ℝ)) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (P : MvPolynomial ((ι ⊕ κ) ⊕ (ι ⊕ κ)) ℝ),
    X = {x | ∃ y : κ → ℝ, expPolyEval P (Sum.elim x y) = 0}

-- The zero set of an exponential polynomial is exp-existential.
theorem isExpExistential_zeroLocus {ι : Type} (P : MvPolynomial (ι ⊕ ι) ℝ) :
    IsExpExistential {x : ι → ℝ | expPolyEval P x = 0} := by
  refine ⟨Empty, inferInstance, renameExp Sum.inl P, ?_⟩
  ext x
  simp only [mem_ofPred_eq, expPolyEval_renameExp, Sum.elim_comp_inl]
  exact ⟨fun h => ⟨isEmptyElim, h⟩, fun ⟨_, h⟩ => h⟩

-- The whole space is exp-existential.
theorem isExpExistential_univ {ι : Type} : IsExpExistential (univ : Set (ι → ℝ)) := by
  simpa using isExpExistential_zeroLocus (ι := ι) 0

-- The empty set is exp-existential.
theorem isExpExistential_empty {ι : Type} : IsExpExistential (∅ : Set (ι → ℝ)) := by
  simpa using isExpExistential_zeroLocus (ι := ι) 1

-- Exp-existential sets are stable under binary intersections.
theorem IsExpExistential.inter {ι : Type} {X X' : Set (ι → ℝ)} (h : IsExpExistential X)
    (h' : IsExpExistential X') : IsExpExistential (X ∩ X') := by
  obtain ⟨κ, _, P, rfl⟩ := h
  obtain ⟨κ', _, P', rfl⟩ := h'
  refine ⟨κ ⊕ κ', inferInstance,
    renameExp (Sum.map id Sum.inl) P ^ 2 + renameExp (Sum.map id Sum.inr) P' ^ 2, ?_⟩
  ext x
  have e1 : ∀ w : κ ⊕ κ' → ℝ,
      Sum.elim x w ∘ Sum.map id Sum.inl = Sum.elim x (w ∘ Sum.inl) := by
    intro w; funext v; cases v <;> rfl
  have e2 : ∀ w : κ ⊕ κ' → ℝ,
      Sum.elim x w ∘ Sum.map id Sum.inr = Sum.elim x (w ∘ Sum.inr) := by
    intro w; funext v; cases v <;> rfl
  simp only [mem_inter_iff, mem_ofPred_eq, expPolyEval_add, expPolyEval_pow,
    expPolyEval_renameExp, e1, e2]
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩
    refine ⟨Sum.elim y y', ?_⟩
    simp [hy, hy']
  · rintro ⟨w, hw⟩
    have ha := sq_nonneg (expPolyEval P (Sum.elim x (w ∘ Sum.inl)))
    have hb := sq_nonneg (expPolyEval P' (Sum.elim x (w ∘ Sum.inr)))
    refine ⟨⟨w ∘ Sum.inl, ?_⟩, ⟨w ∘ Sum.inr, ?_⟩⟩
    · exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    · exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)

-- Exp-existential sets are stable under binary unions.
theorem IsExpExistential.union {ι : Type} {X X' : Set (ι → ℝ)} (h : IsExpExistential X)
    (h' : IsExpExistential X') : IsExpExistential (X ∪ X') := by
  obtain ⟨κ, _, P, rfl⟩ := h
  obtain ⟨κ', _, P', rfl⟩ := h'
  refine ⟨κ ⊕ κ', inferInstance,
    renameExp (Sum.map id Sum.inl) P * renameExp (Sum.map id Sum.inr) P', ?_⟩
  ext x
  have e1 : ∀ w : κ ⊕ κ' → ℝ,
      Sum.elim x w ∘ Sum.map id Sum.inl = Sum.elim x (w ∘ Sum.inl) := by
    intro w; funext v; cases v <;> rfl
  have e2 : ∀ w : κ ⊕ κ' → ℝ,
      Sum.elim x w ∘ Sum.map id Sum.inr = Sum.elim x (w ∘ Sum.inr) := by
    intro w; funext v; cases v <;> rfl
  simp only [mem_union, mem_ofPred_eq, expPolyEval_mul, expPolyEval_renameExp, e1, e2]
  constructor
  · rintro (⟨y, hy⟩ | ⟨y', hy'⟩)
    · exact ⟨Sum.elim y (fun _ => 0), by simp [hy]⟩
    · exact ⟨Sum.elim (fun _ => 0) y', by simp [hy']⟩
  · rintro ⟨w, hw⟩
    rcases mul_eq_zero.1 hw with hw | hw
    · exact Or.inl ⟨_, hw⟩
    · exact Or.inr ⟨_, hw⟩

-- Exp-existential sets are stable under preimages along coordinate maps.
theorem IsExpExistential.preimage {ι ι' : Type} {X : Set (ι → ℝ)} (h : IsExpExistential X)
    (φ : ι → ι') : IsExpExistential ((fun z : ι' → ℝ => z ∘ φ) ⁻¹' X) := by
  obtain ⟨κ, _, P, rfl⟩ := h
  refine ⟨κ, inferInstance, renameExp (Sum.map φ id) P, ?_⟩
  ext x
  have e : ∀ y : κ → ℝ, Sum.elim x y ∘ Sum.map φ id = Sum.elim (x ∘ φ) y := by
    intro y; funext v; cases v <;> rfl
  simp only [mem_preimage, mem_ofPred_eq, expPolyEval_renameExp, e]

-- Exp-existential sets are stable under projections along finitely many coordinates.
theorem IsExpExistential.exists {ι μ : Type} [Finite μ] {T : Set (ι ⊕ μ → ℝ)}
    (h : IsExpExistential T) : IsExpExistential {x : ι → ℝ | ∃ u : μ → ℝ, Sum.elim x u ∈ T} := by
  have := Fintype.ofFinite μ
  obtain ⟨κ, _, P, rfl⟩ := h
  refine ⟨μ ⊕ κ, inferInstance, renameExp (Equiv.sumAssoc ι μ κ) P, ?_⟩
  ext x
  have e : ∀ w : μ ⊕ κ → ℝ, Sum.elim x w ∘ (Equiv.sumAssoc ι μ κ) =
      Sum.elim (Sum.elim x (w ∘ Sum.inl)) (w ∘ Sum.inr) := by
    intro w; funext v; rcases v with (v | v) | v <;> rfl
  simp only [mem_ofPred_eq, expPolyEval_renameExp, e]
  constructor
  · rintro ⟨u, y, hy⟩
    exact ⟨Sum.elim u y, by simpa using hy⟩
  · rintro ⟨w, hw⟩
    exact ⟨w ∘ Sum.inl, w ∘ Sum.inr, hw⟩

-- Exp-existential sets are stable under finite intersections.
private theorem isExpExistential_biInter {ι κ' : Type} (s : Finset κ') {X : κ' → Set (ι → ℝ)}
    (h : ∀ i, IsExpExistential (X i)) : IsExpExistential (⋂ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isExpExistential_univ
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (h a).inter ih

-- Exp-existential sets are stable under intersections indexed by a finite type.
theorem isExpExistential_iInter {ι κ' : Type} [Finite κ'] {X : κ' → Set (ι → ℝ)}
    (h : ∀ i, IsExpExistential (X i)) : IsExpExistential (⋂ i, X i) := by
  have := Fintype.ofFinite κ'
  simpa using isExpExistential_biInter Finset.univ h

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open FirstOrder Language Set Structure

-- Each function symbol of the language of rings with exponentiation and real constants is
-- interpreted by an exponential polynomial.
private theorem exists_expPoly_funMap {l : ℕ} (f : (expRing[[(Set.univ : Set ℝ)]]).Functions l) :
    ∃ Q : MvPolynomial (Fin l ⊕ Fin l) ℝ, ∀ u : Fin l → ℝ, funMap f u = expPolyEval Q u := by
  rcases f with (r | e) | c
  · cases r
    · refine ⟨MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inl 1), fun u => ?_⟩
      simp only [expPolyEval_add, expPolyEval_X_inl]
      rfl
    · refine ⟨MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1), fun u => ?_⟩
      simp only [expPolyEval_mul, expPolyEval_X_inl]
      rfl
    · refine ⟨-MvPolynomial.X (Sum.inl 0), fun u => ?_⟩
      simp only [expPolyEval_neg, expPolyEval_X_inl]
      rfl
    · refine ⟨0, fun u => ?_⟩
      simp only [expPolyEval_zero]
      rfl
    · refine ⟨1, fun u => ?_⟩
      simp only [expPolyEval_one]
      rfl
  · cases e
    refine ⟨MvPolynomial.X (Sum.inr 0), fun u => ?_⟩
    simp only [expPolyEval_X_inr]
    rfl
  · cases l with
    | zero =>
      refine ⟨MvPolynomial.C (c : ℝ), fun u => ?_⟩
      simp only [expPolyEval_C]
      rfl
    | succ k => exact c.elim

-- The graph of the interpretation of a term is exp-existential.
theorem isExpExistential_term_graph {β : Type} (t : (expRing[[(Set.univ : Set ℝ)]]).Term β) :
    IsExpExistential {w : β ⊕ Unit → ℝ | w (Sum.inr ()) = t.realize (w ∘ Sum.inl)} := by
  induction t with
  | var b =>
    have := isExpExistential_zeroLocus (ι := β ⊕ Unit)
      (MvPolynomial.X (Sum.inl (Sum.inr ())) - MvPolynomial.X (Sum.inl (Sum.inl b)))
    convert this using 1
    ext w
    simp [sub_eq_zero]
  | @func l f ts ih =>
    obtain ⟨Q, hQ⟩ := exists_expPoly_funMap f
    let ψ : Fin l → β ⊕ Unit → (β ⊕ Unit) ⊕ Fin l :=
      fun i => Sum.elim (fun b => Sum.inl (Sum.inl b)) (fun _ => Sum.inr i)
    have hA : IsExpExistential (⋂ i, (fun z : (β ⊕ Unit) ⊕ Fin l → ℝ => z ∘ ψ i) ⁻¹'
        {w : β ⊕ Unit → ℝ | w (Sum.inr ()) = (ts i).realize (w ∘ Sum.inl)}) :=
      isExpExistential_iInter fun i => (ih i).preimage (ψ i)
    have hB := isExpExistential_zeroLocus (ι := (β ⊕ Unit) ⊕ Fin l)
      (MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr ()))) - renameExp Sum.inr Q)
    have hAB := (hA.inter hB).exists
    convert hAB using 1
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, expPolyEval_sub,
      expPolyEval_X_inl, expPolyEval_renameExp, sub_eq_zero, Term.realize]
    constructor
    · intro hw
      refine ⟨fun i => (ts i).realize (w ∘ Sum.inl), fun i => ?_, ?_⟩
      · simp only [Function.comp_apply, Sum.elim_inr, ψ]
        congr 1
      · simp only [Sum.elim_inl, Sum.elim_comp_inr]
        rw [hw, hQ]
    · rintro ⟨u, hu, hu'⟩
      simp only [Sum.elim_inl, Sum.elim_comp_inr] at hu'
      rw [hu', ← hQ]
      congr 1
      funext i
      have := hu i
      simp only [Function.comp_apply, Sum.elim_inr, ψ] at this
      rw [this]
      congr 1

end MathlibExt.ModelTheory.WilkiesConjecture.Internal
