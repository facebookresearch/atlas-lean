/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.ScalarPresburger
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.Ring.Cast

/-! # Presburger arithmetic with scalar multiplications -/

namespace MathlibExt.Logic.ScalarPresburgerArithmeticWanted

@[expose] public section

open FirstOrder FirstOrder.ScalarPresburger

/-- The function symbols are binary addition and unary multiplication by the fixed scalar α. -/
inductive RealFunction : ℕ → Type
  | add : RealFunction 2
  | scalar : RealFunction 1

/-- Strict order and the predicate for integers in the real scalar Presburger language. -/
inductive RealRelation : ℕ → Type
  | lt : RealRelation 2
  | integer : RealRelation 1

/-- The language of `(ℝ, <, +, ℤ, x ↦ α * x)`. -/
def realLanguage : FirstOrder.Language where
  Functions := RealFunction
  Relations := RealRelation

/-- Interpret scalar multiplication by `α` and the integer predicate on the reals. -/
@[instance_reducible]
def realStructure (α : ℝ) : realLanguage.Structure ℝ where
  funMap
    | .add, x => x 0 + x 1
    | .scalar, x => α * x 0
  RelMap
    | .lt, x => x 0 < x 1
    | .integer, x => ∃ z : ℤ, (z : ℝ) = x 0

/-- An `∃ᵏ∀ᵏ∃ᵏ∀ᵏ` sentence with the given Boolean matrix. -/
def fourBlockSentence (C : Type) (k : ℕ) (p : Matrix C (0 + k + k + k + k)) : Sentence C where
  formula := .block ⟨.ex, k⟩ (.block ⟨.all, k⟩ (.block ⟨.ex, k⟩
    (.block ⟨.all, k⟩ (.matrix p))))
  alternating := by simp [Prenex.prefix, List.isChain_cons_cons]

/-- Extend an affine-inequality translation through the Boolean connectives. -/
def matrixToReal (α : ℝ)
    (atom : ∀ n : ℕ, Affine (Algebra.adjoin ℤ {α}) n → realLanguage.Formula (Fin n))
    {n : ℕ} : Matrix (Algebra.adjoin ℤ {α}) n → realLanguage.Formula (Fin n)
  | .leZero f => atom n f
  | .neg p => (matrixToReal α atom p).not
  | .conj p q => matrixToReal α atom p ⊓ matrixToReal α atom q

/-- Translate blocks into real quantifiers restricted to integer tuples. -/
noncomputable def prenexToReal (α : ℝ)
    (atom : ∀ n : ℕ, Affine (Algebra.adjoin ℤ {α}) n → realLanguage.Formula (Fin n)) :
    {n : ℕ} → Prenex (Algebra.adjoin ℤ {α}) n → realLanguage.Formula (Fin n)
  | _, .matrix p => matrixToReal α atom p
  | n, .block b p =>
    let body := (prenexToReal α atom p).relabel
      (finSumFinEquiv.symm : Fin (n + b.width) ≃ Fin n ⊕ Fin b.width)
    let guard : realLanguage.Formula (Fin n ⊕ Fin b.width) :=
      Language.Formula.iInf fun i : Fin b.width =>
        Language.Relations.formula₁ (L := realLanguage) RealRelation.integer
          (Language.Term.var (.inr i))
    match b.quantifier with
    | .all => (guard.imp body).iAlls (Fin b.width)
    | .ex => (guard ⊓ body).iExs (Fin b.width)

/-- Close the real translation of a scalar Presburger sentence. -/
noncomputable def sentenceToReal (α : ℝ)
    (atom : ∀ n : ℕ, Affine (Algebra.adjoin ℤ {α}) n → realLanguage.Formula (Fin n))
    (s : AlphaSentence α) : realLanguage.Sentence :=
  (prenexToReal α atom s.formula).relabel Fin.elim0

/-- The true-sentence theories and a faithful presentation in the real scalar language. -/
structure ScalarPresburgerPresentation where
  /-- Membership means truth under integer quantification and real coefficient inclusion. -/
  alphaTheory_spec : ∀ (α : ℝ) (s : AlphaSentence α),
    s ∈ alphaTheory α ↔ s.TrueIn Subtype.val
  /-- Subfield coefficients and constants are interpreted by their inclusion into `ℝ`. -/
  subfieldTheory_spec : ∀ (K : Subfield ℝ) (s : SubfieldSentence K),
    s ∈ subfieldTheory K ↔ s.TrueIn Subtype.val
  /-- Four equal alternating blocks have the indicated integer-tuple semantics. -/
  fourBlocks_spec : ∀ (C : Type) (coe : C → ℝ) (k : ℕ)
      (p : Matrix C (0 + k + k + k + k)),
    (fourBlockSentence C k p).TrueIn coe ↔
      ∃ x₁ : Fin k → ℤ, ∀ x₂ : Fin k → ℤ, ∃ x₃ : Fin k → ℤ, ∀ x₄ : Fin k → ℤ,
        p.Realize coe (Fin.append (Fin.append (Fin.append (Fin.append Fin.elim0 x₁) x₂) x₃) x₄)
  /-- Affine inequalities expressed using only the real scalar language. -/
  affineToReal : ∀ (α : ℝ) (n : ℕ),
    Affine (Algebra.adjoin ℤ {α}) n → realLanguage.Formula (Fin n)
  /-- The affine translation agrees with the real inequality on integer variables. -/
  affineToReal_spec : ∀ (α : ℝ) (n : ℕ) (f : Affine (Algebra.adjoin ℤ {α}) n)
      (x : Fin n → ℤ),
    letI := realStructure α
    (affineToReal α n f).Realize (fun i => (x i : ℝ)) ↔ f.eval Subtype.val x ≤ 0
  /-- The guarded real sentence is true exactly when the original sentence belongs to the theory. -/
  sentenceToReal_spec : ∀ (α : ℝ) (s : AlphaSentence α),
    letI := realStructure α
    (sentenceToReal α (affineToReal α) s).Realize ℝ ↔ s ∈ alphaTheory α

end

open FirstOrder FirstOrder.ScalarPresburger FirstOrder.Language

variable {ι : Type} {n : ℕ} {α : ℝ}

-- There are no constants. Bind one extra variable to the least positive integer.
private def positiveInteger (i : ι) : realLanguage.Formula ι :=
  let t : realLanguage.Term ι := .var i
  Relations.formula₁ (L := realLanguage) RealRelation.integer t ⊓
    Relations.formula₂ (L := realLanguage) RealRelation.lt t
      (Functions.apply₂ (L := realLanguage) RealFunction.add t t)

private noncomputable def oneFormula (i : ι) : realLanguage.Formula ι :=
  positiveInteger i ⊓ ((positiveInteger (Sum.inr () : ι ⊕ Unit)).imp
    (Relations.formula₂ (L := realLanguage) RealRelation.lt (.var (.inr ()))
      (.var (.inl i))).not).iAlls Unit

private theorem realize_positiveInteger (α : ℝ) (i : ι) (v : ι → ℝ) :
    letI := realStructure α
    (positiveInteger i).Realize v ↔ ∃ z : ℤ, 0 < z ∧ (z : ℝ) = v i := by
  let _ := realStructure α
  rw [positiveInteger, Formula.realize_inf]
  change (∃ z : ℤ, (z : ℝ) = v i) ∧ v i < v i + v i ↔ _
  rw [lt_add_iff_pos_right]
  constructor
  · rintro ⟨⟨z, hz⟩, h⟩
    exact ⟨z, Int.cast_pos.mp (hz.symm ▸ h : (0 : ℝ) < z), hz⟩
  · rintro ⟨z, hz, e⟩
    exact ⟨⟨z, e⟩, e ▸ Int.cast_pos.mpr hz⟩

private theorem realize_oneFormula (α : ℝ) (i : ι) (v : ι → ℝ) :
    letI := realStructure α
    (oneFormula i).Realize v ↔ v i = 1 := by
  let _ := realStructure α
  simp only [oneFormula, Formula.realize_inf, realize_positiveInteger α, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_not]
  change (∃ z : ℤ, 0 < z ∧ (z : ℝ) = v i) ∧ (∀ w : Unit → ℝ,
    (∃ z : ℤ, 0 < z ∧ (z : ℝ) = w ()) → ¬ w () < v i) ↔ _
  constructor
  · rintro ⟨⟨z, hz, e⟩, h⟩
    refine le_antisymm (not_lt.mp (h (fun _ => 1) ⟨1, one_pos, Int.cast_one⟩)) ?_
    rw [← e]
    exact Int.cast_one_le_of_pos hz
  · intro h
    refine ⟨⟨1, one_pos, Int.cast_one.trans h.symm⟩, ?_⟩
    rintro w ⟨z, hz, e⟩
    rw [h, ← e, not_lt]
    exact Int.cast_one_le_of_pos hz

-- Encode subtraction by a pair of terms. Work with functions of all real tuples, evaluating
-- the extra variable at one; the existential quantifier will enforce this value in the formula.
private def withOne (v : Fin n → ℝ) : Fin n ⊕ Unit → ℝ := Sum.elim v (fun _ => 1)

private def differenceValues (α : ℝ) (n : ℕ) : AddSubgroup ((Fin n → ℝ) → ℝ) where
  carrier := {f | letI := realStructure α
                  ∃ a b : realLanguage.Term (Fin n ⊕ Unit), ∀ v,
                    a.realize (withOne v) - b.realize (withOne v) = f v}
  zero_mem' := by
    refine ⟨.var (.inr ()), .var (.inr ()), fun v => sub_self _⟩
  add_mem' := by
    let _ := realStructure α
    rintro f g ⟨a, b, hab⟩ ⟨c, d, hcd⟩
    refine ⟨Functions.apply₂ (L := realLanguage) RealFunction.add a c,
      Functions.apply₂ (L := realLanguage) RealFunction.add b d, fun v => ?_⟩
    change (a.realize (withOne v) + c.realize (withOne v)) -
      (b.realize (withOne v) + d.realize (withOne v)) = f v + g v
    rw [← hab v, ← hcd v, sub_add_sub_comm]
  neg_mem' := by
    let _ := realStructure α
    rintro f ⟨a, b, hab⟩
    refine ⟨b, a, fun v => ?_⟩
    rw [Pi.neg_apply, ← hab v, neg_sub]

private theorem variable_mem (α : ℝ) (i : Fin n ⊕ Unit) :
    (fun v => withOne v i) ∈ differenceValues α n := by
  refine ⟨Functions.apply₂ (L := realLanguage) RealFunction.add (.var i) (.var i),
    .var i, fun v => ?_⟩
  exact add_sub_cancel_right (withOne v i) (withOne v i)

-- The scalar symbol gives the generator; composition of the actions gives multiplication.
private theorem scale_mem {c : ℝ} (hc : c ∈ Algebra.adjoin ℤ {α}) :
    ∀ f ∈ differenceValues α n, (fun v => c * f v) ∈ differenceValues α n := by
  rw [Algebra.adjoin_int] at hc
  change c ∈ Subring.closure ({α} : Set ℝ) at hc
  induction hc using Subring.closure_induction with
  | mem c hc =>
    have eq : c = α := hc
    subst c
    let _ := realStructure α
    rintro f ⟨a, b, hab⟩
    refine ⟨Functions.apply₁ (L := realLanguage) RealFunction.scalar a,
      Functions.apply₁ (L := realLanguage) RealFunction.scalar b, fun v => ?_⟩
    change α * a.realize (withOne v) - α * b.realize (withOne v) = α * f v
    rw [← mul_sub, hab]
  | zero =>
    intro f _
    simp only [zero_mul]
    exact (differenceValues α n).zero_mem
  | one =>
    intro f hf
    simpa only [one_mul] using hf
  | add a b _ _ ha hb =>
    intro f hf
    simp only [add_mul]
    exact (differenceValues α n).add_mem (ha f hf) (hb f hf)
  | neg a _ ha =>
    intro f hf
    simp only [neg_mul]
    exact (differenceValues α n).neg_mem (ha f hf)
  | mul a b _ _ ha hb =>
    intro f hf
    simp only [mul_assoc]
    exact ha _ (hb f hf)

private theorem affine_terms (f : Affine (Algebra.adjoin ℤ {α}) n) :
    letI := realStructure α
    ∃ a b : realLanguage.Term (Fin n ⊕ Unit), ∀ v,
      a.realize (withOne v) - b.realize (withOne v) =
        f.constant.val + ∑ i, (f.coefficient i).val * v i := by
  change (fun v : Fin n → ℝ => f.constant.val + ∑ i, (f.coefficient i).val * v i) ∈
    differenceValues α n
  have hc := scale_mem f.constant.property _ (variable_mem (n := n) α (.inr ()))
  change (fun _ : Fin n → ℝ => f.constant.val * 1) ∈ differenceValues α n at hc
  simp only [mul_one] at hc
  have hs : (∑ i, fun v : Fin n → ℝ => (f.coefficient i).val * v i) ∈ differenceValues α n :=
    sum_mem fun i _ => scale_mem (f.coefficient i).property _ (variable_mem α (.inl i))
  rw [Finset.sum_fn] at hs
  exact (differenceValues α n).add_mem hc hs

private noncomputable def compareTerms (a b : realLanguage.Term (Fin n ⊕ Unit)) :
    realLanguage.Formula (Fin n) :=
  (oneFormula (.inr ()) ⊓ (Relations.formula₂ (L := realLanguage) RealRelation.lt b a).not).iExs
    Unit

private theorem realize_compareTerms (α : ℝ) (a b : realLanguage.Term (Fin n ⊕ Unit))
    (v : Fin n → ℝ) :
    letI := realStructure α
    (compareTerms a b).Realize v ↔ a.realize (withOne v) - b.realize (withOne v) ≤ 0 := by
  let _ := realStructure α
  simp only [compareTerms, Formula.realize_iExs, Formula.realize_inf, realize_oneFormula α,
    Formula.realize_not, Formula.realize_rel₂ (L := realLanguage) (R := RealRelation.lt),
    sub_nonpos]
  change (∃ w : Unit → ℝ, w () = 1 ∧
    ¬ b.realize (Sum.elim v w) < a.realize (Sum.elim v w)) ↔ _
  constructor
  · rintro ⟨w, hw, h⟩
    have e : w = fun _ => 1 := funext fun () => hw
    subst w
    exact not_lt.mp h
  · exact fun h => ⟨fun _ => 1, rfl, not_lt.mpr h⟩

private noncomputable def translateAtom (α : ℝ) (n : ℕ) (f : Affine (Algebra.adjoin ℤ {α}) n) :
    realLanguage.Formula (Fin n) :=
  compareTerms (affine_terms f).choose (affine_terms f).choose_spec.choose

private theorem realize_translateAtom (α : ℝ) (n : ℕ) (f : Affine (Algebra.adjoin ℤ {α}) n)
    (x : Fin n → ℤ) :
    letI := realStructure α
    (translateAtom α n f).Realize (fun i => (x i : ℝ)) ↔ f.eval Subtype.val x ≤ 0 := by
  let _ := realStructure α
  rw [translateAtom, realize_compareTerms α, (affine_terms f).choose_spec.choose_spec, Affine.eval]

private theorem realize_matrixToReal (p : Matrix (Algebra.adjoin ℤ {α}) n) (x : Fin n → ℤ) :
    letI := realStructure α
    (matrixToReal α (translateAtom α) p).Realize (fun i => (x i : ℝ)) ↔
      p.Realize Subtype.val x := by
  let _ := realStructure α
  induction p with
  | leZero f => exact realize_translateAtom α n f x
  | neg p ih => exact not_congr ih
  | conj p q hp hq => exact Formula.realize_inf.trans (and_congr hp hq)

private theorem integerTuple {k : ℕ} (y : Fin k → ℝ) :
    (∀ i, ∃ z : ℤ, (z : ℝ) = y i) ↔ ∃ z : Fin k → ℤ, (fun i => (z i : ℝ)) = y := by
  constructor
  · intro h
    exact ⟨fun i => (h i).choose, funext fun i => (h i).choose_spec⟩
  · rintro ⟨z, rfl⟩ i
    exact ⟨z i, rfl⟩

private theorem append_cast {k : ℕ} (x : Fin n → ℤ) (y : Fin k → ℤ) :
    Sum.elim (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) ∘ finSumFinEquiv.symm =
      fun i => ((Fin.append x y i : ℤ) : ℝ) := by
  funext i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := n) (n := k)).surjective i
  cases j <;> simp

private theorem realize_prenexToReal (p : Prenex (Algebra.adjoin ℤ {α}) n) (x : Fin n → ℤ) :
    letI := realStructure α
    (prenexToReal α (translateAtom α) p).Realize (fun i => (x i : ℝ)) ↔
      p.Realize Subtype.val x := by
  let _ := realStructure α
  induction p with
  | matrix p => exact realize_matrixToReal p x
  | @block n b p ih =>
    obtain ⟨q, k⟩ := b
    cases q with
    | all =>
      simp only [prenexToReal, Prenex.Realize, PrenexQuantifier.Holds, Formula.realize_iAlls,
        Formula.realize_imp, Formula.realize_iInf, Formula.realize_relabel]
      constructor
      · intro h y
        have hy := h (fun i => (y i : ℝ)) (fun i => ⟨y i, rfl⟩)
        rw [append_cast] at hy
        exact (ih _).mp hy
      · intro h y hy
        obtain ⟨z, rfl⟩ := (integerTuple y).mp hy
        rw [append_cast]
        exact (ih _).mpr (h z)
    | ex =>
      simp only [prenexToReal, Prenex.Realize, PrenexQuantifier.Holds, Formula.realize_iExs,
        Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel]
      constructor
      · rintro ⟨y, hy, h⟩
        obtain ⟨z, rfl⟩ := (integerTuple y).mp hy
        rw [append_cast] at h
        exact ⟨z, (ih _).mp h⟩
      · rintro ⟨y, hy⟩
        refine ⟨fun i => (y i : ℝ), fun i => ⟨y i, rfl⟩, ?_⟩
        rw [append_cast]
        exact (ih _).mpr hy

public section

/--
**True theories and real translations of $\alpha$-PA and $K$-PA sentences.** Presburger arithmetic
with scalar multiplications: for every real `α`, an `α`-PA sentence has a finite alternating prefix
of blocks of integer variables and a Boolean matrix of affine inequalities whose coefficients and
constant terms lie in `ℤ[α] = Algebra.adjoin ℤ {α}`. `AlphaSentence` and `SubfieldSentence` reuse
this syntax; the latter replaces the coefficient ring by any `K : Subfield ℝ`.
`fourBlockSentence C k p` specifies the shape `∃ᵏ∀ᵏ∃ᵏ∀ᵏ`. The theories contain precisely the true
sentences, so their decision problems ask whether an input sentence belongs to these sets. For
`α`-PA, the real translation uses addition and iterates of scalar multiplication, with every
quantified block guarded by the integer predicate.

The rational case is ordinary Presburger arithmetic after clearing positive denominators;
its decidability is background to this definition, not a requested decision algorithm here.
Likewise, the algebraic input encoding is background: a primitive irreducible integer polynomial
of degree `d` and a rational isolating interval specify `α`; quadratic means `d = 2`.
The binary integers in `c₀ + c₁α + ⋯ + c₍d₋₁₎α^(d-1)` represent all coefficients directly
when `α` is an algebraic integer. For general algebraic `α`, inequalities acquire this form
after multiplication by a positive integer. These encoding conditions do not restrict the
definition to algebraic scalars.

Source: P. Hieronymi, D. Nguyen and I. Pak, *Presburger Arithmetic with algebraic scalar
multiplications*, Logical Methods in Computer Science 17(3), article 4 (2021), §§1.1 and 7,
definitions (1.1) and (7.1), https://doi.org/10.46298/lmcs-17(3:4)2021;
https://arxiv.org/abs/1805.03624v7.
-/
noncomputable def presburgerArithmeticWithScalarMultiplications : ScalarPresburgerPresentation where
  alphaTheory_spec _ _ := Iff.rfl
  subfieldTheory_spec _ _ := Iff.rfl
  fourBlocks_spec _ _ _ _ := Iff.rfl
  affineToReal := translateAtom
  affineToReal_spec := realize_translateAtom
  sentenceToReal_spec α s := by
    let _ := realStructure α
    unfold Language.Sentence.Realize
    rw [sentenceToReal, Formula.realize_relabel]
    refine Iff.trans ?_ (realize_prenexToReal s.formula Fin.elim0)
    exact iff_of_eq (congrArg (Formula.Realize _) (Subsingleton.elim _ _))

end

end MathlibExt.Logic.ScalarPresburgerArithmeticWanted
