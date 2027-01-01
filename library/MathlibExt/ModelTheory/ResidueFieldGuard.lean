/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.TypedBackgroundTheory
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import MathlibExt.RingTheory.DiscreteValuationRing.IntegralClosureComplete
public import MathlibExt.RingTheory.DiscreteValuationRing.TotallyRamified
import Mathlib.Tactic.Tauto

/-!
# A residue-field guard in the language of valued fields with a cross-section

An existential witness outside the prime field switches off the matrix of a prenex sentence.
The transformation acts on syntax, independently of the field in which it will be interpreted.
-/

public section

namespace ValuedFieldGuard

open TypedFirstOrder

/-- **Valued-field sorts.** The three domains are $K$, $k_K$, and $\mathbb Z\cup\{\infty\}$. -/
inductive VFSort
  /-- **Valued field.** Elements of $K$. -/
  | field
  /-- **Residue field.** Elements of $k_K$. -/
  | residue
  /-- **Value sort.** Elements of $\mathbb Z\cup\{\infty\}$. -/
  | value

open VFSort

/-- **Function symbols.** The two rings have $0,1,+,-,\cdot$; the value sort has
$0,+,\infty$. The mixed operations are $v:K\to\Gamma$, $s:\Gamma\to K$ and
$\operatorname{res}:K\to k_K$, where $\Gamma=\mathbb Z\cup\{\infty\}$. -/
inductive FunctionSymbol : List VFSort → VFSort → Type
  /-- **Field zero.** $0_K$. -/
  | fieldZero : FunctionSymbol [] field
  /-- **Field unit.** $1_K$. -/
  | fieldOne : FunctionSymbol [] field
  /-- **Field addition.** $(x,y)\mapsto x+y$. -/
  | fieldAdd : FunctionSymbol [field, field] field
  /-- **Field negation.** $x\mapsto -x$. -/
  | fieldNeg : FunctionSymbol [field] field
  /-- **Field multiplication.** $(x,y)\mapsto xy$. -/
  | fieldMul : FunctionSymbol [field, field] field
  /-- **Residue zero.** $0_{k_K}$. -/
  | residueZero : FunctionSymbol [] residue
  /-- **Residue unit.** $1_{k_K}$. -/
  | residueOne : FunctionSymbol [] residue
  /-- **Residue addition.** $(u,v)\mapsto u+v$. -/
  | residueAdd : FunctionSymbol [residue, residue] residue
  /-- **Residue negation.** $u\mapsto -u$. -/
  | residueNeg : FunctionSymbol [residue] residue
  /-- **Residue multiplication.** $(u,v)\mapsto uv$. -/
  | residueMul : FunctionSymbol [residue, residue] residue
  /-- **Group identity.** $0\in\mathbb Z$. -/
  | valueZero : FunctionSymbol [] value
  /-- **Infinite value.** $\infty=v(0)$. -/
  | infinity : FunctionSymbol [] value
  /-- **Extended addition.** $(m,n)\mapsto m+n$. -/
  | valueAdd : FunctionSymbol [value, value] value
  /-- **Valuation.** $x\mapsto v_K(x)$. -/
  | val : FunctionSymbol [field] value
  /-- **Cross-section.** $n\mapsto s_K(n)$. -/
  | sectionMap : FunctionSymbol [value] field
  /-- **Residue map.** $x\mapsto \operatorname{res}_K(x)$. -/
  | reduction : FunctionSymbol [field] residue

/-- **Value comparison.** The only nonlogical relation is $<\,\subseteq\Gamma\times\Gamma$. -/
inductive RelationSymbol : List VFSort → Type
  /-- **Strict order.** $(m,n)\mapsto(m<n)$. -/
  | lt : RelationSymbol [value, value]

/-- **Three-sorted language.** Equality is available on every sort; the signature consists of
$0,1,+,-,\cdot$ on the rings, $0,+,<,\infty$ on the value sort and the three mixed maps. -/
@[expose] def language : Signature VFSort := ⟨FunctionSymbol, RelationSymbol⟩

local notation "Var" => @BoundVariable VFSort

/-- **Quantifier-free matrices.** Falsity, equality and relation atoms are quantifier-free;
$A\to B$ is quantifier-free exactly when both operands are, and $\forall x\,A$ is not. -/
@[expose] def QuantifierFree {V : VFSort → Type} {D : List VFSort} : Formula language V D → Prop
  | .falsum | .equal .. | .atom .. => True
  | .implies a b => QuantifierFree a ∧ QuantifierFree b
  | .all .. => False

/-- **Existential-universal sentence.** A pair of finite lists of sorts binds the variables of
$\exists\bar x\,\forall\bar u\,A(\bar x,\bar u)$, with quantifier-free matrix $A$. -/
structure Sentence where
  /-- **Existential block.** The sorts of $\bar x$. -/
  witnesses : List VFSort
  /-- **Universal block.** The sorts of $\bar u$. -/
  challenges : List VFSort
  /-- **Matrix.** In $A(\bar x,\bar u)$ the first block occupies the free-variable slots. -/
  matrix : Formula language (BoundVariable witnesses) challenges
  /-- **Prenex condition.** The matrix $A$ contains no quantifier. -/
  quantifierFree : QuantifierFree matrix

/-- **Satisfaction.** For $\varphi=\exists\bar{x}\,\forall\bar{u}\,A$, the defining equivalence is
$M \models \varphi \iff \exists \bar{x}\,\forall \bar{u}\,M \models A[\bar{x},\bar{u}]$,
where each tuple ranges over the carriers of its specified sorts. -/
@[expose] def Sentence.Holds (φ : Sentence) (M : Interpretation language) : Prop :=
  ∃ x : ∀ s, Var φ.witnesses s → M.Carrier s,
    ∀ u : ∀ {s}, Var φ.challenges s → M.Carrier s, φ.matrix.Realize M x u

private def shiftTerm {E D : List VFSort} {s : VFSort} : Term language (Var E) D s →
    Term language (Var (residue :: E)) D s
  | .free i => .free (.succ i)
  | .bound i => .bound i
  | .app f ts => .app f (fun j ↦ shiftTerm (ts j))

private def shift {E D : List VFSort} : Formula language (Var E) D →
    Formula language (Var (residue :: E)) D
  | .falsum => .falsum
  | .equal t u => .equal (shiftTerm t) (shiftTerm u)
  | .atom r ts => .atom r (fun j ↦ shiftTerm (ts j))
  | .implies a b => .implies (shift a) (shift b)
  | .all s a => .all s (shift a)

private theorem shift_qf {E D : List VFSort} {a : Formula language (Var E) D} :
    QuantifierFree (shift a) ↔ QuantifierFree a := by
  induction a with
  | implies a b ha hb => exact and_congr ha hb
  | falsum | equal | atom | all => rfl

private def numeral {V : VFSort → Type} {D : List VFSort} : ℕ → Term language V D residue
  | 0 => .app .residueZero (fun k ↦ k.elim0)
  | n + 1 => .app .residueAdd (fun i ↦ Fin.cases (numeral n)
      (fun j ↦ Fin.cases (.app .residueOne (fun k ↦ k.elim0)) (fun k ↦ k.elim0) j) i)

private def listed {V : VFSort → Type} {D : List VFSort} (y : Term language V D residue) :
    ℕ → Formula language V D
  | 0 => .falsum
  | n + 1 => .implies (.implies (.equal y (numeral n)) .falsum) (listed y n)

private theorem listed_qf {V : VFSort → Type} {D : List VFSort} (y : Term language V D residue)
    (n : ℕ) : QuantifierFree (listed y n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨⟨trivial, trivial⟩, ih⟩

/-- **Residue-field guard.** The sentence $G_p=\forall y\,\bigvee_{i<p} y=\underline i$
uses residue-sort numerals $\underline 0=0$ and $\underline{i+1}=\underline i+1$. -/
def residueGuard (p : ℕ) : Sentence :=
  ⟨[], [residue], listed (.bound .zero) p, listed_qf _ _⟩

/-- **Effective guarded implication.** Given $\exists\bar x\,\forall\bar u\,A$, return
$\exists y\,\bar x\,\forall\bar u\,((\bigvee_{i<p}y=\underline i)\to A)$.
The new witness is in the residue sort; old existential indices shift by one. -/
def guardImpl (p : ℕ) (φ : Sentence) : Sentence :=
  ⟨residue :: φ.witnesses, φ.challenges, .implies (listed (.free .zero) p) (shift φ.matrix),
    ⟨listed_qf _ _, shift_qf.2 φ.quantifierFree⟩⟩

private def digit (M : Interpretation language) : ℕ → M.Carrier residue
  | 0 => M.function .residueZero (fun k ↦ k.elim0)
  | n + 1 => M.function .residueAdd (fun i ↦ Fin.cases (digit M n)
      (fun j ↦ Fin.cases (M.function .residueOne (fun k ↦ k.elim0)) (fun k ↦ k.elim0) j) i)

private theorem eval_numeral {V : VFSort → Type} {D : List VFSort} (M : Interpretation language)
    (x : ∀ s, V s → M.Carrier s) (u : ∀ {s}, Var D s → M.Carrier s) (n : ℕ) :
    (numeral n).eval M x u = digit M n := by
  induction n with
  | zero => exact congrArg (M.function .residueZero) (funext fun i ↦ i.elim0)
  | succ n ih =>
    apply congrArg (M.function .residueAdd)
    funext i
    refine Fin.cases ih (fun j ↦ Fin.cases ?_ (fun k ↦ k.elim0) j) i
    exact congrArg (M.function .residueOne) (funext fun k ↦ k.elim0)

private theorem realize_listed {V : VFSort → Type} {D : List VFSort} {M : Interpretation language}
    {x : ∀ s, V s → M.Carrier s} {u : ∀ {s}, Var D s → M.Carrier s}
    {y : Term language V D residue} {p : ℕ} :
    (listed y p).Realize M x u ↔ ∃ i < p, y.eval M x u = digit M i := by
  induction p with
  | zero =>
    change False ↔ _
    simp
  | succ n ih =>
    change ((y.eval M x u = (numeral n).eval M x u → False) → (listed y n).Realize M x u) ↔ _
    rw [eval_numeral, ih]
    simp only [Nat.lt_succ_iff_lt_or_eq]
    grind

private theorem eval_shift {E D : List VFSort} (M : Interpretation language)
    (x : ∀ s, Var (residue :: E) s → M.Carrier s) (u : ∀ {s}, Var D s → M.Carrier s)
    {s : VFSort} (t : Term language (Var E) D s) :
    (shiftTerm t).eval M x u = t.eval M (fun s i ↦ x s (.succ i)) u := by
  induction t with
  | free | bound => rfl
  | app f ts ih => exact congrArg (M.function f) (funext ih)

private theorem realize_shift {E D : List VFSort} {M : Interpretation language}
    {x : ∀ s, Var (residue :: E) s → M.Carrier s} {u : ∀ {s}, Var D s → M.Carrier s}
    {a : Formula language (Var E) D} :
    (shift a).Realize M x u ↔ a.Realize M (fun s i ↦ x s (.succ i)) u := by
  induction a with
  | falsum => rfl
  | equal t v =>
    change (shiftTerm t).eval M x u = (shiftTerm v).eval M x u ↔ _
    rw [eval_shift, eval_shift]
    rfl
  | atom r ts =>
    apply Iff.of_eq
    exact congrArg (M.RelMap r) (funext fun i ↦ eval_shift M x u (ts i))
  | implies a b ha hb => exact imp_congr ha hb
  | all s a ih => exact forall_congr' fun y ↦ ih (u := M.extendBound y u)

private theorem holds_guard {p : ℕ} {M : Interpretation language} :
    (residueGuard p).Holds M ↔ ∀ y : M.Carrier residue, ∃ i < p, y = digit M i := by
  constructor
  · rintro ⟨x, hx⟩ y
    let u : ∀ {s}, Var [residue] s → M.Carrier s :=
      M.extendBound (Δ := []) y (fun i ↦ nomatch i)
    exact (realize_listed (M := M) (x := x) (u := u) (y := .bound .zero) (p := p)).mp (hx u)
  · intro h
    refine ⟨(fun _ i ↦ nomatch i), fun u ↦ ?_⟩
    exact realize_listed.mpr (h (u .zero))

/-- **Semantics of guarded implication.** For every three-sorted structure $M$ and
existential-universal sentence $\varphi$, the transformed sentence holds in $M$ exactly when
$M\models G_p$ implies $M\models\varphi$. -/
theorem holds_guardImpl {p : ℕ} {φ : Sentence} {M : Interpretation language} :
    (guardImpl p φ).Holds M ↔ ((residueGuard p).Holds M → φ.Holds M) := by
  rw [holds_guard]
  constructor
  · rintro ⟨x, hx⟩ hg
    refine ⟨fun s i ↦ x s (.succ i), fun u ↦
      (realize_shift (M := M) (x := x) (u := u) (a := φ.matrix)).mp (hx u ?_)⟩
    exact realize_listed.mpr (hg (x residue .zero))
  · intro h
    classical
    by_cases hg : ∀ y : M.Carrier residue, ∃ i < p, y = digit M i
    · obtain ⟨x, hx⟩ := h hg
      let y := (M.nonempty_carrier residue).some
      let z (s : VFSort) (i : Var (residue :: φ.witnesses) s) :=
        M.extendBound y (fun {t} ↦ x t) i
      exact ⟨z, fun u _ ↦ realize_shift.mpr (hx u)⟩
    · obtain ⟨y, hy⟩ := Classical.not_forall.mp hg
      let z (s : VFSort) (i : Var (residue :: φ.witnesses) s) :=
        M.extendBound y (fun {t} _ ↦ (M.nonempty_carrier t).some) i
      refine ⟨z, fun u hu ↦ (hy ?_).elim⟩
      exact (realize_listed (M := M) (x := z) (u := u) (y := .free .zero) (p := p)).mp hu

noncomputable section

open IsLocalRing IsDedekindDomain
open scoped WithZero

variable (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K]

private local instance intAlgebra : Algebra ℤ_[p] K :=
  ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

private local instance intTower : IsScalarTower ℤ_[p] ℚ_[p] K :=
  IsScalarTower.of_algebraMap_eq' rfl

private abbrev O := integralClosure ℤ_[p] K

variable [FiniteDimensional ℚ_[p] K]

private local instance intDVR : IsDiscreteValuationRing (O p K) :=
  IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete ℤ_[p] ℚ_[p] K _

private local instance intFraction : IsFractionRing (O p K) K :=
  integralClosure.isFractionRing_of_finite_extension (A := ℤ_[p]) ℚ_[p] K

private local instance intFinite : Module.Finite ℤ_[p] (O p K) :=
  IsIntegralClosure.finite ℤ_[p] ℚ_[p] K _

private local instance intFaithful : FaithfulSMul ℤ_[p] (O p K) :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr <| fun _ _ hab ↦
    (IsFractionRing.injective ℤ_[p] ℚ_[p]) <| (algebraMap ℚ_[p] K).injective <|
      congrArg Subtype.val hab

private local instance intLocal : IsLocalHom (algebraMap ℤ_[p] (O p K)) :=
  Algebra.IsIntegral.isLocalHom _ _

private def place (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    HeightOneSpectrum R :=
  ⟨maximalIdeal R, inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField
    (maximalIdeal.isMaximal R) (IsDiscreteValuationRing.not_isField R)⟩

/-- **Normalized additive valuation.** For a finite extension $K/\mathbb Q_p$ let $w$ be the
multiplicative valuation of the maximal ideal of its integer ring. Set $v_K(0)=\infty$ and
$v_K(x)=-\log w(x)$ for $x\ne0$, so a uniformizer has value one. -/
def normalizedValuation (x : K) : WithTop ℤ := by
  classical
  exact if x = 0 then ⊤ else ((-WithZero.log ((place (O p K)).valuation K x) : ℤ) : WithTop ℤ)

/-- **Chosen cross-section.** A choice of $\pi\in K$ with $v_K(\pi)=1$ specifies precisely
one section $s(n)=\pi^n$ on $\mathbb Z$: conversely a section is determined by $s(1)$. -/
abbrev Uniformizer := {π : K // normalizedValuation p K π = 1}

/-- **Existence of a section.** There exists $\pi\in K$ with $v_K(\pi)=1$. -/
theorem exists_uniformizer : Nonempty (Uniformizer p K) := by
  obtain ⟨π, hπ⟩ := (place (O p K)).valuation_exists_uniformizer K
  have hne : π ≠ 0 := fun h ↦ WithZero.exp_ne_zero (hπ.symm.trans (h ▸ map_zero _))
  exact ⟨π, by simp [normalizedValuation, hne, hπ]⟩

private abbrev carrier : VFSort → Type
  | .field => K
  | .residue => ResidueField (O p K)
  | .value => WithTop ℤ

/-- **The extended cross-section.** For a uniformizer $\pi$, put $s(n)=\pi^n$ for integers
$n$ and $s(\infty)=0$. -/
def sectionValue (π : Uniformizer p K) (γ : WithTop ℤ) : K :=
  γ.recTopCoe 0 (fun n ↦ π.val ^ n)

private theorem uniformizer_ne_zero (π : Uniformizer p K) : π.val ≠ 0 := by
  intro h
  have hv := π.property
  simp [normalizedValuation, h] at hv

/-- **Multiplicativity of the section.** For $m,n\in\mathbb Z$, one has
$s(m+n)=s(m)s(n)$, including when either exponent is negative. -/
theorem sectionValue_add (π : Uniformizer p K) (m n : ℤ) :
    sectionValue p K π (↑(m + n)) = sectionValue p K π m * sectionValue p K π n :=
  zpow_add₀ (uniformizer_ne_zero p K π) m n

/-- **The section splits the valuation.** For every $\gamma\in\mathbb Z\cup\{\infty\}$,
$v_K(s(\gamma))=\gamma$. -/
theorem normalizedValuation_sectionValue (π : Uniformizer p K) (γ : WithTop ℤ) :
    normalizedValuation p K (sectionValue p K π γ) = γ := by
  induction γ using WithTop.recTopCoe with
  | top => simp [sectionValue, normalizedValuation]
  | coe n =>
    have hne := uniformizer_ne_zero p K π
    have hv := π.property
    rw [normalizedValuation, ite_eq_right hne, WithTop.coe_eq_one] at hv
    rw [sectionValue, WithTop.recTopCoe_coe, normalizedValuation, ite_eq_right (zpow_ne_zero n hne),
      map_zpow₀, WithZero.log_zpow, ← smul_neg, hv, zsmul_eq_mul, mul_one, Int.cast_id]

private theorem integral_of_nonnegative (x : K) (h : 0 ≤ normalizedValuation p K x) :
    x ∈ integralClosure ℤ_[p] K := by
  by_cases hx : x = 0
  · exact hx ▸ (integralClosure ℤ_[p] K).zero_mem
  rw [normalizedValuation, ite_eq_right hx, WithTop.coe_nonneg, neg_nonneg] at h
  let w := place (O p K)
  have hval : w.valuation K x ≤ 1 := by
    simpa only [WithZero.exp_zero] using
      (WithZero.log_le_iff_le_exp ((w.valuation K).ne_zero_iff.mpr hx)).mp h
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := O p K) K x fun v ↦ by
    have hv : v = w := HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal v.isMaximal)
    exact hv ▸ hval
  exact ha ▸ a.property

private def reduce (x : K) : ResidueField (O p K) := by
  classical
  exact if h : 0 ≤ normalizedValuation p K x then
    IsLocalRing.residue (O p K) ⟨x, integral_of_nonnegative p K x h⟩ else 0

/-- **The structure of a finite extension.** Its carriers are $K$, $\mathcal O_K/\mathfrak m_K$
and $\mathbb Z\cup\{\infty\}$, with their ring and ordered additive operations. The mixed maps
are $v_K$, $s(n)=\pi^n$ with $s(\infty)=0$, and reduction $x\mapsto x\bmod\mathfrak m_K$
on $\mathcal O_K$, extended by zero outside the integer ring. -/
def model (π : Uniformizer p K) : Interpretation language where
  Carrier := carrier p K
  nonempty_carrier s := by cases s <;> dsimp [carrier] <;> infer_instance
  function := fun f a ↦ match f with
    | .fieldZero => (0 : K)
    | .fieldOne => (1 : K)
    | .fieldAdd => @Add.add K _ (a 0) (a 1)
    | .fieldNeg => @Neg.neg K _ (a 0)
    | .fieldMul => @Mul.mul K _ (a 0) (a 1)
    | .residueZero => (0 : ResidueField (O p K))
    | .residueOne => (1 : ResidueField (O p K))
    | .residueAdd => @Add.add (ResidueField (O p K)) _ (a 0) (a 1)
    | .residueNeg => @Neg.neg (ResidueField (O p K)) _ (a 0)
    | .residueMul => @Mul.mul (ResidueField (O p K)) _ (a 0) (a 1)
    | .valueZero => (0 : WithTop ℤ)
    | .infinity => (⊤ : WithTop ℤ)
    | .valueAdd => @Add.add (WithTop ℤ) _ (a 0) (a 1)
    | .val => normalizedValuation p K (a 0)
    | .sectionMap => sectionValue p K π (a 0)
    | .reduction => reduce p K (a 0)
  RelMap := fun r a ↦ match r with
    | .lt => @LT.lt (WithTop ℤ) _ (a 0) (a 1)

private abbrev e := (maximalIdeal (O p K)).ramificationIdx ℤ_[p]

private abbrev f := Module.finrank (ResidueField ℤ_[p]) (ResidueField (O p K))

private theorem fundamental : Module.finrank ℚ_[p] K = e p K * f p K :=
  IsDiscreteValuationRing.finrank_eq_ramificationIdx_mul_finrank_residueField

private theorem valuation_prime : normalizedValuation p K (p : K) = (e p K : WithTop ℤ) := by
  let v := place ℤ_[p]
  let w := place (O p K)
  have lies : w.asIdeal.LiesOver v.asIdeal :=
    inferInstanceAs ((maximalIdeal (O p K)).LiesOver (maximalIdeal ℤ_[p]))
  have base : v.intValuation (p : ℤ_[p]) = WithZero.exp (-1 : ℤ) :=
    v.intValuation_singleton PadicInt.irreducible_p.ne_zero PadicInt.maximalIdeal_eq_span_p
  have restrict := v.intValuation_liesOver w (p : ℤ_[p])
  rw [base, map_natCast] at restrict
  have valp : w.valuation K (p : K) = w.intValuation (p : O p K) := by
    simpa only [map_natCast] using w.valuation_of_algebraMap (K := K) (p : O p K)
  have hn : (p : K) ≠ 0 := by
    simpa only [map_natCast, map_zero] using (algebraMap ℚ_[p] K).injective.ne
      (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℚ_[p]) ≠ 0)
  rw [normalizedValuation, ite_eq_right hn, valp, ← restrict, WithZero.log_pow, WithZero.log_exp]
  simp [w, place, e]

private theorem digit_model (π : Uniformizer p K) (n : ℕ) :
    digit (model p K π) n = (n : ResidueField (O p K)) := by
  induction n with
  | zero => exact (@Nat.cast_zero (ResidueField (O p K)) _).symm
  | succ n ih =>
    exact (congrArg (fun z : ResidueField (O p K) ↦ z + 1) ih).trans (Nat.cast_succ n).symm

variable {p K} in
private theorem guard_iff_degree_one (π : Uniformizer p K) :
    (residueGuard p).Holds (model p K π) ↔ f p K = 1 := by
  let F := ResidueField (O p K)
  let F₀ := ResidueField ℤ_[p]
  let j : ZMod p →+* F := (algebraMap F₀ F).comp PadicInt.residueField.symm.toRingHom
  have pos : 0 < e p K * f p K := (fundamental p K) ▸ Module.finrank_pos (R := ℚ_[p]) (M := K)
  let dimF : FiniteDimensional F₀ F := Module.finite_of_finrank_pos (Nat.pos_of_mul_pos_left pos)
  let finiteBase : Finite F₀ := Finite.of_equiv (ZMod p) PadicInt.residueField.symm.toEquiv
  let finiteF : Finite F := Finite.of_equiv _ (Module.finBasis F₀ F).equivFun.symm.toEquiv
  have card : Nat.card F = p ^ f p K := by
    rw [Module.natCard_eq_pow_finrank (K := F₀), Nat.card_congr PadicInt.residueField.toEquiv,
      Nat.card_zmod]
  rw [holds_guard]
  simp only [digit_model]
  change (∀ y : F, ∃ i < p, y = i) ↔ _
  have allDigits : (∀ y : F, ∃ i < p, y = i) ↔ Function.Bijective j := by
    refine ⟨fun h ↦ ⟨j.injective, fun y ↦ ?_⟩, fun h y ↦ ?_⟩
    · obtain ⟨i, _, hi⟩ := h y
      exact ⟨i, (map_natCast j i).trans hi.symm⟩
    · obtain ⟨a, rfl⟩ := h.2 y
      exact ⟨a.val, a.val_lt, by rw [← map_natCast j, ZMod.natCast_zmod_val]⟩
  rw [allDigits, Nat.bijective_iff_injective_and_card, and_iff_right j.injective, Nat.card_zmod,
    card]
  exact ⟨fun h ↦ Nat.pow_right_injective hp.out.one_lt (h.symm.trans (pow_one p).symm),
    fun h ↦ by rw [h, pow_one]⟩

variable {p K} in
/-- **The guard detects total ramification.** For every prime $p$, finite extension
$K/\mathbb Q_p$ and chosen cross-section, $K\models G_p$ if and only if $v_K(p)=[K:\mathbb Q_p]$.
The residue field has $p^f$ elements, and $[K:\mathbb Q_p]=ef$ with $e=v_K(p)>0$. -/
theorem holds_residueGuard_iff (π : Uniformizer p K) :
    (residueGuard p).Holds (model p K π) ↔
      normalizedValuation p K (p : K) = (Module.finrank ℚ_[p] K : WithTop ℤ) := by
  rw [guard_iff_degree_one, valuation_prime]
  have pos : 0 < e p K * f p K := (fundamental p K) ▸ Module.finrank_pos (R := ℚ_[p]) (M := K)
  have he : 0 < e p K := Nat.pos_of_mul_pos_right pos
  norm_cast
  rw [fundamental]
  exact ⟨fun h ↦ by rw [h, mul_one], fun h ↦
    Nat.eq_of_mul_eq_mul_left he (h.symm.trans (mul_one _).symm)⟩

/-- **Normalization on the ground field.** For the trivial extension $v_{\mathbb Q_p}(p)=1$. -/
theorem normalizedValuation_self : normalizedValuation p ℚ_[p] (p : ℚ_[p]) = 1 := by
  have h := fundamental p ℚ_[p]
  rw [Module.finrank_self] at h
  have he : e p ℚ_[p] = 1 := Nat.eq_one_of_dvd_one ⟨_, h⟩
  rw [valuation_prime, he, Nat.cast_one]

/-- **Embedded finite extensions.** In a fixed algebraic closure of $\mathbb Q_p$, take the
intermediate fields $E$ with $[E:\mathbb Q_p]<\infty$. -/
abbrev EmbeddedExtension :=
  {E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) // FiniteDimensional ℚ_[p] E}

/-- **Coverage of the embedded extensions.** Every finite $K/\mathbb Q_p$ is
$\mathbb Q_p$-isomorphic to some $E\subseteq\overline{\mathbb Q}_p$. -/
theorem exists_embeddedExtension : ∃ E : EmbeddedExtension p, Nonempty (K ≃ₐ[ℚ_[p]] E.val) := by
  let ι : K →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] := IsAlgClosed.lift
  exact ⟨⟨ι.fieldRange, ι.equivFieldRange.toLinearEquiv.finiteDimensional⟩, ⟨ι.equivFieldRange⟩⟩

/-- **Isomorphism of extensions.** Set $E\sim F$ when there is a $\mathbb Q_p$-algebra
isomorphism $E\cong F$. Neither an embedding nor a uniformizer must be preserved. -/
instance extensionIsomorphism : Setoid (EmbeddedExtension p) where
  r E F := Nonempty (E.val ≃ₐ[ℚ_[p]] F.val)
  iseqv := ⟨fun E ↦ ⟨AlgEquiv.refl (R := ℚ_[p]) (A₁ := E.val)⟩,
    fun ⟨h⟩ ↦ ⟨h.symm⟩, fun ⟨h⟩ ⟨g⟩ ↦ ⟨h.trans g⟩⟩

/-- **Extension classes.** The index set for cofinite truth is the quotient
$\{E\subseteq\overline{\mathbb Q}_p:[E:\mathbb Q_p]<\infty\}/{\cong_{\mathbb Q_p}}$. -/
abbrev ExtensionClass := Quotient (extensionIsomorphism p)

/-- **A representative of each class.** For a class $c$, choose $E$ together with $[E]=c$.
In particular one may use the quotient's chosen representative. -/
abbrev Representatives := (c : ExtensionClass p) → {E : EmbeddedExtension p // ⟦E⟧ = c}

/-- **Representative field.** For a selection $r$, the field at $c$ is the underlying field
of $r(c)$, with its given inclusion of $\mathbb Q_p$. -/
abbrev Representatives.fieldAt {p : ℕ} [Fact p.Prime] (r : Representatives p)
    (c : ExtensionClass p) := (r c).val.val

/-- **Finite degree of the representative.** Each chosen field $r(c)$ has finite dimension
over $\mathbb Q_p$ by the definition of the index set. -/
instance Representatives.finiteAt {p : ℕ} [Fact p.Prime] (r : Representatives p)
    (c : ExtensionClass p) : FiniteDimensional ℚ_[p] (r.fieldAt c) := (r c).val.property

/-- **Total ramification of a representative.** For the field $E=r(c)$ the defining condition
is $v_E(p)=[E:\mathbb Q_p]$. -/
def Representatives.TotallyRamified {p : ℕ} [Fact p.Prime] (r : Representatives p)
    (c : ExtensionClass p) : Prop := normalizedValuation p (r.fieldAt c) (p : r.fieldAt c) =
      (Module.finrank ℚ_[p] (r.fieldAt c) : WithTop ℤ)

open Filter

variable {p} in
/-- **Cofinite truth on totally ramified extensions.** Choose one field and cross-section per
$\mathbb Q_p$-isomorphism class of finite extensions. For any existential-universal $\varphi$,
$G_p\to\varphi$ in its effective prenex form holds outside finitely many classes if and only if
$\varphi$ holds outside finitely many totally ramified classes. Both sides use the same choices.

Source: [K. Kartas, *An undecidability result for the asymptotic theory of p-adic fields*
(§4.3, proof of Theorem A, p. 12)][kartas2023asymptotic] (not read; unverified). -/
theorem eventually_guardImpl_iff {r : Representatives p}
    {π : (c : ExtensionClass p) → Uniformizer p (r.fieldAt c)} {φ : Sentence} :
    (∀ᶠ c in cofinite, (guardImpl p φ).Holds (model p (r.fieldAt c) (π c))) ↔
      ∀ᶠ t : {c // r.TotallyRamified c} in cofinite,
        φ.Holds (model p (r.fieldAt t.val) (π t.val)) := by
  simp only [eventually_cofinite, holds_guardImpl, holds_residueGuard_iff]
  let bad := {t : {c // r.TotallyRamified c} | ¬φ.Holds (model p (r.fieldAt t.val) (π t.val))}
  have failures : {c | ¬(r.TotallyRamified c → φ.Holds (model p (r.fieldAt c) (π c)))} =
      Subtype.val '' bad := by
    ext c
    simp only [not_imp, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨hc, hn⟩ ↦ ⟨hc, hn⟩, fun ⟨hc, hn⟩ ↦ ⟨hc, hn⟩⟩
  change {c | ¬(r.TotallyRamified c → φ.Holds (model p (r.fieldAt c) (π c)))}.Finite ↔ bad.Finite
  rw [failures, Set.finite_image_iff Subtype.val_injective.injOn]

end

end ValuedFieldGuard
