/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.ParikhBounding
import Mathlib.Tactic.FinCases

/-!
# Bounded induction in ordered arithmetic

We use the least-number presentation of bounded induction over the nonnegative part of a
discretely ordered ring. Keeping the symbols as parameters lets the proof use an existing
encoding of the arithmetic signature without introducing a second inductive type for it.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder

/-- **The arithmetic operations.** A choice of $0,S,+,\cdot$ in a language $L$, of arities
$0,1,2,2$ respectively. The order symbol is supplied separately. -/
structure ArithmeticOperations (L : Language) where
  /-- **Zero.** The constant symbol $0$. -/
  zero : L.Constants
  /-- **Successor.** The unary symbol $S$. -/
  succ : L.Functions 1
  /-- **Addition.** The binary symbol $+$. -/
  add : L.Functions 2
  /-- **Multiplication.** The binary symbol $\cdot$. -/
  mul : L.Functions 2

namespace ArithmeticOperations

variable {L : Language} [L.IsOrdered] (A : ArithmeticOperations L)

/-- **Exhaustion of the function signature.** Each function symbol, together with its arity, is
one of $(0,0),(1,S),(2,+),(2,\cdot)$. -/
def Exhaustive : Prop :=
  ∀ (f : Σ n, L.Functions n), f = ⟨0, A.zero⟩ ∨ f = ⟨1, A.succ⟩ ∨ f = ⟨2, A.add⟩ ∨ f = ⟨2, A.mul⟩

local notation "Zₜ" => Constants.term (L := L) A.zero
local notation "Sₜ" => Functions.apply₁ (L := L) A.succ
local notation "Aₜ" => Functions.apply₂ (L := L) A.add
local notation "Mₜ" => Functions.apply₂ (L := L) A.mul

/-- **Ordered arithmetic without induction.** The base theory is that of nonnegative discretely
ordered commutative semirings, with $1=S0$ and $Sx=x+1$. Besides the commutative semiring laws
and linear order, $0\ne1$, $0\le x$, $x<y\leftrightarrow Sx\le y$,
$x\le y\leftrightarrow z+x\le z+y$, and $x\le y\Rightarrow zx\le zy$. An ordered pair
$x\le y$ has a difference: $\exists d\le y\,(x+d=y)$. -/
def orderedArithmeticBase : L.Theory :=
  L.linearOrderTheory ∪ {
    ∼(Zₜ =' Sₜ Zₜ),
    BoundedFormula.alls (n := 1) (Aₜ (&0) Zₜ =' &0),
    BoundedFormula.alls (n := 2) (Aₜ (&0) (&1) =' Aₜ (&1) (&0)),
    BoundedFormula.alls (n := 3) (Aₜ (Aₜ (&0) (&1)) (&2) =' Aₜ (&0) (Aₜ (&1) (&2))),
    BoundedFormula.alls (n := 1) (Mₜ (&0) Zₜ =' Zₜ),
    BoundedFormula.alls (n := 1) (Mₜ (&0) (Sₜ Zₜ) =' &0),
    BoundedFormula.alls (n := 2) (Mₜ (&0) (&1) =' Mₜ (&1) (&0)),
    BoundedFormula.alls (n := 3) (Mₜ (Mₜ (&0) (&1)) (&2) =' Mₜ (&0) (Mₜ (&1) (&2))),
    BoundedFormula.alls (n := 3) (Mₜ (&0) (Aₜ (&1) (&2)) =' Aₜ (Mₜ (&0) (&1)) (Mₜ (&0) (&2))),
    BoundedFormula.alls (n := 1) (Sₜ (&0) =' Aₜ (&0) (Sₜ Zₜ)),
    BoundedFormula.alls (n := 1) (Term.le Zₜ (&0)),
    BoundedFormula.alls (n := 2) ((&0).lt (&1) ⇔ (Sₜ (&0)).le (&1)),
    BoundedFormula.alls (n := 3) ((&0).le (&1) ⇔ (Aₜ (&2) (&0)).le (Aₜ (&2) (&1))),
    BoundedFormula.alls (n := 3) ((&0).le (&1) ⟹ (Mₜ (&2) (&0)).le (Mₜ (&2) (&1))),
    BoundedFormula.alls (n := 2) ((&0).le (&1) ⟹ ((&2).le (&1) ⊓ Aₜ (&0) (&2) =' &1).ex) }

local notation "atVar" => fun {k n : ℕ} (φ : L.BoundedFormula (Fin k) 1) (j : Fin n) ↦
  (BoundedFormula.relabel (Sum.map id (fun _ ↦ j)) (BoundedFormula.toFormula φ) :
    L.BoundedFormula (Fin k) n)

/-- **Least-number axiom with parameters.** For $\theta(\bar u,x)$, this is the universal closure
of $\theta(\bar u,c)\to\exists b\le c\,(\theta(\bar u,b)\land
\forall d\le b\,(\theta(\bar u,d)\to d=b))$. -/
def leastNumberAxiom {k : ℕ} (φ : L.BoundedFormula (Fin k) 1) : L.Sentence :=
  let body : L.Formula (Fin k) :=
    (atVar φ (0 : Fin 1) ⟹ ((&1).le (&0) ⊓ atVar φ (1 : Fin 2) ⊓
      (((&2).le (&1) ⟹ (atVar φ (2 : Fin 3) ⟹ &2 =' &1)).all)).ex).all
  (BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) body).alls

/-- **Bounded arithmetic with ordinary bounded induction.** The theory $I\Delta_0$ consists
of ordered arithmetic without induction and the least-number scheme for term-bounded formulas
with parameters. For every such $\theta(\bar u,x)$, it includes the closure over $\bar u,c$ of
$\theta(\bar u,c)\to\exists b\le c\,(\theta(\bar u,b)\land
\forall d\le b\,(\theta(\bar u,d)\to d=b))$. -/
def iDeltaZero : L.Theory :=
  A.orderedArithmeticBase ∪ {σ | ∃ (k : ℕ) (φ : L.BoundedFormula (Fin k) 1),
    φ.IsTermBounded ∧ leastNumberAxiom φ = σ}

private theorem universal_bounded {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : φ.IsUniversal) : φ.IsUniversallyTermBounded := by
  induction h with
  | of_isQF hq => exact .matrix (.of_isQF hq)
  | all _ ih => exact .all ih

private theorem base_bounded : ∀ σ ∈ A.orderedArithmeticBase, σ.IsUniversallyTermBounded := by
  rintro σ (ho | hs)
  · have hU : Theory.IsUniversal L.linearOrderTheory := inferInstance
    exact universal_bounded (hU.isUniversal_of_mem ho)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    all_goals
      repeat' apply BoundedFormula.IsUniversallyTermBounded.all
      apply BoundedFormula.IsUniversallyTermBounded.matrix
      try
        apply BoundedFormula.IsTermBounded.of_isQF
        repeat' first
          | apply BoundedFormula.IsQF.imp
          | exact BoundedFormula.IsQF.falsum
          | exact .of_isAtomic (.equal _ _)
          | exact .of_isAtomic (.rel _ _)
        done
    exact .imp (.of_isQF (.of_isAtomic (.rel _ _)))
      (.exLE ((&1) : L.Term (Empty ⊕ Fin 2)) (.of_isQF (.of_isAtomic (.equal _ _))))

variable {M : Type*} [L.Structure M]

omit [L.IsOrdered] in
private theorem realize_atVar {k n : ℕ} {φ : L.BoundedFormula (Fin k) 1} {j : Fin n}
    {v : Fin k → M} {xs : Fin n → M} :
    (atVar φ j).Realize v xs ↔ φ.Realize v (fun _ ↦ xs j) := by
  rw [BoundedFormula.realize_relabel, Formula.boundedFormula_realize_eq_realize,
    BoundedFormula.realize_toFormula]
  rfl

private theorem realize_least [LE M] [L.OrderedStructure M] {k : ℕ}
    {φ : L.BoundedFormula (Fin k) 1} : M ⊨ leastNumberAxiom φ ↔
      ∀ (v : Fin k → M) (c : M), (φ.Realize v fun _ ↦ c) →
        ∃ b ≤ c, (φ.Realize v fun _ ↦ b) ∧ ∀ d ≤ b, (φ.Realize v fun _ ↦ d) → d = b := by
  delta leastNumberAxiom
  simp only [Sentence.Realize, BoundedFormula.realize_alls,
    Formula.realize_relabel_sumInr]
  simp only [Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_atVar,
    BoundedFormula.realize_bdEqual, Term.realize_le, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, and_assoc]
  rfl

private theorem cut_model [hM : M ⊨ A.iDeltaZero] (S : L.Substructure M)
    (hS : @IsLowerSet M (L.leOfStructure M) (S : Set M)) : S ⊨ A.iDeltaZero := by
  let instLE := L.leOfStructure M
  constructor
  rintro σ (hb | ⟨k, φ, hφ, rfl⟩)
  · have hσ := A.base_bounded σ hb
    apply hσ.realize_initialSegment S hS default default
    have hmσ : BoundedFormula.Realize σ (default : Empty → M) default :=
      A.iDeltaZero.realize_sentence_of_mem (Or.inl hb)
    convert hmσ using 1
  · apply (realize_least (φ := φ)).mpr
    intro v c hc
    have habs (b : S) : (φ.Realize (Subtype.val ∘ v) fun _ ↦ (b : M)) ↔
        φ.Realize v (fun _ ↦ b) := hφ.realize_initialSegment hS (v := v) (xs := fun _ ↦ b)
    have hmφ : M ⊨ leastNumberAxiom φ := A.iDeltaZero.realize_sentence_of_mem
      (Or.inr ⟨k, φ, hφ, rfl⟩)
    obtain ⟨b, hbc, hb, hmin⟩ := (realize_least (φ := φ)).mp hmφ _ c ((habs c).mpr hc)
    let b' : S := ⟨b, hS hbc c.property⟩
    exact ⟨b', hbc, (habs b').mp hb, fun d hdb hd ↦
      Subtype.ext (hmin d hdb ((habs d).mpr hd))⟩

private abbrev addM (x y : M) := Structure.funMap A.add ![x, y]
private abbrev mulM (x y : M) := Structure.funMap A.mul ![x, y]
private abbrev succM (x : M) := Structure.funMap A.succ ![x]

private structure BoundLaws (A : ArithmeticOperations L) (M : Type*) [L.Structure M] [LE M] :
    Prop where
  zeroLeast (a : M) : (A.zero : M) ≤ a
  addZero (a : M) : A.addM a A.zero = a
  addComm (a b : M) : A.addM a b = A.addM b a
  mulComm (a b : M) : A.mulM a b = A.mulM b a
  succEq (a : M) : A.succM a = A.addM a (A.succM A.zero)
  addMono (a b c : M) : a ≤ b → A.addM c a ≤ A.addM c b
  mulMono (a b c : M) : a ≤ b → A.mulM c a ≤ A.mulM c b

private theorem boundLaws [LE M] [L.OrderedStructure M] (h : M ⊨ A.orderedArithmeticBase) :
    BoundLaws A M := by
  delta orderedArithmeticBase at h
  simp only [Theory.model_union_iff, Theory.model_insert_iff,
    Theory.model_singleton_iff] at h
  obtain ⟨_, _, hz, ha, _, _, _, hm, _, _, hs, hl, _, hao, hmo, _⟩ := h
  simp only [Sentence.Realize, BoundedFormula.realize_alls] at *
  simp only [Formula.Realize, BoundedFormula.realize_bdEqual, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, Term.realize_le, Term.realize_functions_apply₁,
    Term.realize_functions_apply₂, Term.realize_constants, Function.comp_apply, Term.realize_var,
    Sum.elim_inr] at *
  exact ⟨fun a ↦ hl ![a], fun a ↦ hz ![a], fun a b ↦ ha ![a, b], fun a b ↦ hm ![a, b],
    fun a ↦ hs ![a], fun a b c ↦ (hao ![a, b, c]).mp, fun a b c ↦ hmo ![a, b, c]⟩

private theorem monotoneBinary [Preorder M] (op : M → M → M)
    (hc : ∀ x y, op x y = op y x) (hm : ∀ x y z, x ≤ y → op z x ≤ op z y)
    {x y a b : M} (hx : x ≤ a) (hy : y ≤ b) : op x y ≤ op a b := by
  calc
    op x y = op y x := hc ..
    _ ≤ op y a := hm _ _ _ hx
    _ = op a y := hc ..
    _ ≤ op a b := hm _ _ _ hy

omit [L.IsOrdered] in
private theorem functions_mono [Preorder M] (H : BoundLaws A M) (hE : A.Exhaustive)
    (g : Σ n, L.Functions n) (a b : Fin g.1 → M) (hab : ∀ i, a i ≤ b i) :
    Structure.funMap g.2 a ≤ Structure.funMap g.2 b := by
  rcases hE g with rfl | rfl | rfl | rfl
  · rw [Subsingleton.elim a b]
  · change Structure.funMap A.succ a ≤ Structure.funMap A.succ b
    rw [show a = ![a 0] by ext j; fin_cases j; rfl, show b = ![b 0] by ext j; fin_cases j; rfl]
    change A.succM _ ≤ A.succM _
    rw [H.succEq (a 0), H.succEq (b 0)]
    exact monotoneBinary A.addM H.addComm H.addMono (hab 0) le_rfl
  · change Structure.funMap A.add a ≤ Structure.funMap A.add b
    rw [show a = ![a 0, a 1] by ext j; fin_cases j <;> rfl,
      show b = ![b 0, b 1] by ext j; fin_cases j <;> rfl]
    exact monotoneBinary A.addM H.addComm H.addMono (hab 0) (hab 1)
  · change Structure.funMap A.mul a ≤ Structure.funMap A.mul b
    rw [show a = ![a 0, a 1] by ext j; fin_cases j <;> rfl,
      show b = ![b 0, b 1] by ext j; fin_cases j <;> rfl]
    exact monotoneBinary A.mulM H.mulComm H.mulMono (hab 0) (hab 1)

private theorem arithmetic_bounds (hE : A.Exhaustive) : A.iDeltaZero.HasArithmeticBounds where
  constant := ⟨A.zero⟩
  preorder M := by
    have hlin : M ⊨ L.linearOrderTheory := M.is_model.mono
      (Set.Subset.trans Set.subset_union_left
        (Set.subset_union_left (s := A.orderedArithmeticBase)))
    infer_instance
  pair := by
    refine ⟨A.add.term, fun M b i ↦ ?_⟩
    have hbase : M ⊨ A.orderedArithmeticBase := M.is_model.mono Set.subset_union_left
    let instLE := L.leOfStructure M
    have H := A.boundLaws hbase
    have major (x y : M) : x ≤ A.addM x y := by
      simpa only [H.addZero] using H.addMono _ _ x (H.zeroLeast y)
    rw [Term.realize_function_term, show b = ![b 0, b 1] by ext j; fin_cases j <;> rfl]
    fin_cases i
    · exact major _ _
    · exact (major (b 1) (b 0)).trans_eq (H.addComm ..)
  majorant := by
    intro n f
    refine ⟨f.term, fun M a b hab ↦ ?_⟩
    have hbase : M ⊨ A.orderedArithmeticBase := M.is_model.mono Set.subset_union_left
    have hlin : M ⊨ L.linearOrderTheory := hbase.mono Set.subset_union_left
    let instOrder := L.preorderOfModels M
    exact A.functions_mono (A.boundLaws hbase) hE ⟨n, f⟩ a b hab

/-- **Parikh's bound for ordinary bounded arithmetic.** In the arithmetic signature, if
$I\Delta_0\models\forall\bar x\,\exists y\,\varphi(\bar x,y)$ for a term-bounded formula,
there is a term $t(\bar x)$ with $I\Delta_0\models\forall\bar x\,\exists y\le t(\bar x)\,\varphi$.
The same proof allows additional relation symbols.

Source: [S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*
(§III.2)][CookNguyen2010ProofComplexity] (not read; unverified). -/
theorem iDeltaZero_term_bound (hE : A.Exhaustive) {k : ℕ} {φ : L.BoundedFormula (Fin k) 1}
    (hφ : φ.IsTermBounded) (h : A.iDeltaZero ⊨ᵇ φ.ex) : ∃ t, A.iDeltaZero ⊨ᵇ φ.existsLETerm t :=
  Theory.exists_term_bound_of_initialSegments (A.arithmetic_bounds hE)
    (fun M ↦ @cut_model L _ A M _ M.is_model) hφ h

end ArithmeticOperations

end FirstOrder.Language
