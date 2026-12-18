/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

/-!
# Low-degree extension from a rectangular grid

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.48, p. 250. Vadhan states the common-grid extension over a finite field, with the
same coordinate subset in every slot. The rectangular-grid formulation, its hypotheses and the
empty-axis behavior are treated here.
-/

open Finset MvPolynomial

namespace MathlibExt.RectangularGridExtension

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [DecidableEq F]

/-- **Grid points.** A point chooses one actual field value from the finite set $H_i$ on
each axis. An empty coordinate set gives no points; no axes give one empty tuple.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.48, p. 250, uses $H^m$. Here the product is rectangular. -/
public abbrev Point (H : ι → Finset F) := ∀ i, ↥(H i)

/-- **Formal exponent box.** Every monomial in the support must have exponent strictly below
$|H_i|$ on axis $i$. Unlike a strict bound on natural `degreeOf`, this convention admits the
zero polynomial even when some $H_i$ is empty; in that case it admits only zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.48, p. 250, bounds the individual degrees of the extension. The support
formulation and its empty-axis convention are used here. -/
public noncomputable def box (H : ι → Finset F) : Submodule F (MvPolynomial ι F) :=
  restrictSupport F {e | ∀ i, e i < (H i).card}

private noncomputable def axis (s : Finset F) (i : ι) (a : F) : MvPolynomial ι F :=
  Polynomial.aeval (X i) (Lagrange.basis s id a)

/-- **Tensor cardinal polynomial.** For a point $a$ in the rectangular grid over $F$, take
the product over axes of the ordinary one-variable Lagrange basis polynomial for $a_i$,
substituting $X_i$ for its indeterminate. Sets of nodes have no repetitions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.48, p. 250, states the extension theorem on $H^m$. Here the product basis
specifies the formal polynomial at each rectangular node. -/
public noncomputable def cardinal (H : ι → Finset F) (a : Point H) : MvPolynomial ι F :=
  ∏ i, axis (H i) i (a i)

omit [Fintype ι] [DecidableEq ι] in
private theorem axis_eval (s : Finset F) (i : ι) (a : s) (x : ι → F) (hx : x i ∈ s) :
    eval x (axis s i a) = if (a : F) = x i then 1 else 0 := by
  change aeval x ((Polynomial.aeval (X i)) (Lagrange.basis s id a.val)) = _
  rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id]
  split_ifs with he
  · rw [← he]; exact Lagrange.eval_basis_self (v := id) (fun _ _ _ _ h ↦ h) a.property
  · exact Lagrange.eval_basis_of_ne (v := id) he hx

omit [DecidableEq ι] in
/-- **Kronecker-delta evaluation.** At a grid node $x$ the cardinal polynomial indexed by
$a$ takes value one if the full tuples agree and zero otherwise, including singleton axes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.48, p. 250, requires agreement with the given table. Here this pointwise identity
for the product basis proves that agreement. -/
public theorem cardinal_eval (H : ι → Finset F) (a x : Point H) :
    eval (fun i ↦ (x i).val) (cardinal H a) = if a = x then 1 else 0 := by
  rw [cardinal, eval_prod]
  have h (i : ι) := axis_eval (H i) i (a i) (fun j ↦ (x j).val) (x i).property
  simp_rw [h]
  have he : (∀ i, (a i).val = (x i).val) ↔ a = x :=
    ⟨fun hh ↦ funext fun i ↦ Subtype.ext (hh i), fun hh i ↦ hh ▸ rfl⟩
  simp only [prod_ite_zero, mem_univ, forall_const, prod_const_one, he]

omit [Fintype ι] in
private theorem axis_degree (s : Finset F) (i j : ι) (a : s) :
    (axis s i a).degreeOf j ≤ if j = i then s.card - 1 else 0 := by
  simp only [axis, Lagrange.basis, Lagrange.basisDivisor, map_prod, map_mul, map_sub,
    Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq, id_eq]
  apply (degreeOf_prod_le ..).trans
  calc _ ≤ ∑ _k ∈ s.erase a.val, (if j = i then 1 else 0 : ℕ) := sum_le_sum fun k _ ↦
         (degreeOf_C_mul_le _ _ _).trans ((degreeOf_sub_le ..).trans (by simp [degreeOf_X]))
       _ = _ := by split_ifs <;> simp [card_erase_of_mem a.property]

omit [DecidableEq ι] in
private theorem cardinal_mem (H : ι → Finset F) (a : Point H) : cardinal H a ∈ box H := by
  classical
  apply (mem_restrictSupport_iff F).mpr
  intro e he i
  have h : (cardinal H a).degreeOf i ≤ (H i).card - 1 := by
    apply (degreeOf_prod_le ..).trans
    exact (sum_le_sum fun j _ ↦ axis_degree (H j) j i (a j)).trans_eq (by simp)
  have hpos : 0 < (H i).card := card_pos.mpr ⟨_, (a i).property⟩
  exact (monomial_le_degreeOf i he).trans_lt (by omega)

/-- **Rectangular grid extension.** For a field-valued table $f$ on the grid, sum its values
times the corresponding cardinal polynomials. The result is a formal polynomial, not just a
function on the field. An empty grid gives the empty sum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.48, p. 250, gives a low-degree extension on $H^m$. Here the tensor interpolation
formula uses an independent finite node set on each axis. -/
public noncomputable def extend (H : ι → Finset F) (f : Point H → F) : MvPolynomial ι F :=
  ∑ a, f a • cardinal H a

/-- **The interpolation formula lies in the exponent box.** For any scalar table on the
finite rectangular grid over $F$, all supported monomials respect every axis bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.48, p. 250, specifies individual degrees on a common grid. Here closure under
linear combination gives support-box membership. -/
public theorem extend_mem (H : ι → Finset F) (f : Point H → F) : extend H f ∈ box H :=
  (box H).sum_mem fun a _ ↦ (box H).smul_mem (f a) (cardinal_mem H a)

/-- **Systematic grid values.** Evaluating the interpolant of $f$ at any original grid node
$x$ returns exactly $f(x)$. There is no sampling or approximation in this equality.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.48, p. 250, states this restriction property for a common grid; here the sum of
tensor basis values proves it for rectangular grids. -/
public theorem systematic (H : ι → Finset F) (f : Point H → F) (x : Point H) :
    eval (fun i ↦ (x i).val) (extend H f) = f x := by
  simp [extend, smul_eq_C_mul, cardinal_eval, mul_ite]

omit [Fintype ι] [DecidableEq ι] [DecidableEq F] in
private theorem box_zero {H : ι → Finset F} {p : MvPolynomial ι F} (hp : p ∈ box H)
    (j : ι) (hj : H j = ∅) : p = 0 := by
  classical
  ext e; by_cases he : e ∈ p.support
  · have h := (mem_restrictSupport_iff F).mp hp he j; simp [hj] at h
  · simpa using notMem_support_iff.mp he

omit [Fintype ι] [DecidableEq ι] [DecidableEq F] in
/-- **Uniqueness in the formal exponent box.** If two box-supported polynomials over $F$
agree at every point of the finite rectangular grid, they are equal as polynomials. This
also handles an empty axis, since then the exponent box contains no monomial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.48, p. 250, states uniqueness for the common grid. Here the finite-grid vanishing
lemma applied to the difference proves formal uniqueness. -/
public theorem unique [Finite ι] {H : ι → Finset F} {p q : MvPolynomial ι F}
    (hp : p ∈ box H) (hq : q ∈ box H)
    (h : ∀ x : Point H, eval (fun i ↦ (x i).val) p = eval (fun i ↦ (x i).val) q) : p = q := by
  classical
  by_cases hem : ∃ i, H i = ∅
  · obtain ⟨i, hi⟩ := hem; rw [box_zero hp i hi, box_zero hq i hi]
  apply sub_eq_zero.mp (eq_zero_of_eval_zero_at_prod_finset (p-q) H ?_ ?_)
  · intro i
    apply (degreeOf_lt_iff (card_pos.mpr (nonempty_iff_ne_empty.mpr fun hi ↦ hem ⟨i, hi⟩))).mpr
    exact fun _ he ↦ (mem_restrictSupport_iff F).mp ((box H).sub_mem hp hq) he i
  · intro x hx; rw [map_sub]; exact sub_eq_zero.mpr (h (fun i ↦ ⟨x i, hx i⟩))

/-- **Individual and total degree budgets.** Over a field, the rectangular extension has
natural degree in coordinate $i$ at most $\max(0,|H_i|-1)$, strictly below $|H_i|$ on each
nonempty axis. Its total degree is at most the sum of those truncated coordinate budgets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.48, p. 250, bounds the degrees by $|H|-1$ and $m(|H|-1)$ in the common-grid
setting. Here the sum uses the actual coordinate sizes. -/
public theorem degrees (H : ι → Finset F) (f : Point H → F) :
    (∀ i, (extend H f).degreeOf i ≤ (H i).card - 1) ∧
    (∀ i, (H i).Nonempty → (extend H f).degreeOf i < (H i).card) ∧
    (extend H f).totalDegree ≤ ∑ i, ((H i).card - 1) := by
  have he {e} (h : e ∈ (extend H f).support) (i) : e i < (H i).card :=
    (mem_restrictSupport_iff F).mp (extend_mem H f) h i
  have hb i := degreeOf_le_iff.mpr (fun e h ↦ Nat.le_pred_of_lt (he h i))
  refine ⟨hb, fun i hi ↦ (hb i).trans_lt (Nat.pred_lt (card_pos.mpr hi).ne'), ?_⟩
  unfold totalDegree; apply Finset.sup_le; intro e h
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  exact sum_le_sum fun i _ ↦ Nat.le_pred_of_lt (he h i)

/-- **Interpolation is a linear equivalence.** On a finite rectangular grid over any field,
restriction takes the subspace of box-supported polynomials bijectively and linearly onto
all field-valued tables. Its inverse is precisely the tensor interpolation formula above.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.48, p. 250, states existence and uniqueness for a common grid. This rectangular
linear equivalence packages the two directions explicitly. -/
@[expose] public noncomputable def restriction (H : ι → Finset F) : box H ≃ₗ[F] (Point H → F) where
  toFun p x := eval (fun i ↦ (x i).val) p.val
  invFun f := ⟨extend H f, extend_mem H f⟩
  left_inv p := Subtype.ext (unique (extend_mem H _) p.property (systematic H _))
  right_inv f := funext (systematic H f)
  map_add' p q := by ext; simp
  map_smul' c p := by ext; simp [smul_eq_C_mul]

omit [DecidableEq ι] in
/-- **Cardinal basis and dimension of the box.** For a rectangular grid in a field $F$,
there is a basis indexed by its nodes whose vector at $a$ is the tensor cardinal polynomial
at $a$. In particular the dimension is exactly $\prod_i |H_i|$, including the empty product.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.48, p. 250, gives the unique extension of each table. Here the transported
coordinate basis and dimension are formal-polynomial consequences. -/
public theorem cardinal_basis (H : ι → Finset F) :
    (∃ b : Module.Basis (Point H) F (box H), ∀ a, (b a).val = cardinal H a) ∧
      Module.finrank F (box H) = ∏ i, (H i).card := by
  classical
  let b := (Pi.basisFun F (Point H)).map (restriction H).symm
  refine ⟨⟨b, fun a ↦ ?_⟩, ?_⟩
  · apply unique (b a).property (cardinal_mem H a)
    intro x
    change restriction H (b a) x = _
    simp [b, Module.Basis.map_apply, Pi.basisFun_apply, Pi.single_apply, cardinal_eval, eq_comm]
  · simpa [Point, Fintype.card_pi] using Module.finrank_eq_card_basis b

omit [DecidableEq F] in
/-- **Common-grid low-degree extension.** Over any field $F$, let $H$ be a nonempty finite
set of nodes and $m$ a natural number. Every table on $H^m$ has a unique formal polynomial
extension with each variable having degree below $|H|$. Every polynomial in $m$ variables with
each variable having degree below $|H|$ has total degree at most $m(|H|-1)$. This includes
$m=0$ and $|H|=1$. No complexity or local decoding bound is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.48, p. 250, gives the individual and total bounds for the common grid in a finite
field. Here formal uniqueness is proved over any field. -/
public theorem uniform {m : ℕ} (H : Finset F) (hH : H.Nonempty) (f : (Fin m → H) → F) :
    (∃! p : MvPolynomial (Fin m) F, (∀ i, p.degreeOf i < H.card) ∧
      ∀ x : Fin m → H, eval (fun i ↦ (x i).val) p = f x) ∧
    ∀ p : MvPolynomial (Fin m) F, (∀ i, p.degreeOf i < H.card) →
      p.totalDegree ≤ m * (H.card - 1) := by
  classical
  let R (_ : Fin m) := H
  obtain ⟨_, hi, _⟩ := degrees R f
  refine ⟨⟨extend R f, ⟨fun i ↦ hi i hH, systematic R f⟩, ?_⟩, ?_⟩
  · intro q hq; apply unique (H := R) ?_ (extend_mem R f) ?_
    · exact (mem_restrictSupport_iff F).mpr fun e he i ↦
        (monomial_le_degreeOf i he).trans_lt (hq.1 i)
    · intro x; rw [systematic]; exact hq.2 x
  · intro p hp
    unfold totalDegree; apply Finset.sup_le; intro e he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    calc ∑ i, e i ≤ ∑ _i : Fin m, (H.card - 1) :=
          sum_le_sum fun i _ ↦ Nat.le_pred_of_lt ((monomial_le_degreeOf i he).trans_lt (hp i))
      _ = m * (H.card - 1) := by simp

/-- **An empty axis forces the zero polynomial.** If one finite coordinate set over $F$ is
empty, the strict monomial exponent box is the zero submodule, and interpolation of any
table is zero. In particular this does not assert a strict *natural* degree bound below zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.48, p. 250, is used with nonempty nodes. This separate consequence specifies how
the support-box convention handles a missing axis. -/
public theorem empty_axis (H : ι → Finset F) (i : ι) (hi : H i = ∅) (f : Point H → F) :
    box H = ⊥ ∧ extend H f = 0 := by
  exact ⟨eq_bot_iff.mpr fun p hp ↦ by simpa using box_zero hp i hi,
    box_zero (extend_mem H f) i hi⟩

/-- **Simultaneous sharpness of all degree bounds.** On a rectangular grid over a field,
suppose every node set is nonempty. The table given by the product of coordinate powers
$|H_i|-1$ extends to the same monomial on the entire ambient space. Each individual
degree, and therefore also the sum bound on total degree, is attained by this single table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.2, Lemma 7.48, p. 250, gives upper bounds on a common grid. This rectangular example and its
matching degrees are derived here. -/
public theorem sharp (H : ι → Finset F) (hne : ∀ i, (H i).Nonempty) :
    let d (i : ι) := (H i).card - 1
    let p := extend H (fun x ↦ ∏ i, (x i).val ^ d i)
    (∀ y : ι → F, eval y p = ∏ i, y i ^ d i) ∧ (∀ i, p.degreeOf i = d i) ∧
      p.totalDegree = ∑ i, d i := by
  intro d p
  let e := Finsupp.equivFunOnFinite.symm d
  let q : MvPolynomial ι F := monomial e 1
  have hq : q ∈ box H := (monomial_mem_restrictSupport F).mpr <| Or.inl fun i ↦
    Nat.pred_lt (card_pos.mpr (hne i)).ne'
  have hev (y : ι → F) : eval y q = ∏ i, y i ^ d i := by
    rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl
  have hp : p = q := unique (extend_mem _ _) hq fun x ↦ (systematic H _ x).trans (hev _).symm
  rw [hp]; refine ⟨hev, fun i ↦ degreeOf_monomial_eq e i one_ne_zero, ?_⟩
  rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; rfl

end MathlibExt.RectangularGridExtension
