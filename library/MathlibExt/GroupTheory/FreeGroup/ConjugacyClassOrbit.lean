/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basis
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import MathlibExt.GroupTheory.FreeGroup.ConjugacySeparable
import MathlibExt.GroupTheory.ZassenhausConjecture.ClassSums

/-!
# Orbits of conjugacy classes under an automorphism of a free group

Let `φ` be an automorphism of a free group of finite rank. If an element is conjugate to a member of
the orbit of `u` under `φ` in every finite quotient, then it is conjugate to a member of the orbit.

The file also defines polynomial maps on a group, as the maps to an abelian group whose iterated
differences for the right multiplications vanish from some order on. On a free group of finite rank,
integer-valued polynomial class functions separate the conjugacy classes, and modulo any nonzero
integer such a function only depends on the conjugacy class in some finite quotient.
-/

open Multiplicative
open scoped Topology

/-- **Polynomial maps of bounded degree.** Let $G$ be a group and let $A$ be an abelian group,
written additively. A map $f : G \to A$ is polynomial of degree less than $0$ if it is zero. It is
polynomial of degree less than $d + 1$ if, for every $a \in G$, the difference
$x \mapsto f(xa) - f(x)$ is polynomial of degree less than $d$. -/
@[expose] public def Group.IsPolynomialMap {G A : Type*} [Group G] [AddCommGroup A] :
    ℕ → (G → A) → Prop
  | 0, f => f = 0
  | d + 1, f => ∀ a : G, IsPolynomialMap d fun x => f (x * a) - f x

namespace Group.IsPolynomialMap

variable {G H A B : Type*} [Group G] [Group H] [AddCommGroup A] [AddCommGroup B] {d : ℕ}
  {f g : G → A}

/-- The zero map is polynomial of every degree. -/
public theorem zero (d : ℕ) : IsPolynomialMap d (0 : G → A) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    intro a
    convert ih using 1
    exact funext fun x => sub_self _

/-- The sum of two polynomial maps is polynomial, of the same degree bound. -/
public theorem add (hf : IsPolynomialMap d f) (hg : IsPolynomialMap d g) :
    IsPolynomialMap d (f + g) := by
  induction d generalizing f g with
  | zero => rw [show f = 0 from hf, show g = 0 from hg, add_zero]; rfl
  | succ d ih =>
    intro a
    convert ih (hf a) (hg a) using 1
    exact funext fun x => add_sub_add_comm _ _ _ _

/-- A polynomial map followed by a homomorphism of abelian groups is polynomial. -/
public theorem map (hf : IsPolynomialMap d f) (L : A →+ B) :
    IsPolynomialMap d fun x => L (f x) := by
  induction d generalizing f with
  | zero => exact funext fun x => by simp [show f = 0 from hf]
  | succ d ih => exact fun a => by simpa only [map_sub] using ih (hf a)

/-- The difference of two polynomial maps is polynomial, of the same degree bound. -/
public theorem sub (hf : IsPolynomialMap d f) (hg : IsPolynomialMap d g) :
    IsPolynomialMap d (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add (hg.map (-AddMonoidHom.id A))

/-- A group homomorphism followed by a polynomial map is polynomial. -/
public theorem comp (hf : IsPolynomialMap d f) (φ : H →* G) :
    IsPolynomialMap d fun x => f (φ x) := by
  induction d generalizing f with
  | zero => exact funext fun x => by simp [show f = 0 from hf]
  | succ d ih => exact fun a => by simpa only [map_mul] using ih (hf (φ a))

/-- A left translation followed by a polynomial map is polynomial. -/
public theorem comp_mul_left (hf : IsPolynomialMap d f) (g : G) :
    IsPolynomialMap d fun x => f (g * x) := by
  induction d generalizing f with
  | zero => exact funext fun x => by simp [show f = 0 from hf]
  | succ d ih => exact fun a => by simpa only [mul_assoc] using ih (hf a)

end Group.IsPolynomialMap

open Group (IsPolynomialMap)

section Finiteness

variable {ι : Type*}

private theorem eq_of_generator_diff {A : Type*} [AddCommGroup A] (u v : FreeGroup ι → A)
    (h1 : u 1 = v 1)
    (h : ∀ a : ι, ∀ x, u (x * FreeGroup.of a) - u x = v (x * FreeGroup.of a) - v x) : u = v := by
  suffices ∀ w x, u (x * w) - u x = v (x * w) - v x by
    ext w
    simpa [h1] using this w 1
  intro w
  induction w using FreeGroup.induction_on with
  | one => simp
  | of a => exact h a
  | inv_of a ih =>
    intro x
    simpa using congrArg Neg.neg (ih (x * (FreeGroup.of a)⁻¹))
  | mul a b ia ib =>
    intro x
    simpa only [sub_add_sub_cancel, mul_assoc] using congrArg₂ (· + ·) (ib (x * a)) (ia x)

/- The iterated differences at `1` along a list of generators. -/
private def taylor (R : Type*) {A : Type*} [Ring R] [AddCommGroup A] [Module R A] :
    List ι → (FreeGroup ι → A) →ₗ[R] A
  | [] => LinearMap.proj 1
  | i :: l => (taylor R l).comp (LinearMap.funLeft R A (· * FreeGroup.of i) - LinearMap.id)

private theorem ext_of_taylor (R : Type*) {A : Type*} [Ring R] [AddCommGroup A] [Module R A]
    {d : ℕ} {f g : FreeGroup ι → A} (hf : IsPolynomialMap d f) (hg : IsPolynomialMap d g)
    (h : ∀ l : List ι, l.length < d → taylor R l f = taylor R l g) : f = g := by
  induction d generalizing f g with
  | zero => exact (show f = 0 from hf).trans (show g = 0 from hg).symm
  | succ d ih =>
    exact eq_of_generator_diff f g (h [] d.succ_pos) fun i => congrFun
      (ih (hf (FreeGroup.of i)) (hg (FreeGroup.of i)) fun l hl => h (i :: l) (Nat.succ_lt_succ hl))

variable [Finite ι]

/- A free group of finite rank has finitely many polynomial maps of degree less than `d` to a finite
abelian group. -/
private theorem finite_setOf_isPolynomialMap (d : ℕ) (A : Type*) [AddCommGroup A]
    [Finite A] : {f : FreeGroup ι → A | IsPolynomialMap d f}.Finite := by
  have : Finite {l : List ι // l.length < d} := (List.finite_length_lt ι d).to_subtype
  let T (f : {f : FreeGroup ι → A | IsPolynomialMap d f}) (l : {l : List ι // l.length < d}) : A :=
    taylor ℤ l.val f.val
  exact Set.finite_coe_iff.mp (Finite.of_injective T fun f g h =>
    Subtype.ext (ext_of_taylor ℤ f.2 g.2 fun l hl => congrFun h ⟨l, hl⟩))

/- On a free group of finite rank, the polynomial maps of degree less than `d` to a field span a
finite-dimensional space. -/
private theorem finiteDimensional_span_isPolynomialMap (d : ℕ) (E : Type*) [Field E] :
    FiniteDimensional E (Submodule.span E {f : FreeGroup ι → E | IsPolynomialMap d f}) := by
  have : Finite {l : List ι // l.length < d} := (List.finite_length_lt ι d).to_subtype
  have h : ∀ f ∈ Submodule.span E {f : FreeGroup ι → E | IsPolynomialMap d f},
      IsPolynomialMap d f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact hf
    | zero => exact .zero d
    | add f g _ _ hf hg => exact hf.add hg
    | smul c f _ hf => exact hf.map (AddMonoidHom.mulLeft c)
  let T : Submodule.span E {f : FreeGroup ι → E | IsPolynomialMap d f} →ₗ[E]
      ({l : List ι // l.length < d} → E) :=
    (LinearMap.pi fun l => taylor E l.val).comp (Submodule.subtype _)
  exact Module.Finite.of_injective T fun f g hfg =>
    Subtype.ext (ext_of_taylor E (h _ f.2) (h _ g.2) fun l hl => congrFun hfg ⟨l, hl⟩)

/-- **Integer-valued polynomial class functions on a free group of finite rank are visible in finite
quotients modulo every nonzero integer.** Let $F$ be a free group of finite rank, and let
$f : F \to \mathbb{Z}$ be constant on conjugacy classes and polynomial of degree less than some $d$:
every $d$-fold iterated difference of $f$, formed with maps $x \mapsto f(xa) - f(x)$ for $a \in F$,
is zero. For every nonzero integer $n$ there is a normal subgroup $N$ of finite index in $F$ such
that $n$ divides $f(x) - f(y)$ for all $x, y \in F$ whose images in $F/N$ are conjugate. -/
public theorem FreeGroup.exists_normal_dvd_sub {d : ℕ} {f : FreeGroup ι → ℤ}
    (h : IsPolynomialMap d f) (hc : ∀ x y, IsConj x y → f x = f y) {n : ℤ} (hn : n ≠ 0) :
    ∃ N : Subgroup (FreeGroup ι), N.Normal ∧ N.FiniteIndex ∧
      ∀ x y g, g * x * g⁻¹ * y⁻¹ ∈ N → n ∣ f x - f y := by
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
  let _ : MulAction (FreeGroup ι) (FreeGroup ι → ZMod n.natAbs) := arrowAction
  let e : FreeGroup ι → ZMod n.natAbs := fun x => f x
  have : Finite (MulAction.orbit (FreeGroup ι) e) := by
    refine ((finite_setOf_isPolynomialMap d (ZMod n.natAbs)).subset ?_).to_subtype
    rintro _ ⟨g, rfl⟩
    exact (h.map (Int.castAddHom (ZMod n.natAbs))).comp_mul_left g⁻¹
  let ρ := MulAction.toPermHom (FreeGroup ι) (MulAction.orbit (FreeGroup ι) e)
  refine ⟨ρ.ker, inferInstance, inferInstance, fun x y g hg => ?_⟩
  have hρ : ρ (g * x * g⁻¹)⁻¹ = ρ y⁻¹ := by
    rw [MonoidHom.mem_ker, _root_.map_mul, mul_eq_one_iff_eq_inv, _root_.map_inv, inv_inv] at hg
    rw [_root_.map_inv, _root_.map_inv, hg]
  have he := congrArg (fun σ : Equiv.Perm _ =>
    (σ ⟨e, MulAction.mem_orbit_self e⟩ : MulAction.orbit (FreeGroup ι) e).val 1) hρ
  have he' : (f (g * x * g⁻¹) : ZMod n.natAbs) = f y := by
    change e ((g * x * g⁻¹)⁻¹⁻¹ * 1) = e (y⁻¹⁻¹ * 1) at he
    simpa [e] using he
  rw [hc x _ (isConj_iff.mpr ⟨g, rfl⟩), ← Int.natAbs_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact he'.symm

end Finiteness

namespace MathlibExt.GroupTheory.PolynomialTrace.Internal

section Traces

open Polynomial

variable {R : Type*} [Ring R]

-- The evaluation of a polynomial at `1`, a ring homomorphism for every ring of coefficients.
@[expose, nolint docBlame] public noncomputable def evalOne (R : Type*) [Ring R] : R[X] →+* R :=
  eval₂RingHom' (RingHom.id _) 1 fun _ => Commute.one_right _

-- Let `ρ` be a representation by polynomials with constant term `1`, `L` an additive map to `ℤ` and
-- `B` a fixed polynomial. Then `x ↦ L ((ρ x * B).coeff k)` is polynomial of degree at most `k`.
public theorem isPolynomialMap_coeff {G : Type*} [Group G] (ρ : G →* R[X])
    (h0 : ∀ x, constantCoeff (ρ x) = 1) (L : R →+ ℤ) (k : ℕ) (B : R[X]) :
    IsPolynomialMap (k + 1) fun x => L ((ρ x * B).coeff k) := by
  induction k generalizing B with
  | zero =>
    intro a
    refine funext fun x => ?_
    simp only [← constantCoeff_apply, map_mul, h0, one_mul, sub_self, Pi.zero_apply]
  | succ k ih =>
    intro a
    obtain ⟨D, hD⟩ : (X : R[X]) ∣ (ρ a - 1) * B := by
      rw [X_dvd_iff, ← constantCoeff_apply, map_mul, map_sub, h0, map_one, sub_self, zero_mul]
    have he : (fun x => L ((ρ (x * a) * B).coeff (k + 1)) - L ((ρ x * B).coeff (k + 1))) =
        fun x => L ((ρ x * D).coeff k) := by
      refine funext fun x => ?_
      rw [← map_sub, ← coeff_sub, map_mul, ← sub_mul, ← mul_sub_one, mul_assoc, hD, X_mul,
        ← mul_assoc, coeff_mul_X]
    rw [he]
    exact ih D

-- A trace on the coefficient ring is cyclic on each coefficient of a product.
public theorem trace_coeff_mul_comm {L : R →+ ℤ} (hL : ∀ a b, L (a * b) = L (b * a))
    (P Q : R[X]) (k : ℕ) : L ((P * Q).coeff k) = L ((Q * P).coeff k) := by
  rw [coeff_mul, coeff_mul, map_sum, map_sum, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun _ _ => hL _ _

/- If a trace separates the values at `1` of two elements under such a representation, some
polynomial class function separates the elements. -/
private theorem exists_isPolynomialMap_of_trace {G : Type*} [Group G] (ρ : G →* R[X])
    (h0 : ∀ x, constantCoeff (ρ x) = 1) (L : R →+ ℤ) (hL : ∀ a b, L (a * b) = L (b * a)) {x y : G}
    (h : L (evalOne R (ρ x)) ≠ L (evalOne R (ρ y))) :
    ∃ (d : ℕ) (f : G → ℤ), IsPolynomialMap d f ∧ (∀ a b, IsConj a b → f a = f b) ∧ f x ≠ f y := by
  obtain ⟨k, hk⟩ : ∃ k, L ((ρ x).coeff k) ≠ L ((ρ y).coeff k) := by
    by_contra! hn
    refine h (sub_eq_zero.mp ?_)
    rw [← map_sub, ← map_sub, evalOne, eval₂RingHom'_apply, eval₂_eq_sum, Polynomial.sum_def,
      map_sum]
    exact Finset.sum_eq_zero fun k _ => by simp [hn k]
  refine ⟨k + 1, fun x => L ((ρ x).coeff k),
    by simpa using isPolynomialMap_coeff ρ h0 L k 1, ?_, hk⟩
  intro a b hc
  obtain ⟨g, rfl⟩ := isConj_iff.mp hc
  dsimp only
  rw [map_mul, trace_coeff_mul_comm hL, ← map_mul, inv_mul_cancel_left]

end Traces

section Matrices

open Polynomial

variable {R I : Type*} [Ring R] [DecidableEq I] [Fintype I]

-- The unit `1 + E X` of the polynomials over matrices, where `E` is the matrix with the entry `a`
-- at the place `(i, j)`, for `i ≠ j`, and zero elsewhere.
@[expose, nolint docBlame]
public noncomputable def shear (i j : I) (h : i ≠ j) (a : R) : (Matrix I I R)[X]ˣ where
  val := 1 + C (Matrix.single i j a) * X
  inv := 1 - C (Matrix.single i j a) * X
  val_inv := by
    have hz : C (Matrix.single i j a) * X * (C (Matrix.single i j a) * X) = 0 := by
      rw [mul_assoc, ← mul_assoc X, X_mul, ← mul_assoc, ← mul_assoc, ← map_mul,
        Matrix.single_mul_single_of_ne _ _ _ _ h.symm, map_zero, zero_mul, zero_mul]
    rw [mul_sub, mul_one, add_mul, one_mul, hz, add_zero, add_sub_cancel_right]
  inv_val := by
    have hz : C (Matrix.single i j a) * X * (C (Matrix.single i j a) * X) = 0 := by
      rw [mul_assoc, ← mul_assoc X, X_mul, ← mul_assoc, ← mul_assoc, ← map_mul,
        Matrix.single_mul_single_of_ne _ _ _ _ h.symm, map_zero, zero_mul, zero_mul]
    rw [mul_add, mul_one, sub_mul, one_mul, hz, sub_zero, sub_add_cancel]

private theorem evalOne_shear (i j : I) (h : i ≠ j) (a : R) :
    evalOne _ (shear i j h a).val = 1 + Matrix.single i j a := by
  change evalOne _ (1 + C (Matrix.single i j a) * X) = _
  simp [evalOne, eval₂RingHom'_apply]

-- A product of four shears.
@[expose, nolint docBlame]
public noncomputable def diagPath (i j : I) (h : i ≠ j) (a b : R) : (Matrix I I R)[X]ˣ :=
  shear i j h (a - 1) * (shear j i h.symm 1 * (shear i j h (b - 1) * shear j i h.symm (-a)))

-- The constant term of the product of four shears is the identity.
public theorem constantCoeff_diagPath (i j : I) (h : i ≠ j) (a b : R) :
    constantCoeff (diagPath i j h a b).val = 1 := by
  simp [diagPath, shear]

-- If `a` and `b` are mutually inverse, the product at `X = 1` is the diagonal matrix with the
-- entries `a` at `i`, `b` at `j` and `1` elsewhere.
public theorem evalOne_diagPath (i j : I) (h : i ≠ j) (a b : R) (hab : a * b = 1)
    (hba : b * a = 1) : evalOne _ (diagPath i j h a b).val =
      Matrix.diagonal (fun l => if l = i then a else if l = j then b else 1) := by
  have h1 : ∀ (i j : I) (a : R) (P : Matrix I I R) (k : I),
      ((1 + Matrix.single i j a) * P) i k = P i k + a * P j k := fun i j a P k => by
    rw [add_mul, one_mul, Matrix.add_apply, Matrix.single_mul_apply_same]
  have h2 : ∀ (i j : I) (a : R) (P : Matrix I I R) (l k : I), l ≠ i →
      ((1 + Matrix.single i j a) * P) l k = P l k := fun i j a P l k hl => by
    rw [add_mul, one_mul, Matrix.add_apply, Matrix.single_mul_apply_of_ne _ _ _ _ _ hl, add_zero]
  simp only [diagPath, Units.val_mul, map_mul, evalOne_shear]
  ext l k
  by_cases hli : l = i
  · subst l
    by_cases hi : i = k
    · subst k
      simp [h1, h2, h, h.symm, sub_mul, hba]
    · by_cases hj : j = k
      · subst k
        simp [h1, h2, h, h.symm, sub_mul, mul_sub, hab]
      · simp [h1, h2, h, h.symm, hi, hj, Matrix.diagonal_apply_ne]
  · by_cases hlj : l = j
    · subst l
      by_cases hi : i = k
      · subst k
        simp [h1, h2, h.symm, sub_mul, hba]
      · by_cases hj : j = k
        · subst k
          simp [h1, h2, h, h.symm]
        · simp [h1, h2, h.symm, hi, hj, Matrix.diagonal_apply_ne]
    · simp [h2, hli, hlj, Ne.symm hlj, Matrix.one_apply, Matrix.diagonal_apply]

end Matrices

section Classes

-- The sum of the coefficients over the conjugacy class of `x`.
@[nolint docBlame]
public noncomputable def classCoeff {G : Type*} [Group G] (x : G) : MonoidAlgebra ℤ G →+ ℤ :=
  (Finsupp.applyAddHom (ConjClasses.mk x)).comp
    ((Finsupp.mapDomain.addMonoidHom ConjClasses.mk).comp
      MonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

open scoped Classical in
-- The class coefficients of a group element.
public theorem classCoeff_of {G : Type*} [Group G] (x g : G) :
    classCoeff x (MonoidAlgebra.of ℤ G g) = if IsConj g x then 1 else 0 := by
  change Finsupp.mapDomain ConjClasses.mk (Finsupp.single g (1 : ℤ)) (ConjClasses.mk x) = _
  simp only [Finsupp.mapDomain_single, Finsupp.single_apply, ConjClasses.mk_eq_mk_iff_isConj]

-- Interchanging the two factors of a product does not change its class coefficient.
public theorem classCoeff_mul_comm {G : Type*} [Group G] (x : G) (a b : MonoidAlgebra ℤ G) :
    classCoeff x (a * b) = classCoeff x (b * a) :=
  congrArg (fun z => z.coeff (ConjClasses.mk x))
    (MathlibExt.GroupTheory.ZassenhausConjecture.classSums_mul_comm a b)

end Classes

end MathlibExt.GroupTheory.PolynomialTrace.Internal

open MathlibExt.GroupTheory.PolynomialTrace.Internal

section Separation

open Polynomial

variable {ι : Type*} [DecidableEq ι]

/- The exponent sum of a generator. -/
private def expSum (i : ι) : FreeGroup ι →* Multiplicative ℤ :=
  FreeGroup.lift fun j => if j = i then ofAdd 1 else 1

/- The entries of the diagonal matrices: the element itself, and for each generator the inverse of
its power with the exponent sum of the element. -/
private noncomputable def entries (ι : Type*) [DecidableEq ι] :
    FreeGroup ι →* (Option ι → MonoidAlgebra ℤ (FreeGroup ι)) :=
  MonoidHom.pi fun i => match i with
    | none => MonoidAlgebra.of ℤ _
    | some i => (MonoidAlgebra.of ℤ _).comp ((zpowersHom _ (FreeGroup.of i)⁻¹).comp (expSum i))

variable [Fintype ι]

/- A representation with constant term `1` and the diagonal matrices of `entries` at `X = 1`. -/
private noncomputable def deformation (ι : Type*) [DecidableEq ι] [Fintype ι] :
    FreeGroup ι →* (Matrix (Option ι) (Option ι) (MonoidAlgebra ℤ (FreeGroup ι)))[X] :=
  (Units.coeHom _).comp (FreeGroup.lift fun i => diagPath none (some i) (by simp)
    (MonoidAlgebra.of ℤ _ (FreeGroup.of i)) (MonoidAlgebra.of ℤ _ (FreeGroup.of i)⁻¹))

private theorem constantCoeff_deformation (x : FreeGroup ι) :
    constantCoeff (deformation ι x) = 1 := by
  have he : constantCoeff.toMonoidHom.comp (deformation ι) = 1 := by
    apply FreeGroup.ext_hom
    intro i
    simp only [deformation, MonoidHom.comp_apply, FreeGroup.lift_apply_of, MonoidHom.one_apply]
    exact constantCoeff_diagPath ..
  exact DFunLike.congr_fun he x

private theorem evalOne_deformation (x : FreeGroup ι) :
    evalOne _ (deformation ι x) = Matrix.diagonal (entries ι x) := by
  have he : (evalOne _).toMonoidHom.comp (deformation ι) =
      (Matrix.diagonalRingHom _ _).toMonoidHom.comp (entries ι) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [deformation, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    change evalOne _ (diagPath none (some i) _
      (MonoidAlgebra.of ℤ _ (FreeGroup.of i)) (MonoidAlgebra.of ℤ _ (FreeGroup.of i)⁻¹)).val =
        Matrix.diagonal (entries ι (FreeGroup.of i))
    rw [evalOne_diagPath _ _ _ _ _ (by rw [← map_mul, mul_inv_cancel, map_one])
        (by rw [← map_mul, inv_mul_cancel, map_one])]
    congr 1
    funext j
    cases j with
    | none => rfl
    | some j =>
      change (if some j = none then _ else if some j = some i then _ else _) =
        MonoidAlgebra.of ℤ _ (zpowersHom _ (FreeGroup.of j)⁻¹ (expSum j (FreeGroup.of i)))
      by_cases h : i = j
      · subst i; simp [expSum]
      · simp [expSum, h, Ne.symm h]
        rfl
  exact DFunLike.congr_fun he x

omit [DecidableEq ι] [Fintype ι] in
/-- **Polynomial class functions separate the conjugacy classes of a free group of finite rank.**
Let $x$ and $y$ be elements of a free group $F$ of finite rank that are not conjugate. Then there is
a function $f : F \to \mathbb{Z}$ with $f(x) \ne f(y)$ that is constant on conjugacy classes and
polynomial of degree less than some $d$: every $d$-fold iterated difference of $f$, formed with maps
$x \mapsto f(xa) - f(x)$ for $a \in F$, is zero. -/
public theorem FreeGroup.exists_isPolynomialMap_ne [Finite ι] {x y : FreeGroup ι}
    (hne : ¬ IsConj x y) :
    ∃ (d : ℕ) (f : FreeGroup ι → ℤ), IsPolynomialMap d f ∧ (∀ a b, IsConj a b → f a = f b) ∧
      f x ≠ f y := by
  classical
  have := Fintype.ofFinite ι
  by_cases hs : ∀ i, expSum i x = expSum i y
  · let L : Matrix (Option ι) (Option ι) (MonoidAlgebra ℤ (FreeGroup ι)) →+ ℤ :=
      (classCoeff x).comp (Matrix.traceAddMonoidHom _ _)
    refine exists_isPolynomialMap_of_trace (deformation ι) constantCoeff_deformation L
      (fun A B => ?_) ?_
    · change classCoeff x (Matrix.trace (A * B)) = classCoeff x (Matrix.trace (B * A))
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => classCoeff_mul_comm ..
    · have he : ∀ i, entries ι x (some i) = entries ι y (some i) := fun i => by
        simp [entries, hs]
      change classCoeff x (Matrix.trace _) ≠ classCoeff x (Matrix.trace _)
      rw [evalOne_deformation, evalOne_deformation, Matrix.trace_diagonal, Matrix.trace_diagonal,
        Fintype.sum_option, Fintype.sum_option, map_add, map_add]
      simp only [he, ne_eq, add_left_inj]
      change classCoeff x (MonoidAlgebra.of ℤ _ x) ≠ classCoeff x (MonoidAlgebra.of ℤ _ y)
      rw [classCoeff_of, classCoeff_of, ite_eq_left (IsConj.refl x),
        ite_eq_right (show ¬IsConj y x from fun h => hne h.symm)]
      exact one_ne_zero
  · push Not at hs
    obtain ⟨i, hi⟩ := hs
    refine ⟨2, fun z => toAdd (expSum i z), fun a b => funext fun z => ?_, fun a b h => ?_,
      fun he => hi (toAdd.injective he)⟩
    · simp
    · obtain ⟨g, rfl⟩ := isConj_iff.mp h
      simp [mul_comm, mul_assoc, mul_left_comm]

end Separation

section Quotients

variable {G : Type*} [Group G]

/- The images of `x` and `y` modulo `N` are conjugate. -/
private def ConjMod (N : Subgroup G) (x y : G) : Prop := ∃ g, g * x * g⁻¹ * y⁻¹ ∈ N

private theorem ConjMod.congr {N : Subgroup G} [N.Normal] {x x' y : G} (h : ConjMod N x y)
    (hx : QuotientGroup.mk' N x = QuotientGroup.mk' N x') : ConjMod N x' y := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker] at hg ⊢
  simpa only [map_mul, ← hx] using hg

/- In every finite quotient, some element of the orbit of `u` becomes conjugate to `v`. -/
private def CloseOrbit (φ : MulAut G) (u v : G) : Prop :=
  ∀ N : Subgroup G, N.Normal → N.FiniteIndex → ∃ j : ℤ, ConjMod N ((φ ^ j) u) v

/- For some `r`, the orbit of `(φ ^ r) u` under `φ ^ m` has the same property. -/
private theorem CloseOrbit.pow {φ : MulAut G} {u v : G} (h : CloseOrbit φ u v) {m : ℕ}
    (hm : 0 < m) : ∃ r : ℕ, CloseOrbit (φ ^ m) ((φ ^ r) u) v := by
  by_contra! hn
  simp only [CloseOrbit, not_forall, not_exists] at hn
  choose N hN hfN hs using hn
  let K := ⨅ r : Fin m, N r
  have : K.Normal := Subgroup.normal_iInf_normal fun r => hN r
  have : K.FiniteIndex := Subgroup.finiteIndex_iInf fun r => hfN r
  obtain ⟨j, g, hg⟩ := h K inferInstance inferInstance
  have h0 := Int.emod_nonneg j (by omega : (m : ℤ) ≠ 0)
  have hr : ((j % m).toNat : ℤ) = j % m := Int.toNat_of_nonneg h0
  have hlt := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < m)
  refine hs (j % m).toNat (j / m) ⟨g, ?_⟩
  rw [← MulAut.mul_apply, ← zpow_natCast φ m, ← zpow_natCast φ, ← zpow_mul, ← zpow_add, hr,
    add_comm, Int.emod_add_mul_ediv]
  exact iInf_le (fun r : Fin m => N r) ⟨(j % m).toNat, by omega⟩ hg

/- A positive power of an automorphism acts trivially on all homomorphisms to a finite group. -/
private theorem exists_period {ι : Type*} [Finite ι] (φ : MulAut (FreeGroup ι)) (Q : Type*)
    [Group Q] [Finite Q] : ∃ p : ℕ, 0 < p ∧
      ∀ (θ : FreeGroup ι →* Q) (i : ℤ) (x : FreeGroup ι), θ (((φ ^ p) ^ i) x) = θ x := by
  let S : Subgroup (MulAut (FreeGroup ι)) := {
    carrier := {ψ | ∀ (θ : FreeGroup ι →* Q) x, θ (ψ x) = θ x}
    one_mem' := fun _ _ => rfl
    mul_mem' := fun ha hb θ x => (ha θ _).trans (hb θ x)
    inv_mem' := fun {ψ} h θ x => by rw [← h θ (ψ⁻¹ x), MulAut.apply_inv_self] }
  have : Finite (FreeGroup ι →* Q) := Finite.of_equiv (ι → Q) FreeGroup.lift
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
    fun (k : ℕ) (θ : FreeGroup ι →* Q) => θ.comp (φ ^ k).toMonoidHom
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (by omega)
  have hS : φ ^ (b - a) ∈ S := fun θ x => by
    have h := DFunLike.congr_fun (congrFun he θ) ((φ ^ a)⁻¹ x)
    change θ ((φ ^ a) _) = θ ((φ ^ b) _) at h
    rw [MulAut.apply_inv_self, ← MulAut.mul_apply, ← pow_sub _ hlt.le] at h
    exact h.symm
  exact ⟨b - a, by omega, fun θ i x => S.zpow_mem hS i θ x⟩

end Quotients

section Drift

variable {ι : Type*} [Finite ι] {φ : MulAut (FreeGroup ι)} {u v : FreeGroup ι}

/- If a polynomial class function grows linearly along the orbit of `u`, its value at `v` selects an
element of the orbit. -/
private theorem exists_isConj_of_linear (h : CloseOrbit φ u v) {d : ℕ} {f : FreeGroup ι → ℤ}
    (hf : IsPolynomialMap d f) (hc : ∀ x y, IsConj x y → f x = f y) {c : ℤ} (hc0 : c ≠ 0)
    (ha : ∀ j : ℤ, f ((φ ^ j) u) = f u + c * j) : ∃ j : ℤ, IsConj ((φ ^ j) u) v := by
  obtain ⟨N, hN, hfN, hd⟩ := FreeGroup.exists_normal_dvd_sub hf hc hc0
  obtain ⟨i, g, hg⟩ := h N hN hfN
  obtain ⟨k, hk⟩ := hd _ _ g hg
  rw [ha] at hk
  refine ⟨i - k, FreeGroup.isConjugacySeparable ι _ _ fun M _ _ => ?_⟩
  obtain ⟨p, hp, hper⟩ := exists_period φ (FreeGroup ι ⧸ M)
  obtain ⟨P, _, _, hP⟩ := FreeGroup.exists_normal_dvd_sub hf hc (n := c * p)
    (mul_ne_zero hc0 (by exact_mod_cast hp.ne'))
  obtain ⟨j, g', hg'⟩ := h (M ⊓ P) inferInstance inferInstance
  have h1 := hP _ _ g' hg'.2
  rw [ha, show f u + c * j - f v = c * (j - (i - k)) by linear_combination hk] at h1
  obtain ⟨l, hl⟩ := (mul_dvd_mul_iff_left hc0).mp h1
  refine ConjMod.congr ⟨g', hg'.1⟩ ?_
  rw [show j = p * l + (i - k) by linear_combination hl, zpow_add, zpow_mul, zpow_natCast,
    MulAut.mul_apply, hper]

/- The difference of a function along an automorphism. -/
private def step {G : Type*} [Group G] (φ : MulAut G) (f : G → ℤ) (x : G) : ℤ := f (φ x) - f x

private theorem step_zpow {G : Type*} [Group G] (φ : MulAut G) (f : G → ℤ) (u : G) (j : ℤ) :
    step φ f ((φ ^ j) u) = f ((φ ^ (j + 1)) u) - f ((φ ^ j) u) := by
  rw [step, add_comm, zpow_add, zpow_one, MulAut.mul_apply]

private theorem eq_add_mul_of_sub_eq {s : ℤ → ℤ} {c : ℤ} (h : ∀ j, s (j + 1) - s j = c) (j : ℤ) :
    s j = s 0 + c * j := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => linear_combination ih + h i
  | pred i ih =>
    have := h (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    linear_combination ih - this

/- If the iterated differences along `φ` of a polynomial class function vanish on the orbit of `u`
from some order on, and the function is not constant there, one of these differences grows
linearly. -/
private theorem exists_isConj_of_vanishing (h : CloseOrbit φ u v) {d : ℕ} (n : ℕ) :
    ∀ f : FreeGroup ι → ℤ, IsPolynomialMap d f → (∀ x y, IsConj x y → f x = f y) →
      (∃ j : ℤ, step φ f ((φ ^ j) u) ≠ 0) → (∀ j : ℤ, (step φ)^[n] f ((φ ^ j) u) = 0) →
        ∃ j : ℤ, IsConj ((φ ^ j) u) v := by
  induction n with
  | zero =>
    rintro f - - ⟨j, hj⟩ h0
    exact absurd (by rw [step_zpow]; simpa using congrArg₂ (· - ·) (h0 (j + 1)) (h0 j)) hj
  | succ n ih =>
    rintro f hf hc ⟨j, hj⟩ h0
    by_cases hg : ∃ j : ℤ, step φ (step φ f) ((φ ^ j) u) ≠ 0
    · refine ih (step φ f) ((hf.comp φ.toMonoidHom).sub hf) (fun x y hxy => ?_) hg h0
      rw [step, step, hc _ _ hxy,
        hc _ _ (show IsConj (φ x) (φ y) from φ.toMonoidHom.map_isConj hxy)]
    · push Not at hg
      have h1 := eq_add_mul_of_sub_eq (s := fun j => step φ f ((φ ^ j) u)) (c := 0)
        fun j => by rw [← step_zpow, hg]
      simp only [zero_mul, add_zero, zpow_zero, MulAut.one_apply] at h1
      exact exists_isConj_of_linear h hf hc (h1 j ▸ hj) fun j => by
        simpa using eq_add_mul_of_sub_eq (s := fun j => f ((φ ^ j) u)) (c := step φ f u)
          (fun j => by rw [← step_zpow, h1]) j

end Drift

section Weights

variable {G : Type*} [Group G]

/- The iterated differences of `f` along a list of elements. -/
private def differences (f : G → ℤ) : List G → G → ℤ
  | [] => f
  | a :: l => differences (fun x => f (x * a) - f x) l

private theorem differences_append (f : G → ℤ) (l r : List G) :
    differences f (l ++ r) = differences (differences f l) r := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => exact ih _

private theorem differences_add (f g : G → ℤ) (l : List G) (x : G) :
    differences (fun x => f x + g x) l x = differences f l x + differences g l x := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    simp only [differences, add_sub_add_comm]
    exact ih _ _

private theorem differences_comp (f : G → ℤ) (φ : MulAut G) (l : List G) (x : G) :
    differences (fun x => f (φ x)) l x = differences f (l.map φ) (φ x) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [differences, map_mul, List.map_cons]
    exact ih fun x => f (x * φ a) - f x

private theorem differences_step (φ : MulAut G) (f : G → ℤ) (l : List G) (x : G) :
    differences (step φ f) l x = differences f (l.map φ) (φ x) - differences f l x := by
  rw [eq_sub_iff_add_eq, ← differences_comp, ← differences_add]
  exact congrArg (fun g => differences g l x) (funext fun x => sub_add_cancel _ _)

private theorem differences_mul (f : G → ℤ) (l r : List G) (a b x : G) :
    differences f (l ++ (a * b) :: r) x = differences f (l ++ a :: r) x +
      differences f (l ++ b :: r) x + differences f (l ++ b :: a :: r) x := by
  simp only [differences_append, differences, ← differences_add]
  refine congrArg (fun g => differences g r x) (funext fun y => ?_)
  rw [mul_assoc]
  ring

private theorem differences_eq_zero {d : ℕ} {f : G → ℤ} (hf : IsPolynomialMap d f) (l : List G)
    (hl : d ≤ l.length) (x : G) : differences f l x = 0 := by
  induction d generalizing f l with
  | zero =>
    rw [show f = 0 from hf]
    clear hf hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [differences, show (fun y => (0 : G → ℤ) (y * a) - (0 : G → ℤ) y) = 0 from
        funext fun y => sub_self _]
      exact ih
  | succ d ih =>
    cases l with
    | nil => simp at hl
    | cons a l => exact ih (hf a) l (by simpa using hl)

/- The iterated difference of `3 ^ e * f` at `1` along `n` elements is divisible by
`3 ^ (n + k)`. -/
private def Weighted (e : ℕ) (f : G → ℤ) (k : ℕ) : Prop :=
  ∀ l : List G, (3 : ℤ) ^ (l.length + k) ∣ 3 ^ e * differences f l 1

/- If `φ` acts trivially on the homomorphisms to `ℤ / 3`, differences along `φ` raise the
weight. -/
private theorem Weighted.step {φ : MulAut G}
    (hφ : ∀ (χ : G →* Multiplicative (ZMod 3)) (x : G), χ (φ x) = χ x) {e : ℕ} {f : G → ℤ} {k : ℕ}
    (h : Weighted e f k) : Weighted e (step φ f) (k + 1) := by
  -- replace one entry of the list by its image
  have h1 : ∀ (l r : List G) (x : G), (3 : ℤ) ^ ((l ++ x :: r).length + k + 1) ∣
      3 ^ e * differences f (l ++ φ x :: r) 1 - 3 ^ e * differences f (l ++ x :: r) 1 := by
    intro l r x
    let n := (l ++ x :: r).length + k
    have hg : ∀ a, (3 : ℤ) ^ n ∣ 3 ^ e * differences f (l ++ a :: r) 1 := fun a => by
      simpa only [n, List.length_append, List.length_cons] using h (l ++ a :: r)
    choose c hc using hg
    have hadd : ∀ a b, (c (a * b) : ZMod 3) = c a + c b := by
      intro a b
      have hd := h (l ++ b :: a :: r)
      rw [show (l ++ b :: a :: r).length + k = n + 1 by simp [n]; omega, show
        3 ^ e * differences f (l ++ b :: a :: r) 1 = 3 ^ n * (c (a * b) - (c a + c b)) by
          rw [mul_sub, mul_add, ← hc, ← hc, ← hc, differences_mul]; ring, pow_succ,
        mul_dvd_mul_iff_left (by positivity)] at hd
      rw [← Int.cast_add, eq_comm]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (by simpa using hd)
    have he : (c x : ZMod 3) = c (φ x) := congrArg toAdd
      (hφ (MonoidHom.mk' (fun a => ofAdd (c a : ZMod 3)) fun a b => congrArg ofAdd (hadd a b))
        x).symm
    rw [hc, hc x, ← mul_sub, pow_succ]
    exact mul_dvd_mul_left _ (by simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he)
  -- replace all entries of the second part of the list
  have h2 : ∀ r l : List G, (3 : ℤ) ^ ((l ++ r).length + k + 1) ∣
      3 ^ e * differences f (l ++ r.map φ) 1 - 3 ^ e * differences f (l ++ r) 1 := by
    intro r
    induction r with
    | nil => simp
    | cons a r ih =>
      intro l
      have h3 := ih (l ++ [φ a])
      rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at h3
      rw [List.map_cons, ← sub_add_sub_cancel _ (3 ^ e * differences f (l ++ φ a :: r) 1) _]
      exact dvd_add (by simpa only [List.length_append, List.length_cons] using h3) (h1 l r a)
  intro l
  rw [differences_step, map_one, mul_sub, ← add_assoc]
  exact h2 l []

/- If `φ` acts trivially on the homomorphisms to `ℤ / 3`, then `3 ^ d` times the `k`-th iterated
difference along `φ` of a polynomial map of degree less than `d` is divisible by `3 ^ k`. -/
private theorem pow_three_dvd_step {φ : MulAut G}
    (hφ : ∀ (χ : G →* Multiplicative (ZMod 3)) (x : G), χ (φ x) = χ x) {d : ℕ} {f : G → ℤ}
    (hf : IsPolynomialMap d f) (k : ℕ) (x : G) : (3 : ℤ) ^ k ∣ 3 ^ d * (step φ)^[k] f x := by
  have hw : Weighted d ((step φ)^[k] f) k := by
    induction k with
    | zero =>
      intro l
      rcases le_total d l.length with hl | hl
      · simp [differences_eq_zero hf l hl]
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hl) _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.step hφ
  have h0 : (3 : ℤ) ^ k ∣ 3 ^ d * (step φ)^[k] f 1 := by simpa [differences] using hw []
  have h1 : (3 : ℤ) ^ (1 + k) ∣ 3 ^ d * ((step φ)^[k] f x - (step φ)^[k] f 1) := by
    simpa [differences] using hw [x]
  rw [mul_sub] at h1
  exact (dvd_sub_left h0).mp ((pow_dvd_pow (3 : ℤ) (by omega)).trans h1)

end Weights

section Archimedean

open Filter NumberField

/- Infinitely many powers of finitely many complex numbers other than `1` keep a common distance
from `1`. -/
private theorem frequently_gap {I : Type*} [Finite I] (z : I → ℂ) (hz : ∀ i, z i ≠ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop, 0 < n ∧ ∀ i, ε ≤ ‖z i ^ n - 1‖ := by
  classical
  have := Fintype.ofFinite I
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, 2 * ε ≤ ‖z i - 1‖ ∧ (‖z i‖ ≠ 1 → ε ≤ |‖z i‖ - 1|) := by
    refine eventually_all.mpr fun i => ?_
    have h (c : ℝ) (hc : 0 < c) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ c :=
      eventually_of_mem (Ioo_mem_nhdsGT hc) fun ε h => h.2.le
    refine ((h _ (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz i))))).mono
      fun ε h => by linarith).and ?_
    by_cases hi : ‖z i‖ = 1
    · simp [hi]
    · exact (h _ (abs_pos.mpr (sub_ne_zero.mpr hi))).mono fun ε h _ => h
  obtain ⟨ε, hε, h⟩ := (eventually_mem_nhdsWithin.and h1).exists
  change 0 < ε at hε
  let x : I → Circle := fun i => if hi : ‖z i‖ = 1 then
    ⟨z i, mem_sphere_zero_iff_norm.mpr hi⟩ else 1
  have hx := (mapClusterPt_iff_frequently.mp (mapClusterPt_self_atTop_pow x))
    _ (Metric.ball_mem_nhds x hε)
  refine ⟨ε, hε, (hx.and_eventually (eventually_gt_atTop 0)).mono fun n hn => ⟨hn.2, fun i => ?_⟩⟩
  by_cases hi : ‖z i‖ = 1
  · have h2 := (dist_le_pi_dist (x ^ n) x i).trans_lt hn.1
    have h3 : ‖z i ^ n - z i‖ < ε := by
      have h3 : dist ((x i ^ n : Circle) : ℂ) (x i) < ε := h2
      rwa [Circle.coe_pow, dist_eq_norm, show (x i : ℂ) = z i by simp [x, hi]] at h3
    have h4 := norm_sub_le (z i ^ n - 1) (z i ^ n - z i)
    rw [sub_sub_sub_cancel_left] at h4
    linarith [(h i).1]
  · have h2 := abs_norm_sub_norm_le (z i ^ n) 1
    rw [norm_one, norm_pow] at h2
    refine ((h i).2 hi).trans (le_trans ?_ h2)
    rcases le_total ‖z i‖ 1 with hl | hl
    · have := pow_le_of_le_one (norm_nonneg (z i)) hl hn.2.ne'
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have := le_self_pow₀ hl hn.2.ne'
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/- If `a * x ^ j - b = (x ^ n - 1) * u` with `j ≤ n`, then `u` is bounded in terms of `a`, `b` and
the distance of `x ^ n` from `1`. -/
private theorem norm_le_of_gap {x a b u : ℂ} {n j : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hn : ε ≤ ‖x ^ n - 1‖) (hj : j ≤ n) (he : a * x ^ j - b = (x ^ n - 1) * u) :
    ‖u‖ ≤ ‖a‖ + (‖a‖ + ‖b‖) / ε := by
  have h1 : ‖x‖ ^ j ≤ ‖x ^ n - 1‖ + 1 := by
    rcases le_total ‖x‖ 1 with hx | hx
    · exact (pow_le_one₀ (norm_nonneg _) hx).trans (le_add_of_nonneg_left (norm_nonneg _))
    · have h := norm_sub_norm_le (x ^ n) (1 : ℂ)
      rw [norm_one, norm_pow] at h
      exact (pow_le_pow_right₀ hx hj).trans (by linarith)
  have h2 := norm_sub_le (a * x ^ j) b
  rw [he, norm_mul, norm_mul, norm_pow] at h2
  rw [← sub_le_iff_le_add', le_div_iff₀ hε]
  by_cases h3 : ‖u‖ ≤ ‖a‖
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h3) hε.le).trans (by positivity)
  have h4 := mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr (le_of_not_ge h3))
  nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg a)]

/- If `1 < ‖x‖`, this equation with `2 * j ≤ n` and a given `u ≠ 0` fails for all large `n`. -/
private theorem eventually_ne_of_small {x a b u : ℂ} (hx : 1 < ‖x‖) (hu : u ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, 2 * j ≤ n → a * x ^ j - b ≠ (x ^ n - 1) * u := by
  have hpos := norm_pos_iff.mpr hu
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_pow_atTop_atTop_of_one_lt hx).eventually
    (eventually_gt_atTop ((‖a‖ + ‖b‖ + ‖u‖) / ‖u‖)))
  filter_upwards [eventually_ge_atTop (2 * M)] with n hn
  intro j hj he
  have h0 := hM (n - j) (by omega)
  change _ < ‖x‖ ^ (n - j) at h0
  rw [div_lt_iff₀ hpos] at h0
  have h1 := mul_lt_mul_of_pos_right h0 (pow_pos (by linarith : 0 < ‖x‖) j)
  rw [mul_right_comm (‖x‖ ^ (n - j)), ← pow_add, Nat.sub_add_cancel (by omega)] at h1
  have h2 := norm_sub_le (a * x ^ j) b
  rw [he, norm_mul, norm_mul, norm_pow] at h2
  have h3 := norm_sub_norm_le (x ^ n) (1 : ℂ)
  rw [norm_pow, norm_one] at h3
  nlinarith [mul_le_mul_of_nonneg_right h3 hpos.le,
    mul_le_mul_of_nonneg_left (one_le_pow₀ (n := j) hx.le) (by positivity : 0 ≤ ‖b‖ + ‖u‖)]

variable {K : Type*} [Field K] [NumberField K] {t a b : K}

/- If `a * t ^ j - b` is a multiple `(t ^ n - 1) * u` with `j ≤ n / 2` and `u` integral, then
`u = 0`, for the large `n` such that no conjugate of `t ^ n` is close to `1`. -/
private theorem eventually_eq_zero (σ : K →+* ℂ) (ht : 1 < ‖σ t‖) {ε : ℝ} (hε : 0 < ε) (a b : K) :
    ∀ᶠ n : ℕ in atTop, (∀ τ : K →+* ℂ, ε ≤ ‖τ t ^ n - 1‖) →
      ∀ j : ℕ, 2 * j ≤ n → ∀ u : K, IsIntegral ℤ u →
        a * t ^ j - b = (t ^ n - 1) * u → u = 0 := by
  classical
  obtain ⟨B, hB⟩ := (Set.finite_range (fun τ : K →+* ℂ =>
    ‖τ a‖ + (‖τ a‖ + ‖τ b‖) / ε)).exists_le
  let S := {u : K | IsIntegral ℤ u ∧ ∀ τ : K →+* ℂ, ‖τ u‖ ≤ B}
  have : Finite S := (Embeddings.finite_of_norm_le K ℂ B).to_subtype
  have hh : ∀ᶠ n : ℕ in atTop, ∀ u : S, u.val ≠ 0 → ∀ j : ℕ, 2 * j ≤ n →
      σ a * σ t ^ j - σ b ≠ (σ t ^ n - 1) * σ u.val := by
    refine eventually_all.mpr fun u => ?_
    by_cases he : u.val = 0
    · simp [he]
    · exact (eventually_ne_of_small ht (by simpa using σ.injective.ne he)).mono fun n hn _ => hn
  filter_upwards [hh] with n hn
  intro hgap j hj u hu he
  by_contra hne
  refine hn ⟨u, hu, fun τ => ?_⟩ hne j hj (by simpa using congrArg σ he)
  exact (norm_le_of_gap (j := j) hε (hgap τ) (by omega) (by simpa using congrArg τ he)).trans
    (hB _ ⟨τ, rfl⟩)

/- If, for every `n > 0`, some term `a * t ^ r` with `r < n` differs from `b` by an integral
multiple of `t ^ n - 1`, then `b` is a term of the geometric progression. -/
private theorem exists_zpow_of_forall_pow_sub_one (σ : K →+* ℂ) (ht : 1 < ‖σ t‖)
    (h : ∀ n : ℕ, 0 < n → ∃ r : ℕ, r < n ∧ ∃ u : K, IsIntegral ℤ u ∧
      a * t ^ r - b = (t ^ n - 1) * u)
    (ht' : IsIntegral ℤ t) (ha : IsIntegral ℤ a) : ∃ j : ℤ, a * t ^ j = b := by
  have ht1 : t ≠ 1 := by intro he; simp [he] at ht
  have ht0 : t ≠ 0 := by intro he; norm_num [he] at ht
  obtain ⟨ε, hε, he⟩ := frequently_gap (fun τ : K →+* ℂ => τ t) fun τ => by
    simpa using τ.injective.ne ht1
  obtain ⟨n, ⟨hn, hg⟩, h1, h2⟩ := (he.and_eventually
    ((eventually_eq_zero σ ht hε a b).and (eventually_eq_zero σ ht hε b a))).exists
  obtain ⟨r, hr, u, hu, heq⟩ := h n hn
  by_cases hs : 2 * r ≤ n
  · refine ⟨r, ?_⟩
    rw [h1 hg r hs u hu heq, mul_zero, sub_eq_zero] at heq
    rwa [zpow_natCast]
  · let j := n - r
    have hu' : IsIntegral ℤ (a - t ^ j * u) := ha.sub ((ht'.pow j).mul hu)
    have heq' : b * t ^ j - a = (t ^ n - 1) * (a - t ^ j * u) := by
      rw [show b = a * t ^ r - (t ^ n - 1) * u by linear_combination -heq]
      have hpow : t ^ r * t ^ j = t ^ n := by rw [← pow_add, Nat.add_sub_of_le hr.le]
      linear_combination a * hpow
    rw [h2 hg j (by dsimp only [j]; omega) _ hu' heq', mul_zero, sub_eq_zero] at heq'
    exact ⟨-(j : ℤ), by rw [zpow_neg, zpow_natCast, ← heq', mul_inv_cancel_right₀
      (pow_ne_zero _ ht0)]⟩

end Archimedean

section Algebraic

open NumberField

/- An algebraic number `t ≠ 1` with `(t - 1) / 3` integral has a conjugate outside the unit
disc. -/
private theorem exists_one_lt_norm {K : Type*} [Field K] [NumberField K]
    {t : K} (ht : t ≠ 1) (hint : IsIntegral ℤ ((t - 1) / 3)) :
    ∃ σ : K →+* ℂ, 1 < ‖σ t‖ := by
  by_contra! hn
  have h : ∀ σ : K →+* ℂ, ‖σ ((t - 1) / 3)‖ < 1 := by
    intro σ
    rw [map_div₀, map_sub, map_one, map_ofNat, norm_div]
    have hle := norm_sub_le (σ t) 1
    rw [norm_one] at hle
    norm_num
    linarith [hn σ]
  obtain ⟨n, hn, he⟩ := Embeddings.pow_eq_one_of_norm_le_one K ℂ
    (div_ne_zero (sub_ne_zero.mpr ht) (by norm_num)) hint (fun σ => (h σ).le)
  let σ : K →+* ℂ := Classical.choice inferInstance
  have hx := congrArg (fun a => ‖σ a‖) he
  simp only [map_pow, norm_pow, map_one, norm_one] at hx
  exact (pow_lt_one₀ (norm_nonneg _) (h σ) hn.ne').ne hx

/- Such a number is not a root of unity. -/
private theorem pow_ne_one_of_isIntegral {K : Type*} [Field K] [NumberField K] {t : K} (ht : t ≠ 1)
    (hint : IsIntegral ℤ ((t - 1) / 3)) {n : ℕ} (hn : 0 < n) : t ^ n ≠ 1 := by
  obtain ⟨σ, hσ⟩ := exists_one_lt_norm ht hint
  intro he
  have h := congrArg (fun z => ‖σ z‖) he
  simp only [map_pow, map_one, norm_one, norm_pow] at h
  exact (one_lt_pow₀ hσ hn.ne').ne h.symm

private theorem exists_intCast_mul_isIntegral {E : Type*} [Field E] [CharZero E]
    [Algebra.IsAlgebraic ℚ E] (x : E) : ∃ n : ℤ, n ≠ 0 ∧ IsIntegral ℤ ((n : E) * x) := by
  obtain ⟨n, hn, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  exact ⟨n, hn, by simpa only [zsmul_eq_mul] using hi⟩

/- A geometric progression `a * t ^ j` is closed for the congruences modulo all integers. -/
private theorem exists_zpow_of_congruences {K : Type*} [Field K] [NumberField K] (t a b : K)
    (ht1 : t ≠ 1) (ht : IsIntegral ℤ t) (ht3 : IsIntegral ℤ ((t - 1) / 3)) (ha : IsIntegral ℤ a)
    (h : ∀ m : ℤ, m ≠ 0 → ∃ i : ℕ, IsIntegral ℤ ((a * t ^ i - b) / m)) :
    ∃ j : ℤ, a * t ^ j = b := by
  obtain ⟨σ, hσ⟩ := exists_one_lt_norm ht1 ht3
  refine exists_zpow_of_forall_pow_sub_one σ hσ (fun n hn => ?_) ht ha
  have h0 : t ^ n - 1 ≠ 0 := sub_ne_zero.mpr (pow_ne_one_of_isIntegral ht1 ht3 hn)
  obtain ⟨m, hm, hmi⟩ := exists_intCast_mul_isIntegral (t ^ n - 1)⁻¹
  obtain ⟨i, hi⟩ := h m hm
  have hw : IsIntegral ℤ (∑ k ∈ Finset.range (i / n), (t ^ n) ^ k) :=
    IsIntegral.sum _ fun k _ => (ht.pow n).pow k
  refine ⟨i % n, Nat.mod_lt i hn, _, (hi.mul hmi).sub ((ha.mul (ht.pow (i % n))).mul hw), ?_⟩
  have hg := mul_geom_sum (t ^ n) (i / n)
  have he : t ^ i = t ^ (i % n) * (t ^ n) ^ (i / n) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have hm0 : (m : K) ≠ 0 := by exact_mod_cast hm
  rw [mul_sub, he]
  field_simp
  linear_combination a * t ^ (i % n) * hg

section Closure

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsAlgebraic ℚ E]

/- Finitely many algebraic numbers lie in a number field. -/
private theorem exists_numberField (S : Set E) (hS : S.Finite) :
    ∃ L : IntermediateField ℚ E, NumberField L ∧ S ⊆ L := by
  have := hS.to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := S)
    fun x _ => Algebra.IsIntegral.isIntegral x
  exact ⟨_, .of_module_finite ℚ _, IntermediateField.subset_adjoin ℚ S⟩

/- If `t ≠ 1` and `(t - 1) / 3` is integral, then the integral powers of `t` are distinct. -/
private theorem zpow_injective {t : E} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (ht3 : IsIntegral ℤ ((t - 1) / 3)) : Function.Injective fun j : ℤ => t ^ j := by
  obtain ⟨L, _, hL⟩ := exists_numberField {t} (Set.finite_singleton t)
  let x : L := ⟨t, hL rfl⟩
  have hx3 : IsIntegral ℤ ((x - 1) / 3) :=
    (isIntegral_algebraMap_iff (A := L) (B := E)).mp (by simpa [x])
  have h : ∀ n : ℕ, 0 < n → t ^ n ≠ 1 := fun n hn he =>
    pow_ne_one_of_isIntegral (fun h => ht1 (congrArg Subtype.val h)) hx3 hn
      (Subtype.ext (by simpa [x]))
  have h' : ∀ i j : ℤ, i < j → t ^ i ≠ t ^ j := fun i j hij he => by
    refine h (j - i).toNat (by omega) ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ ht0, he,
      div_self (zpow_ne_zero _ ht0)]
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  exacts [absurd he (h' i j hij), hij, absurd he.symm (h' j i hij)]

/- The preceding result on geometric progressions, for the ratio `t ^ p` and for numbers in an
algebraic extension of the rational numbers. -/
private theorem exists_pow_zpow_of_congruences {t a b : E} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (ht : IsIntegral ℤ t) (ht3 : IsIntegral ℤ ((t - 1) / 3)) (ha : IsIntegral ℤ a) {p : ℕ}
    (hp : 0 < p) (h : ∀ m : ℤ, m ≠ 0 → ∃ i : ℕ, IsIntegral ℤ ((a * (t ^ p) ^ i - b) / m)) :
    ∃ j : ℤ, a * (t ^ p) ^ j = b := by
  obtain ⟨L, _, hS⟩ := exists_numberField {t, a, b} (Set.toFinite _)
  have hL (w : L) : IsIntegral ℤ w.val ↔ IsIntegral ℤ w :=
    isIntegral_algebraMap_iff (A := L) (B := E)
  let x : L := ⟨t, hS (by simp)⟩
  let y : L := ⟨a, hS (by simp)⟩
  let z : L := ⟨b, hS (by simp)⟩
  have hx : IsIntegral ℤ x := (hL x).mp ht
  have hx3 : IsIntegral ℤ ((x - 1) / 3) := (hL _).mp (by simpa [x])
  have hp3 : IsIntegral ℤ ((x ^ p - 1) / 3) := by
    rw [← mul_geom_sum, mul_div_right_comm]
    exact hx3.mul (IsIntegral.sum _ fun k _ => hx.pow k)
  have hp1 : x ^ p ≠ 1 := fun he => hp.ne' (by
    have := zpow_injective ht0 ht1 ht3 (a₁ := p) (a₂ := 0) (by
      simpa [x] using congrArg Subtype.val he)
    exact_mod_cast this)
  obtain ⟨j, hj⟩ := exists_zpow_of_congruences (x ^ p) y z hp1 (hx.pow p) hp3 ((hL y).mp ha)
    fun m hm => (h m hm).imp fun i hi => (hL _).mp (by simpa [x, y, z] using hi)
  have hj' := congrArg (algebraMap L E) hj
  rw [map_mul, map_zpow₀, map_pow] at hj'
  exact ⟨j, hj'⟩

end Closure

end Algebraic

section Sequences

/- An endomorphism of a finite-dimensional space is nilpotent or has an eigenvalue other than
zero. -/
private theorem isNilpotent_or_exists_eigenvector {E V : Type*} [Field E] [IsAlgClosed E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] (T : Module.End E V) :
    IsNilpotent T ∨ ∃ (c : E) (w : V), c ≠ 0 ∧ w ≠ 0 ∧ T w = c • w := by
  by_contra! h
  refine h.1 (T.isNilpotent_iff_charpoly.mpr ?_)
  have h0 : ∀ c ∈ T.charpoly.roots, c = 0 := by
    intro c hc
    by_contra hc0
    obtain ⟨w, hw⟩ := (Module.End.hasEigenvalue_iff_isRoot_charpoly T c |>.mpr
      (Polynomial.isRoot_of_mem_roots hc)).exists_hasEigenvector
    exact h.2 c w hc0 hw.2 hw.apply_eq_smul
  have hs := IsAlgClosed.splits T.charpoly
  rw [hs.eq_prod_roots_of_monic T.charpoly_monic, Multiset.eq_replicate.mpr ⟨rfl, h0⟩]
  simp [← hs.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]

variable {ι : Type*} {φ : MulAut (FreeGroup ι)} {u v : FreeGroup ι} {d : ℕ}
  {E : Type*} [Field E]

/- The difference operator on sequences. -/
private def shift (E : Type*) [Field E] : Module.End E (ℤ → E) :=
  LinearMap.funLeft E E (· + 1) - LinearMap.id

/- The space spanned by the values of the polynomial class functions along the orbit of `u`. -/
private def sequences (E : Type*) [Field E] (d : ℕ) (φ : MulAut (FreeGroup ι)) (u : FreeGroup ι) :
    Submodule E (ℤ → E) :=
  Submodule.span E {s | ∃ f : FreeGroup ι → ℤ, IsPolynomialMap d f ∧
    (∀ x y, IsConj x y → f x = f y) ∧ s = fun j => (f ((φ ^ j) u) : E)}

private theorem finite_sequences [Finite ι] : FiniteDimensional E (sequences E d φ u) := by
  have := finiteDimensional_span_isPolynomialMap (ι := ι) d E
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span E {f : FreeGroup ι → E |
    IsPolynomialMap d f}).map (LinearMap.funLeft E E fun j : ℤ => (φ ^ j) u))
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨f, hf, -, rfl⟩
  exact ⟨fun x => (f x : E), Submodule.subset_span (hf.map (Int.castAddHom E)), rfl⟩

private theorem shift_pow (f : FreeGroup ι → ℤ) (k : ℕ) :
    (shift E ^ k) (fun j => (f ((φ ^ j) u) : E)) = fun j => ((step φ)^[k] f ((φ ^ j) u) : E) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
    exact funext fun j => by rw [step_zpow, Int.cast_sub]; rfl

private theorem shift_mem (s : ℤ → E) (hs : s ∈ sequences E d φ u) :
    shift E s ∈ sequences E d φ u := by
  refine (Submodule.span_le (p := (sequences E d φ u).comap (shift E))).mpr ?_ hs
  rintro _ ⟨f, hf, hc, rfl⟩
  refine Submodule.subset_span ⟨step φ f, (hf.comp φ.toMonoidHom).sub hf, fun x y h => ?_, ?_⟩
  · rw [step, step, hc _ _ h, hc _ _ (show IsConj (φ x) (φ y) from φ.toMonoidHom.map_isConj h)]
  · simpa using shift_pow (E := E) f 1

/- Unless the orbit of `u` meets the class of `v`, a polynomial class function that is not constant
along the orbit leads to a geometric progression in the space of sequences. -/
private theorem exists_zpow_mem [Finite ι] [CharZero E] [IsAlgClosed E] (h : CloseOrbit φ u v)
    (hn : ¬ ∃ j : ℤ, IsConj ((φ ^ j) u) v) {f : FreeGroup ι → ℤ} (hf : IsPolynomialMap d f)
    (hc : ∀ x y, IsConj x y → f x = f y) (hne : ∃ j : ℤ, step φ f ((φ ^ j) u) ≠ 0) :
    ∃ t : E, t ≠ 0 ∧ t ≠ 1 ∧ (fun j : ℤ => t ^ j) ∈ sequences E d φ u := by
  have := finite_sequences (E := E) (d := d) (φ := φ) (u := u)
  rcases isNilpotent_or_exists_eigenvector ((shift E).restrict (shift_mem (d := d) (φ := φ)
    (u := u))) with ⟨n, h0⟩ | ⟨c, w, hc0, hw, he⟩
  · refine absurd (exists_isConj_of_vanishing h n f hf hc hne fun j => ?_) hn
    rw [Module.End.pow_restrict] at h0
    have h1 := congrArg Subtype.val (LinearMap.congr_fun h0
      ⟨_, Submodule.subset_span ⟨f, hf, hc, rfl⟩⟩)
    have h2 := congrFun ((shift_pow f n).symm.trans h1) j
    exact Int.cast_eq_zero (α := E) |>.mp h2
  · have h1 : ∀ j, w.val (j + 1) = (c + 1) * w.val j := fun j => by
      have h := congrFun (congrArg Subtype.val he) j
      change w.val (j + 1) - w.val j = c * w.val j at h
      linear_combination h
    have ht : c + 1 ≠ 0 := fun h => hw (Subtype.ext (funext fun j => by
      have := h1 (j - 1)
      rwa [h, zero_mul, sub_add_cancel] at this))
    have h2 : ∀ j, w.val j = (c + 1) ^ j * w.val 0 := fun j => by
      induction j using Int.induction_on with
      | zero => simp
      | succ i ih => rw [h1, ih, zpow_add_one₀ ht]; ring
      | pred i ih =>
        apply mul_left_cancel₀ ht
        rw [← h1, sub_add_cancel, ih, ← mul_assoc, ← zpow_one_add₀ ht, add_sub_cancel]
    have h3 : w.val 0 ≠ 0 := fun h =>
      hw (Subtype.ext (funext fun j => by rw [h2, h, mul_zero]; rfl))
    refine ⟨c + 1, ht, by simpa using hc0, ?_⟩
    rw [show (fun j => (c + 1) ^ j) = (w.val 0)⁻¹ • w.val from funext fun j => by
      rw [Pi.smul_apply, h2 j, smul_eq_mul]; field_simp]
    exact Submodule.smul_mem _ _ w.2

/- The terms of the sequence, and its differences divided by powers of three, lie in a finitely
generated group. -/
private def HasLattice (s : ℤ → E) : Prop :=
  ∃ M : Submodule ℤ E, M.FG ∧ ∀ k : ℕ, s k ∈ M ∧ (shift E ^ k) s 0 / 3 ^ k ∈ M

/- If `φ` acts trivially on the homomorphisms to `ℤ / 3`, every sequence of the space has this
property. -/
private theorem hasLattice_of_mem [CharZero E]
    (hφ : ∀ (χ : FreeGroup ι →* Multiplicative (ZMod 3)) (x : FreeGroup ι), χ (φ x) = χ x)
    {s : ℤ → E} (hs : s ∈ sequences E d φ u) : HasLattice s := by
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨f, hf, -, rfl⟩ := hs
    refine ⟨Submodule.span ℤ {((3 : E) ^ d)⁻¹}, Submodule.fg_span_singleton _, fun k => ⟨?_, ?_⟩⟩
    · refine Submodule.mem_span_singleton.mpr ⟨f ((φ ^ (k : ℤ)) u) * 3 ^ d, ?_⟩
      rw [zsmul_eq_mul]
      push_cast
      field_simp
    · obtain ⟨c, hc⟩ := pow_three_dvd_step hφ hf k u
      refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
      rw [shift_pow, zsmul_eq_mul]
      have hc' : (3 : E) ^ d * ((step φ)^[k] f u : ℤ) = 3 ^ k * c := by exact_mod_cast hc
      simp only [zpow_zero, MulAut.one_apply]
      field_simp
      linear_combination -hc'
  | zero => exact ⟨⊥, Submodule.fg_bot, fun k => by simp⟩
  | add s t _ _ hs ht =>
    obtain ⟨M, hM, hs⟩ := hs
    obtain ⟨N, hN, ht⟩ := ht
    refine ⟨M ⊔ N, hM.sup hN, fun k => ⟨Submodule.add_mem_sup (hs k).1 (ht k).1, ?_⟩⟩
    rw [map_add, Pi.add_apply, add_div]
    exact Submodule.add_mem_sup (hs k).2 (ht k).2
  | smul c s _ hs =>
    obtain ⟨M, hM, hs⟩ := hs
    refine ⟨M.map (LinearMap.mulLeft ℤ c), hM.map _, fun k => ⟨⟨_, (hs k).1, rfl⟩, ?_⟩⟩
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    exact ⟨_, (hs k).2, rfl⟩

private theorem isIntegral_of_pow_mem {x : E} {M : Submodule ℤ E} (hM : M.FG)
    (hx : ∀ k : ℕ, x ^ k ∈ M) : IsIntegral ℤ x := by
  have hle : (Algebra.adjoin ℤ {x}).toSubmodule ≤ M := by
    rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hx k
  exact IsIntegral.of_mem_of_fg _ (hM.of_le hle) _ (Algebra.self_mem_adjoin_singleton ℤ x)

/- If a geometric progression with ratio `t` has this property, then `t` and `(t - 1) / 3` are
integral. -/
private theorem isIntegral_of_hasLattice {t : E} (ht0 : t ≠ 0) (h : HasLattice fun j : ℤ => t ^ j) :
    IsIntegral ℤ t ∧ IsIntegral ℤ ((t - 1) / 3) := by
  obtain ⟨M, hM, h⟩ := h
  have hs : ∀ k : ℕ, (shift E ^ k) (fun j : ℤ => t ^ j) = fun j => (t - 1) ^ k * t ^ j := by
    intro k
    induction k with
    | zero => exact funext fun j => by simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      refine funext fun j => ?_
      change (t - 1) ^ k * t ^ (j + 1) - (t - 1) ^ k * t ^ j = _
      rw [zpow_add_one₀ ht0]
      ring
  exact ⟨isIntegral_of_pow_mem hM fun k => by simpa using (h k).1,
    isIntegral_of_pow_mem hM fun k => by simpa [hs, div_pow] using (h k).2⟩

/- For suitable `a ≠ 0` and `b`, conjugacy of `(φ ^ j) u` and `v` in a finite quotient makes
`a * s j` congruent to `b`, for any given modulus. -/
private theorem exists_congruences [Finite ι] [CharZero E] [Algebra.IsAlgebraic ℚ E] {s : ℤ → E}
    (hs : s ∈ sequences E d φ u) (v : FreeGroup ι) :
    ∃ a b : E, a ≠ 0 ∧ IsIntegral ℤ a ∧ ∀ m : ℤ, m ≠ 0 →
      ∃ N : Subgroup (FreeGroup ι), N.Normal ∧ N.FiniteIndex ∧
        ∀ j : ℤ, ConjMod N ((φ ^ j) u) v → IsIntegral ℤ ((a * s j - b) / m) := by
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨f, hf, hc, rfl⟩ := hs
    refine ⟨1, f v, one_ne_zero, isIntegral_one, fun m hm => ?_⟩
    obtain ⟨N, hN, hfN, hd⟩ := FreeGroup.exists_normal_dvd_sub hf hc hm
    refine ⟨N, hN, hfN, fun j ⟨g, hg⟩ => ?_⟩
    obtain ⟨z, hz⟩ := hd _ _ g hg
    rw [one_mul, ← Int.cast_sub, hz, Int.cast_mul, mul_div_cancel_left₀ _
      (by exact_mod_cast hm : (m : E) ≠ 0)]
    exact isIntegral_intCast z
  | zero =>
    exact ⟨1, 0, one_ne_zero, isIntegral_one, fun m _ => ⟨⊤, inferInstance, inferInstance,
      fun j _ => by simpa using (isIntegral_zero : IsIntegral ℤ (0 : E))⟩⟩
  | add s t _ _ hs ht =>
    obtain ⟨a, b, ha, hia, h⟩ := hs
    obtain ⟨a', b', ha', hia', h'⟩ := ht
    refine ⟨a * a', a' * b + a * b', mul_ne_zero ha ha', hia.mul hia', fun m hm => ?_⟩
    obtain ⟨N, _, _, hN⟩ := h m hm
    obtain ⟨M, _, _, hM⟩ := h' m hm
    refine ⟨N ⊓ M, inferInstance, inferInstance, fun j ⟨g, hg⟩ => ?_⟩
    convert (hia'.mul (hN j ⟨g, hg.1⟩)).add (hia.mul (hM j ⟨g, hg.2⟩)) using 1
    rw [Pi.add_apply]
    ring
  | smul c s _ hs =>
    obtain ⟨a, b, ha, hia, h⟩ := hs
    obtain ⟨n, hn, hi⟩ := exists_intCast_mul_isIntegral c
    refine ⟨n * a, n * c * b, mul_ne_zero (by exact_mod_cast hn) ha,
      (isIntegral_intCast n).mul hia, fun m hm => ?_⟩
    obtain ⟨N, hN, hfN, h⟩ := h m hm
    refine ⟨N, hN, hfN, fun j hj => ?_⟩
    convert hi.mul (h j hj) using 1
    rw [Pi.smul_apply, smul_eq_mul]
    ring

end Sequences

section Main

variable {ι : Type*} [Finite ι] {φ : MulAut (FreeGroup ι)} {u v : FreeGroup ι}

private theorem CloseOrbit.exists_nat (h : CloseOrbit φ u v) (N : Subgroup (FreeGroup ι))
    [N.Normal] [N.FiniteIndex] : ∃ j : ℕ, ConjMod N ((φ ^ j) u) v := by
  obtain ⟨p, hp, hper⟩ := exists_period φ (FreeGroup ι ⧸ N)
  obtain ⟨i, hi⟩ := h N inferInstance inferInstance
  refine ⟨(i % p).toNat, hi.congr ?_⟩
  have h0 := Int.emod_nonneg i (by omega : (p : ℤ) ≠ 0)
  conv_lhs => rw [← Int.emod_add_mul_ediv i p, add_comm, zpow_add, zpow_mul, zpow_natCast,
    MulAut.mul_apply, hper]
  rw [← zpow_natCast φ, Int.toNat_of_nonneg h0]

/- The main result for an automorphism that acts trivially on the homomorphisms to `ℤ / 3`. -/
private theorem exists_isConj_of_trivial_mod_three
    (hφ : ∀ (χ : FreeGroup ι →* Multiplicative (ZMod 3)) (x : FreeGroup ι), χ (φ x) = χ x)
    (h : CloseOrbit φ u v) : ∃ j : ℤ, IsConj ((φ ^ j) u) v := by
  by_contra hn
  by_cases hfix : IsConj (φ u) u
  · -- the whole orbit lies in the class of `u`
    let S : Subgroup (MulAut (FreeGroup ι)) := {
      carrier := {ψ | IsConj (ψ u) u}
      one_mem' := IsConj.refl u
      mul_mem' := fun {ψ ψ'} h h' => (ψ.toMonoidHom.map_isConj h').trans h
      inv_mem' := fun {ψ} h => by
        have h' : IsConj (ψ⁻¹ u) (ψ⁻¹ (ψ u)) := (ψ⁻¹).toMonoidHom.map_isConj h.symm
        rwa [MulAut.inv_apply_self] at h' }
    refine hn ⟨0, FreeGroup.isConjugacySeparable ι _ _ fun N hN hfN => ?_⟩
    obtain ⟨j, g, hg⟩ := h N hN hfN
    obtain ⟨k, hk⟩ := isConj_iff.mp (S.zpow_mem hfix j).symm
    exact ⟨g * k, by simpa [← hk, mul_assoc] using hg⟩
  obtain ⟨d, f, hf, hc, hne⟩ := FreeGroup.exists_isPolynomialMap_ne hfix
  obtain ⟨t, ht0, ht1, hs⟩ := exists_zpow_mem (E := AlgebraicClosure ℚ) h hn hf hc
    ⟨0, by simpa [step, sub_eq_zero] using hne⟩
  obtain ⟨hi, hi3⟩ := isIntegral_of_hasLattice ht0 (hasLattice_of_mem hφ hs)
  obtain ⟨a, b, ha, hia, hab⟩ := exists_congruences hs v
  have key : ∀ N : Subgroup (FreeGroup ι), N.Normal → N.FiniteIndex →
      ∃ j : ℤ, a * t ^ j = b ∧ ConjMod N ((φ ^ j) u) v := by
    intro N hN hfN
    obtain ⟨p, hp, hper⟩ := exists_period φ (FreeGroup ι ⧸ N)
    obtain ⟨r, hr⟩ := h.pow hp
    obtain ⟨j, hj⟩ := exists_pow_zpow_of_congruences (a := a * t ^ r) (b := b) ht0 ht1 hi hi3
      (hia.mul (hi.pow r)) hp fun m hm => by
        obtain ⟨M, _, _, hM⟩ := hab m hm
        obtain ⟨i, hi⟩ := hr.exists_nat M
        refine ⟨i, ?_⟩
        convert hM (p * i + r) (by
          rwa [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast,
            MulAut.mul_apply]) using 3
        rw [zpow_add₀ ht0, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast]
        ring
    refine ⟨p * j + r, ?_, ?_⟩
    · rw [zpow_add₀ ht0, zpow_mul, zpow_natCast, zpow_natCast, ← hj]
      ring
    · obtain ⟨i, hi⟩ := hr N hN hfN
      refine hi.congr ?_
      rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, MulAut.mul_apply, hper, hper]
  obtain ⟨j, hj, -⟩ := key ⊤ inferInstance inferInstance
  refine hn ⟨j, FreeGroup.isConjugacySeparable ι _ _ fun N hN hfN => ?_⟩
  obtain ⟨i, hi', hc'⟩ := key N hN hfN
  obtain rfl := zpow_injective ht0 ht1 hi3 (mul_left_cancel₀ ha (hi'.trans hj.symm))
  exact hc'

end Main

/-- **Orbits of conjugacy classes under an automorphism of a free group of finite rank are detected
in finite quotients.** Let $\varphi$ be an automorphism of a free group $F$ of finite rank, and let
$u, v \in F$. Suppose that for every normal subgroup $N$ of finite index in $F$ there is an integer
$j$, which may depend on $N$, such that the images of $\varphi^j(u)$ and $v$ in $F/N$ are conjugate.
Then there is an integer $j$ such that $\varphi^j(u)$ and $v$ are conjugate in $F$. -/
public theorem FreeGroup.exists_isConj_zpow_apply {ι : Type*} [Finite ι]
    (φ : MulAut (FreeGroup ι)) {u v : FreeGroup ι}
    (h : ∀ N : Subgroup (FreeGroup ι), N.Normal → N.FiniteIndex →
      ∃ (j : ℤ) (g : FreeGroup ι), g * (φ ^ j) u * g⁻¹ * v⁻¹ ∈ N) :
    ∃ j : ℤ, IsConj ((φ ^ j) u) v := by
  obtain ⟨m, hm, hper⟩ := exists_period φ (Multiplicative (ZMod 3))
  obtain ⟨r, hr⟩ := CloseOrbit.pow h hm
  obtain ⟨j, hj⟩ := exists_isConj_of_trivial_mod_three (fun χ x => by simpa using hper χ 1 x) hr
  exact ⟨m * j + r, by rwa [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, MulAut.mul_apply]⟩
