/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.GroupTheory.GroupAction.Hom

/-!
# Polynomials in the shifts of unknowns

`MPolynomial M A ι` is the ring of polynomials over `A` in the shifted unknowns `σ^u(X_i)`, for
`u : M` and `i : ι`, with its action of the monoid `M`. The shift acts on coefficients as well as
on indeterminates; it is not merely a renaming of variables. For a fixed equivariant ring
homomorphism `h : A → B`, `MPolynomial.lift` identifies assignments to the unknowns with
equivariant ring homomorphisms out of `MPolynomial M A ι` extending `h`.

See G. Pogudin, T. Scanlon and M. Wibmer, *Solving difference equations in sequences:
universality and undecidability*, [arXiv:1909.03239v2](https://arxiv.org/abs/1909.03239v2),
§2, Definitions 2.3, 2.6 and 2.10–2.11.
-/

@[expose] public noncomputable section

/-- The ring of `M`-polynomials over `A` in unknowns indexed by `ι`: polynomials in the shifted
unknowns `σ^u(X_i)`, written `X (u, i)`, for `u : M` and `i : ι`. The type and the shifts make sense
over any commutative semiring `A`; the ring structure, the `M`-action and the universal property
below are stated over a commutative ring, the setting of Pogudin, Scanlon and Wibmer. -/
def MPolynomial (M A ι : Type*) [CommSemiring A] : Type _ :=
  MvPolynomial (M × ι) A

namespace MPolynomial

variable {M A ι : Type*}

section CommSemiring

variable [CommSemiring A]

/-- The shifted unknown `σ^u(X_i)`, written `X (u, i)`. -/
abbrev X (j : M × ι) : MPolynomial M A ι :=
  MvPolynomial.X j

section Shift

variable [Monoid M] [MulSemiringAction M A]

variable (A ι) in
/-- The shift by `m` acts on coefficients and multiplies the orbit index on the left. -/
def shift (m : M) :
    MvPolynomial (M × ι) A →+* MvPolynomial (M × ι) A :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (MulSemiringAction.toRingHom M A m))
    fun j ↦ MvPolynomial.X (m * j.1, j.2)

@[simp] theorem shift_C (m : M) (a : A) :
    shift A ι m (MvPolynomial.C a) = MvPolynomial.C (m • a) :=
  MvPolynomial.eval₂Hom_C ..

@[simp] theorem shift_X (m u : M) (i : ι) :
    shift A ι m (MvPolynomial.X (u, i)) = MvPolynomial.X (m * u, i) :=
  MvPolynomial.eval₂Hom_X' ..

variable (A ι) in
@[simp] theorem shift_one : shift A ι (1 : M) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp
  · rintro ⟨u, i⟩; simp

variable (A ι) in
theorem shift_mul (m u : M) : shift A ι (m * u) = (shift A ι m).comp (shift A ι u) := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [mul_smul]
  · rintro ⟨v, i⟩; simp [mul_assoc]

/-- For the additive monoid of times, a single shift advances the index by one. The coefficients
may lie in any commutative semiring. -/
theorem shift_succ {R : Type*} [CommSemiring R] [MulSemiringAction (Multiplicative ℕ) R]
    (j : ℕ) (i : ι) :
    shift R ι (Multiplicative.ofAdd 1) (MvPolynomial.X (Multiplicative.ofAdd j, i)) =
      MvPolynomial.X (Multiplicative.ofAdd (j + 1), i) := by
  rw [shift_X, Nat.add_comm j 1]
  rfl

end Shift

end CommSemiring

variable [CommRing A]

instance : CommRing (MPolynomial M A ι) :=
  inferInstanceAs (CommRing (MvPolynomial (M × ι) A))

instance : Algebra A (MPolynomial M A ι) :=
  inferInstanceAs (Algebra A (MvPolynomial (M × ι) A))

/-- The constant `M`-polynomials. -/
abbrev C : A →+* MPolynomial M A ι :=
  MvPolynomial.C

section Action

variable [Monoid M] [MulSemiringAction M A]

/-- `M` acts on `M`-polynomials by `σ^m` on coefficients and by `σ^m(σ^u(X_i)) = σ^{mu}(X_i)`
on the shifted unknowns. -/
instance : MulSemiringAction M (MPolynomial M A ι) where
  smul m := shift A ι m
  one_smul p := DFunLike.congr_fun (shift_one A ι) p
  mul_smul m u p := DFunLike.congr_fun (shift_mul A ι m u) p
  smul_zero m := map_zero (shift A ι m)
  smul_add m := map_add (shift A ι m)
  smul_one m := map_one (shift A ι m)
  smul_mul m := map_mul (shift A ι m)

/-- The shift by `m` sends the coefficient `a` to `m • a`. -/
@[simp] theorem smul_C (m : M) (a : A) : m • (C a : MPolynomial M A ι) = C (m • a) :=
  shift_C m a

/-- The shift by `m` sends `σ^u(X_i)` to `σ^{mu}(X_i)`. -/
@[simp] theorem smul_X (m u : M) (i : ι) : m • (X (u, i) : MPolynomial M A ι) = X (m * u, i) :=
  shift_X m u i

variable (M A ι) in
/-- The inclusion of coefficients as constant `M`-polynomials, an equivariant ring
homomorphism. -/
def CHom : A →+*[M] MPolynomial M A ι :=
  { MvPolynomial.C with map_smul' := fun m a ↦ (shift_C m a).symm }

@[simp] theorem CHom_apply (a : A) : CHom M A ι a = C a :=
  rfl

end Action

variable [Monoid M] [MulSemiringAction M A] {B : Type*} [CommRing B] [MulSemiringAction M B]

variable (ι) in
/-- Equivariant ring homomorphisms out of the `M`-polynomials whose restriction to constants is
`h`. -/
abbrev Extension (h : A →+*[M] B) :=
  { F : MPolynomial M A ι →+*[M] B // ∀ a, F (C a) = h a }

/-- Evaluate each orbit variable `(u, i)` at the translate `u • b i`. -/
def specialize (h : A →+*[M] B) (b : ι → B) : Extension ι h := by
  let e := MvPolynomial.eval₂Hom h.toRingHom fun j : M × ι ↦ j.1 • b j.2
  refine ⟨{ e with map_smul' := ?_ }, fun a ↦ MvPolynomial.eval₂Hom_C ..⟩
  intro m p
  change e (shift A ι m p) = m • e p
  suffices e.comp (shift A ι m) = (MulSemiringAction.toRingHom M B m).comp e from
    DFunLike.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [e]
  · rintro ⟨u, i⟩
    simp [e, mul_smul]

@[simp] theorem specialize_X (h : A →+*[M] B) (b : ι → B) (u : M) (i : ι) :
    (specialize h b).1 (X (u, i)) = u • b i := MvPolynomial.eval₂Hom_X' ..

@[simp] theorem specialize_C (h : A →+*[M] B) (b : ι → B) (a : A) :
    (specialize h b).1 (C a) = h a := (specialize h b).2 a

/-- For an equivariant ring homomorphism `F` out of the `M`-polynomials,
`F (σ^u(X_i)) = σ^u (F (X_i))`. -/
theorem map_X_eq_smul (F : MPolynomial M A ι →+*[M] B) (u : M) (i : ι) :
    F (X (u, i)) = u • F (X (1, i)) := by
  have he := F.map_smul u (X (1, i) : MPolynomial M A ι)
  rw [smul_X, mul_one] at he
  exact he

variable (ι) in
/-- Polynomials in the shifts of the unknowns form the free `M`-algebra over `A`: for a fixed
equivariant ring homomorphism `h : A → B` into an `M`-ring `B`, assigning the unknowns in `B` is
equivalent to giving an equivariant ring homomorphism out of `MPolynomial M A ι` extending `h`.
The inverse reads the values of the unshifted unknowns, indexed by the identity of `M`. -/
def lift (h : A →+*[M] B) : (ι → B) ≃ Extension ι h where
  toFun := specialize h
  invFun F i := F.1 (X (1, i))
  left_inv b := funext fun i ↦ (specialize_X h b 1 i).trans (one_smul M _)
  right_inv F := by
    apply Subtype.ext
    apply MulSemiringActionHom.ext
    let b := fun i : ι ↦ F.1 (X (1, i))
    have eq : (specialize h b).1.toRingHom = F.1.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        exact ((specialize h b).2 a).trans (F.2 a).symm
      · rintro ⟨u, i⟩
        exact (specialize_X h b u i).trans (map_X_eq_smul F.1 u i).symm
    exact fun p ↦ DFunLike.congr_fun eq p

@[simp] theorem lift_apply (h : A →+*[M] B) (b : ι → B) :
    lift ι h b = specialize h b := rfl

@[simp] theorem lift_symm_apply (h : A →+*[M] B) (F : Extension ι h) (i : ι) :
    (lift ι h).symm F i = F.1 (X (1, i)) := rfl

/-- An equivariant ring homomorphism extending `h` that sends each unknown `X_i` to `b i` is the
specialization at `b`. Pogudin, Scanlon and Wibmer (Definitions 2.10 and 2.11) take finitely many
unknowns `X_1, …, X_n`: for each tuple in `B^n` there is a unique map of `M`-rings extending
`h : A → B` and sending each `X_i` to the corresponding entry. This theorem allows an arbitrary
family of unknowns. -/
theorem specialize_unique (h : A →+*[M] B) (b : ι → B) (F : Extension ι h)
    (hb : ∀ i, F.1 (X (1, i)) = b i) : F = specialize h b :=
  (lift ι h).symm.injective ((funext hb).trans ((lift ι h).symm_apply_apply b).symm)

end MPolynomial
