/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.HopfAlgebra.Primitive
public import Mathlib.RingTheory.Bialgebra.Equiv
public import MathlibExt.RingTheory.HopfAlgebra.CartierDual
import Mathlib.Algebra.CharP.Algebra

/-!
# The primitive Hopf structure in height one
-/

@[expose] public noncomputable section
open Polynomial Coalgebra
open scoped TensorProduct
namespace AdjoinRoot.HeightOne
variable (K : Type*) [Field K] (p : ℕ)

local notation "A" => AdjoinRoot ((X : K[X]) ^ p)
local notation "z" => AdjoinRoot.root ((X : K[X]) ^ p)

lemma nil : z ^ p = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow]; exact AdjoinRoot.mk_self

instance finite : Module.Finite K A := (monic_X_pow p).finite_adjoinRoot
instance free : Module.Free K A := (monic_X_pow p).free_adjoinRoot

-- The monic power basis, with the exponent itself as index.
def basis : Module.Basis (Fin p) K A :=
  (AdjoinRoot.powerBasis' (monic_X_pow (R := K) p)).basis.reindex (finCongr (by simp))

lemma basis_at (i : Fin p) : basis K p i = z ^ i.val := by
  rw [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl

lemma coeff_pow (i : Fin p) (k : ℕ) :
    (basis K p).repr (z ^ k) i = if k = i.val then 1 else 0 := by
  by_cases hk : k < p
  · rw [← basis_at K p ⟨k, hk⟩, Module.Basis.repr_self_apply]; simp [Fin.ext_iff]
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
    simp [pow_add, nil, show p + a ≠ i.val by omega]

abbrev evalAt {B : Type*} [CommRing B] [Algebra K B] (b : B) (hb : b ^ p = 0) :
    A →ₐ[K] B := AdjoinRoot.liftAlgHom _ (Algebra.ofId K B) b (by simpa using hb)

variable [Fact p.Prime] [CharP K p]
abbrev delta : A ⊗[K] A := z ⊗ₜ[K] 1 + 1 ⊗ₜ[K] z

lemma delta_nil : delta K p ^ p = 0 := by
  have b := (basis K p).tensorProduct (basis K p)
  let i : Fin p := ⟨0, (Fact.out : p.Prime).pos⟩
  let _ : Nontrivial (A ⊗[K] A) := ⟨b (i, i), 0, b.ne_zero _⟩
  let _ := charP_of_injective_algebraMap (algebraMap K (A ⊗[K] A)).injective p
  simp [delta, add_pow_char, Algebra.TensorProduct.tmul_pow, nil]

abbrev diag := evalAt K p (delta K p) (delta_nil K p)
abbrev eps := evalAt K p (0 : K) (zero_pow (Fact.out : p.Prime).ne_zero)
abbrev neg : A →ₐ[K] A := evalAt K p (-z) (by
  rw [← neg_one_mul, mul_pow, nil, mul_zero])

lemma diag_t : diag K p z = delta K p := AdjoinRoot.liftAlgHom_root ..
omit [CharP K p] in
lemma eps_t : eps K p z = 0 := AdjoinRoot.liftAlgHom_root ..
omit [CharP K p] [Fact p.Prime] in
lemma neg_t : neg K p z = -z := AdjoinRoot.liftAlgHom_root ..

/-- **The height-one additive truncation carries the primitive Hopf structure.**
Over a field of prime characteristic $p$, the relation $t^p=0$ is compatible with the ordinary
coproduct $t\mapsto t\otimes1+1\otimes t$. The counit sends $t$ to zero and the antipode sends
it to $-t$. This is the ordinary tensor convention for an even generator or in characteristic two.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.3, printed p. 284, for the primitive truncation.
Its prime-field self-duality is posed as an exercise in §3.C, Exercise 13, printed p. 292
(truncated-polynomial part only). -/
@[implicit_reducible] def hopf : HopfAlgebra K A := by
  letI : Bialgebra K A := by
    apply Bialgebra.ofAlgHom (diag K p) (eps K p)
    all_goals apply AdjoinRoot.algHom_ext
    · simp [delta, TensorProduct.add_tmul, TensorProduct.tmul_add,
        Algebra.TensorProduct.one_def, add_assoc]
    · simp [delta]
    · simp [delta]
  apply HopfAlgebra.ofAlgHom (neg K p)
  all_goals
    apply AdjoinRoot.algHom_ext
    change Algebra.TensorProduct.lift _ _ (fun _ _ => Commute.all _ _) (diag K p z) =
      (Algebra.ofId K _) (eps K p z)
    simp [delta]

attribute [local instance] hopf
lemma comul_t : Bialgebra.comulAlgHom K _ z = z ⊗ₜ[K] 1 + 1 ⊗ₜ[K] z := diag_t ..
lemma counit_t : Bialgebra.counitAlgHom K _ z = 0 := eps_t ..
lemma antipode_t : HopfAlgebra.antipode K z = -z := neg_t ..

theorem cocomm : IsCocomm K A where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm K A A).toAlgHom.comp
        (Bialgebra.comulAlgHom K _) = Bialgebra.comulAlgHom K A := by
      apply AdjoinRoot.algHom_ext
      change Algebra.TensorProduct.comm K _ _ (Bialgebra.comulAlgHom K _ z) = _
      rw [comul_t]; simp only [map_add, Algebra.TensorProduct.comm_tmul]; exact add_comm ..
    exact congrArg AlgHom.toLinearMap h

end AdjoinRoot.HeightOne
