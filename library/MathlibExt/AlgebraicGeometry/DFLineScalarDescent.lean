/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Ideal.Basic

/-!
# Local frames for flat scalar descent

A scalar cocycle for a flat algebra admits a compatible section outside any given proper ideal
of the algebra. This suffices to choose a frame near one point of an étale chart at a time.
-/

public section

namespace AlgebraicGeometry

open TensorProduct Algebra.TensorProduct

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

private noncomputable def difference (g : S ⊗[R] S) : S →ₗ[R] S ⊗[R] S where
  toFun x := x ⊗ₜ[R] (1 : S) - g * ((1 : S) ⊗ₜ[R] x)
  map_add' x y := by
    rw [TensorProduct.add_tmul, TensorProduct.tmul_add, mul_add]
    abel
  map_smul' r x := by
    rw [RingHom.id_apply, smul_sub, ← mul_smul_comm, TensorProduct.smul_tmul',
      ← TensorProduct.tmul_smul]

-- The inverse transition h belongs to the base change of the twisted equalizer.
private lemma exists_coefficient [Module.Flat R S] (g h : S ⊗[R] S)
    (hc : Algebra.TensorProduct.map (AlgHom.id R S)
        (includeLeft : S →ₐ[R] S ⊗[R] S) h =
      ((1 : S) ⊗ₜ[R] g) * Algebra.TensorProduct.map (AlgHom.id R S)
        (includeRight : S →ₐ[R] S ⊗[R] S) h)
    (hd : Algebra.TensorProduct.lmul' R h = (1 : S))
    (p : Ideal S) (hp : p ≠ ⊤) :
    ∃ x : S, x ∉ p ∧ x ⊗ₜ[R] (1 : S) = g * ((1 : S) ⊗ₜ[R] x) := by
  let d := difference g
  let L := Algebra.TensorProduct.map (AlgHom.id R S) (includeLeft : S →ₐ[R] S ⊗[R] S)
  let H := Algebra.TensorProduct.map (AlgHom.id R S) (includeRight : S →ₐ[R] S ⊗[R] S)
  have key (y : S ⊗[R] S) :
      AlgebraTensorModule.lTensor S S d y = L y - ((1 : S) ⊗ₜ[R] g) * H y := by
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      change a ⊗ₜ[R] d b = a ⊗ₜ[R] (b ⊗ₜ[R] (1 : S)) -
        ((1 : S) ⊗ₜ[R] g) * (a ⊗ₜ[R] ((1 : S) ⊗ₜ[R] b))
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← tmul_sub]
      rfl
    | add a b ha hb =>
      rw [map_add, ha, hb, map_add, map_add, mul_add]
      abel
  have mem : h ∈ LinearMap.ker (AlgebraTensorModule.lTensor S S d) :=
    LinearMap.mem_ker.mpr ((key h).trans (sub_eq_zero.mpr hc))
  rw [Module.Flat.ker_lTensor_eq] at mem
  obtain ⟨y, rfl⟩ := mem
  by_contra! bad
  apply hp
  rw [Ideal.eq_top_iff_one, ← hd]
  clear hd hc
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    rw [AlgebraTensorModule.lTensor_tmul, lmul'_apply_tmul]
    apply p.mul_mem_left
    by_contra hx
    exact bad b hx (sub_eq_zero.mp b.property)
  | add a b ha hb => rw [map_add, map_add]; exact p.add_mem ha hb

/-- For a flat commutative algebra `S` over `R`, let `c a b` be a scalar on a pair of
`S`-points in any commutative `R`-algebra of the same universe, natural under base change,
equal to one on the diagonal and satisfying the cocycle identity. For each proper ideal
`p` of `S` there is an `x` outside `p` whose two images differ by this scalar, for every
such pair. The proof uses `Module.Flat.ker_lTensor_eq` on the difference of the two maps. -/
theorem exists_scalar_of_flat_cocycle [Module.Flat R S]
    (c : ∀ {B : Type u} [CommRing B] [Algebra R B], (S →ₐ[R] B) → (S →ₐ[R] B) → B)
    (nat : ∀ {B C : Type u} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
      (a b : S →ₐ[R] B) (f : B →ₐ[R] C), f (c a b) = c (f.comp a) (f.comp b))
    (diag : ∀ {B : Type u} [CommRing B] [Algebra R B] (a : S →ₐ[R] B), c a a = 1)
    (mul : ∀ {B : Type u} [CommRing B] [Algebra R B] (a b d : S →ₐ[R] B),
      c a b * c b d = c a d)
    (p : Ideal S) (hp : p ≠ ⊤) :
    ∃ x : S, x ∉ p ∧ ∀ {B : Type u} [CommRing B] [Algebra R B] (a b : S →ₐ[R] B),
      a x = c a b * b x := by
  let i : S →ₐ[R] S ⊗[R] S := includeLeft
  let j : S →ₐ[R] S ⊗[R] S := includeRight
  have hc : Algebra.TensorProduct.map (AlgHom.id R S) i (c j i) =
      ((1 : S) ⊗ₜ[R] c i j) * Algebra.TensorProduct.map (AlgHom.id R S) j (c j i) := by
    let k : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⊗[R] S) := includeRight
    change _ = k (c i j) * _
    rw [nat, nat, nat]
    have eq (l : S →ₐ[R] S ⊗[R] S) :
        (Algebra.TensorProduct.map (AlgHom.id R S) l).comp i =
          (includeLeft : S →ₐ[R] S ⊗[R] (S ⊗[R] S)) := by
      ext x
      change x ⊗ₜ[R] l 1 = x ⊗ₜ[R] (1 : S ⊗[R] S)
      rw [map_one]
    rw [eq, eq]
    exact (mul (k.comp i) (k.comp j) includeLeft).symm
  have hd : Algebra.TensorProduct.lmul' R (c j i) = 1 := by
    rw [nat, lmul'_comp_includeRight, lmul'_comp_includeLeft, diag]
  obtain ⟨x, hx, he⟩ := exists_coefficient _ _ hc hd p hp
  refine ⟨x, hx, ?_⟩
  intro B _ _ a b
  let f := Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _)
  have eq := congrArg f he
  rw [map_mul, nat] at eq
  have ha : f.comp i = a := by ext; simp [f, i]
  have hb : f.comp j = b := by ext; simp [f, j]
  rw [ha, hb] at eq
  simpa [f] using eq

end AlgebraicGeometry
