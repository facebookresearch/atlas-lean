/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Basic
import MathlibExt.Algebra.Ring.NegOnePow

/-!
# Signed reversal of singular simplices

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  proof of Theorem 3.11, pp. 210–212. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Convexity Opposite
open scoped Simplicial

universe w u v

namespace AlgebraicTopology.SingularReversal

variable {X Y : TopCat.{w}}

/-- **Reversal of the vertices of a singular simplex.**
For a singular simplex $s:\Delta^n\to X$, its reversal is the composite with the affine map
of $\Delta^n$ sending vertex $i$ to vertex $n-i$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.11, p. 210. -/
@[expose] def simplex {n : ℕ} (s : TopCat.toSSet.obj X _⦋n⦌) : TopCat.toSSet.obj X _⦋n⦌ :=
  (X.toSSetObjEquiv _).symm ((X.toSSetObjEquiv _ s).comp ⟨StdSimplex.map Fin.rev, by fun_prop⟩)

@[simp] theorem simplex_apply {n : ℕ} (s : TopCat.toSSet.obj X _⦋n⦌)
    (t : StdSimplex ℝ (Fin (n + 1))) :
    X.toSSetObjEquiv _ (simplex s) t = X.toSSetObjEquiv _ s (t.map Fin.rev) := rfl

@[simp] theorem simplex_simplex {n : ℕ} (s : TopCat.toSSet.obj X _⦋n⦌) :
    simplex (simplex s) = s := by
  apply (X.toSSetObjEquiv _).injective; ext t
  simp only [simplex_apply, StdSimplex.map_map, Fin.rev_rev]
  exact congrArg (X.toSSetObjEquiv _ s) (StdSimplex.map_id t)

/-- **Vertex reversal and restriction of singular simplices.**
Restricting a reversed singular simplex along a monotone vertex map $f:[m]\to[n]$ gives the
reversal of the restriction along $i\mapsto n-f(m-i)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.11, pp. 210–211, for restriction to faces. Compatibility
with every monotone vertex map, including degeneracies, is derived here. -/
theorem simplex_restrict {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : TopCat.toSSet.obj X _⦋n⦌) :
    (TopCat.toSSet.obj X).map f.op (simplex s) =
      simplex ((TopCat.toSSet.obj X).map (SimplexCategory.rev.map f).op s) := by
  apply (X.toSSetObjEquiv _).injective; ext t
  simp only [TopCat.toSSetObjEquiv_naturality_apply, simplex_apply, StdSimplex.map_map]
  congr 2; funext i; exact (congrArg Fin.rev (congrArg f.toOrderHom (Fin.rev_rev i))).symm

@[simp] theorem face_simplex {n : ℕ} (i : Fin (n + 2)) (s : TopCat.toSSet.obj X _⦋n + 1⦌) :
    (TopCat.toSSet.obj X).δ i (simplex s) = simplex ((TopCat.toSSet.obj X).δ i.rev s) := by
  simpa only [SimplicialObject.δ, SimplexCategory.rev_map_δ] using
    simplex_restrict (SimplexCategory.δ i) s

private abbrev sign (n : ℕ) : ℤ := (Int.triangularSign n : ℤ)

private lemma sign_choose (n : ℕ) : sign n = (-1 : ℤ) ^ ((n+1).choose 2) := by
  rw [← Int.coe_negOnePow_natCast, Nat.choose_two_right]
  simp [sign, Int.triangularSign, Int.natCast_ediv, mul_comm]

private lemma sign_succ (n : ℕ) : sign (n+1) = sign n * (-1 : ℤ) ^ (n+1) := by
  simpa only [sign, Nat.cast_add, Nat.cast_one, Int.triangularSign_succ, Units.val_mul] using
    congrArg (fun a : ℤ => sign n * a) (Int.coe_negOnePow_natCast (n+1))

private lemma sign_add (p q : ℕ) : sign (p+q) = (-1 : ℤ)^(p*q) * (sign p * sign q) := by
  induction q with
  | zero => simp [sign]
  | succ q ih => rw [Nat.add_succ, sign_succ, ih, sign_succ, Nat.mul_succ,
      show p+q+1 = p+(q+1) by omega, pow_add (-1 : ℤ) p (q+1), pow_add (-1 : ℤ) (p*q) p]; ring

open AlexanderWhitney in
private lemma rev_front (p q : ℕ) :
    SimplexCategory.rev.map (frontInclusion q p (p+q) (Nat.add_comm q p)) =
      backInclusion p q (p+q) rfl := by
  ext i : 3; apply Fin.ext
  change (p+q+1) - (((frontInclusion q p _ _).toOrderHom i.rev).val+1) =
    ((backInclusion p q _ rfl).toOrderHom i).val
  rw [frontInclusion_toOrderHom, backInclusion_toOrderHom, Fin.val_rev]
  have hi : i.val < q+1 := i.isLt
  change _ - (q+1-(i.val+1)+1) = _; omega

open AlexanderWhitney in
private lemma rev_back (p q : ℕ) :
    SimplexCategory.rev.map (backInclusion q p (p+q) (Nat.add_comm q p)) =
      frontInclusion p q (p+q) rfl := by
  ext i : 3; apply Fin.ext
  change (p+q+1) - (((backInclusion q p _ _).toOrderHom i.rev).val+1) =
    ((frontInclusion p q _ rfl).toOrderHom i).val
  rw [frontInclusion_toOrderHom, backInclusion_toOrderHom, Fin.val_rev]
  have hi : i.val < p+1 := i.isLt
  change _ - (p+1-(i.val+1)+q+1) = _; omega

open AlexanderWhitney in
/-- **Signed reversal exchanges the two factors in the front–back evaluation.**
Let $a,b$ be functions on singular simplices of degrees $p,q$,
respectively, with values in a commutative ring that need not have a unit.
Write $F_r,B_r$ for the front and back $r$-faces, $\bar s$ for reversal,
and $\epsilon_r=(-1)^{r(r+1)/2}$. On every singular $(p+q)$-simplex $s$,
$\epsilon_{p+q} b(F_q\bar s)a(B_p\bar s)$ equals
$(-1)^{pq}\bigl(\epsilon_p a(\overline{F_p s})\bigr)\bigl(\epsilon_q b(\overline{B_q s})\bigr)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.11, p. 211, for the cochain evaluation formula. See p. 207
for the distinction between multiplication and the extra hypothesis for a cup-product identity. -/
theorem exchange {A : Type*} [NonUnitalCommRing A] {p q : ℕ} (a : TopCat.toSSet.obj X _⦋p⦌ → A)
    (b : TopCat.toSSet.obj X _⦋q⦌ → A) (s : TopCat.toSSet.obj X _⦋p + q⦌) :
    let S := TopCat.toSSet.obj X
    let ε (r : ℕ) := (-1 : ℤ) ^ ((r+1).choose 2)
    ε (p+q) • (b (frontFace S (Nat.add_comm q p) (simplex s)) *
      a (backFace S (Nat.add_comm q p) (simplex s))) = (-1 : ℤ) ^ (p*q) •
        ((ε p • a (simplex (frontFace S (q := q) rfl s))) *
          (ε q • b (simplex (backFace S (p := p) rfl s)))) := by
  intro S ε
  have hf := simplex_restrict (frontInclusion q p (p+q) (Nat.add_comm q p)) s
  have hg := simplex_restrict (backInclusion q p (p+q) (Nat.add_comm q p)) s
  rw [rev_front] at hf; rw [rev_back] at hg
  change frontFace S (Nat.add_comm q p) (simplex s) = simplex (backFace S (p := p) rfl s) at hf
  change backFace S (Nat.add_comm q p) (simplex s) = simplex (frontFace S (q := q) rfl s) at hg
  rw [hf, hg]; dsimp only [ε]; simp_rw [← sign_choose]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, sign_add, mul_comm (b _), mul_assoc]

@[simp] theorem map_simplex (f : X ⟶ Y) {n : ℕ} (s : TopCat.toSSet.obj X _⦋n⦌) :
    (TopCat.toSSet.map f).app _ (simplex s) = simplex ((TopCat.toSSet.map f).app _ s) := rfl

private lemma sign_face (n : ℕ) (i : Fin (n + 2)) :
    sign (n + 1) * (-1) ^ i.val = (-1) ^ i.rev.val * sign n := by
  have e : (-1 : ℤ) ^ (n+1) * (-1) ^ i.val = (-1) ^ i.rev.val := by
    rw [← pow_add]; apply neg_one_pow_congr
    simp only [Fin.val_rev, Nat.even_iff]; omega
  rw [sign_succ, mul_assoc, e, mul_comm]

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)

private abbrev K (X : TopCat.{w}) := (TopCat.toSSet.obj X).chainComplex R
private abbrev ins {n : ℕ} (s : TopCat.toSSet.obj X _⦋n⦌) :=
  SSet.ιChainComplex (X := TopCat.toSSet.obj X) (R := R) s

private def component (X : TopCat.{w}) (n : ℕ) : (K R X).X n ⟶ (K R X).X n :=
  Sigma.desc fun s : TopCat.toSSet.obj X _⦋n⦌ => sign n • ins R (simplex s)

private lemma ins_component {n : ℕ} (s : TopCat.toSSet.obj X _⦋n⦌) :
    ins R s ≫ component R X n = sign n • ins R (simplex s) := Sigma.ι_comp_desc _ _

private lemma comm_d (X : TopCat.{w}) (n : ℕ) :
    component R X (n + 1) ≫ (K R X).d (n+1) n = (K R X).d (n+1) n ≫ component R X n := by
  apply SSet.chainComplex_hom_ext; intro s
  change ins R s ≫ _ ≫ _ = ins R s ≫ _ ≫ _
  rw [← Category.assoc, ins_component, Preadditive.zsmul_comp, SSet.ιChainComplex_d]
  rw [← Category.assoc, SSet.ιChainComplex_d, Finset.smul_sum, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ins_component, smul_smul, face_simplex, sign_face]
  exact Equiv.sum_comp Fin.revPerm (fun i : Fin (n + 2) =>
    ((-1 : ℤ) ^ i.val * sign n) • ins R (simplex ((TopCat.toSSet.obj X).δ i s)))

/-- **Signed reversal on singular chains.**
For singular chains with coefficients in a preadditive category admitting the required
coproducts, reverse the order of the vertices of each $n$-simplex and multiply its coefficient by
$(-1)^{n(n+1)/2}$. These maps commute with the boundary and are natural in the space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.11, pp. 210–211, for integral chains. The construction in
a preadditive coefficient category admitting the required coproducts is derived here. -/
def chainMap : (singularChainComplexFunctor C).obj R ⟶ (singularChainComplexFunctor C).obj R where
  app X := { f := component R X, comm' := by rintro i j rfl; exact comm_d R X j }
  naturality X Y f := by
    apply HomologicalComplex.hom_ext; intro n
    apply SSet.chainComplex_hom_ext; intro s
    change ins R s ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n ≫ component R Y n =
      ins R s ≫ component R X n ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n
    rw [← Category.assoc, SSet.ι_chainComplexMap_f, ins_component, ← Category.assoc, ins_component,
      Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f, map_simplex]

@[reassoc] theorem ι_chainMap {n : ℕ} (s : TopCat.toSSet.obj X _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex (R := R) s ≫ ((chainMap R).app X).f n =
      (-1 : ℤ) ^ ((n + 1).choose 2) • (TopCat.toSSet.obj X).ιChainComplex (R := R) (simplex s) :=
  (ins_component R s).trans (by rw [sign_choose])

@[simp] theorem chainMap_f_zero (X : TopCat.{w}) : ((chainMap R).app X).f 0 = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext; intro s
  change ins R s ≫ component R X 0 = ins R s ≫ 𝟙 ((K R X).X 0)
  rw [ins_component, Category.comp_id]
  have hs : simplex s = s := by
    apply (X.toSSetObjEquiv _).injective; ext t
    exact congrArg (X.toSSetObjEquiv _ s) (Subsingleton.elim _ t)
  simp [hs, sign_choose]

/-- **Signed vertex reversal is a chain involution.**
On singular chains with coefficients in a preadditive category admitting the required
coproducts, applying signed reversal twice is the identity chain map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.11, pp. 210–211, for the signed integral chain map.
The involution identity in the stated generality is derived here. -/
@[simp] theorem chainMap_sq : chainMap R ≫ chainMap R = 𝟙 _ := by
  apply NatTrans.ext; funext X; apply HomologicalComplex.hom_ext; intro n
  apply SSet.chainComplex_hom_ext; intro s
  change ins R s ≫ component R X n ≫ component R X n = ins R s ≫ 𝟙 _
  rw [← Category.assoc, ins_component, Preadditive.zsmul_comp, ins_component, simplex_simplex,
    smul_smul, Category.comp_id]
  simp [sign_choose, ← mul_pow]

end AlgebraicTopology.SingularReversal
