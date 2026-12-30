/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.JointPolynomial
public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.FixedPolynomial

/-!
# Principal idempotents under restriction to an involution centralizer

Polynomial calculus on the sum of odd-order elements and pairing nonfixed indices in the
residue field compare the genuine principal projectors of the group and the centralizer.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open Matrix Polynomial BurnsidePaqb

private noncomputable def oddOp (G R : Type) [Group G] [CommRing R] : Matrix G G R :=
  fun i j ↦ if Odd (orderOf (j * i⁻¹)) then 1 else 0

private theorem acts_odd {G R : Type} [Group G] [Fintype G] [DecidableEq G] [CommRing R]
    (j : R →+* ℂ)
    (c : Irr G) (b : G) : j.mapMatrix (oddOp G R) *ᵥ (fun x ↦ Irr.charFun G c (x * b)) =
      (oddClassScalar c : ℂ) • (fun x ↦ Irr.charFun G c (x * b)) := by
  classical
  funext i
  change (∑ y : G, j (oddOp G R i y) * Irr.charFun G c (y * b)) = _
  rw [← Equiv.sum_comp (Equiv.mulRight i) (fun y ↦ j (oddOp G R i y) * Irr.charFun G c (y * b))]
  simpa only [Equiv.coe_mulRight, oddOp, mul_inv_cancel, mul_one, apply_ite j, map_one, map_zero,
    ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Pi.smul_apply, smul_eq_mul, mul_assoc] using
    odd_translate c (i * b)

open Classical in
private theorem poly_acts {R X : Type} [CommRing R] [Fintype X] [DecidableEq X] (j : R →+* ℂ)
    (A : Matrix X X R) (f : X → ℂ) (a : R) (h : j.mapMatrix A *ᵥ f = j a • f) (p : R[X]) :
    j.mapMatrix (aeval A p) *ᵥ f = j (p.eval a) • f := by
  induction p using Polynomial.induction_on with
  | C z =>
    ext i
    simp [aeval_C, algebraMap_eq_diagonal, RingHom.mapMatrix_apply, diagonal_map, mulVec_diagonal]
  | add p q hp hq => rw [map_add, map_add, add_mulVec, hp, hq, eval_add, map_add, add_smul]
  | monomial n b ih =>
    let q : Polynomial R := C b * Polynomial.X ^ n
    rw [pow_succ, ← mul_assoc]
    change j.mapMatrix (aeval A (q * Polynomial.X)) *ᵥ f = j ((q * Polynomial.X).eval a) • f
    rw [map_mul, map_mul, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul]
    congr 1
    change j a * j (q.eval a) = j ((q * Polynomial.X).eval a)
    rw [eval_mul_X, map_mul, mul_comm]

open Classical in
/-- **The odd-order incidence matrix at the principal polynomial.** For a finite group $G$, let
$A_{uv}$ be one if $vu^{-1}$ has odd order and zero otherwise. Let $I$ be a prime ideal of the
ring $O$ of complex algebraic integers, and let $j:O_I\hookrightarrow\mathbb C$ extend the
inclusion of $O$. Let $B$ consist of the irreducible characters whose central characters agree
modulo $I$ on class sums with that of the trivial character. For each irreducible $\chi$, let
$s_\chi\in O_I$ be the scalar by which the sum of all odd-order elements acts on $\chi$'s
representation. Suppose $p\in O_I[X]$ satisfies $p(s_\chi)=1$ for $\chi\in B$ and
$p(s_\chi)=0$ otherwise. Then $E=p(A)$ is idempotent and
$|G|j(E_{ab})=\sum_{\chi\in B}\chi(1)\chi(ab^{-1})$.

Source: [T. Breuer, *Blocks of Character Tables* (§3.3-13, Osima coefficients)][breuerCTBlocks]. -/
public theorem principal_polynomial_projector {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsPrime] (j : Localization.AtPrime I →+* ℂ)
    (hji : Function.Injective j) (hj : ∀ o : integralClosure ℤ ℂ, j (algebraMap _ _ o) = (o : ℂ))
    (p : Polynomial (Localization.AtPrime I)) (hp : ∀ c : Irr G,
      p.eval (algebraMap _ _ (oddClassScalar c)) =
        if c ∈ principalCongruenceClass G I then 1 else 0) :
    let A : Matrix G G (Localization.AtPrime I) :=
      fun i l ↦ if Odd (orderOf (l * i⁻¹)) then 1 else 0
    let E := aeval A p
    E * E = E ∧ ∀ a b : G, (Fintype.card G : ℂ) * j (E a b) =
      ∑ c ∈ principalCongruenceClass G I, Irr.charFun G c 1 * Irr.charFun G c (a * b⁻¹) := by
  classical
  intro A E
  apply projector_of_translate_action j hji _ E
  intro c b
  have he := poly_acts j A (fun x ↦ Irr.charFun G c (x * b)) (algebraMap _ _ (oddClassScalar c))
    (by rw [hj]; exact acts_odd j c b) p
  rw [hp] at he
  by_cases hc : c ∈ principalCongruenceClass G I <;> simpa [hc, E] using he

private theorem centralizer_polynomial {G R K : Type} [Group G] [Fintype G] [DecidableEq G]
    [CommRing R] [CommRing K] [CharP K 2] (r : R →+* K) (w : G) (hw : w ^ 4 = 1)
    [Fintype (Subgroup.centralizer ({w} : Set G))] (p : Polynomial R) :
    let H := Subgroup.centralizer ({w} : Set G)
    (r.mapMatrix (aeval (oddOp G R) p)).submatrix H.subtype H.subtype =
      r.mapMatrix (aeval (oddOp H R) p) := by
  intro H
  let τ := (MulAut.conj w).toEquiv
  have ht (x : G) : τ (τ (τ (τ x))) = x := by
    change (MulAut.conj w) ((MulAut.conj w) ((MulAut.conj w) ((MulAut.conj w) x))) = x
    simp only [MulAut.conj_apply]
    calc w * (w * (w * (w * x * w⁻¹) * w⁻¹) * w⁻¹) * w⁻¹ = w ^ 4 * x * (w ^ 4)⁻¹ := by
           simp only [pow_succ, pow_zero, one_mul, _root_.mul_inv_rev, mul_assoc]
         _ = x := by rw [hw, one_mul, inv_one, mul_one]
  have hfix (x : G) : x ∈ H ↔ τ x = x := by
    change x ∈ Subgroup.centralizer {w} ↔ w * x * w⁻¹ = x
    rw [Subgroup.mem_centralizer_singleton_iff, mul_inv_eq_iff_eq_mul]
    exact eq_comm
  let e := Equiv.subtypeEquivRight hfix
  apply fixed_polynomial r τ ht e (oddOp G R) (oddOp H R) _ _ p
  · ext i l
    change (if Odd (orderOf (MulAut.conj w l * (MulAut.conj w i)⁻¹)) then (1 : R) else 0) = _
    rw [← map_inv, ← map_mul, MulEquiv.orderOf_eq]
    rfl
  · ext i l
    change r (if Odd (orderOf ((l : G) * (i : G)⁻¹)) then (1 : R) else 0) =
      r (if Odd (orderOf (l * i⁻¹)) then 1 else 0)
    rw [← Subgroup.orderOf_coe (l * i⁻¹)]
    rfl

open Classical in
/-- **Brauer restriction of the principal idempotent at fourth roots of unity.** Let $G$ be finite,
let $w\in G$ satisfy $w^4=1$, and put $H=C_G(w)$. For a maximal ideal $I$ above two in the ring
$O$ of complex algebraic integers, there exist an embedding $j:O_I\hookrightarrow\mathbb C$
extending the inclusion of $O$, a ring homomorphism $r:O_I\to O/I$, and idempotent matrices
$E_G,E_H$ over $O_I$. Their entries under $j$ are specified by the ordinary principal character
sums in the respective groups. Applying the same $r$ entrywise gives
$r(E_G)|_{H\times H}=r(E_H)$. No compatibility of $r$ with the quotient map $O\to O/I$ is asserted.
If $w$ is central, the restriction is on all indices.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, Theorem 13.27, principal-block correspondence)][dade1971simple]. -/
public theorem principal_centralizer_restriction {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    (w : G) (hw : w ^ 4 = 1) [Fintype (Subgroup.centralizer ({w} : Set G))] :
    let H := Subgroup.centralizer ({w} : Set G)
    let R := Localization.AtPrime I
    ∃ (j : R →+* ℂ) (r : R →+* (integralClosure ℤ ℂ) ⧸ I), Function.Injective j ∧
      (∀ o : integralClosure ℤ ℂ, j (algebraMap _ _ o) = (o : ℂ)) ∧
      ∃ (E : Matrix G G R) (F : Matrix H H R), E * E = E ∧ F * F = F ∧
      (∀ a b : G, (Fintype.card G : ℂ) * j (E a b) = ∑ c ∈ principalCongruenceClass G I,
        Irr.charFun G c 1 * Irr.charFun G c (a * b⁻¹)) ∧
      (∀ a b : H, (Fintype.card H : ℂ) * j (F a b) = ∑ c ∈ principalCongruenceClass H I,
        Irr.charFun H c 1 * Irr.charFun H c (a * b⁻¹)) ∧
      (r.mapMatrix E).submatrix H.subtype H.subtype = r.mapMatrix F := by
  classical
  intro H R
  obtain ⟨j, hji, hj, ⟨r⟩⟩ := block_local_maps I
  have htwo : (2 : integralClosure ℤ ℂ) ∈ I := by
    simpa using (Ideal.mem_of_liesOver I (Ideal.span ({2} : Set ℤ)) 2).mp
      (Ideal.mem_span_singleton_self (2 : ℤ))
  have ch : CharP ((integralClosure ℤ ℂ) ⧸ I) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    (by simpa only [Nat.cast_ofNat, map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr htwo))
  obtain ⟨p, _, hg, hh⟩ := common_principal_polynomial G H I
  obtain ⟨hE, hGE⟩ := principal_polynomial_projector I j hji hj p hg
  obtain ⟨hF, hHF⟩ := principal_polynomial_projector I j hji hj p hh
  exact ⟨j, r, hji, hj, aeval (oddOp G R) p, aeval (oddOp H R) p, hE, hF, hGE, hHF,
    centralizer_polynomial r w hw p⟩

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
