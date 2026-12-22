/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# The decimal-adic integer ring

At each precision the two prime-power residues reconstruct a unique decimal residue by
Chinese remaindering. The reconstructions commute with reduction in precision, yielding
an isomorphism on the full rings of compatible families, not just on finite quotients.

## References

* K. Kedlaya, UC San Diego Math 204A, fall 2022, problem set 6, problem 6(b), p. 1,
  <https://kskedlaya.org/math204a-fall22/ps6.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **The decimal-adic integer ring.**
A decimal-adic integer is a sequence whose $n$-th term is a residue modulo $10 ^ n$, for
$n\ge0$, and whose reduction to any lower precision agrees with the term at that precision.
Addition and multiplication are componentwise.

Source: posed as an exercise in K. Kedlaya, Math 204A, fall 2022, problem set 6, problem 6(b), p. 1,
<https://kskedlaya.org/math204a-fall22/ps6.pdf>. -/
@[expose] public noncomputable def decimalAdicIntegers : Subring (∀ n : ℕ, ZMod (10 ^ n)) where
  carrier := {x | ∀ i j (h : i ≤ j), ZMod.castHom (pow_dvd_pow 10 h) _ (x j) = x i}
  zero_mem' := fun _ _ _ ↦ map_zero _
  one_mem' := fun _ _ _ ↦ map_one _
  add_mem' hx hy i j h := (map_add _ _ _).trans (congrArg₂ (·+·) (hx i j h) (hy i j h))
  mul_mem' hx hy i j h := (map_mul _ _ _).trans (congrArg₂ (·*·) (hx i j h) (hy i j h))
  neg_mem' hx i j h := (map_neg _ _).trans (congrArg Neg.neg (hx i j h))

private instance dadInst1 : Fact (Nat.Prime 5) := ⟨by decide⟩
private noncomputable abbrev D := decimalAdicIntegers
private noncomputable def level (n : ℕ) : D →+* ZMod (10 ^ n) :=
  (Pi.evalRingHom _ n).comp decimalAdicIntegers.subtype
private noncomputable def proj {p : ℕ} (hp : p ∣ 10) (n : ℕ) : ZMod (10 ^ n) →+* ZMod (p^n) :=
  ZMod.castHom (pow_dvd_pow_of_dvd hp n) _
private lemma compatible {p : ℕ} (hp : p ∣ 10) {i j : ℕ} (h : i ≤ j) :
    (ZMod.castHom (pow_dvd_pow p h) _).comp (proj hp j) =
      (proj hp i).comp (ZMod.castHom (pow_dvd_pow 10 h) _) := Subsingleton.elim ..
private lemma maps {p : ℕ} (hp : p ∣ 10) (i j : ℕ) (h : i ≤ j) :
    (ZMod.castHom (pow_dvd_pow p h) _).comp ((proj hp j).comp (level j)) =
      (proj hp i).comp (level i) := by
  ext x; change ((ZMod.castHom (pow_dvd_pow p h) _).comp (proj hp j)) (x.val j) = _
  rw [compatible hp h,RingHom.comp_apply,x.property i j h]; rfl
private noncomputable def project {p : ℕ} [Fact p.Prime] (hp : p ∣ 10) : D →+* ℤ_[p] :=
  PadicInt.lift (maps hp)
private lemma spec {p : ℕ} [Fact p.Prime] (hp : p ∣ 10) (x : D) (n : ℕ) :
    PadicInt.toZModPow n (project hp x) = proj hp n (x.val n) :=
  DFunLike.congr_fun (PadicInt.lift_spec (maps hp) n) x

private abbrev d2 : 2 ∣ 10 := by decide
private abbrev d5 : 5 ∣ 10 := by decide
private noncomputable def C (n : ℕ) : ZMod (10 ^ n) ≃+* ZMod (2^n) × ZMod (5^n) :=
  (ZMod.ringEquivCongr (by rw [show 10 = 2*5 by decide,mul_pow])).trans
    (ZMod.chineseRemainder (((by decide : Nat.Coprime 2 5).pow_left n).pow_right n))
private lemma compC (n : ℕ) (x : ZMod (10 ^ n)) : C n x = (proj d2 n x,proj d5 n x) :=
  Prod.ext (DFunLike.congr_fun (Subsingleton.elim
    ((RingHom.fst _ _).comp (C n).toRingHom) (proj d2 n)) x)
    (DFunLike.congr_fun (Subsingleton.elim ((RingHom.snd _ _).comp (C n).toRingHom) (proj d5 n)) x)
private noncomputable def join (u : ℤ_[2] × ℤ_[5]) (n : ℕ) : ZMod (10 ^ n) :=
  (C n).symm (PadicInt.toZModPow n u.1,PadicInt.toZModPow n u.2)
private lemma components (u : ℤ_[2] × ℤ_[5]) (n : ℕ) :
    proj d2 n (join u n) = PadicInt.toZModPow n u.1 ∧
    proj d5 n (join u n) = PadicInt.toZModPow n u.2 := by
  have he := (C n).apply_symm_apply (PadicInt.toZModPow n u.1,PadicInt.toZModPow n u.2)
  rw [compC] at he; exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
private lemma join_ok (u : ℤ_[2] × ℤ_[5]) : join u ∈ decimalAdicIntegers := by
  intro i j h; apply (C i).injective; rw [compC,compC]; apply Prod.ext
  · change ((proj d2 i).comp _) (join u j) = proj d2 i (join u i)
    rw [← compatible d2 h,RingHom.comp_apply,(components u j).1,(components u i).1]
    exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow i j h) u.1
  · change ((proj d5 i).comp _) (join u j) = proj d5 i (join u i)
    rw [← compatible d5 h,RingHom.comp_apply,(components u j).2,(components u i).2]
    exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow i j h) u.2

/-- **Decimal-adic integers split into two prime-adic factors.**
The ring of decimal-adic integers is isomorphic to $\mathbb Z_2\times\mathbb Z_5$, the
product of the rings of $2$-adic and $5$-adic integers. At every precision $n$ the two
components are the reductions of the original residue modulo $2^n$ and $5^n$.

Source: posed as an exercise in K. Kedlaya, Math 204A, fall 2022, problem set 6, problem 6(b), p. 1,
<https://kskedlaya.org/math204a-fall22/ps6.pdf>. The isomorphism is derived here. -/
public noncomputable def decimalAdicEquiv :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    decimalAdicIntegers ≃+* ℤ_[2] × ℤ_[5] := by
  exact
    RingEquiv.ofBijective ((project d2).prod (project d5)) ⟨by
    intro x y h; apply Subtype.ext; funext n; apply (C n).injective; rw [compC,compC]
    apply Prod.ext
    · exact (spec d2 x n).symm.trans
        ((congrArg (PadicInt.toZModPow n) (congrArg Prod.fst h)).trans (spec d2 y n))
    · exact (spec d5 x n).symm.trans
        ((congrArg (PadicInt.toZModPow n) (congrArg Prod.snd h)).trans (spec d5 y n)),by
    intro u; refine ⟨⟨join u,join_ok u⟩,Prod.ext ?_ ?_⟩
    · apply PadicInt.ext_of_toZModPow.mp; intro n; exact (spec d2 _ n).trans (components u n).1
    · apply PadicInt.ext_of_toZModPow.mp; intro n; exact (spec d5 _ n).trans (components u n).2⟩

/-- **Prime-power residues of a decimal-adic integer.**
At precision $n$, reducing the two components of a decimal-adic integer $x$ modulo $2^n$
and $5^n$ gives the corresponding reductions of its residue modulo $10^n$.

Source: posed as an exercise in K. Kedlaya, Math 204A, fall 2022, problem set 6, problem 6(b), p. 1,
<https://kskedlaya.org/math204a-fall22/ps6.pdf>. The coordinate description is derived here. -/
public theorem decimalAdicEquiv_residues (x : decimalAdicIntegers) (n : ℕ) :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    PadicInt.toZModPow n (decimalAdicEquiv x).1 = ZMod.cast (x.val n) ∧
      PadicInt.toZModPow n (decimalAdicEquiv x).2 = ZMod.cast (x.val n) :=
  ⟨spec d2 x n,spec d5 x n⟩

/-- **A nontrivial decimal-adic idempotent.**
In the decimal-adic integers there is an element $e$ other than zero and one such that
$e^2=e$ and $e(1-e)=0$. In particular the ring is not an integral domain.

Source: posed as an exercise in K. Kedlaya, Math 204A, fall 2022, problem set 6, problem 6(b), p. 1,
<https://kskedlaya.org/math204a-fall22/ps6.pdf>. The idempotent witness is derived here. -/
public theorem decimalAdic_nontrivial_idempotent :
    ∃ e : decimalAdicIntegers, e ≠ 0 ∧ e ≠ 1 ∧ e^2 = e ∧ e*(1-e) = 0 := by
  let q : ℤ_[2] × ℤ_[5] := (1,0)
  refine ⟨decimalAdicEquiv.symm q,?_,?_,?_,?_⟩
  · intro h; have h' := congrArg decimalAdicEquiv h; simpa [q] using congrArg Prod.fst h'
  · intro h; have h' := congrArg decimalAdicEquiv h; simpa [q] using congrArg Prod.snd h'
  · apply decimalAdicEquiv.injective; simp [q]
  · apply decimalAdicEquiv.injective
    rw [map_mul,map_sub,map_one,decimalAdicEquiv.apply_symm_apply,map_zero]
    apply Prod.ext <;> simp [q]

end MathlibExt.NumberTheory
