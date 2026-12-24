/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Cyclotomic.LehmerMinpolyTrace
public import MathlibExt.NumberTheory.Cyclotomic.LehmerLaurentIdentity
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic

/-!
# Integer bases for real cyclotomic subfields

## References

* J. S. Milne, *Algebraic Number Theory*, Exercise 6-2.
-/
open IntermediateField
open scoped IntermediateField Algebra ComplexConjugate
namespace IsPrimitiveRoot
private noncomputable abbrev full (z : ℂ) :=
  ℚ⟮z⟯

private noncomputable abbrev tr (z : ℂ) :=
  z + z⁻¹

private noncomputable abbrev R (z : ℂ) :=
  ℤ[tr z]

private lemma conjInv {n : ℕ} {z : ℂ} (hn : 2 < n) (hz : IsPrimitiveRoot z n) :
    conj z = z⁻¹ ∧ conj z ≠ z := by
  have nz := hz.ne_zero (by omega)
  have h : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz.pow_eq_one, norm_one]
  have nr : ‖z‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg _) zero_le_one (by omega : n ≠ 0)).mp (by simpa using h)
  have e : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, nr]
    norm_num
  refine ⟨(eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using e)), ?_⟩; intro eq
  rw [eq, ← pow_two] at e
  have := Nat.le_of_dvd (by decide : 0 < 2) (hz.dvd_of_pow_eq_one 2 e); omega

private lemma isWhole {n : ℕ} {z : ℂ} (hn : 2 < n) (hz : IsPrimitiveRoot z n) {w : ℂ}
    (hw : w ∈ full z) : IsIntegral ℤ w ↔ w ∈ ℤ[z] := by
  let K := full z; let a : K := ⟨z, mem_adjoin_simple_self ℚ z⟩
  let nn : NeZero n := ⟨by omega⟩
  have prim : IsPrimitiveRoot a n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  have cyc := IsPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension ℚ hz
  have integral : IsIntegralClosure ℤ[a] ℤ K :=
    IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton prim
  let b : K := ⟨w, hw⟩; let m := K.val.restrictScalars ℤ
  have mapA : (ℤ[a]).map m = ℤ[z] := by rw [AlgHom.map_adjoin_singleton]; rfl
  constructor
  · intro h; have hb : IsIntegral ℤ b := (isIntegral_algHom_iff m m.injective).mp h
    obtain ⟨v, hv⟩ := (IsIntegralClosure.isIntegral_iff (A := ℤ[a])).mp hb; rw [← mapA]
    exact ⟨v.val, v.2, congrArg m hv⟩
  · intro h; exact adjoin_le_integralClosure (hz.isIntegral (by omega : 0 < n)) h

private lemma decompose {n : ℕ} {z : ℂ} (hn : 2 < n) (hz : IsPrimitiveRoot z n) {w : ℂ}
    (hw : w ∈ ℤ[z]) : ∃ a b : R z, w = a.val + b.val * z := by
  have nz := hz.ne_zero (by omega)
  let t : R z := ⟨tr z, Algebra.self_mem_adjoin_singleton ℤ (tr z)⟩
  have rel : z ^ 2 = t.val * z - 1 := by change _ = (z + z⁻¹) * z - 1; field_simp; ring
  induction hw using Algebra.adjoin_induction with
  | mem a h => obtain rfl := Set.mem_singleton_iff.mp h; exact ⟨0, 1, by simp⟩
  | algebraMap a => exact ⟨algebraMap ℤ (R z) a, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx; obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx; obtain ⟨c, d, rfl⟩ := hy
    exact
      ⟨a * c - b * d, a * d + b * c + b * d * t, by
        push_cast
        linear_combination b.val * d.val * rel⟩

private lemma fixed {n : ℕ} {z : ℂ} (hn : 2 < n) (hz : IsPrimitiveRoot z n) {x : ℂ}
    (hx : x ∈ ℚ⟮tr z⟯) : conj x = x := by
  have h : conj (tr z) = tr z := by simp [tr, (conjInv hn hz).1, add_comm]
  induction hx using adjoin_induction with
  | mem y hy => obtain rfl := Set.mem_singleton_iff.mp hy; exact h
  | algebraMap x => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

private lemma rle (z : ℂ) : R z ≤ (ℚ⟮tr z⟯).toSubalgebra.restrictScalars ℤ :=
  Algebra.adjoin_le (by rintro _ (rfl : _ = _); exact mem_adjoin_simple_self ℚ _)

private lemma independent {n : ℕ} {z : ℂ} (hn : 2 < n) (hz : IsPrimitiveRoot z n)
    (a b c d : R z) (h : a.val + b.val * z = c.val + d.val * z) : a = c ∧ b = d := by
  have cf (w : R z) := fixed hn hz (rle z w.prop); have e := congrArg conj h
  simp only [map_add, map_mul, cf] at e
  have mul : (b.val - d.val) * (conj z - z) = 0 := by linear_combination e - h
  have bd :=
    sub_eq_zero.mp
      ((mul_eq_zero.mp mul).resolve_right (sub_ne_zero.mpr (conjInv hn hz).2))
  exact ⟨Subtype.ext (by rw [bd] at h; exact add_right_cancel h), Subtype.ext bd⟩

/-- **Integer bases in a cyclotomic field and its real subfield.**
Let $n>2$, let $\zeta$ be a primitive $n$th root of unity and $\theta=\zeta+\zeta^{-1}$. The
integers of $\mathbb Q(\theta)$ are $\mathbb Z[\theta]$, with basis
$1,\theta,\dots,\theta^{\varphi(n)/2-1}$, and every integer of $\mathbb Q(\zeta)$ is uniquely
$a+b\zeta$ with $a,b\in\mathbb Z[\theta]$.

Source: posed as an exercise in J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08, Exercise 6-2, p. 104, with Milne’s solution on p. 156. The relative two-element basis is derived here.
-/
public theorem real_cyclotomic_integers_and_relative_integral_basis {n : ℕ} (hn : 2 < n)
    {z : ℂ} (hz : IsPrimitiveRoot z n) :
    let t := z + z⁻¹
    let A := ℤ[t]
    (∀ x ∈ ℚ⟮t⟯, IsIntegral ℤ x ↔ x ∈ A) ∧
      (∃ b : Module.Basis (Fin (n.totient / 2)) ℤ A, ∀ i, ((b i : A) : ℂ) = t ^ i.val) ∧
        ∀ x ∈ ℚ⟮z⟯, IsIntegral ℤ x → ∃! p : A × A, x = p.1.val + p.2.val * z := by
  intro t A; let nn : NeZero n := ⟨by omega⟩; have nz := hz.ne_zero (by omega)
  have hK : t ∈ full z :=
    (full z).add_mem (mem_adjoin_simple_self ℚ z)
      ((full z).inv_mem (mem_adjoin_simple_self ℚ z))
  have iz := hz.isIntegral (by omega)
  have it : IsIntegral ℤ t :=
    iz.add (by change IsIntegral ℤ z⁻¹; exact hz.inv.isIntegral (by omega))
  have inside : ℚ⟮t⟯ ≤ full z := adjoin_simple_le_iff.mpr hK; refine ⟨?_, ?_, ?_⟩
  · intro x hx; constructor
    · intro h; obtain ⟨a, b, he⟩ := decompose hn hz ((isWhole hn hz (inside hx)).mp h)
      have c := congrArg conj he; have cf (w : R z) := fixed hn hz (rle z w.2)
      simp only [map_add, map_mul, cf, fixed hn hz hx] at c
      have mul : b.val * (conj z - z) = 0 := by linear_combination he - c
      have b0 := (mul_eq_zero.mp mul).resolve_right (sub_ne_zero.mpr (conjInv hn hz).2)
      rw [b0, zero_mul, add_zero] at he; exact he ▸ a.prop
    · exact fun h => adjoin_le_integralClosure it h
  · let pb := Algebra.adjoin.powerBasis' it
    have dim : pb.dim = n.totient / 2 := by
      rw [Algebra.adjoin.powerBasis'_dim, ←
        MetaMathlibExt.realCyclotomicPolynomial_eq_minpoly_trace hn hz,
        (MetaMathlibExt.natDegree_realCyclotomicPolynomial n hn).2]
    refine ⟨pb.basis.reindex (finCongr dim), fun i => ?_⟩
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    change (pb.gen.val) ^ i.val = _; rw [Algebra.adjoin.powerBasis'_gen]
  · intro x hx hi; obtain ⟨a, b, h⟩ := decompose hn hz ((isWhole hn hz hx).mp hi)
    exact
      ⟨(a, b), h, fun (c, d) e =>
        Prod.ext (independent hn hz c d a b (e.symm.trans h)).1
          (independent hn hz c d a b (e.symm.trans h)).2⟩


end IsPrimitiveRoot
