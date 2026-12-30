/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import MathlibExt.FieldTheory.FiniteFieldNormalBasis
import MathlibExt.FieldTheory.Finite.KNormalCount

/-!
# The ratio of normal and one-normal elements

Frobenius acts as multiplication by the root of $X^n-1$ in its polynomial quotient, and
`FiniteField.natCard_kNormal` counts the elements of each Frobenius-span codimension by a sum over
the monic divisors of $X^n-1$. When the Frobenius orbit span has codimension one, its annihilator
is $g_a=(X^n-1)/(X-a)$. We count lifts of units modulo $g_a$ to units modulo $X^n-1$.
-/

namespace FiniteField.OneNormalRatio

open _root_.Polynomial Module

-- The monic divisors of `f` of degree `d`, over which `FiniteField.natCard_kNormal` sums.
private abbrev DSet {K : Type*} [Field K] (f : K[X]) (d : ℕ) :=
  {h : K[X] // h.Monic ∧ h ∣ f ∧ h.natDegree = d}

section Lifts

variable {K : Type*} [Field K]

private theorem unit_mk (f p : K[X]) : IsUnit (AdjoinRoot.mk f p) ↔ IsCoprime p f := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v,hv⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot f)
    have h : f ∣ v * p - 1 := AdjoinRoot.mk_eq_zero.mp (by
      rw [map_sub, map_mul, map_one, hv, ← hu, Units.inv_mul, sub_self])
    obtain ⟨w,hw⟩ := h
    exact ⟨v, -w, by linear_combination hw⟩
  · rintro ⟨v,w,hw⟩
    apply IsUnit.of_mul_eq_one_right (AdjoinRoot.mk f v)
    simpa [map_add, map_mul, AdjoinRoot.mk_self] using congrArg (AdjoinRoot.mk f) hw

private noncomputable def unitsEquiv (R : Type*) [CommRing R] : Rˣ ≃ {x : R // IsUnit x} where
  toFun u := ⟨u,u.isUnit⟩
  invFun y := y.prop.unit
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Splitting off one linear cofactor leaves one freely chosen scalar. -/
private noncomputable def liftEquiv [Finite K] (g : K[X]) (hg : g.Monic) (a : K) :
    AdjoinRoot g × K ≃ AdjoinRoot (g * (X - C a)) := by
  let f := g * (X - C a)
  let rep := AdjoinRoot.modByMonicHom hg
  let F (z : AdjoinRoot g × K) := AdjoinRoot.mk f (rep z.1 + C z.2 * g)
  have hf := hg.mul (monic_X_sub_C a)
  let _ : Module.Finite K (AdjoinRoot g) := hg.finite_adjoinRoot
  let _ : Module.Finite K (AdjoinRoot f) := hf.finite_adjoinRoot
  let _ : Finite (AdjoinRoot f) := Module.finite_of_finite K
  refine Equiv.ofBijective F ((Nat.bijective_iff_injective_and_card F).mpr ⟨?_,?_⟩)
  · rintro ⟨y,c⟩ ⟨z,d⟩ h
    have hv := AdjoinRoot.mk_eq_mk.mp h
    have hx : g ∣ (rep y + C c * g) - (rep z + C d * g) := (dvd_mul_right ..).trans hv
    have he := AdjoinRoot.mk_eq_mk.mpr hx
    simp only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero] at he
    rw [show AdjoinRoot.mk g (rep y) = y from AdjoinRoot.mk_leftInverse hg y,
      show AdjoinRoot.mk g (rep z) = z from AdjoinRoot.mk_leftInverse hg z] at he
    obtain rfl : y = z := he
    change g * (X - C a) ∣ rep y + C c * g - (rep y + C d * g) at hv
    rw [show rep y + C c * g - (rep y + C d * g) = g * (C c - C d) by ring,
      mul_dvd_mul_iff_left hg.ne_zero, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, eval_C] at hv
    rw [sub_eq_zero.mp hv]
  · rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := K) (V := AdjoinRoot g),
      Module.natCard_eq_pow_finrank (K := K) (V := AdjoinRoot f),
      (AdjoinRoot.powerBasis' hg).finrank, (AdjoinRoot.powerBasis' hf).finrank]
    simp [natDegree_mul hg.ne_zero (X_sub_C_ne_zero a), pow_succ]

private theorem lift_unit [Finite K] (g : K[X]) (hg : g.Monic) (a : K) (y : AdjoinRoot g) (c : K) :
    IsUnit (liftEquiv g hg a (y,c)) ↔ IsUnit y ∧
      (AdjoinRoot.modByMonicHom hg y).eval a + c * g.eval a ≠ 0 := by
  let p := AdjoinRoot.modByMonicHom hg y
  change IsUnit (AdjoinRoot.mk (g * (X - C a)) (p + C c * g)) ↔ _
  rw [unit_mk, IsCoprime.mul_right_iff, IsCoprime.add_mul_right_left_iff,
    ← unit_mk g, AdjoinRoot.mk_leftInverse hg y]
  apply and_congr_right; intro _
  rw [isCoprime_comm, (irreducible_X_sub_C a).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot.def]
  simp [p]

open scoped Classical in
private theorem phi_lift [Finite K] (g : K[X]) (hg : g.Monic) (a : K) :
    Nat.card (AdjoinRoot (g * (X - C a)))ˣ = Nat.card (AdjoinRoot g)ˣ *
      (if g.eval a = 0 then Nat.card K else Nat.card K - 1) := by
  classical
  let rep := AdjoinRoot.modByMonicHom hg
  let U := {y : AdjoinRoot g // IsUnit y}
  let T (y : U) := {c : K // (rep y.val).eval a + c * g.eval a ≠ 0}
  let e : (Σ y : U, T y) ≃ {z : AdjoinRoot g × K // IsUnit z.1 ∧
      (rep z.1).eval a + z.2 * g.eval a ≠ 0} := {
    toFun := fun z => ⟨(z.1.val,z.2.val),z.1.prop,z.2.prop⟩
    invFun := fun z => ⟨⟨z.val.1,z.prop.1⟩,⟨z.val.2,z.prop.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let E := e.trans ((liftEquiv g hg a).subtypeEquiv (p := fun z => IsUnit z.1 ∧
      (rep z.1).eval a + z.2*g.eval a ≠ 0) (q := IsUnit) (fun z => (lift_unit g hg a z.1 z.2).symm))
  let _ : Module.Finite K (AdjoinRoot g) := hg.finite_adjoinRoot
  let _ : Finite (AdjoinRoot g) := Module.finite_of_finite K
  let _ := Fintype.ofFinite U
  have hc (y : U) : Nat.card (T y) = if g.eval a = 0 then Nat.card K else Nat.card K - 1 := by
    by_cases h : g.eval a = 0
    · have hcp : IsCoprime (rep y.val) g := (unit_mk g _).mp (by
        rw [AdjoinRoot.mk_leftInverse hg y.val]; exact y.prop)
      obtain ⟨u,v,hu⟩ := hcp
      have hp : (rep y.val).eval a ≠ 0 := by
        intro hz; have he := congrArg (eval a) hu; simp [hz,h] at he
      simp [T,h,hp]
    · let t := -(rep y.val).eval a / g.eval a
      have hiff (c : K) : (rep y.val).eval a + c*g.eval a ≠ 0 ↔ c ≠ t := by
        rw [ne_eq, add_eq_zero_iff_neg_eq, eq_comm (a := -(rep y.val).eval a), ← eq_div_iff h]
      change Nat.card {c : K // _} = _
      rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), ite_eq_right h]
      change (({t} : Set K)ᶜ).ncard = _
      rw [Set.ncard_compl _ (Set.toFinite _), Set.ncard_singleton]
  rw [Nat.card_congr (unitsEquiv _), ← Nat.card_congr E, Nat.card_sigma]
  simp_rw [hc]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
    Nat.card_congr (unitsEquiv (AdjoinRoot g))]; rfl

end Lifts

section Divisors

variable {K : Type*} [Field K]
private noncomputable abbrev F (K : Type*) [Field K] (n : ℕ) : K[X] := X ^ n - 1
private abbrev Roots (K : Type*) [Field K] (n : ℕ) := {a : K // a ^ n = 1}

private theorem root_card [Finite K] {n : ℕ} (hn : 0 < n) :
    Nat.card (Roots K n) = n.gcd (Nat.card K - 1) := by
  classical
  let _ := Fintype.ofFinite K
  let e : Roots K n ≃ {u : Kˣ // u ^ n = 1} := {
    toFun := fun a => ⟨Units.mk0 a.val (by rintro hz; have h := a.prop; simp [hz, hn.ne'] at h),
      Units.ext (by simpa using a.prop)⟩
    invFun := fun u => ⟨(u.val : K), by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val u.prop⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => Subtype.ext (Units.ext rfl) }
  let d := n.gcd (Fintype.card Kˣ)
  have hd : d ≠ 0 := (Nat.gcd_pos_of_pos_left _ hn).ne'
  have he (u : Kˣ) : u^n = 1 ↔ u^d = 1 := by
    simp only [← orderOf_dvd_iff_pow_eq_one, d, Nat.dvd_gcd_iff, orderOf_dvd_card, and_true]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [he]; rw [← sum_card_orderOf_eq_card_pow_eq_one hd]
  calc
    _ = ∑ i ∈ d.divisors, Nat.totient i := by
      apply Finset.sum_congr rfl; intro i hi
      exact IsCyclic.card_orderOf_eq_totient
        ((Nat.dvd_of_mem_divisors hi).trans (Nat.gcd_dvd_right ..))
    _ = _ := by rw [Nat.sum_totient]; dsimp [d]; rw [Fintype.card_units, Nat.card_eq_fintype_card]

private noncomputable abbrev omitted {n : ℕ} (a : Roots K n) := F K n /ₘ (X - C a.val)

private theorem factor {n : ℕ} (a : Roots K n) : omitted a * (X - C a.val) = F K n := by
  rw [mul_comm]; apply mul_divByMonic_eq_iff_isRoot.mpr; simp [IsRoot.def, F, a.prop]

private noncomputable def ofRoot {n : ℕ} (hn : 0 < n) (a : Roots K n) : DSet (F K n) (n-1) := by
  have hf : (F K n).Monic := monic_X_pow_sub_one hn.ne'
  have hg := (monic_X_sub_C a.val).of_mul_monic_right ((factor a).symm ▸ hf)
  refine ⟨omitted a,hg,⟨_,(factor a).symm⟩,?_⟩
  have hd := congrArg natDegree (factor a)
  rw [natDegree_mul hg.ne_zero (X_sub_C_ne_zero _), natDegree_X_sub_C] at hd
  have hdeg : (F K n).natDegree = n := by simpa [F] using natDegree_X_pow_sub_C (n := n) (1 : K)
  omega

private noncomputable def rootEquiv {n : ℕ} (hn : 0 < n) : Roots K n ≃ DSet (F K n) (n-1) := by
  refine Equiv.ofBijective (ofRoot hn) ⟨?_,?_⟩
  · intro a b he
    have hh : omitted a = omitted b := congrArg Subtype.val he
    have hx := (factor a).trans (factor b).symm
    rw [hh] at hx
    have hab := mul_left_cancel₀ (ofRoot hn b).prop.1.ne_zero hx
    apply Subtype.ext
    exact C_injective (sub_right_inj.mp hab)
  · rintro ⟨h,hm,⟨d,hd⟩,hg⟩
    have hf : (F K n).Monic := monic_X_pow_sub_one hn.ne'
    have hmd := hm.of_mul_monic_left (hd ▸ hf)
    have hdeg := congrArg natDegree hd
    have hfdeg : (F K n).natDegree = n := by simpa [F] using natDegree_X_pow_sub_C (n := n) (1 : K)
    rw [hfdeg, natDegree_mul hm.ne_zero hmd.ne_zero, hg] at hdeg
    let a := -d.coeff 0
    have hlin : X - C a = d := by rw [hmd.eq_X_add_C (by omega)]; simp [a]
    have hv : (F K n).eval a = 0 := by rw [hd, ← hlin, eval_mul]; simp
    have ha : a ^ n = 1 := by simpa [F,sub_eq_zero] using hv
    let z : Roots K n := ⟨a,ha⟩
    refine ⟨z, Subtype.ext ?_⟩
    change omitted z = h
    apply mul_right_cancel₀ (X_sub_C_ne_zero a)
    exact (factor z).trans (hd.trans (by rw [hlin]))

private theorem eval_omitted {n : ℕ} (a : Roots K n) : (omitted a).eval a.val =
    (n : K) * a.val ^ (n-1) := by
  have hh := congrArg (fun p : K[X] => eval a.val (derivative p)) (factor a)
  simpa [derivative_mul, derivative_X_pow] using hh

private theorem full_count (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    Nat.card {a : L // finrank K (Submodule.span K (Set.range fun i : ℕ => a ^ (Nat.card K ^ i))) =
      finrank K L} = Nat.card (AdjoinRoot (F K (finrank K L)))ˣ := by
  classical
  let n := finrank K L
  let f := F K n
  have hm : f.Monic := monic_X_pow_sub_one (show n ≠ 0 from Module.finrank_pos.ne')
  have hd : f.natDegree = n := by simpa [f,F] using natDegree_X_pow_sub_C (n := n) (1 : K)
  let _ : Unique (DSet f n) := ⟨⟨⟨f,hm,dvd_refl _,hd⟩⟩,fun h => Subtype.ext
    (eq_of_monic_of_dvd_of_natDegree_le h.prop.1 hm h.prop.2.1 (hd.trans h.prop.2.2.symm).le).symm⟩
  have h := natCard_kNormal K L 0 (Nat.zero_le _)
  simp only [Nat.add_zero, Nat.sub_zero] at h
  exact h.trans (show (∑ᶠ g : DSet f n, Nat.card (AdjoinRoot g.val)ˣ) = _ by
    rw [finsum_unique]; rfl)

end Divisors
end FiniteField.OneNormalRatio

namespace FiniteField

open OneNormalRatio _root_.Polynomial Module

/-- **Normal and one-normal elements.** Let $L/K$ be a degree-$n$ extension of a finite field of
order $q$ and characteristic $p$, with $n\ge2$. Let $N_0$ and $N_1$ count the elements whose
Frobenius conjugates span a space over $K$ of dimension $n$ and $n-1$, respectively. Then
$qN_1=\gcd(n,q-1)N_0$ if $p\mid n$, and $(q-1)N_1=\gcd(n,q-1)N_0$ otherwise.

Source: J. J. R. Aguirre and V. G. L. Neumann, *Number of k-normal elements over a finite
field*, [arXiv:2202.09866v1](https://arxiv.org/pdf/2202.09866v1), Theorem 3.1 (2), p. 4,
and Proposition 4.1 (5), pp. 7–8. They give the two product counts and identify the number of
distinct linear factors as $\gcd(n,q-1)$. In Theorem 2.2, pp. 2–3, they attribute the divisor
count to Huczynska, Mullen, Panario and Thomson [3, Theorem 3.5]. Immediately after the proof of
Proposition 4.1 on [p. 8](https://arxiv.org/pdf/2202.09866v1#page=8), Aguirre and Neumann state
$N_1=v_1N_0/q$ when $p\mid n$ and $N_1=v_1N_0/(q-1)$ otherwise, with $v_1=\gcd(n,q-1)$.
Here the denominators are cleared, and the identity is proved by counting unit lifts. -/
public theorem card_oneNormal_mul_eq_normal (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (hn : 2 ≤ finrank K L) :
    let n := finrank K L
    let q := Nat.card K
    let d (a : L) := finrank K (Submodule.span K (Set.range fun i : ℕ => a ^ (q ^ i)))
    (if ringChar K ∣ n then q else q-1) * Nat.card {a : L // d a + 1 = n} =
      n.gcd (q-1) * Nat.card {a : L // d a = n} := by
  classical
  let n := finrank K L
  let f := F K n
  let q := Nat.card K
  have hn' : 0 < n := by change 2 ≤ n at hn; omega
  let c := if ringChar K ∣ n then q else q-1
  have h₁ := natCard_kNormal K L 1 (by omega)
  dsimp only at h₁ ⊢
  rw [h₁, full_count]
  let _ : Finite (DSet f (n-1)) := Finite.of_equiv _ (rootEquiv hn')
  let _ := Fintype.ofFinite (DSet f (n-1))
  let _ := Fintype.ofFinite (Roots K n)
  change c * (∑ᶠ h : DSet f (n-1), Nat.card (AdjoinRoot h.val)ˣ) =
    n.gcd (q-1) * Nat.card (AdjoinRoot f)ˣ
  rw [finsum_eq_sum_of_fintype, ← (rootEquiv (K := K) hn').sum_comp, Finset.mul_sum]
  have term (a : Roots K n) : c * Nat.card (AdjoinRoot ((rootEquiv hn') a).val)ˣ =
      Nat.card (AdjoinRoot f)ˣ := by
    have ha : a.val ≠ 0 := by intro hz; have h := a.prop; simp [hz,hn'.ne'] at h
    have hh := phi_lift (omitted a) (ofRoot hn' a).prop.1 a.val
    rw [OneNormalRatio.factor, eval_omitted, mul_eq_zero,
      CharP.cast_eq_zero_iff K (ringChar K)] at hh
    change c * Nat.card (AdjoinRoot (omitted a))ˣ = Nat.card (AdjoinRoot f)ˣ
    simpa [c, f, q, ha, mul_comm] using hh.symm
  simp_rw [term]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
    root_card hn']; rfl

end FiniteField
