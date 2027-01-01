/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.PrimitiveCount
import Mathlib.Data.Int.GCD

/-!
# All representations of a positive integer by the principal form

The gcd of the two coordinates is the unique positive scale of a primitive representation. Its
square divides the represented integer. Both signs of a primitive vector are counted.
-/

namespace MetaMathlibExt.StarkHeegner

private abbrev value (c : ℕ) (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.1 * z.2 + c * z.2 ^ 2

private abbrev Reps (c n : ℕ) := {z : ℤ × ℤ // value c z = n}

private abbrev Prim (c n : ℕ) := {z : ℤ × ℤ // IsCoprime z.1 z.2 ∧ value c z = n}

/-- **Finite representation fibers of the principal form.** For $c>1$ and $n\ge0$ there are
only finitely many integer pairs with $x^2+xy+cy^2=n$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§2, (17.4))][openmaths2026classnumbersi]. -/
public theorem finite_representations {c : ℕ} (hc : 1 < c) (n : ℕ) :
    Finite {z : ℤ × ℤ // z.1 ^ 2 + z.1 * z.2 + c * z.2 ^ 2 = n} := by
  let B := Finset.Icc (-(2 * n + 1 : ℤ)) (2 * n + 1)
  have hmem (z : Reps c n) : z.val.1 ∈ B ∧ z.val.2 ∈ B := by
    obtain ⟨⟨x, y⟩, he⟩ := z
    change x ^ 2 + x * y + c * y ^ 2 = n at he
    have hcy := mul_nonneg (by exact_mod_cast (show 0 ≤ (c : ℤ) - 1 by omega) : 0 ≤ (c : ℤ) - 1)
      (sq_nonneg y)
    have hx : x ^ 2 ≤ 2 * (n : ℤ) := by nlinarith [sq_nonneg (x + y), sq_nonneg y]
    have hy : y ^ 2 ≤ 2 * (n : ℤ) := by nlinarith [sq_nonneg (x + y), sq_nonneg x]
    have hbound (u : ℤ) (h : u ^ 2 ≤ 2 * (n : ℤ)) : u ∈ B := by
      apply Finset.mem_Icc.mpr
      constructor <;> by_contra! he' <;> nlinarith [sq_nonneg (u + 1), sq_nonneg (u - 1)]
    exact ⟨hbound x hx, hbound y hy⟩
  let f (z : Reps c n) : B × B := (⟨z.val.1, (hmem z).1⟩, ⟨z.val.2, (hmem z).2⟩)
  exact Finite.of_injective f fun _ _ he ↦ Subtype.ext (Prod.ext
    (congrArg (fun z : B × B ↦ z.1.val) he) (congrArg (fun z : B × B ↦ z.2.val) he))

private abbrev squareDivisors (n : ℕ) := n.divisors.filter fun g ↦ g ^ 2 ∣ n

private theorem scale_value (c g : ℕ) (x y : ℤ) :
    value c ((g : ℤ) * x, (g : ℤ) * y) = (g : ℤ) ^ 2 * value c (x, y) := by dsimp [value]; ring

private theorem count_by_scale {c n : ℕ} (hc : 1 < c) (hn : 0 < n) :
    Nat.card (Reps c n) = ∑ g ∈ squareDivisors n, Nat.card (Prim c (n / g ^ 2)) := by
  classical
  let S := squareDivisors n
  have hdiv (g : S) : g.val ^ 2 ∣ n := (Finset.mem_filter.mp g.prop).2
  have hpos (g : S) : 0 < g.val := Nat.pos_of_mem_divisors (Finset.mem_filter.mp g.prop).1
  let scale (p : Σ g : S, Prim c (n / g.val ^ 2)) : Reps c n :=
    ⟨((p.1.val : ℤ) * p.2.val.1, (p.1.val : ℤ) * p.2.val.2), by
      rw [scale_value, show value c (p.2.val.1, p.2.val.2) = _ from p.2.prop.2]
      exact_mod_cast Nat.mul_div_cancel' (hdiv p.1)⟩
  have hgcd (g : S) (u : Prim c (n / g.val ^ 2)) :
      (scale ⟨g, u⟩).val.1.gcd (scale ⟨g, u⟩).val.2 = g.val := by
    simp only [scale, Int.gcd_mul_left, Int.natAbs_natCast,
      Int.isCoprime_iff_gcd_eq_one.mp u.prop.1, mul_one]
  have hinj : Function.Injective scale := by
    rintro ⟨g, a⟩ ⟨g', b⟩ he
    have hgg : g = g' := Subtype.ext ((hgcd g a).symm.trans ((congrArg
      (fun z : Reps c n ↦ z.val.1.gcd z.val.2) he).trans (hgcd g' b)))
    subst g'
    congr 1
    apply Subtype.ext
    have hne : (g.val : ℤ) ≠ 0 := by exact_mod_cast (hpos g).ne'
    exact Prod.ext (mul_left_cancel₀ hne (congrArg (fun z : Reps c n ↦ z.val.1) he))
      (mul_left_cancel₀ hne (congrArg (fun z : Reps c n ↦ z.val.2) he))
  have hsur : Function.Surjective scale := by
    rintro ⟨⟨x, y⟩, he⟩
    have hg : 0 < x.gcd y := Int.gcd_pos_iff.mpr (by
      by_contra! hz
      obtain ⟨rfl, rfl⟩ := hz
      have hzero : (0 : ℤ) = n := by simpa [value] using he
      omega)
    obtain ⟨g, u, v, hgp, huv, hxu, hyv⟩ := Int.exists_gcd_one' hg
    have heq : (g : ℤ) ^ 2 * value c (u, v) = n := by
      rw [← scale_value, mul_comm (g : ℤ), ← hxu, mul_comm (g : ℤ), ← hyv]
      exact he
    have hdvd : g ^ 2 ∣ n := Int.natCast_dvd_natCast.mp ⟨value c (u, v), by simpa using heq.symm⟩
    let G : S := ⟨g, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(dvd_pow_self g (by decide : 2 ≠ 0)).trans hdvd, hn.ne'⟩, hdvd⟩⟩
    have hv : value c (u, v) = ((n / g ^ 2 : ℕ) : ℤ) := by
      apply mul_left_cancel₀ (by positivity : (g : ℤ) ^ 2 ≠ 0)
      exact heq.trans (by exact_mod_cast (Nat.mul_div_cancel' hdvd).symm)
    refine ⟨⟨G, ⟨(u, v), Int.isCoprime_iff_gcd_eq_one.mpr huv, hv⟩⟩, Subtype.ext ?_⟩
    exact Prod.ext (by simpa only [scale, G, mul_comm] using hxu.symm)
      (by simpa only [scale, G, mul_comm] using hyv.symm)
  have hfin (g : S) : Finite (Prim c (n / g.val ^ 2)) := by
    have hrepr : Finite (Reps c (n / g.val ^ 2)) := finite_representations hc _
    exact Finite.of_injective (fun z ↦ (⟨z.val, z.prop.2⟩ : Reps c (n / g.val ^ 2)))
      fun _ _ he ↦ Subtype.ext (congrArg (fun w : Reps c (n / g.val ^ 2) ↦ w.val) he)
  rw [← Nat.card_congr (Equiv.ofBijective scale ⟨hinj, hsur⟩), Nat.card_sigma]
  exact Finset.sum_coe_sort S (fun g ↦ Nat.card (Prim c (n / g ^ 2)))

/-- **All coefficients of the principal form.** For fundamental $D=1-4c<-4$ with $h(D)=1$ and
$n>0$, count all integer pairs representing $n$ by $x^2+xy+cy^2$, without a coprimality
restriction. Their number is $2\sum_{g^2\mid n}\nu_D(n/g^2)$, where
$\nu_D(v)=\sum_{ab=v}|\mu(a)|\chi_D(b)$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§2, (17.4)–(17.8))][openmaths2026classnumbersi]. -/
public theorem principal_representation_count {c n : ℕ} (hn : 0 < n) (hc : 1 < c)
    (hf : IsFundamentalDiscriminant (1 - 4 * (c : ℤ)))
    (hone : gaussClassNumber (1 - 4 * (c : ℤ)) = 1) :
    (Nat.card {z : ℤ × ℤ // z.1 ^ 2 + z.1 * z.2 + c * z.2 ^ 2 = n} : ℤ) =
      2 * ∑ g ∈ n.divisors with g ^ 2 ∣ n,
        AbsMoebiusKronecker.nu (1 - 4 * (c : ℤ)) (n / g ^ 2) := by
  change (Nat.card (Reps c n) : ℤ) = _
  rw [count_by_scale hc hn, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  have hdvd := (Finset.mem_filter.mp hg).2
  have hpos := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hg).1
  exact principal_primitive_count (Nat.div_pos (Nat.le_of_dvd hn hdvd) (pow_pos hpos 2)) hc hf hone

end MetaMathlibExt.StarkHeegner
