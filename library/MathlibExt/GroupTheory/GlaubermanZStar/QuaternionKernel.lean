/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.QuaternionMoment
public import MathlibExt.GroupTheory.GlaubermanZStar.QuaternionCounts

/-!
# Signed degrees in the order-four character column

Convert restriction multiplicities to signed integral degrees. Subtracting the constant
and linear orthogonality relations from the quadratic one leaves a ternary form.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

/-- **Signed degree and defect in the quaternion column.** Let $b,d,m,k$ be integers and
$t\in\mathbb C$. Suppose $b^2=1$, $d\ne0$, $d-t=4m$ and $d+t+6b=8k$. There exist integers
$A\ne0$ and $x$ such that $A\equiv1+2x\pmod4$, $b(d-t)^2/d=16x^2/A$, and $x=0$ implies
$t=d$. The proof takes $A=bd$ and $x=bm$.

Source: Arithmetic consequence of the multiplicities in [E. C. Dade, *Character Theory
Pertaining to Finite Simple Groups* (§14, proof of Theorem 14.11)][dade1971blocknotes]. -/
public theorem quaternion_signed_defect (b d m k : ℤ) (t : ℂ) (hb : b ^ 2 = 1)
    (hd : (d : ℂ) ≠ 0) (ht : (d : ℂ) - t = 4 * m) (hs : (d : ℂ) + t + 6 * b = 8 * k) :
    ∃ A x : ℤ, A ≠ 0 ∧ (A : ZMod 4) = 1 + 2 * x ∧
      (b : ℂ) * ((d : ℂ) - t) ^ 2 / d = 16 * (x : ℂ) ^ 2 / A ∧ (x = 0 → t = d) := by
  have hb' : b ≠ 0 := by rintro rfl; norm_num at hb
  have hdeg : d = 2 * m - 3 * b + 4 * k := by
    exact_mod_cast (show (d : ℂ) = 2 * m - 3 * b + 4 * k by linear_combination (ht + hs) / 2)
  have hA : b * d = 1 + 2 * (b * m) + 4 * (b * k - 1) := by
    rw [hdeg]
    linear_combination -3 * hb
  refine ⟨b * d, b * m, mul_ne_zero hb' (fun h ↦ hd (by simp [h])), ?_, ?_, ?_⟩
  · rw [hA]
    push_cast
    rw [show (4 : ZMod 4) = 0 by decide, zero_mul, add_zero]
  · have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb'
    push_cast
    rw [ht]
    field_simp
    ring
  · intro he
    have hm := (mul_eq_zero.mp he).resolve_left hb'
    rw [hm, Int.cast_zero, mul_zero] at ht
    exact (sub_eq_zero.mp ht).symm

private theorem four_support {ι : Type*} [Fintype ι] (b : ι → ℤ) (u : ι) (hu : b u = 1)
    (hb : ∑ i, (b i) ^ 2 = 4) : ∃ S : Finset ι, S.card = 3 ∧
      (∀ i, i ∈ S ↔ i ≠ u ∧ b i ≠ 0) ∧ ∀ i ∈ S, (b i) ^ 2 = 1 := by
  classical
  let a (i : ι) := if i = u then 0 else b i
  have hs : ∑ i, (a i) ^ 2 = 3 := by
    have he (i : ι) : (b i) ^ 2 = (a i) ^ 2 + if i = u then 1 else 0 := by
      by_cases h : i = u <;> simp [a, h, hu]
    simp_rw [he, Finset.sum_add_distrib] at hb
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hb
    omega
  obtain ⟨S, hS, hmem, hsq⟩ := three_coefficient_support a hs
  have hm (i : ι) : i ∈ S ↔ i ≠ u ∧ b i ≠ 0 := by
    rw [hmem]
    by_cases h : i = u <;> simp [a, h]
  exact ⟨S, hS, hm, fun i hi ↦ by simpa [a, ((hm i).mp hi).1] using hsq i hi⟩

private theorem three_defects {ι : Type*} (S : Finset ι) (hS : S.card = 3) (F : ι → ℂ)
    (P : ι → Prop) (he : ∀ i ∈ S, ∃ A x : ℤ, A ≠ 0 ∧ (A : ZMod 4) = 1 + 2 * x ∧
      F i = 16 * (x : ℂ) ^ 2 / A ∧ (x = 0 → P i)) (hs : ∑ i ∈ S, F i = 0) :
    ∀ i ∈ S, P i := by
  classical
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hS
  obtain ⟨a, x, ha, hax, hix, px⟩ := he i (by simp)
  obtain ⟨b, y, hb, hby, hjy, py⟩ := he j (by simp)
  obtain ⟨c, z, hc, hcz, hkz, pz⟩ := he k (by simp)
  simp [hij, hik, hjk, hix, hjy, hkz] at hs
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  field_simp at hs
  have hq : x ^ 2 * b * c + y ^ 2 * a * c + z ^ 2 * a * b = 0 := by
    exact_mod_cast (show (x : ℂ) ^ 2 * b * c + (y : ℂ) ^ 2 * a * c + (z : ℂ) ^ 2 * a * b = 0 by
      linear_combination hs / 16)
  obtain ⟨hx, hy, hz⟩ := quaternion_ternary_descent a b c x y z hax hby hcz hq
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact px hx
  · exact py hy
  · exact pz hz

private theorem sum_defect {ι : Type*} (B : Finset ι) (b d t : ι → ℂ) (hd : ∀ i, d i ≠ 0)
    (h0 : ∑ i ∈ B, b i * d i = 0) (h1 : ∑ i ∈ B, b i * t i = 0)
    (h2 : ∑ i ∈ B, b i * (t i ^ 2 / d i) = 0) : ∑ i ∈ B, b i * (d i - t i) ^ 2 / d i = 0 := by
  have he (i : ι) : b i * (d i - t i) ^ 2 / d i =
      b i * d i - 2 * (b i * t i) + b i * (t i ^ 2 / d i) := by
    field_simp [hd]
    ring
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, h1, h2]
  ring

/-- **A zero defect from the order-four column.** Let $B$ contain a distinguished row with
coefficient, degree and trace all one. Suppose the integral coefficients have squared norm
four, each degree is nonzero, the weighted moments of $d,t,t^2/d$ on $B$ vanish, and the
quaternion restriction multiplicities exist there. Then some other row of $B$ has $t=d$.

Source: Arithmetic alternative to the concluding argument in [E. C. Dade, *Character Theory
Pertaining to Finite Simple Groups* (§14, proof of Theorem 14.11)][dade1971blocknotes]. -/
public theorem quaternion_column_zero_defect {ι : Type*} [Fintype ι] (B : Finset ι) (u : ι)
    (hu : u ∈ B) (b d : ι → ℤ) (t : ι → ℂ) (hb : ∑ i, (b i) ^ 2 = 4)
    (hbu : b u = 1) (hdu : d u = 1) (htu : t u = 1) (hd : ∀ i, (d i : ℂ) ≠ 0)
    (h0 : ∑ i ∈ B, (b i : ℂ) * d i = 0) (h1 : ∑ i ∈ B, (b i : ℂ) * t i = 0)
    (h2 : ∑ i ∈ B, (b i : ℂ) * (t i ^ 2 / d i) = 0)
    (hc : ∀ i ∈ B, ∃ m k : ℕ, (d i : ℂ) - t i = 4 * m ∧
      (d i : ℂ) + t i + 6 * b i = 8 * k) : ∃ i ∈ B, i ≠ u ∧ t i = d i := by
  classical
  obtain ⟨S, hcard, hm, hsq⟩ := four_support b u hbu hb
  let f (i : ι) := (b i : ℂ) * ((d i : ℂ) - t i) ^ 2 / d i
  let F (i : ι) := if i ∈ B then f i else 0
  have hvan (i : ι) (hi : i ∉ S) : F i = 0 := by
    by_cases h : i = u
    · simp [F, f, h, hdu, htu]
    · have hz : b i = 0 := not_not.mp fun hn ↦ hi ((hm i).mpr ⟨h, hn⟩)
      simp [F, f, hz]
  have hsum : ∑ i ∈ S, F i = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ S) (fun i _ ↦ hvan i)]
    simpa only [F, Finset.sum_ite_mem, Finset.univ_inter, f] using
      sum_defect B (fun i ↦ (b i : ℂ)) (fun i ↦ (d i : ℂ)) t hd h0 h1 h2
  have he (i : ι) (hi : i ∈ S) : ∃ A x : ℤ, A ≠ 0 ∧ (A : ZMod 4) = 1 + 2 * x ∧
      F i = 16 * (x : ℂ) ^ 2 / A ∧ (x = 0 → i ∈ B → t i = d i) := by
    by_cases h : i ∈ B
    · obtain ⟨m, k, h₁, h₂⟩ := hc i h
      obtain ⟨A, x, hA, hz, hf, hx⟩ := quaternion_signed_defect (b i) (d i) m k (t i)
        (hsq i hi) (hd i) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
      exact ⟨A, x, hA, hz, by simpa only [F, ite_eq_left h, f] using hf, fun H _ ↦ hx H⟩
    · exact ⟨1, 0, one_ne_zero, by simp, by simp [F, h], fun _ hh ↦ (h hh).elim⟩
  have hall := three_defects S hcard F (fun i ↦ i ∈ B → t i = d i) he hsum
  by_contra! hnone
  have hv (i : ι) (him : i ∈ B) (hi : i ≠ u) : b i = 0 := not_not.mp fun hn ↦
    hnone i him hi (hall i ((hm i).mpr ⟨hi, hn⟩) him)
  rw [Finset.sum_eq_single_of_mem u hu (fun i hi hn ↦ by rw [hv i hi hn, Int.cast_zero, zero_mul]),
    hbu, hdu, Int.cast_one, one_mul] at h0
  exact one_ne_zero h0

end MathlibExt.GroupTheory.GlaubermanZStar
