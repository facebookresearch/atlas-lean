/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.UniqueProds.Basic
public import MathlibExt.GroupTheory.LeftOrderable
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A unique product group that is not left-orderable (Kourovka Notebook Problem 15.49)

Every left-orderable group has unique products. Problem 15.49 of the Kourovka Notebook
(P. Linnell) concerns the converse, and `uniqueProductGroupNotLeftOrderable_holds` shows that the
converse fails.

The proof is purely algebraic and does not use the resolution cited below. Let `ℤ[ω]` be the ring of
Eisenstein integers, with `ω² = ω - 1`, and let `θ = 2ω - 1`, so that `θ² = -3`. In the quaternion
algebra over `ℤ[ω]` with `i² = -1`, `j² = θ` and `k = ij`, let `Γ` be the group of the elements
`x₀ + x₁i + x₂j + x₃k` of norm one with `x₀ ≡ 1` and `x₁ ≡ 0` modulo `θ`.

* `Γ` has unique products. If `g ∈ Γ` has real part `x₀`, then `g + g⁻¹ = 2x₀` and `x₀ ≠ 0`. Let the
  size of a quaternion be the sum of the norms of its four coordinates. By the parallelogram law, if
  `g ≠ 1` then, for every `x ∈ Γ`, one of `gx` and `g⁻¹x` is larger than `x`. Hence a largest
  element of a product set `AB` has only one factorisation.
* `Γ` is not left-orderable. There are elements `a`, `b`, `c`, `d` of `Γ` such that, for every
  choice of one element from each of the pairs `{a, a⁻¹}`, `{b, b⁻¹}`, `{c, c⁻¹}`, `{d, d⁻¹}`, some
  nonempty product of the chosen elements, repetitions allowed, is `1`. In a left order, choosing
  the element greater than `1` from each pair would make all these products greater than `1`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.UniqueProductNotLeftOrderableKourovka15Problem49Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 15.49 (P.
Linnell) (not read; unverified). UnsolvedMath record UM-00701137 (`KOU-15.49`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The unique product property is Mathlib's `UniqueProds`: for finite nonempty `A, B` some `a₀ ∈ A`,
`b₀ ∈ B` form the only pair with product `a₀ b₀`. Left-orderable means a linear order invariant
under left multiplication.
-/

/-- **Kourovka Problem 15.49 (unique product groups and left orders).** The statement, asked by
P. Linnell, that there exists a group $G$ with unique products that is not left-orderable. Here $G$
has unique products if for all finite nonempty subsets $X, Y \subseteq G$ there are $x_0 \in X$ and
$y_0 \in Y$ such that $(x_0, y_0)$ is the only pair $(x, y) \in X \times Y$ with $xy = x_0 y_0$. -/
def uniqueProductGroupNotLeftOrderable : Prop :=
  ∃ (G : Type) (_ : Group G), UniqueProds G ∧ ¬ IsLeftOrderable G

/-! ### A criterion for unique products -/

/-- A group has unique products if it carries a function `f` to a linear order such that `f (g * x)`
or `f (g⁻¹ * x)` is larger than `f x` whenever `g ≠ 1`. -/
private theorem uniqueProds_of_lt_or_lt {G ι : Type*} [Group G] [LinearOrder ι] (f : G → ι)
    (hf : ∀ g x : G, g ≠ 1 → f x < f (g * x) ∨ f x < f (g⁻¹ * x)) : UniqueProds G where
  uniqueMul_of_nonempty {A B} hA hB := by
    obtain ⟨⟨a, b⟩, hab, hmax⟩ :=
      (A ×ˢ B).exists_max_image (fun p ↦ f (p.1 * p.2)) (hA.product hB)
    rw [Finset.mem_product] at hab
    refine ⟨a, hab.1, b, hab.2, fun a' b' ha' hb' h ↦ ?_⟩
    have haa : a' = a := by
      by_contra hne
      rcases hf (a' * a⁻¹) (a * b) (by rwa [ne_eq, mul_inv_eq_one]) with h1 | h1
      · refine (hmax (a', b) (Finset.mk_mem_product ha' hab.2)).not_gt ?_
        simpa [mul_assoc] using h1
      · refine (hmax (a, b') (Finset.mk_mem_product hab.1 hb')).not_gt ?_
        have h2 : (a' * a⁻¹)⁻¹ * (a * b) = a * b' := by simp [← h, mul_assoc]
        rwa [h2] at h1
    subst haa
    exact ⟨rfl, mul_left_cancel h⟩

/-! ### The Eisenstein integers and the size of a quaternion -/

open scoped Quaternion

/-- The ring `ℤ[ω]` of Eisenstein integers, with `ω² = -1 + ω`. -/
private abbrev Eis : Type := QuadraticAlgebra ℤ (-1) 1

/-- The square root `θ = -1 + 2ω` of `-3`. -/
private abbrev θ : Eis := ⟨-1, 2⟩

/-- The quaternion algebra over `ℤ[ω]` with `i² = -1` and `j² = θ`. -/
private abbrev Quat : Type := ℍ[Eis, -1, θ]

private instance instIsDomainEis : IsDomain Eis :=
  QuadraticAlgebra.Int.isDomain_iff.2 fun ⟨r, hr⟩ ↦ by
    rw [QuadraticAlgebra.discr_def] at hr
    linarith [mul_self_nonneg r]

private theorem norm_nonneg (z : Eis) : 0 ≤ z.norm := by
  rw [QuadraticAlgebra.norm_def]
  nlinarith [sq_nonneg (z.re + z.im), sq_nonneg z.re, sq_nonneg z.im]

private theorem norm_pos {z : Eis} (hz : z ≠ 0) : 0 < z.norm :=
  (norm_nonneg z).lt_of_ne' <| mem_nonZeroDivisors_iff_ne_zero.1 <|
    QuadraticAlgebra.norm_mem_nonZeroDivisors_iff.2 <| mem_nonZeroDivisors_iff_ne_zero.2 hz

/-- The size of a quaternion: the sum of the norms of its coordinates. -/
private def size (x : Quat) : ℤ := x.re.norm + x.imI.norm + x.imJ.norm + x.imK.norm

private theorem size_nonneg (x : Quat) : 0 ≤ size x :=
  add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    (norm_nonneg _)

private theorem eq_zero_of_size_nonpos {x : Quat} (h : size x ≤ 0) : x = 0 := by
  have h1 := norm_nonneg x.re
  have h2 := norm_nonneg x.imI
  have h3 := norm_nonneg x.imJ
  have h4 := norm_nonneg x.imK
  unfold size at h
  ext1 <;> by_contra hz <;> linarith [norm_pos hz]

private theorem size_smul (c : Eis) (x : Quat) : size (c • x) = c.norm * size x := by
  simp [size, mul_add]

/-- The parallelogram law. -/
private theorem size_add_add_size_sub (x y : Quat) :
    size (x + y) + size (x - y) = 2 * (size x + size y) := by
  simp [size, QuadraticAlgebra.norm_def]
  ring

private theorem mul_add_star_mul (g x : Quat) : g * x + star g * x = (2 * g.re) • x := by
  rw [← add_mul, QuaternionAlgebra.self_add_star', QuaternionAlgebra.coe_mul_eq_smul, zero_mul,
    add_zero]

/-- If the real part of `g` is not zero and `g` is not its own conjugate, then left multiplication
by `g` or by its conjugate enlarges every `x` of norm one. -/
private theorem size_lt_or_size_lt {g x : Quat} (hre : g.re ≠ 0) (hg : g ≠ star g)
    (hx : x * star x = 1) : size x < size (g * x) ∨ size x < size (star g * x) := by
  by_contra! h
  have h1 := size_add_add_size_sub (g * x) (star g * x)
  rw [mul_add_star_mul, size_smul, map_mul, show (2 : Eis).norm = 4 by decide] at h1
  have h2 : size x ≤ g.re.norm * size x :=
    le_mul_of_one_le_left (size_nonneg x) (norm_pos hre)
  have h3 : size (g * x - star g * x) ≤ 0 := by linarith
  have h4 := eq_zero_of_size_nonpos h3
  rw [← sub_mul] at h4
  refine hg (sub_eq_zero.1 ?_)
  rw [← mul_one (g - star g), ← hx, ← mul_assoc, h4, zero_mul]

/-! ### The group -/

private theorem not_dvd {z : Eis} (hz : ¬ (3 : ℤ) ∣ z.norm) : ¬ θ ∣ z := by
  rintro ⟨w, rfl⟩
  exact hz ⟨w.norm, by rw [map_mul]; congr 1⟩

/-- The group of the quaternions `x₀ + x₁i + x₂j + x₃k` of norm one with `x₀ ≡ 1` and `x₁ ≡ 0`
modulo `θ`. -/
private def Γ : Subgroup (unitary Quat) where
  carrier := {g | θ ∣ (g : Quat).re - 1 ∧ θ ∣ (g : Quat).imI}
  one_mem' := by simp
  mul_mem' := by
    rintro ⟨g, _⟩ ⟨h, _⟩ ⟨⟨a, (ha : g.re - 1 = θ * a)⟩, ⟨b, (hb : g.imI = θ * b)⟩⟩
      ⟨⟨c, (hc : h.re - 1 = θ * c)⟩, ⟨d, (hd : h.imI = θ * d)⟩⟩
    constructor
    · refine ⟨a * h.re + c - b * h.imI + (g.imJ * h.imJ + g.imK * h.imK), ?_⟩
      simp only [Submonoid.mk_mul_mk, QuaternionAlgebra.re_mul]
      linear_combination h.re * ha + hc - h.imI * hb
    · refine ⟨g.re * d + b * h.re + (g.imK * h.imJ - g.imJ * h.imK), ?_⟩
      simp only [Submonoid.mk_mul_mk, QuaternionAlgebra.imI_mul]
      linear_combination g.re * hd + h.re * hb
  inv_mem' := by
    rintro ⟨g, _⟩ ⟨ha, hb⟩
    exact ⟨by simpa [← Unitary.star_eq_inv] using ha, by simpa [← Unitary.star_eq_inv] using hb⟩

private theorem re_ne_zero {x : Quat} (hx : θ ∣ x.re - 1) : x.re ≠ 0 := by
  intro h
  rw [h] at hx
  exact not_dvd (by decide) hx

private theorem eq_one_of_eq_star {x : Quat} (hx : x * star x = 1) (hre : θ ∣ x.re - 1)
    (h : x = star x) : x = 1 := by
  have h1 : x = x.re := QuaternionAlgebra.star_eq_self.1 h.symm
  rw [← h, h1, ← QuaternionAlgebra.coe_mul, ← QuaternionAlgebra.coe_one,
    QuaternionAlgebra.coe_inj, mul_self_eq_one_iff] at hx
  rcases hx with hx | hx
  · rw [h1, hx, QuaternionAlgebra.coe_one]
  · rw [hx] at hre
    exact absurd hre (not_dvd (by decide))

private theorem uniqueProds_Γ : UniqueProds Γ := by
  refine uniqueProds_of_lt_or_lt (fun g ↦ size ((g : unitary Quat) : Quat)) fun g x hg ↦ ?_
  refine size_lt_or_size_lt (re_ne_zero g.2.1) (fun h ↦ hg ?_)
    (Unitary.mul_star_self_of_mem x.1.2)
  exact Subtype.ext <| Subtype.ext <|
    eq_one_of_eq_star (Unitary.mul_star_self_of_mem g.1.2) g.2.1 h

/-! ### The group is not left-orderable -/

private instance instDecidableEqQuat : DecidableEq Quat :=
  fun _ _ ↦ decidable_of_iff _ QuaternionAlgebra.ext_iff.symm

/-- The element `ω² - ωj`. -/
private def a : Γ :=
  ⟨⟨⟨⟨-1, 1⟩, 0, ⟨0, -1⟩, 0⟩, by decide, by decide⟩, ⟨⟨0, 1⟩, by decide⟩, ⟨0, by decide⟩⟩

/-- The element `ω² - ωk`. -/
private def b : Γ :=
  ⟨⟨⟨⟨-1, 1⟩, 0, 0, ⟨0, -1⟩⟩, by decide, by decide⟩, ⟨⟨0, 1⟩, by decide⟩, ⟨0, by decide⟩⟩

/-- The element `-ω - j - ωk`. -/
private def c : Γ :=
  ⟨⟨⟨⟨0, -1⟩, 0, -1, ⟨0, -1⟩⟩, by decide, by decide⟩, ⟨⟨-1, 1⟩, by decide⟩, ⟨0, by decide⟩⟩

/-- The element `-ω - ωj + k`. -/
private def d : Γ :=
  ⟨⟨⟨⟨0, -1⟩, 0, ⟨0, -1⟩, 1⟩, by decide, by decide⟩, ⟨⟨-1, 1⟩, by decide⟩, ⟨0, by decide⟩⟩

/-- No set of elements of `Γ` contains `a`, omits `1`, is closed under multiplication and contains
one of `x` and `x⁻¹` for every `x ≠ 1`: whichever of `b^±1`, `c^±1` and `d^±1` it contains, some
product of these and `a` is `1`. The eight products were found by a computer search. -/
private theorem false_of_cone (P : Γ → Prop) (hone : ¬ P 1)
    (hmul : ∀ x y, P x → P y → P (x * y)) (htot : ∀ x, x ≠ 1 → P x ∨ P x⁻¹) (ha : P a) :
    False := by
  have key (l : List Γ) (h0 : l ≠ []) (h1 : l.prod = 1) (h : ∀ x ∈ l, P x) : False :=
    hone (h1 ▸ List.prod_induction_nonempty P hmul h0 h)
  rcases htot b (by decide) with hb | hb <;> rcases htot c (by decide) with hc | hc <;>
    rcases htot d (by decide) with hd | hd
  · exact key [a, a, c, a, b, a, d, d, a, b, a, c]
      (by simp) (by decide +kernel) (by simp [ha, hb, hc, hd])
  · exact key [a, a, c, d⁻¹, c, b, c, c, b, c, d⁻¹, c]
      (by simp) (by decide +kernel) (by simp [ha, hb, hc, hd])
  · exact key [c⁻¹, d, a, b, a, d, d, a, d, d, a, b, a, d, a, b, a, d, d, a, b, a, d, a, b, a, d,
      d, a, d, d, a, b, a, d, c⁻¹]
      (by simp) (by decide +kernel) (by simp [ha, hb, hc, hd])
  · exact key [a, b, d⁻¹, c⁻¹, d⁻¹, b, b, d⁻¹, b, b, d⁻¹, c⁻¹, d⁻¹, b, d⁻¹, c⁻¹, d⁻¹, b, b, d⁻¹,
      c⁻¹, d⁻¹, b, d⁻¹, c⁻¹, d⁻¹, b, b, d⁻¹, b, b, d⁻¹, c⁻¹, d⁻¹, b, a]
      (by simp) (by decide +kernel) (by simp [ha, hb, hc, hd])
  · exact key [a, d, c, d, b⁻¹, b⁻¹, d, c, d, a, d, d]
      (by simp) (by decide +kernel) (by simp [ha, hb, hc, hd])
  · exact key [b⁻¹, a, c, d⁻¹, c, a, a, c, a, a, c, d⁻¹, c, a, c, d⁻¹, c, a, a, c, d⁻¹, c, a, c,
      d⁻¹, c, a, a, c, a, a, c, d⁻¹, c, a, b⁻¹]
      (by simp) (by decide +kernel) (by simp [ha, hb, hc, hd])
  · exact key [a, b⁻¹, c⁻¹, c⁻¹, b⁻¹, a, b⁻¹, d, b⁻¹, b⁻¹, d, b⁻¹]
      (by simp) (by decide +kernel) (by simp [ha, hb, hc, hd])
  · exact key [d⁻¹, c⁻¹, b⁻¹, a, b⁻¹, c⁻¹, c⁻¹, b⁻¹, c⁻¹, c⁻¹, b⁻¹, a, b⁻¹, c⁻¹, b⁻¹, a, b⁻¹, c⁻¹,
      c⁻¹, b⁻¹, a, b⁻¹, c⁻¹, b⁻¹, a, b⁻¹, c⁻¹, c⁻¹, b⁻¹, c⁻¹, c⁻¹, b⁻¹, a, b⁻¹, c⁻¹, d⁻¹]
      (by simp) (by decide +kernel) (by simp [ha, hb, hc, hd])

private theorem not_isLeftOrderable_Γ : ¬ IsLeftOrderable Γ := by
  rintro ⟨r, hr⟩
  let := r
  have : MulLeftStrictMono Γ := ⟨fun z x y h ↦
    (hr x y z h.le).lt_of_ne fun e ↦ h.ne (mul_left_cancel e)⟩
  rcases lt_or_gt_of_ne (show (1 : Γ) ≠ a by decide) with ha | ha
  · refine false_of_cone (1 < ·) (lt_irrefl 1) (fun _ _ ↦ Left.one_lt_mul) (fun x hx ↦ ?_) ha
    exact hx.lt_or_gt.symm.imp_right Left.one_lt_inv_iff.2
  · refine false_of_cone (· < 1) (lt_irrefl 1) (fun _ _ ↦ Left.mul_lt_one) (fun x hx ↦ ?_) ha
    exact hx.lt_or_gt.imp_right Left.inv_lt_one_iff.2

/-- **A unique product group need not be left-orderable.** There exists a group $G$ that has unique
products but is not left-orderable: for all finite nonempty subsets $X, Y \subseteq G$ there are
$x_0 \in X$ and $y_0 \in Y$ such that $(x_0, y_0)$ is the only pair $(x, y) \in X \times Y$ with
$xy = x_0 y_0$, and yet $G$ admits no linear order invariant under left multiplication.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 15.49 (P.
Linnell) (not read; unverified); resolution: N. Dunfield, Appendix B in S. Kionke and J. Raimbault,
On geometric aspects of diffuse groups, Doc. Math. 21 (2016), 873-915, arXiv:1411.6449, Section 2.2
and the appendix (diffuse groups have unique products, by Bowditch's observation; the appendix gives
a compact hyperbolic 3-manifold group that is diffuse but not left-orderable); Kourovka Archive,
Problem 15.49 (answered in the affirmative) (not read; unverified), https://arxiv.org/abs/1411.6449.
-/
theorem uniqueProductGroupNotLeftOrderable_holds : uniqueProductGroupNotLeftOrderable :=
  ⟨Γ, inferInstance, uniqueProds_Γ, not_isLeftOrderable_Γ⟩

end MathlibExt.GroupTheory.UniqueProductNotLeftOrderableKourovka15Problem49Wanted
