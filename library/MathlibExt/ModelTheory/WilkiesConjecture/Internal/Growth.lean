/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.WilkiesConjecture.Internal.RootBounds
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial growth and height estimates
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set Filter Topology

noncomputable section

variable {d n : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {q : Vec 2 → ℝ}

-- The zero set of a polynomial function is semialgebraic (from Mathlib's
-- `FirstOrder.Ring.mvPolynomial_zeroLocus_definable`).
theorem Cost.semialg_zero {p : Vec n → ℝ} (hp : Cost ∅ d p) :
    IsSemialgebraic {z | p z = 0} := by
  obtain ⟨P, -, he⟩ := hp.polynomial
  have h := (FirstOrder.Ring.mvPolynomial_zeroLocus_definable (K := ℝ) {P}).mono (subset_univ _)
  unfold IsSemialgebraic
  convert h using 1
  ext z
  simp [MvPolynomial.zeroLocus_span, MvPolynomial.aeval_eq_eval, he]

-- For `a < b`, the condition `a ≤ z i ≤ b` defines a semialgebraic set.
theorem semialg_interval (i : Fin n) {a b : ℝ} (hab : a < b) :
    IsSemialgebraic {z : Vec n | z i ∈ Icc a b} := by
  have hi : IsSemialgebraic {z : Vec n | z i ∈ Ioo a b} := by
    have h := (isSemialgebraic_Ioo_fin_one hab).preimage_comp (fun _ : Fin 1 => i)
    unfold IsSemialgebraic
    convert h using 1
    ext; simp
  have ha := ((Cost.proj (s := ∅) i).sub_const a).semialg_zero
  have hb := ((Cost.proj (s := ∅) i).sub_const b).semialg_zero
  unfold IsSemialgebraic at *
  convert (hi.union ha).union hb using 1
  ext z
  simp only [mem_ofPred_eq, mem_union, mem_Icc, mem_Ioo, sub_eq_zero]
  constructor
  · rintro ⟨h₁, h₂⟩
    rcases h₁.eq_or_lt with h₁ | h₁
    · exact Or.inl (Or.inr h₁.symm)
    rcases h₂.eq_or_lt with h₂ | h₂
    · exact Or.inr h₂
    exact Or.inl (Or.inl ⟨h₁, h₂⟩)
  · rintro ((⟨h₁, h₂⟩ | h) | h) <;> constructor <;> linarith

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set Polynomial

noncomputable section

variable {d n : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {q : Vec 2 → ℝ}

-- Restriction to an affine line gives a univariate polynomial of bounded degree.
theorem Cost.restrict {p : Vec n → ℝ} (hp : Cost ∅ d p) (l : ℝ → Vec n)
    (hl : ∀ i, ∃ P : ℝ[X], P.natDegree ≤ 1 ∧ ∀ x, P.eval x = l x i) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ x, P.eval x = p (l x) := by
  induction hp with
  | const c => exact ⟨C c, by simp⟩
  | proj i => exact hl i
  | exp hi => simp at hi
  | add _ _ ih jh =>
    obtain ⟨P, hP, hp⟩ := ih
    obtain ⟨Q, hQ, hq⟩ := jh
    exact ⟨P + Q, (natDegree_add_le _ _).trans (max_le hP hQ), by simp [hp, hq]⟩
  | mul _ _ ih jh =>
    obtain ⟨P, hP, hp⟩ := ih
    obtain ⟨Q, hQ, hq⟩ := jh
    exact ⟨P * Q, natDegree_mul_le.trans (Nat.add_le_add hP hQ), by simp [hp, hq]⟩
  | mono _ h ih =>
    obtain ⟨P, hP, hp⟩ := ih
    exact ⟨P, hP.trans h, hp⟩

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set

noncomputable section

variable {n m d e : ℕ} {X : Set (Vec n)} {f : ℝ → ℝ} {I : Set ℝ} {q : Vec 2 → ℝ}

-- A projection of one exponential equation of bounded dimension and degree.
def Presentation (X : Set (Vec n)) (m e : ℕ) :=
  ∃ (π : Fin n → Fin m) (G : Vec m → ℝ), Cost Finset.univ e G ∧
    X = (fun z => z ∘ π) '' {z | G z = 0}

-- Coordinate substitution in an ordinary polynomial preserves its degree bound.
theorem Cost.pullback {p : Vec n → ℝ} (hp : Cost ∅ d p) (π : Fin n → Fin m) :
    Cost Finset.univ d (fun z => p (z ∘ π)) := by
  induction hp with
  | const => exact .const _
  | proj i => exact .proj (π i)
  | exp hi => simp at hi
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | mono _ h ih => exact ih.mono h

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set

noncomputable section

variable {u v : ℕ → ℕ → ℕ} {n m e d N : ℕ} {A X : Set (Vec n)}

-- The common scale for degree and logarithmic height.
def size (g H : ℕ) : ℝ := (1 + g) * (1 + Real.log H)

private theorem one_le_size (g H : ℕ) : 1 ≤ size g H := by
  have hl : 0 ≤ Real.log (H : ℝ) := by
    rcases Nat.eq_zero_or_pos H with rfl | h
    · simp
    exact Real.log_nonneg (by exact_mod_cast h)
  exact one_le_mul_of_one_le_of_one_le (by simp) (by linarith)

-- `u g H` is at most a constant times a fixed power of `size g H`.
def Growth (u : ℕ → ℕ → ℕ) : Prop :=
  ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ g H, (u g H : ℝ) ≤ c * size g H ^ k

-- Constant bounds have polynomial growth.
theorem Growth.const (c : ℕ) : Growth (fun _ _ => c) := ⟨c, 0, by positivity, by simp⟩

-- Pointwise domination preserves polynomial growth.
private theorem Growth.mono (hv : Growth v) (h : ∀ g H, u g H ≤ v g H) : Growth u := by
  obtain ⟨a, k, ha, h₁⟩ := hv
  exact ⟨a, k, ha, fun g H => (Nat.cast_le.mpr (h g H)).trans (h₁ g H)⟩

-- Sums preserve polynomial growth.
theorem Growth.add (hu : Growth u) (hv : Growth v) : Growth (fun g H => u g H + v g H) := by
  obtain ⟨a, k, ha, h₁⟩ := hu
  obtain ⟨b, l, hb, h₂⟩ := hv
  refine ⟨a + b, k + l, add_nonneg ha hb, fun g H => ?_⟩
  rw [Nat.cast_add, add_mul]
  have h := one_le_size g H
  exact add_le_add ((h₁ g H).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h (Nat.le_add_right _ _)) ha))
    ((h₂ g H).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (Nat.le_add_left _ _)) hb))

-- Pointwise maxima preserve polynomial growth.
theorem Growth.max (hu : Growth u) (hv : Growth v) :
    Growth (fun g H => max (u g H) (v g H)) :=
  (hu.add hv).mono fun _ _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

-- Products preserve polynomial growth.
theorem Growth.mul (hu : Growth u) (hv : Growth v) : Growth (fun g H => u g H * v g H) := by
  obtain ⟨a, k, ha, h₁⟩ := hu
  obtain ⟨b, l, hb, h₂⟩ := hv
  refine ⟨a * b, k + l, mul_nonneg ha hb, fun g H => ?_⟩
  rw [Nat.cast_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h₁ g H) (h₂ g H) (by positivity) (by
    have : 0 ≤ size g H := zero_le_one.trans (one_le_size _ _)
    positivity)

-- Fixed natural powers preserve polynomial growth.
theorem Growth.pow (hu : Growth u) (k : ℕ) : Growth (fun g H => u g H ^ k) := by
  induction k with
  | zero => simpa using Growth.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hu

-- The degree update at fixed dimension preserves polynomial growth.
private theorem Growth.step (hu : Growth u) (n : ℕ) : Growth (fun g H => stepDegree n (u g H)) := by
  have h := (Growth.const 2).mul (((Growth.const 1).add
    ((Growth.const (n + 1)).mul ((Growth.const 1).max hu))).max hu)
  exact (Growth.const 1).max (h.add h)

-- The root bound at fixed dimension and rank preserves polynomial growth.
theorem Growth.root (hu : Growth u) (r n : ℕ) : Growth (fun g H => rootBound r n (u g H)) := by
  induction r generalizing n u with
  | zero => exact (((Growth.const n).mul hu).add (Growth.const 1)).pow n
  | succ r ih => exact ih (hu.step n) (n + 2)

-- `A` is covered by the zero sets of `N` nonzero polynomials of degree at most `d`.
def Hypersurfaces (A : Set (Vec n)) (N d : ℕ) : Prop :=
  ∃ q : Fin N → Vec n → ℝ, (∀ j, Cost ∅ d (q j) ∧ ∃ z, q j z ≠ 0) ∧
    ∀ x ∈ A, ∃ j, q j x = 0

-- If every finite subset has at most `N` elements, so has the whole set.
theorem encard_le_all_finite {α : Type*} {T : Set α}
    (h : ∀ A ⊆ T, A.Finite → A.encard ≤ N) : T.encard ≤ N := by
  by_contra! hlt
  obtain ⟨A, hA, he⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have he' : A.encard = ↑(N + 1 : ℕ) := by simpa using he
  have := h A hA (finite_of_encard_eq_coe he')
  rw [he', Nat.cast_le] at this
  omega

-- A bound of polynomial growth on all finite sets of points of degree at most `g` and height at
-- most `H` in the transcendental part gives `PolylogBound X`.
theorem polylog_of_finite_bound (hu : Growth u)
    (h : ∀ g H, ∀ A ⊆ degreeHeightLE (transPart X) g H, A.Finite → A.encard ≤ u g H) :
    PolylogBound X := by
  obtain ⟨c, k, -, hc⟩ := hu
  refine ⟨c, k, fun g H => ?_⟩
  obtain ⟨hf, hle⟩ := encard_le_coe_iff_finite_ncard_le.mp (encard_le_all_finite (h g H))
  refine ⟨hf, ?_⟩
  rw [Nat.card_coe_set_eq]
  exact (Nat.cast_le.mpr hle).trans (hc g H)

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set NumberField Height IntermediateField

noncomputable section

section Field

variable {K : Type*} [Field K] [NumberField K]

private theorem embedding_le_height (σ : K →+* ℂ) (x : K) : ‖σ x‖ ≤ mulHeight₁ x := by
  classical
  let w := InfinitePlace.mk σ
  let f : InfinitePlace K → ℝ := fun v => max (v x) 1 ^ v.mult
  have hf : ∀ v, 1 ≤ f v := fun _ => one_le_pow₀ (le_max_right _ _)
  have h₁ : ‖σ x‖ ≤ f w := by
    change w x ≤ max (w x) 1 ^ w.mult
    exact (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_ne_zero)
  rw [NumberField.mulHeight₁_eq]
  have h₂ : f w ≤ ∏ v, f v := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    exact le_mul_of_one_le_right (zero_le_one.trans (hf w)) (Finset.one_le_prod₀ fun v _ => hf v)
  exact h₁.trans (h₂.trans (le_mul_of_one_le_right
    (Finset.prod_nonneg fun v _ => zero_le_one.trans (hf v))
    (one_le_finprod fun _ => le_max_right _ _)))

private theorem integral_height_le (x : K) (hx : IsIntegral ℤ x) {B : ℝ} (hB : 1 ≤ B)
    (hσ : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B) : mulHeight₁ x ≤ B ^ Module.finrank ℚ K := by
  have hs : (∏ᶠ v : FinitePlace K, max (v x) 1) = 1 := by
    apply finprod_eq_one_of_forall_eq_one
    intro v
    apply max_eq_right
    rw [← v.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal (⟨x, hx⟩ : 𝓞 K)
  rw [NumberField.mulHeight₁_eq, hs, mul_one, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · intro i _; exact pow_nonneg (le_max_of_le_right zero_le_one) _
  · intro i _
    refine pow_le_pow_left₀ (le_max_of_le_right zero_le_one) (max_le ?_ hB) _
    rw [← i.norm_embedding_eq]
    exact hσ _

-- In a number field `K`, if all conjugates of an algebraic integer `x` have norm at most `B`, and
-- `B ≥ 1`, then `‖σ x‖⁻¹ ≤ B ^ [K : ℚ]` for every embedding `σ`.
theorem norm_inv_le_of_integral {x : K} (hx : IsIntegral ℤ x) {B : ℝ} (hB : 1 ≤ B)
    (hσ : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B) (σ : K →+* ℂ) : ‖σ x‖⁻¹ ≤ B ^ Module.finrank ℚ K := by
  rw [← norm_inv, ← map_inv₀]
  exact (embedding_le_height σ x⁻¹).trans (by
    rw [mulHeight₁_inv]; exact integral_height_le x hx hB hσ)

end Field

variable {g H n : ℕ} {z : Vec n} {X : Set (Vec n)}

-- The coordinates of a point of bounded degree and height generate a finite extension: a corollary
-- of Mathlib's `IntermediateField.finiteDimensional_adjoin`.
theorem adjoin_finite (hz : z ∈ degreeHeightLE X g H) :
    FiniteDimensional ℚ (adjoin ℚ (range z)) := by
  have := finite_range z |>.to_subtype
  apply finiteDimensional_adjoin
  rintro _ ⟨i, rfl⟩
  exact (hz.2.1 i).isIntegral

private theorem coord_height (hz : z ∈ degreeHeightLE X g H) (i : Fin n) :
    absMulHeight₁ (z i) ≤ H :=
  (le_ciSup (Set.finite_range (fun j => absMulHeight₁ (z j))).bddAbove i).trans hz.2.2.2

private theorem coordinate_data {L : IntermediateField ℚ ℝ} [FiniteDimensional ℚ L]
    (x : L) (hx : IsIntegral ℚ (x : ℝ)) (hdeg : Module.finrank ℚ L ≤ g)
    (hheight : absMulHeight₁ (x : ℝ) ≤ H) :
    (∀ σ : L →+* ℂ, ‖σ x‖ ≤ (H : ℝ) ^ g) ∧
      ∃ a : ℕ, a ≠ 0 ∧ (a : ℝ) ≤ (H : ℝ) ^ g ∧ IsIntegral ℤ ((a : L) * x) := by
  let E := ℚ⟮(x : ℝ)⟯
  let y := AdjoinSimple.gen ℚ (x : ℝ)
  have : FiniteDimensional ℚ E := adjoin.finiteDimensional hx
  have : NumberField E := {}
  let j : E →ₐ[ℚ] L := inclusion (adjoin_simple_le_iff.mpr x.property)
  have hj : j y = x := rfl
  have hd : Module.finrank ℚ E ≤ g :=
    (LinearMap.finrank_le_finrank_of_injective (f := j.toLinearMap) j.injective).trans hdeg
  have he : (mulHeight₁ y) ^ (Module.finrank ℚ E : ℝ)⁻¹ ≤ (H : ℝ) := by
    unfold absMulHeight₁ at hheight
    rw [dite_eq_left hx] at hheight
    exact hheight
  have hH : (1 : ℝ) ≤ H := (Real.one_le_rpow (one_le_mulHeight₁ y) (by positivity)).trans he
  have hM : mulHeight₁ y ≤ (H : ℝ) ^ g := by
    have h := pow_le_pow_left₀ (by positivity) he (Module.finrank ℚ E)
    rw [Real.rpow_inv_natCast_pow (mulHeight₁_nonneg y) Module.finrank_pos.ne'] at h
    exact h.trans (pow_le_pow_right₀ hH hd)
  constructor
  · intro σ
    rw [← hj]
    exact (embedding_le_height (σ.comp j.toRingHom) y).trans hM
  · obtain ⟨a, ha, ha', hi⟩ := exists_nat_le_mulHeight₁ y
    refine ⟨a, ha, ha'.trans hM, ?_⟩
    have hj' := hi.map (j.restrictScalars ℤ)
    change IsIntegral ℤ (j ((a : E) * y)) at hj'
    rwa [map_mul, map_natCast, hj] at hj'

-- The coordinates of a point of degree at most `g` and height at most `H` lie in a field of degree
-- at most `g`, where their conjugates and some positive denominators are at most `H ^ g`.
theorem coordinates (hz : z ∈ degreeHeightLE X g H) :
    ∃ (L : IntermediateField ℚ ℝ) (_ : FiniteDimensional ℚ L), Module.finrank ℚ L ≤ g ∧
      ∃ x : Fin n → L, (∀ i, (x i : ℝ) = z i) ∧ (∀ i (σ : L →+* ℂ), ‖σ (x i)‖ ≤ (H : ℝ) ^ g) ∧
      ∀ i, ∃ a : ℕ, a ≠ 0 ∧ (a : ℝ) ≤ (H : ℝ) ^ g ∧ IsIntegral ℤ ((a : L) * x i) := by
  let L := adjoin ℚ (range z)
  have hL : FiniteDimensional ℚ L := adjoin_finite hz
  let x : Fin n → L := fun i => ⟨z i, subset_adjoin ℚ _ (mem_range_self _)⟩
  have hdata := fun i => coordinate_data (x i) (hz.2.1 i).isIntegral hz.2.2.1 (coord_height hz i)
  exact ⟨L, hL, hz.2.2.1, x, fun _ => rfl, fun i => (hdata i).1, fun i => (hdata i).2⟩

-- The coordinates of a point of degree at most `g` and height at most `H` are at most `H ^ g` in
-- absolute value.
theorem abs_coord_le (hz : z ∈ degreeHeightLE X g H) (i : Fin n) : |z i| ≤ (H : ℝ) ^ g := by
  obtain ⟨L, _, _, x, hx, hσ, _⟩ := coordinates hz
  specialize hσ i (Complex.ofRealHom.comp L.val.toRingHom)
  change ‖((x i : ℝ) : ℂ)‖ ≤ _ at hσ
  rwa [Complex.norm_real, Real.norm_eq_abs, hx] at hσ

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set NumberField

noncomputable section

variable {d g H : ℕ} {K : Type*} [CommRing K]

-- If `a * x` is integral over `ℤ`, so is `a ^ d * x ^ k` for `k ≤ d`.
theorem clear_factor {a : ℕ} {x : K} (hx : IsIntegral ℤ ((a : K) * x)) {k : ℕ} (hk : k ≤ d) :
    IsIntegral ℤ ((a : K) ^ d * x ^ k) := by
  convert ((isIntegral_natCast (R := ℤ) (B := K) a).pow (d - k)).mul (hx.pow k) using 1
  rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set

noncomputable section

variable {d b k W M g H : ℕ} {A X : Set (Vec 2)}

-- For `W ≥ 2`, there is a labelling of the reals by `W ^ 5` labels, not all of them necessarily
-- used, such that points of `[-W ^ 2, W ^ 2]` with the same label are at distance at most `1 / W`.
theorem bins (hW : 2 ≤ W) :
    ∃ code : ℝ → Fin (W ^ 5), ∀ x y : ℝ, |x| ≤ (W : ℝ) ^ 2 → |y| ≤ (W : ℝ) ^ 2 →
      code x = code y → |x - y| ≤ (W : ℝ)⁻¹ := by
  have hw : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hw' : (0 : ℝ) < W := by linarith
  let f := fun x : ℝ => (x + W ^ 2) * W
  have h₁ : ∀ x, |x| ≤ (W : ℝ) ^ 2 → ⌊f x⌋₊ < W ^ 5 := by
    intro x hx
    have hfx : 0 ≤ f x := mul_nonneg (by linarith [(abs_le.mp hx).1]) hw'.le
    rw [Nat.floor_lt hfx, Nat.cast_pow]
    calc f x ≤ (W ^ 2 + (W : ℝ) ^ 2) * W :=
          mul_le_mul_of_nonneg_right (add_le_add_left (le_trans (le_abs_self x) hx) _) hw'.le
      _ = 2 * W ^ 3 := by ring
      _ < (W : ℝ) ^ 2 * W ^ 3 := by gcongr; nlinarith
      _ = _ := by ring
  let code := fun x : ℝ => (⟨⌊f x⌋₊ % W ^ 5, Nat.mod_lt _ (by positivity)⟩ : Fin (W ^ 5))
  refine ⟨code, fun x y hx hy he => ?_⟩
  have he' := congrArg Fin.val he
  simp only [code, Nat.mod_eq_of_lt (h₁ x hx), Nat.mod_eq_of_lt (h₁ y hy)] at he'
  have hxy : f x < f y + 1 := by
    apply (Nat.lt_floor_add_one (f x)).trans_le
    rw [he']
    exact add_le_add_left (Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp hy).1]) hw'.le)) _
  have hyx : f y < f x + 1 := by
    apply (Nat.lt_floor_add_one (f y)).trans_le
    rw [← he']
    exact add_le_add_left (Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp hx).1]) hw'.le)) _
  unfold f at hxy hyx
  rw [← one_div, le_div_iff₀ hw', ← abs_of_pos hw', ← abs_mul, abs_le]
  constructor <;> linarith

-- If all terms of a finite sum are at most `C` in absolute value, the sum is at most `C` times
-- their number (from Mathlib's `Finset.abs_sum_le_sum_abs`).
theorem bounded_sum {ι : Type} [Fintype ι] {u : ι → ℝ} {C : ℝ} (h : ∀ i, |u i| ≤ C) :
    |∑ i, u i| ≤ Fintype.card ι * C := by
  calc _ ≤ ∑ i, |u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open Set

noncomputable section

variable {d t b g H : ℕ} {A X : Set (Vec 2)}

-- A binary size parameter for degree and logarithmic height.
def bits (g H : ℕ) := g + 1 + g * ⌈Real.log H / Real.log 2⌉₊

-- The binary size is at least one plus the degree bound.
theorem bits_ge (g H : ℕ) : g + 1 ≤ bits g H := Nat.le_add_right _ _

-- The binary size parameter is positive.
theorem bits_pos (g H : ℕ) : 0 < bits g H := (Nat.succ_pos g).trans_le (bits_ge g H)

-- The binary size controls the height bound raised to the degree bound.
theorem bits_bound (g H : ℕ) : (H : ℝ) ^ g ≤ 2 ^ bits g H := by
  have hl : (H : ℝ) ≤ 2 ^ ⌈Real.log H / Real.log 2⌉₊ := by
    rcases Nat.eq_zero_or_pos H with rfl | h
    · simp
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp (Nat.le_ceil _)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg H) hl g).trans ?_
  rw [← pow_mul, mul_comm _ g]
  exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)

-- The binary size grows polynomially in the common scale.
theorem growth_bits : Growth bits := by
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hg : Growth (fun g _ => g) := by
    refine ⟨1, 1, zero_le_one, fun g H => ?_⟩
    rw [one_mul, pow_one]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (Real.log_natCast_nonneg H)))
  have hh : Growth (fun _ H => ⌈Real.log H / Real.log 2⌉₊) := by
    refine ⟨1 + (Real.log 2)⁻¹, 1, by positivity, fun g H => ?_⟩
    have hH := Real.log_natCast_nonneg H
    have hc := Nat.ceil_lt_add_one (div_nonneg hH hl.le)
    rw [pow_one]
    calc _ ≤ Real.log H / Real.log 2 + 1 := hc.le
      _ ≤ (1 + (Real.log 2)⁻¹) * (1 + Real.log H) := by
        rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hl]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (by simp))
        (by positivity)
  exact (hg.add (.const 1)).add (hg.mul hh)

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal
