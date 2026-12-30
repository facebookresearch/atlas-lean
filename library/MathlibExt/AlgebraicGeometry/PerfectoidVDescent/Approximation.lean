/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.Gluing
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Approximation on a compact space of real points

Let `p` be a prime, and let `A` be a commutative ring with a subring `D`, an element `t` and a
compact space of points as in `IsPointed`. `IsPointed.exists_approx` passes from approximations by
fractions of elements of `A` on the fibres of this space over the real points of `(A, D, t)` to an
approximation by one element of `A`, with a bound weakened by a factor `4`. It assumes that the
errors of approximation by fractions of elements of `A` are continuous functions of the point.
-/

@[expose] public noncomputable section

open NNReal

namespace MathlibExt.AlgebraicGeometry.PerfectoidVDescent

universe u v

section Separate
variable {A : Type u} [CommRing A]

/-- Let `v` and `w` be valuations with nonnegative real values on a commutative ring, and let `τ` be
a unit with `v τ = 1 / 2` and `w τ = 1 / 2`. If `v b < w b` for some element `b`, then there is an
element `f` with `v f < 1` and `1 < w f`. -/
theorem exists_lt_one_lt {v w : Valuation A ℝ≥0} {τ : Aˣ} (hv : v (τ : A) = 1 / 2)
    (hw : w (τ : A) = 1 / 2) {b : A} (hb : v b < w b) : ∃ f : A, v f < 1 ∧ 1 < w f := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_rpow_btwn hb
  have hinv : ∀ {u : Valuation A ℝ≥0}, u (τ : A) = 1 / 2 → ∀ n : ℕ,
      u (((τ⁻¹ : Aˣ) : A) ^ n) * (1 / 2) ^ n = 1 := by
    intro u hu n
    rw [← hu, map_pow, ← mul_pow, ← map_mul, Units.inv_mul, map_one, one_pow]
  have hpos : ∀ n : ℕ, (0 : ℝ≥0) < (1 / 2) ^ n := fun n ↦ by positivity
  refine ⟨b ^ q.den * (τ : A) ^ (-q.num).toNat * ((τ⁻¹ : Aˣ) : A) ^ q.num.toNat, ?_, ?_⟩
  · have h1 := lt_of_not_ge fun h ↦ absurd ((rpow_le_iff hv b q).2 h) (not_le.2 hq1)
    rw [map_mul]
    rw [map_pow v (τ : A), hv] at h1
    refine lt_of_mul_lt_mul_right ?_ (hpos q.num.toNat).le
    rw [mul_assoc, hinv hv, mul_one, one_mul]
    exact h1
  · have h1 := lt_of_not_ge fun h ↦ absurd ((le_rpow_iff hw b q).2 h) (not_le.2 hq2)
    rw [map_mul]
    rw [map_pow w (τ : A), hw] at h1
    refine lt_of_mul_lt_mul_right ?_ (hpos q.num.toNat).le
    rw [mul_assoc, hinv hw, mul_one, one_mul]
    exact h1

end Separate

section Approx
variable {p : ℕ} [hp : Fact p.Prime] {A : Type u} [CommRing A] {D : Subring A} {t : A}
  {X : Type v} [TopologicalSpace X] [CompactSpace X]
  {L : X → Type u} [∀ x, Field (L x)] {val : ∀ x, Valuation (L x) ℝ≥0} {h : ∀ x, A →+* L x}

omit hp in
/-- Suppose that a fraction of elements of `A` approximates the function `c` up to `(1 / 2) ^ N` at
the points which induce the same valuation of `A` as `x₀`. Then finitely many comparisons of values
with `1` around `x₀` force such an approximation up to `(1 / 2) ^ (N - 1)`. -/
private theorem IsPointed.exists_local_comparisons (H : IsPointed p D t val h) (c : ∀ x, L x)
    (hcont : ∀ a s : A, Continuous fun x ↦ val x (h x s * c x - h x a)) (N : ℤ) (x₀ : X)
    (hloc : ∃ a s : A, val x₀ (h x₀ s) ≠ 0 ∧
      ∀ x, (∀ b, val x (h x b) = val x₀ (h x₀ b)) →
        val x (h x s * c x - h x a) ≤ (1 / 2) ^ N * val x (h x s)) :
    ∃ (F : Finset A) (O : Set X) (a s : A), IsOpen O ∧ x₀ ∈ O ∧ s ∈ F ∧
      ∀ x₁ ∈ O, 1 < val x₁ (h x₁ s) ∧ ∀ x₂,
        (∀ f ∈ F, (val x₁ (h x₁ f) < 1 → val x₂ (h x₂ f) ≤ 1) ∧
          (1 < val x₁ (h x₁ f) → 1 ≤ val x₂ (h x₂ f))) →
        val x₂ (h x₂ s * c x₂ - h x₂ a) ≤ (1 / 2) ^ (N - 1) * val x₂ (h x₂ s) := by
  classical
  obtain ⟨τ, hτ⟩ := H.t_unit
  obtain ⟨a, s, hs, hx⟩ := hloc
  have hcont' : ∀ f : A, Continuous fun x ↦ val x (h x f) := fun f ↦ by
    have := hcont (-f) 0
    simpa using this
  -- the closed set where the approximation fails
  let K : Set X := {x | (1 / 2) ^ (N - 1) * val x (h x s) ≤ val x (h x s * c x - h x a)}
  have hK : IsCompact K := (isClosed_le ((hcont' s).const_mul _) (hcont a s)).isCompact
  have hKsep : ∀ x ∈ K, ∃ f : A, (val x₀ (h x₀ f) < 1 ∧ 1 < val x (h x f)) ∨
      (val x (h x f) < 1 ∧ 1 < val x₀ (h x₀ f)) := by
    intro x hxK
    have hne : ∃ b, val x (h x b) ≠ val x₀ (h x₀ b) := by
      by_contra hall
      push Not at hall
      have h1 := hx x hall
      have h2 : 0 < val x (h x s) := by rw [hall s]; exact zero_lt_iff.2 hs
      have h3 : (1 / 2 : ℝ≥0) ^ N * val x (h x s) < (1 / 2) ^ (N - 1) * val x (h x s) := by
        refine mul_lt_mul_of_pos_right ?_ h2
        exact zpow_lt_zpow_right_of_lt_one₀ (by norm_num)
          (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num) (by omega)
      exact absurd (hxK.trans h1) (not_le.2 h3)
    obtain ⟨b, hb⟩ := hne
    have e0 : ∀ y, (val y).comap (h y) (τ : A) = 1 / 2 := fun y ↦ by rw [hτ]; exact H.val_t y
    rcases lt_or_gt_of_ne hb with hb | hb
    · obtain ⟨f, hf⟩ := exists_lt_one_lt (v := (val x).comap (h x)) (w := (val x₀).comap (h x₀))
        (e0 x) (e0 x₀) hb
      exact ⟨f, Or.inr hf⟩
    · obtain ⟨f, hf⟩ := exists_lt_one_lt (v := (val x₀).comap (h x₀)) (w := (val x).comap (h x))
        (e0 x₀) (e0 x) hb
      exact ⟨f, Or.inl hf⟩
  let G : A → Set X := fun f ↦ {x | (val x₀ (h x₀ f) < 1 ∧ 1 < val x (h x f)) ∨
      (val x (h x f) < 1 ∧ 1 < val x₀ (h x₀ f))}
  have hG : ∀ f, IsOpen (G f) := fun f ↦
    ((isOpen_const.inter (isOpen_lt continuous_const (hcont' f))).union
      ((isOpen_lt (hcont' f) continuous_const).inter isOpen_const))
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover G hG fun x hxK ↦ Set.mem_iUnion.2 (hKsep x hxK)
  -- normalise `s` to have value greater than one at `x₀`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (1 / 2 : ℝ≥0) ^ M < val x₀ (h x₀ s) :=
    _root_.exists_pow_lt_of_lt_one (zero_lt_iff.2 hs)
      (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
  let ρ : A := ((τ ^ (-(M : ℤ)) : Aˣ) : A)
  have hρ : ∀ x, val x (h x ρ) = (1 / 2) ^ (-(M : ℤ)) := fun x ↦ H.val_zpow hτ _ x
  have hsρ : 1 < val x₀ (h x₀ (ρ * s)) := by
    rw [map_mul, map_mul, hρ, zpow_neg, zpow_natCast, ← div_eq_inv_mul, one_lt_div (by positivity)]
    exact hM
  let O : Set X := {x | 1 < val x (h x (ρ * s))} ∩ ⋂ f ∈ F,
    {x | (val x₀ (h x₀ f) < 1 → val x (h x f) < 1) ∧ (1 < val x₀ (h x₀ f) → 1 < val x (h x f))}
  refine ⟨insert (ρ * s) F, O, ρ * a, ρ * s, ?_, ?_, Finset.mem_insert_self _ _, ?_⟩
  · refine (isOpen_lt continuous_const (hcont' _)).inter (isOpen_biInter_finset fun f _ ↦ ?_)
    have h1 : IsOpen {x | val x₀ (h x₀ f) < 1 → val x (h x f) < 1} := by
      by_cases hf : val x₀ (h x₀ f) < 1
      · simpa [hf] using isOpen_lt (hcont' f) continuous_const
      · simp [hf]
    have h2 : IsOpen {x | 1 < val x₀ (h x₀ f) → 1 < val x (h x f)} := by
      by_cases hf : 1 < val x₀ (h x₀ f)
      · simpa [hf] using isOpen_lt continuous_const (hcont' f)
      · simp [hf]
    exact h1.inter h2
  · exact ⟨hsρ, Set.mem_iInter₂.2 fun f _ ↦ ⟨id, id⟩⟩
  · rintro x₁ ⟨hx₁, hx₁F⟩
    refine ⟨hx₁, fun x₂ hx₂ ↦ ?_⟩
    have hx₂K : x₂ ∉ K := by
      intro hmem
      obtain ⟨f, hfF, hf⟩ := Set.mem_iUnion₂.1 (hF hmem)
      have h1 := Set.mem_iInter₂.1 hx₁F f hfF
      have h2 := hx₂ f (Finset.mem_insert_of_mem hfF)
      rcases hf with ⟨hf0, hf2⟩ | ⟨hf2, hf0⟩
      · exact absurd (h2.1 (h1.1 hf0)) (not_le.2 hf2)
      · exact absurd (h2.2 (h1.2 hf0)) (not_le.2 hf2)
    have h3 : val x₂ (h x₂ s * c x₂ - h x₂ a) ≤ (1 / 2) ^ (N - 1) * val x₂ (h x₂ s) :=
      (not_le.1 hx₂K).le
    have h4 : h x₂ (ρ * s) * c x₂ - h x₂ (ρ * a) = h x₂ ρ * (h x₂ s * c x₂ - h x₂ a) := by
      rw [map_mul, map_mul]; ring
    rw [h4, map_mul, map_mul, map_mul, mul_left_comm]
    exact mul_le_mul_right h3 _

/-- Let `p` be a prime and `N` an integer. Assume `IsPointed p D t val h` for points indexed by a
compact space `X`, and let `c x : L x` for every `x : X` be such that
`x ↦ val x (h x s * c x - h x a)` is continuous for all `a s : A`. Suppose that for every `x₀ : X`
there are `a s : A` with `val x₀ (h x₀ s) ≠ 0` such that
`val x (h x s * c x - h x a) ≤ (1 / 2) ^ N * val x (h x s)` for every `x` which induces the same
valuation of `A` as `x₀`. Then some `u : A` satisfies `val x (c x - h x u) ≤ (1 / 2) ^ (N - 2)` for
every `x : X`. -/
theorem IsPointed.exists_approx (H : IsPointed p D t val h) (c : ∀ x, L x)
    (hcont : ∀ a s : A, Continuous fun x ↦ val x (h x s * c x - h x a)) (N : ℤ)
    (hloc : ∀ x₀, ∃ a s : A, val x₀ (h x₀ s) ≠ 0 ∧
      ∀ x, (∀ b, val x (h x b) = val x₀ (h x₀ b)) →
        val x (h x s * c x - h x a) ≤ (1 / 2) ^ N * val x (h x s)) :
    ∃ u : A, ∀ x, val x (c x - h x u) ≤ (1 / 2) ^ (N - 2) := by
  classical
  choose F O a s hO hmem hsF hOx using fun x₀ ↦ H.exists_local_comparisons c hcont N x₀ (hloc x₀)
  obtain ⟨Z, hZ⟩ := isCompact_univ.elim_finite_subcover O hO
    fun x _ ↦ Set.mem_iUnion.2 ⟨x, hmem x⟩
  let E : Finset A := Z.biUnion F
  let n := E.card
  let ℓ₀ : Fin n → A := fun i ↦ (E.equivFin.symm i : A)
  have hℓ₀ : ∀ f ∈ E, ∃ i, ℓ₀ i = f := fun f hf ↦ ⟨E.equivFin ⟨f, hf⟩, by simp [ℓ₀]⟩
  -- a power of `p` beating the number of comparisons
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * n ≤ p ^ k := ⟨2 * n, (Nat.lt_pow_self hp.out.one_lt).le⟩
  have hq : p ^ k ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hLchar : ∀ x, (p : L x) = 0 := fun x ↦ by
    rw [← map_natCast (h x), H.char, map_zero]
  have hsub : ∀ x (y z : L x), (y - z) ^ p ^ k = y ^ p ^ k - z ^ p ^ k := fun x y z ↦ by
    rw [sub_eq_add_neg, add_pow_prime_pow (hLchar x), neg_pow_prime_pow (hLchar x), sub_eq_add_neg]
  obtain ⟨u, hu⟩ := H.glue n (fun i ↦ ℓ₀ i ^ p ^ k) (fun x ↦ c x ^ p ^ k) ((N - 1) * (p ^ k : ℕ))
    (by
      intro σ
      by_cases hne : ∃ x₁, ∀ i, if σ i then 1 ≤ val x₁ (h x₁ (ℓ₀ i ^ p ^ k))
          else val x₁ (h x₁ (ℓ₀ i ^ p ^ k)) ≤ 1
      · obtain ⟨x₁, hx₁⟩ := hne
        obtain ⟨z, hzZ, hz⟩ := Set.mem_iUnion₂.1 (hZ (Set.mem_univ x₁))
        obtain ⟨h1, h2⟩ := hOx z x₁ hz
        obtain ⟨i, hi⟩ := hℓ₀ (s z) (Finset.mem_biUnion.2 ⟨z, hzZ, hsF z⟩)
        have hσi : σ i = true := by
          by_contra hσ
          have h3 := hx₁ i
          rw [ite_eq_right hσ, hi, map_pow, map_pow] at h3
          exact absurd h3 (not_le.2 (one_lt_pow₀ h1 hq))
        refine ⟨a z ^ p ^ k, s z ^ p ^ k, Or.inr ⟨i, by rw [hi], hσi⟩, fun x₂ hx₂ ↦ ?_⟩
        have h4 := h2 x₂ fun f hf ↦ by
          obtain ⟨j, hj⟩ := hℓ₀ f (Finset.mem_biUnion.2 ⟨z, hzZ, hf⟩)
          have h5 := hx₁ j
          have h6 := hx₂ j
          rw [hj, map_pow, map_pow] at h5 h6
          constructor
          · intro hlt
            have hσj : ¬ σ j = true := by
              intro hσ
              rw [ite_eq_left hσ] at h5
              exact absurd h5 (not_le.2 (pow_lt_one₀ zero_le hlt hq))
            rw [ite_eq_right hσj] at h6
            by_contra h7
            exact absurd h6 (not_le.2 (one_lt_pow₀ (not_le.1 h7) hq))
          · intro hlt
            have hσj : σ j = true := by
              by_contra hσ
              rw [ite_eq_right hσ] at h5
              exact absurd h5 (not_le.2 (one_lt_pow₀ hlt hq))
            rw [ite_eq_left hσj] at h6
            by_contra h7
            exact absurd h6 (not_le.2 (pow_lt_one₀ zero_le (not_le.1 h7) hq))
        have h8 : h x₂ (s z ^ p ^ k) * c x₂ ^ p ^ k - h x₂ (a z ^ p ^ k) =
            (h x₂ (s z) * c x₂ - h x₂ (a z)) ^ p ^ k := by
          rw [hsub, mul_pow, map_pow, map_pow]
        rw [h8, map_pow, map_pow, map_pow, zpow_mul, zpow_natCast, ← mul_pow]
        exact pow_le_pow_left' h4 _
      · refine ⟨0, 1, Or.inl isUnit_one, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩)
  obtain ⟨w, hw⟩ := (bijective_pow_prime_pow H.perfect k).2 u
  simp only at hw
  refine ⟨w, fun x ↦ ?_⟩
  have h1 := hu x
  rw [← hw, map_pow, ← hsub, map_pow] at h1
  rw [← pow_le_pow_iff_left₀ zero_le zero_le hq]
  refine h1.trans ?_
  rw [← zpow_natCast, ← zpow_mul]
  refine half_zpow_le ?_
  have h2 : (2 * n : ℤ) ≤ (p ^ k : ℕ) := by exact_mod_cast hk
  linarith

end Approx

end MathlibExt.AlgebraicGeometry.PerfectoidVDescent
