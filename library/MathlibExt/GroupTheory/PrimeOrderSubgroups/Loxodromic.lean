/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PrimeOrderSubgroups.Good

/-!
# Elements of infinite order in hyperbolic groups

An element `z` is loxodromic (`Lox`) if some point is moved by `z` without backtracking. In a
hyperbolic group:

* `almost_fixed`: a finite set of elements such that neither they nor their quotients are
  loxodromic almost fixes a point.
* `finite_of_no_lox`: a subgroup without loxodromic elements is finite.
* `line_zpow`: the powers of an element of infinite order form a coarse line.
* `overlap`: if the translate by `g` of the powers of `z` follows these powers for long enough,
  then `g` conjugates a nontrivial power of `z` to a power of `z`.
-/

@[expose] public section

namespace PrimeOrderSubgroups

universe u

variable {G : Type u} [Group G]

/-! ### Subgroups without loxodromic elements -/

/-- Loxodromic: `z ^ 2` moves some point by at least `2 * δ + 2` more than `z` does. -/
def Lox (ℓ : Len G) (δ : ℕ) (z : G) : Prop := ∃ x, ℓ.D x (z * x) + 2 * δ + 2 ≤ ℓ.D x (z * (z * x))

/-- The product of two displacements in different directions is loxodromic. -/
private theorem lox_of_diverge {ℓ : Len G} {δ : ℕ} (H : ℓ.Hyp δ) {h h' x : G} (hh : ¬ Lox ℓ δ h)
    (hh' : ¬ Lox ℓ δ h') {s : ℕ} (hs : 2 * s + 10 * δ + 10 ≤ ℓ.D x (h * x))
    (hs' : 2 * s + 10 * δ + 10 ≤ ℓ.D x (h' * x))
    (hdiv : ℓ.D x (h * x) + ℓ.D x (h' * x) ≤ ℓ.D (h * x) (h' * x) + 2 * s + δ) :
    Lox ℓ δ (h⁻¹ * h') := by
  have a1 : ℓ.D x (h * (h * x)) ≤ ℓ.D x (h * x) + 2 * δ + 1 := by
    by_contra hc
    exact hh ⟨x, by omega⟩
  have a2 : ℓ.D x (h' * (h' * x)) ≤ ℓ.D x (h' * x) + 2 * δ + 1 := by
    by_contra hc
    exact hh' ⟨x, by omega⟩
  -- notation
  obtain ⟨u, hu⟩ : ∃ u, u = h⁻¹ * h' * x := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = h'⁻¹ * h * x := ⟨_, rfl⟩
  have e1 : ℓ.D x u = ℓ.D (h * x) (h' * x) := by
    rw [← ℓ.D_mul h x u, hu]
    simp [mul_assoc]
  have e2 : ℓ.D x v = ℓ.D (h' * x) (h * x) := by
    rw [← ℓ.D_mul h' x v, hv]
    simp [mul_assoc]
  have e3 : ℓ.D x (h⁻¹ * x) = ℓ.D (h * x) x := by
    rw [← ℓ.D_mul h x (h⁻¹ * x)]
    simp
  have e4 : ℓ.D u (h⁻¹ * x) = ℓ.D (h' * x) x := by
    rw [← ℓ.D_mul h u (h⁻¹ * x), hu]
    simp [mul_assoc]
  have e5 : ℓ.D (h⁻¹ * x) (h * x) = ℓ.D x (h * (h * x)) := by
    rw [← ℓ.D_mul h (h⁻¹ * x) (h * x)]
    simp
  have e6 : ℓ.D x (h'⁻¹ * x) = ℓ.D (h' * x) x := by
    rw [← ℓ.D_mul h' x (h'⁻¹ * x)]
    simp
  have e7 : ℓ.D v (h'⁻¹ * x) = ℓ.D (h * x) x := by
    rw [← ℓ.D_mul h' v (h'⁻¹ * x), hv]
    simp [mul_assoc]
  have e8 : ℓ.D (h'⁻¹ * x) (h' * x) = ℓ.D x (h' * (h' * x)) := by
    rw [← ℓ.D_mul h' (h'⁻¹ * x) (h' * x)]
    simp
  have c1 := ℓ.D_comm (h * x) x
  have c2 := ℓ.D_comm (h' * x) x
  have c3 := ℓ.D_comm (h' * x) (h * x)
  have c4 := ℓ.D_comm u (h⁻¹ * x)
  have c5 := ℓ.D_comm v (h'⁻¹ * x)
  have c6 := ℓ.D_comm v x
  have c7 := ℓ.D_comm (h * x) u
  have c8 := ℓ.D_comm (h * x) v
  have c9 := ℓ.D_comm (h' * x) v
  have h1 := H x (h⁻¹ * x) u (h * x)
  have h1' := H x u (h⁻¹ * x) (h * x)
  have h2 := H x (h'⁻¹ * x) v (h' * x)
  have h2' := H x v (h'⁻¹ * x) (h' * x)
  have h3 := H (h * x) x (h' * x) v
  have h4 := H v x (h * x) u
  have h5 : ℓ.D x (h⁻¹ * h' * (h⁻¹ * h' * x)) = ℓ.D v u := by
    rw [← ℓ.D_mul (h'⁻¹ * h) x]
    have e : h'⁻¹ * h * (h⁻¹ * h' * (h⁻¹ * h' * x)) = u := by rw [hu]; group
    rw [e, ← hv]
  refine ⟨x, ?_⟩
  rw [h5, ← hu]
  omega

/-- If no element or quotient of a finite set is loxodromic, the set almost fixes some point. -/
theorem almost_fixed {ℓ : Len G} {δ : ℕ} (H : ℓ.Hyp δ) (F : Finset G)
    (h1 : ∀ h ∈ F, ¬ Lox ℓ δ h) (h2 : ∀ h ∈ F, ∀ h' ∈ F, ¬ Lox ℓ δ (h⁻¹ * h')) :
    ∃ x, ∀ h ∈ F, ℓ.D x (h * x) ≤ 100 * (δ + 1) := by
  classical
  let M : G → ℕ := fun x => F.sup fun h => ℓ.D x (h * x)
  have hex : ∃ n, ∃ x, M x = n := ⟨_, 1, rfl⟩
  obtain ⟨x, hx⟩ := Nat.find_spec hex
  have hmin : ∀ y, M x ≤ M y := fun y => by
    rw [hx]
    exact Nat.find_min' hex ⟨y, rfl⟩
  refine ⟨x, fun h₀ hh₀ => ?_⟩
  by_contra hcon
  have hF : F.Nonempty := ⟨h₀, hh₀⟩
  obtain ⟨h, hh, hhM⟩ := Finset.exists_mem_eq_sup F hF fun h => ℓ.D x (h * x)
  have hMh : M x = ℓ.D x (h * x) := hhM
  have hle : ∀ h' ∈ F, ℓ.D x (h' * x) ≤ M x := fun h' hh' =>
    Finset.le_sup (f := fun h => ℓ.D x (h * x)) hh'
  have hbig := hle h₀ hh₀
  obtain ⟨y, hy1, hy2⟩ := ℓ.exists_between x (h * x) (2 * δ + 2) (by omega)
  have : M y < M x := by
    refine (Finset.sup_lt_iff (by simp only [Nat.bot_eq_zero]; omega)).2 fun h' hh' => ?_
    have b1 := hle h' hh'
    have t1 := ℓ.D_tri y x (h' * y)
    have t2 := ℓ.D_tri x (h' * x) (h' * y)
    have t3 := ℓ.D_mul h' x y
    have c1 := ℓ.D_comm y x
    by_cases hc : ℓ.D x (h' * x) + 4 * δ + 5 ≤ M x
    · omega
    -- the directions agree
    have hA : ℓ.D (h * x) (h' * x) + 2 * (2 * δ + 2) + δ < ℓ.D x (h * x) + ℓ.D x (h' * x) := by
      by_contra hc'
      exact h2 h hh h' hh' (lox_of_diverge (x := x) H (h1 h hh) (h1 h' hh') (s := 2 * δ + 2)
        (by omega) (by omega) (by omega))
    have a2 : ℓ.D x (h' * (h' * x)) ≤ ℓ.D x (h' * x) + 2 * δ + 1 := by
      by_contra hc
      exact h1 h' hh' ⟨x, by omega⟩
    have e6 : ℓ.D x (h'⁻¹ * x) = ℓ.D (h' * x) x := by
      rw [← ℓ.D_mul h' x (h'⁻¹ * x)]
      simp
    have e8 : ℓ.D (h'⁻¹ * x) (h' * x) = ℓ.D x (h' * (h' * x)) := by
      rw [← ℓ.D_mul h' (h'⁻¹ * x) (h' * x)]
      simp
    have e9 : ℓ.D y (h'⁻¹ * x) = ℓ.D (h' * y) x := by
      rw [← ℓ.D_mul h' y (h'⁻¹ * x)]
      simp
    have c2 := ℓ.D_comm (h' * x) x
    have c3 := ℓ.D_comm (h' * y) x
    have c4 := ℓ.D_comm (h' * x) (h * x)
    have c5 := ℓ.D_comm (h'⁻¹ * x) (h' * x)
    have c6 := ℓ.D_comm (h * x) y
    have c7 := ℓ.D_comm (h' * x) y
    have c8 := ℓ.D_comm (h' * x) (h' * y)
    have c9 := ℓ.D_comm (h * x) (h'⁻¹ * x)
    have g1 := H x y (h * x) (h' * x)
    have g2 := H x (h * x) (h' * x) (h'⁻¹ * x)
    have g3 := H x y (h * x) (h'⁻¹ * x)
    have g4 := H x y (h' * x) (h' * y)
    omega
  exact absurd (hmin y) (not_le.2 this)

/-- The constant of the broken line of a loxodromic element. -/
private theorem lox_const {ℓ : Len G} {δ : ℕ} {z x : G}
    (h : ℓ.D x (z * x) + 2 * δ + 2 ≤ ℓ.D x (z * (z * x))) :
    ∃ k, 2 * k + 2 * δ + 1 ≤ ℓ.D x (z * x) ∧
      2 * ℓ.D x (z * x) ≤ ℓ.D x (z * (z * x)) + 2 * k := by
  have t1 := ℓ.D_tri x (z * x) (z * (z * x))
  have t2 := ℓ.D_mul z x (z * x)
  exact ⟨(2 * ℓ.D x (z * x) - ℓ.D x (z * (z * x)) + 1) / 2, by omega, by omega⟩

/-- In a hyperbolic group, elements of finite order are not loxodromic. -/
theorem not_lox_of_finite {ℓ : Len G} {δ : ℕ} (H : ℓ.Hyp δ) {z : G} (hz : IsOfFinOrder z) :
    ¬ Lox ℓ δ z := by
  rintro ⟨x, hx⟩
  obtain ⟨k, hk1, hk2⟩ := lox_const hx
  obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.1 hz
  have e1 : ∀ i, ℓ.D (z ^ i * x) (z ^ (i + 1) * x) = ℓ.D x (z * x) := fun i => by
    have := ℓ.D_mul (z ^ i) x (z * x)
    rwa [← mul_assoc, ← pow_succ] at this
  have e2 : ∀ i, ℓ.D (z ^ i * x) (z ^ (i + 2) * x) = ℓ.D x (z * (z * x)) := fun i => by
    have := ℓ.D_mul (z ^ i) x (z * (z * x))
    rwa [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_succ] at this
  have key := Len.broken_step H (p := fun i => z ^ i * x) (k := k)
    (fun i => by rw [e1, e1, e2]; omega) (fun i => by rw [e1]; omega)
  have grow : ∀ j, j ≤ ℓ.D (z ^ 0 * x) (z ^ j * x) := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have := key j
      simp only [e1] at this
      omega
  have := grow n
  rw [hn', pow_zero, ℓ.D_self] at this
  omega

private theorem lox_line {ℓ : Len G} {δ : ℕ} (H : ℓ.Hyp δ) {z : G} (hz : Lox ℓ δ z) :
    ∃ x K, ℓ.Line (fun i : ℤ => z ^ i * x) K := by
  obtain ⟨x, hx⟩ := hz
  obtain ⟨k, hk1, hk2⟩ := lox_const hx
  have e1 : ∀ i : ℤ, ℓ.D (z ^ i * x) (z ^ (i + 1) * x) = ℓ.D x (z * x) := fun i => by
    have := ℓ.D_mul (z ^ i) x (z * x)
    rwa [← mul_assoc, ← zpow_add_one] at this
  have e2 : ∀ i : ℤ, ℓ.D (z ^ i * x) (z ^ (i + 2) * x) = ℓ.D x (z * (z * x)) := fun i => by
    have := ℓ.D_mul (z ^ i) x (z * (z * x))
    rw [← mul_assoc, ← mul_assoc, ← zpow_add_one, ← zpow_add_one] at this
    have e : i + 1 + 1 = i + 2 := by ring
    rwa [e] at this
  have e3 : ∀ i : ℤ, ℓ.D (z ^ (i + 1) * x) (z ^ (i + 2) * x) = ℓ.D x (z * x) := fun i => by
    have := e1 (i + 1)
    have e : i + 1 + 1 = i + 2 := by ring
    rwa [e] at this
  refine ⟨x, ℓ.D x (z * x) + 2 * k + 2 * δ, fun i => by rw [e1]; omega, ?_⟩
  intro i j m hij hjm
  have := Len.broken_line H (p := fun i : ℤ => z ^ i * x) (k := k)
    (fun i => by rw [e1, e3, e2]; omega) (fun i => by rw [e1]; omega) hij hjm
  omega

private theorem Lox.of_inv {ℓ : Len G} {δ : ℕ} {z : G} (hz : Lox ℓ δ z⁻¹) : Lox ℓ δ z := by
  obtain ⟨x, hx⟩ := hz
  refine ⟨x, ?_⟩
  have e1 : ℓ.D x (z⁻¹ * x) = ℓ.D x (z * x) := by
    rw [← ℓ.D_mul z x (z⁻¹ * x), mul_inv_cancel_left, ℓ.D_comm]
  have e2 : ℓ.D x (z⁻¹ * (z⁻¹ * x)) = ℓ.D x (z * (z * x)) := by
    rw [← ℓ.D_mul (z * z) x (z⁻¹ * (z⁻¹ * x))]
    have : z * z * (z⁻¹ * (z⁻¹ * x)) = x := by group
    rw [this, ℓ.D_comm, mul_assoc]
  rwa [e1, e2] at hx

/-- In a hyperbolic group, a subgroup without loxodromic elements is finite. -/
theorem finite_of_no_lox {ℓ : Len G} {δ : ℕ} (H : ℓ.Hyp δ) (K : Subgroup G)
    (hK : ∀ h ∈ K, ¬ Lox ℓ δ h) : (K : Set G).Finite := by
  classical
  by_contra hinf
  have hinf : (K : Set G).Infinite := hinf
  have hb := ℓ.fin (100 * (δ + 1))
  obtain ⟨F, hF, hcard⟩ := hinf.exists_subset_card_eq (hb.toFinset.card + 1)
  obtain ⟨x, hx⟩ := almost_fixed H F (fun h hh => hK h (hF hh))
    (fun h hh h' hh' => hK _ (K.mul_mem (K.inv_mem (hF hh)) (hF hh')))
  have : F.card ≤ hb.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun h => x⁻¹ * (h * x)) ?_ ?_
    · intro h hh
      have := hx h hh
      simpa [Len.D] using this
    · intro h _ h' _ e
      have e' : x⁻¹ * (h * x) = x⁻¹ * (h' * x) := e
      exact mul_right_cancel (mul_left_cancel e')
  omega

private theorem exists_lox_pow {ℓ : Len G} {δ : ℕ} (H : ℓ.Hyp δ) {z : G} (hz : ¬ IsOfFinOrder z) :
    ∃ n : ℕ, 0 < n ∧ Lox ℓ δ (z ^ n) := by
  by_contra hcon
  push Not at hcon
  have hnat : ∀ n : ℕ, ¬ Lox ℓ δ (z ^ n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero]
      exact not_lox_of_finite H IsOfFinOrder.one
    · exact hcon n hn
  have := finite_of_no_lox H (Subgroup.zpowers z) (by
    rintro _ ⟨i, rfl⟩
    change ¬ Lox ℓ δ (z ^ i)
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
    · rw [zpow_natCast]
      exact hnat n
    · rw [zpow_neg, zpow_natCast]
      exact fun h => hnat n h.of_inv)
  apply hz
  rw [← finite_zpowers]
  exact this

/-- In a hyperbolic group, the powers of an element of infinite order form a coarse line. -/
theorem line_zpow {ℓ : Len G} {δ : ℕ} (H : ℓ.Hyp δ) {z : G} (hz : ¬ IsOfFinOrder z) :
    ∃ K, ℓ.Line (fun i : ℤ => z ^ i) K := by
  classical
  obtain ⟨n, hn, hlox⟩ := exists_lox_pow H hz
  obtain ⟨x, K, hK⟩ := lox_line H hlox
  obtain ⟨M, hM⟩ : ∃ M, ∀ r : ℕ, r < n → ℓ.D (z ^ r) x ≤ M :=
    ⟨(Finset.range n).sup fun r => ℓ.D (z ^ r) x, fun r hr =>
      Finset.le_sup (f := fun r => ℓ.D (z ^ r) x) (Finset.mem_range.2 hr)⟩
  have near : ∀ i : ℤ, ℓ.D (z ^ i) ((z ^ n) ^ (i / n) * x) ≤ M := by
    intro i
    have h0 : 0 ≤ i % n := Int.emod_nonneg _ (by omega)
    have h1 : i % n < n := Int.emod_lt_of_pos _ (by omega)
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h0
    have e : z ^ i = (z ^ n) ^ (i / n) * z ^ r := by
      rw [← zpow_natCast z n, ← zpow_mul, ← zpow_natCast z r, ← zpow_add, ← hr,
        Int.mul_ediv_add_emod]
    rw [e, ℓ.D_mul]
    exact hM r (by omega)
  refine ⟨ℓ.D 1 z + K + 6 * M, ?_, ?_⟩
  · intro i
    have := ℓ.D_mul (z ^ i) 1 z
    rw [mul_one, ← zpow_add_one] at this
    omega
  · intro i j m hij hjm
    have h1 := hK.mid (i / n) (j / n) (m / n) (Int.ediv_le_ediv (by omega) hij)
      (Int.ediv_le_ediv (by omega) hjm)
    have n1 := near i
    have n2 := near j
    have n3 := near m
    have t1 := ℓ.D_tri (z ^ i) ((z ^ n) ^ (i / n) * x) (z ^ j)
    have t2 := ℓ.D_tri ((z ^ n) ^ (i / n) * x) ((z ^ n) ^ (j / n) * x) (z ^ j)
    have t3 := ℓ.D_tri (z ^ j) ((z ^ n) ^ (j / n) * x) (z ^ m)
    have t4 := ℓ.D_tri ((z ^ n) ^ (j / n) * x) ((z ^ n) ^ (m / n) * x) (z ^ m)
    have t5 := ℓ.D_tri ((z ^ n) ^ (i / n) * x) (z ^ i) ((z ^ n) ^ (m / n) * x)
    have t6 := ℓ.D_tri (z ^ i) (z ^ m) ((z ^ n) ^ (m / n) * x)
    have c1 := ℓ.D_comm (z ^ i) ((z ^ n) ^ (i / n) * x)
    have c2 := ℓ.D_comm (z ^ j) ((z ^ n) ^ (j / n) * x)
    have c3 := ℓ.D_comm (z ^ m) ((z ^ n) ^ (m / n) * x)
    omega

/-- The powers of an element of infinite order leave every ball. -/
theorem growth (ℓ : Len G) {z : G} (hz : ¬ IsOfFinOrder z) (M : ℕ) :
    ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ |i| → M < ℓ.D 1 (z ^ i) := by
  have h1 : {i : ℤ | ℓ.D 1 (z ^ i) ≤ M}.Finite := by
    refine Set.Finite.preimage (f := fun i : ℤ => z ^ i)
      (injective_zpow_iff_not_isOfFinOrder.2 hz).injOn ?_
      |>.subset (s := (fun i : ℤ => z ^ i) ⁻¹' {g | ℓ.l g ≤ M}) ?_
    · exact ℓ.fin M
    · intro i hi
      have : ℓ.D 1 (z ^ i) ≤ M := hi
      rwa [ℓ.D_one] at this
  obtain ⟨a, ha⟩ := h1.bddAbove
  obtain ⟨b, hb⟩ := h1.bddBelow
  refine ⟨a.natAbs + b.natAbs + 1, fun i hi => ?_⟩
  by_contra hcon
  have h2 := ha (show ℓ.D 1 (z ^ i) ≤ M by omega)
  have h3 := hb (show ℓ.D 1 (z ^ i) ≤ M by omega)
  push_cast at hi
  have h6 := le_abs_self a
  have h7 := neg_abs_le b
  have h8 := abs_nonneg a
  have h9 := abs_nonneg b
  rcases abs_cases i with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> omega

/-- If the powers of `z` and their translate by `g` overlap for long, `g` commensurates them. -/
theorem overlap {ℓ : Len G} {δ : ℕ} (H : ℓ.Hyp δ) {z : G} (hz : ¬ IsOfFinOrder z) :
    ∃ T : ℕ, ∀ g : G, ∀ b ∈ Subgroup.zpowers z, ∀ b' ∈ Subgroup.zpowers z, ∀ p q,
      ℓ.Near (Subgroup.zpowers z : Set G) (g * b) p →
      ℓ.Near (Subgroup.zpowers z : Set G) (g * b') q → T < ℓ.D p q →
      ∃ n m : ℤ, n ≠ 0 ∧ m ≠ 0 ∧ g * z ^ n * g⁻¹ = z ^ m := by
  classical
  obtain ⟨K, hK⟩ := line_zpow H hz
  have hA : (Subgroup.zpowers z : Set G) = Set.range fun i : ℤ => z ^ i := rfl
  have hpr : ℓ.PR (Subgroup.zpowers z : Set G) (4 * (2 * K + δ) + 5 * δ + 2) := by
    rw [hA]
    exact (hK.qc H).pr H
  set C := 4 * (2 * K + δ) + 5 * δ + 2 with hC
  have hb := ℓ.fin (C + 3 * K + δ)
  refine ⟨C + ℓ.D 1 z * (hb.toFinset.card + 1), ?_⟩
  -- the statement for increasing indices
  have main : ∀ g : G, ∀ i₀ i₁ : ℤ, i₀ ≤ i₁ → ∀ j₀ j₁ : ℤ,
      ℓ.D (g * z ^ j₀) (z ^ i₀) + ℓ.D (z ^ i₀) (z ^ i₁) + ℓ.D (z ^ i₁) (g * z ^ j₁) ≤
        ℓ.D (g * z ^ j₀) (g * z ^ j₁) + C →
      ℓ.D 1 z * (hb.toFinset.card + 1) < ℓ.D (z ^ i₀) (z ^ i₁) →
      ∃ n m : ℤ, n ≠ 0 ∧ m ≠ 0 ∧ g * z ^ n * g⁻¹ = z ^ m := by
    intro g i₀ i₁ hi j₀ j₁ h1 h2
    -- a companion for each point of the segment
    have comp : ∀ t : ℤ, i₀ ≤ t → t ≤ i₁ → ∃ s : ℤ, ℓ.D (z ^ t) (g * z ^ s) ≤ C + 3 * K + δ := by
      intro t ht1 ht2
      have m1 := hK.mid i₀ t i₁ ht1 ht2
      have hx1 := ℓ.D_tri (g * z ^ j₀) (z ^ i₀) (z ^ t)
      have hx2 := ℓ.D_tri (z ^ t) (z ^ i₁) (g * z ^ j₁)
      -- a point of the translated line at the right distance
      have : ∃ s : ℤ, ℓ.D (g * z ^ j₀) (g * z ^ s) + ℓ.D (g * z ^ s) (g * z ^ j₁) ≤
          ℓ.D (g * z ^ j₀) (g * z ^ j₁) + K ∧
          ℓ.D (g * z ^ j₀) (z ^ t) ≤ ℓ.D (g * z ^ j₀) (g * z ^ s) + C + 2 * K ∧
          ℓ.D (g * z ^ j₀) (g * z ^ s) ≤ ℓ.D (g * z ^ j₀) (z ^ t) + K := by
        have hx3 := ℓ.D_tri (g * z ^ j₀) (z ^ t) (g * z ^ j₁)
        rcases le_total j₀ j₁ with hj | hj
        · obtain ⟨s, s1, s2, s3, s4⟩ := hK.exists_mid hj
            (min (ℓ.D (g * z ^ j₀) (z ^ t)) (ℓ.D (z ^ j₀) (z ^ j₁))) (min_le_right _ _)
          have m2 := hK.mid j₀ s j₁ s1 s2
          refine ⟨s, ?_, ?_, ?_⟩ <;> simp only [ℓ.D_mul] at * <;> omega
        · -- the line is traversed backwards
          obtain ⟨s, s1, s2, s3, s4⟩ := hK.exists_mid hj
            (ℓ.D (z ^ j₁) (z ^ j₀) - min (ℓ.D (g * z ^ j₀) (z ^ t)) (ℓ.D (z ^ j₁) (z ^ j₀)))
            (by omega)
          have m2 := hK.mid j₁ s j₀ s1 s2
          have c1 := ℓ.D_comm (z ^ j₁) (z ^ j₀)
          have c2 := ℓ.D_comm (z ^ s) (z ^ j₀)
          have c3 := ℓ.D_comm (z ^ j₁) (z ^ s)
          have t3 := ℓ.D_tri (z ^ j₁) (z ^ s) (z ^ j₀)
          refine ⟨s, ?_, ?_, ?_⟩ <;> simp only [ℓ.D_mul] at * <;> omega
      obtain ⟨s, s1, s2, s3⟩ := this
      refine ⟨s, ?_⟩
      have h4 := H (g * z ^ j₀) (z ^ t) (g * z ^ j₁) (g * z ^ s)
      have c1 := ℓ.D_comm (g * z ^ j₁) (g * z ^ s)
      omega
    choose! s hs using comp
    -- there are many indices
    have hcount : hb.toFinset.card + 1 ≤ (Finset.Icc i₀ i₁).card := by
      have hlen : ∀ n : ℕ, ℓ.D (z ^ i₀) (z ^ (i₀ + n)) ≤ n * ℓ.D 1 z := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have t := ℓ.D_tri (z ^ i₀) (z ^ (i₀ + n)) (z ^ (i₀ + (n + 1 : ℕ)))
          have e := ℓ.D_mul (z ^ (i₀ + n)) 1 z
          rw [mul_one, ← zpow_add_one] at e
          have e' : i₀ + ((n + 1 : ℕ) : ℤ) = i₀ + n + 1 := by push_cast; ring
          rw [e'] at t ⊢
          rw [Nat.succ_mul]
          omega
      obtain ⟨n, hn⟩ := Int.le.dest hi
      have h3 := hlen n
      rw [hn] at h3
      rw [Int.card_Icc]
      have h4 : hb.toFinset.card + 1 < n := by
        by_contra hc
        have h5 : n * ℓ.D 1 z ≤ (hb.toFinset.card + 1) * ℓ.D 1 z :=
          Nat.mul_le_mul_right _ (not_lt.1 hc)
        rw [mul_comm (ℓ.D 1 z)] at h2
        omega
      omega
    obtain ⟨t, ht, t', ht', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.Icc i₀ i₁) (t := hb.toFinset) (by omega)
      (f := fun t => (z ^ t)⁻¹ * (g * z ^ s t)) (by
        intro t ht
        rw [Finset.mem_coe, Finset.mem_Icc] at ht
        have := hs t ht.1 ht.2
        simpa [Len.D] using this)
    have heq' : (z ^ t)⁻¹ * (g * z ^ s t) = (z ^ t')⁻¹ * (g * z ^ s t') := heq
    have key : g * z ^ (s t - s t') * g⁻¹ = z ^ (t - t') := by
      have e1 : g * z ^ s t = z ^ t * ((z ^ t')⁻¹ * (g * z ^ s t')) := by
        rw [← heq', mul_inv_cancel_left]
      rw [zpow_sub, zpow_sub, ← mul_assoc, e1, ← zpow_neg]
      have : z ^ t * (z ^ (-t') * (g * z ^ s t')) * (z ^ s t')⁻¹ * g⁻¹ = z ^ t * z ^ (-t') := by
        group
      rw [this, zpow_neg]
    refine ⟨s t - s t', t - t', ?_, sub_ne_zero.2 hne, key⟩
    intro e
    rw [e, zpow_zero, mul_one, mul_inv_cancel] at key
    exact sub_ne_zero.2 hne (injective_zpow_iff_not_isOfFinOrder.2 hz (by simpa using key.symm))
  rintro g _ ⟨j₀, rfl⟩ _ ⟨j₁, rfl⟩ p q hp hq hT
  have h0 : ℓ.D (g * z ^ j₀) p + ℓ.D p q + ℓ.D q (g * z ^ j₁) ≤
      ℓ.D (g * z ^ j₀) (g * z ^ j₁) + C ∨ ℓ.D p q ≤ C := hpr _ _ _ _ hp hq
  obtain ⟨i₀, hi₀⟩ := hp.1
  obtain ⟨i₁, hi₁⟩ := hq.1
  have hi₀ : z ^ i₀ = p := hi₀
  have hi₁ : z ^ i₁ = q := hi₁
  subst hi₀ hi₁
  rcases le_total i₀ i₁ with hi | hi
  · exact main g i₀ i₁ hi j₀ j₁ (by omega) (by omega)
  · refine main g i₁ i₀ hi j₁ j₀ ?_ ?_
    · have c1 := ℓ.D_comm (g * z ^ j₁) (z ^ i₁)
      have c2 := ℓ.D_comm (z ^ i₁) (z ^ i₀)
      have c3 := ℓ.D_comm (z ^ i₀) (g * z ^ j₀)
      have c4 := ℓ.D_comm (g * z ^ j₁) (g * z ^ j₀)
      omega
    · have c2 := ℓ.D_comm (z ^ i₁) (z ^ i₀)
      omega

end PrimeOrderSubgroups
