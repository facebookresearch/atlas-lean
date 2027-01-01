/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PrimeOrderSubgroups.Quotient

/-!
# Conjugacy in small cancellation quotients

This file relates conjugacy in the quotient by the normal closure `N` of `R₀` to conjugacy in `G`,
for small cancellation data `SCR` over a hyperbolic group.

* `SCR.stab`: let `t` be shortest among the elements whose images are conjugate to its image in the
  quotient. If some power of `t` lies in `N` and is not `1`, then `t` preserves a translate of `B`.
* `SCR.flip_short`: a relation `g * τ₁ * g⁻¹ = τ₂` of the quotient, with `τ₁` and `τ₂` short and
  `g` of least length in its coset of `N`, holds in `G` or else `g * τ₁ * g⁻¹` preserves a
  translate of `B`.
* `SCR.flip_axis`: when `B = E` is malnormal, a relation `g * e₁ * g⁻¹ = e₂` of the quotient
  between elements of `E` of length at most `(L + C) / 2`, with `e₁ ≠ 1`, is impossible for a
  `g ∉ E` which is shortest in its double coset modulo `N`.

In each case the Greendlinger lemma `SC.gl` gives a translate of `B` which the path spelled by the
relation follows, and two such contacts at the same distance from a common point coincide
(`two_contacts`).
-/

@[expose] public section

namespace PrimeOrderSubgroups

universe u

variable {G : Type u} [Group G]

/-- An element of minimal displacement does not backtrack. -/
private theorem min_sq {ℓ : Len G} {δ : ℕ} (H : ℓ.Hyp δ) {t : G}
    (hmin : ∀ x, ℓ.D 1 t ≤ ℓ.D x (t * x)) (hl : 2 * δ + 2 ≤ ℓ.D 1 t) :
    2 * ℓ.D 1 t ≤ ℓ.D 1 (t * t) + 2 * δ + 1 := by
  by_contra hcon
  obtain ⟨k, hk⟩ : ∃ k, k = min ((2 * ℓ.D 1 t - ℓ.D 1 (t * t)) / 2) (ℓ.D 1 t / 2) := ⟨_, rfl⟩
  have hk1 : k ≤ (2 * ℓ.D 1 t - ℓ.D 1 (t * t)) / 2 := hk ▸ min_le_left _ _
  have hk2 : k ≤ ℓ.D 1 t / 2 := hk ▸ min_le_right _ _
  have hk3 : δ + 1 ≤ k := by
    rw [hk]
    refine le_min ?_ ?_ <;> omega
  obtain ⟨x, hx1, hx2⟩ := ℓ.exists_between 1 t (ℓ.D 1 t - k) (by omega)
  obtain ⟨y, hy1, hy2⟩ := ℓ.exists_between 1 x k (by omega)
  have a1 : ℓ.D t (t * y) = ℓ.D 1 y := by
    have := ℓ.D_mul t 1 y
    rwa [mul_one] at this
  have a2 := ℓ.D_mul t y x
  have a3 : ℓ.D t (t * t) = ℓ.D 1 t := by
    have := ℓ.D_mul t 1 t
    rwa [mul_one] at this
  have a4 := ℓ.D_mul t y t
  have a5 := ℓ.D_tri y x t
  have h1 := H t x 1 (t * t)
  have h2 := H t x (t * t) (t * y)
  have h3 := ℓ.D_tri x (t * y) (t * x)
  have h4 := hmin x
  have c1 := ℓ.D_comm t 1
  have c2 := ℓ.D_comm t x
  have c3 := ℓ.D_comm x 1
  have c4 := ℓ.D_comm (t * t) (t * y)
  omega

namespace SCR

open SC

variable {ℓ : Len G} {E R₀ : Subgroup G} {B : Set G} {C L : ℕ}

set_option quotPrecheck false in
local notation "D'" => Len.D (Len.quot ℓ (N R₀))

/-- Two translates which both follow the same geodesic from the same distance on agree. -/
private theorem two_contacts (h : SCR ℓ E R₀ B C L) {a b : G ⧸ E} {s s' p p' q q' : G}
    (hp : ℓ.Near (A E B a) s p) (hp' : ℓ.Near (A E B a) s' p') (hq : ℓ.Near (A E B b) s q)
    (hq' : ℓ.Near (A E B b) s' q') (h1 : 30 * C < ℓ.D p p') (h2 : 30 * C < ℓ.D q q')
    (h3 : ℓ.D s p ≤ ℓ.D s q + 10 * C) (h4 : ℓ.D s q ≤ ℓ.D s p + 10 * C) : a = b := by
  by_contra hab
  obtain ⟨z, hz⟩ := ℓ.exists_near (h.toSC.ne_A a) q
  obtain ⟨z', hz'⟩ := ℓ.exists_near (h.toSC.ne_A a) q'
  obtain ⟨y, hy⟩ := ℓ.exists_near (h.toSC.ne_A b) p
  obtain ⟨y', hy'⟩ := ℓ.exists_near (h.toSC.ne_A b) p'
  have e1 := h.toSC.small_A hab hq.1 hq'.1 hz hz'
  have e2 := h.toSC.small_A (Ne.symm hab) hp.1 hp'.1 hy hy'
  have b1 := h.toSC.behrstock hp hq hz hy
  have b2 := h.toSC.behrstock hp' hq' hz' hy'
  have g1 := h.toSC.pr_A b s p q y hq hy
  have g2 := h.toSC.pr_A a s q p z hp hz
  have t1 := ℓ.D_tri p z p'
  have t2 := ℓ.D_tri z z' p'
  have t3 := ℓ.D_tri q y q'
  have t4 := ℓ.D_tri y y' q'
  have c1 := ℓ.D_comm z' p'
  have c2 := ℓ.D_comm y' q'
  omega

private theorem smul_eq_iff {t g : G} : t • (g : G ⧸ E) = (g : G ⧸ E) ↔ g⁻¹ * t * g ∈ E := by
  have e : t • (g : G ⧸ E) = ((t * g : G) : G ⧸ E) := rfl
  rw [e, eq_comm, QuotientGroup.eq, mul_assoc]

/-- If `t` is shortest up to conjugacy modulo `N` and `1 ≠ t ^ m ∈ N`, it is conjugate into `E`. -/
theorem stab {δ : ℕ} (H : ℓ.Hyp δ) (hδ : δ ≤ C) (hC : 1 ≤ C) (h : SCR ℓ E R₀ B C L) {t : G}
    {m : ℕ} (hmin : ∀ x : G, ℓ.D 1 t ≤ D' (x : G ⧸ N R₀) ((t * x : G) : G ⧸ N R₀))
    (hm : t ^ m ∈ N R₀) (hm1 : t ^ m ≠ 1) : ∃ g : G, g⁻¹ * t * g ∈ E := by
  have hbig := h.big
  obtain ⟨a, p0, pm, h0, h1, h01⟩ := h.toSC.gl (by omega) hm hm1 1
  by_contra hcon
  have hta : a ≠ t • a := by
    intro e
    induction a using QuotientGroup.induction_on with
    | H g => exact hcon ⟨g, smul_eq_iff.1 e.symm⟩
  have hte : ∀ i : ℤ, t * t ^ i = t ^ (i + 1) := fun i => by
    rw [add_comm, zpow_add, zpow_one]
  have hte' : ∀ i : ℤ, t ^ i * t = t ^ (i + 1) := fun i => by
    rw [zpow_add, zpow_one]
  have hmin' : ∀ x : G, ℓ.D 1 t ≤ ℓ.D x (t * x) := fun x =>
    (hmin x).trans (quot_D_le ℓ (N R₀) _ _)
  choose π hπ using fun i : ℤ => ℓ.exists_near (h.toSC.ne_A a) (t ^ i)
  have hτ : ∀ i : ℤ, ℓ.Near (A E B (t • a)) (t ^ (i + 1)) (t * π i) := fun i => by
    rw [← hte]
    exact (h.toSC.near_smul t a).2 (hπ i)
  obtain ⟨y', hy'⟩ := ℓ.exists_near (h.toSC.ne_A (t • a)) (π 0)
  obtain ⟨z, hz⟩ := ℓ.exists_near (h.toSC.ne_A a) (t * π 0)
  obtain ⟨y, rfl⟩ : ∃ y, t * y = y' := ⟨t⁻¹ * y', by simp⟩
  -- the basic alternative
  have key : ∀ i : ℤ, ℓ.D (π (i + 1)) z ≤ 3 * C ∨ ℓ.D (π i) y ≤ 3 * C := by
    intro i
    obtain ⟨u, hu⟩ := ℓ.exists_near (h.toSC.ne_A a) (t * π i)
    obtain ⟨v, hv⟩ := ℓ.exists_near (h.toSC.ne_A (t • a)) (π (i + 1))
    have b := h.toSC.behrstock (hπ (i + 1)) (hτ i) hu hv
    have b1 := h.toSC.small_A hta (hτ i).1 (hτ 0).1 hu hz
    have b2 := h.toSC.small_A hta.symm (hπ (i + 1)).1 (hπ 0).1 hv hy'
    have t1 := ℓ.D_tri (π (i + 1)) u z
    have t2 := ℓ.D_tri (t * π i) v (t * y)
    have t3 := ℓ.D_mul t (π i) y
    omega
  -- contacts reach at most half a turn before the projection of the translate
  have cont : ∀ x ∈ A E B a, ℓ.D x (t * x) ≤ ℓ.D 1 t + C → 2 * ℓ.D x z ≤ L + 10 * C := by
    intro x hx hxt
    have hx' : t * x ∈ A E B (t • a) := (h.toSC.smul_A t a).2 hx
    obtain ⟨ζ, hζ⟩ := ℓ.exists_near (h.toSC.ne_A a) (t * x)
    have b1 := h.toSC.small_A hta hx' (hτ 0).1 hζ hz
    obtain ⟨ρ, hρ, hρ'⟩ := h.half hx hζ.1
    have b2 := h.toSC.pr_A a x (t * x) x ζ (Len.near_self hx) hζ
    have b3 := quot_D_le ℓ (N R₀) x (ρ * (t * x))
    rw [mk_mul_of_mem _ (h.rot_le_N hρ)] at b3
    have b4 := hmin x
    have b5 := ℓ.D_tri x (ρ * ζ) (ρ * (t * x))
    have b6 := ℓ.D_mul ρ ζ (t * x)
    have b7 := ℓ.D_tri x ζ z
    have b8 := ℓ.D_self x
    omega
  have hD : ∀ i : ℤ, ℓ.D (t ^ i) (t ^ (i + 1)) = ℓ.D 1 t := fun i => by
    have := ℓ.D_mul (t ^ i) 1 t
    rwa [mul_one, hte'] at this
  have red : ∀ i : ℤ, 2 * ℓ.D (π i) (π (i + 1)) ≤ L + 3 * C := fun i => by
    refine h.red_proj (s := t ^ i) (s' := t ^ (i + 1)) ?_ (hπ i) (hπ (i + 1))
    rw [hD, ← hte]
    exact hmin (t ^ i)
  have prs : ∀ i : ℤ, ℓ.D (t ^ i) (π i) + ℓ.D (π i) (π (i + 1)) + ℓ.D (π (i + 1)) (t ^ (i + 1)) ≤
      ℓ.D 1 t + C ∨ ℓ.D (π i) (π (i + 1)) ≤ C := fun i => by
    have := h.toSC.pr_A a _ _ _ _ (hπ i) (hπ (i + 1))
    rwa [hD] at this
  have cont' : ∀ i : ℤ, C < ℓ.D (π i) (π (i + 1)) → 2 * ℓ.D (π i) z ≤ L + 10 * C := by
    intro i hi
    refine cont _ (hπ i).1 ?_
    have t1 := ℓ.D_tri (π i) (π (i + 1)) (t ^ (i + 1))
    have t2 := ℓ.D_tri (π i) (t ^ (i + 1)) (t * π i)
    have t3 := ℓ.D_mul t (t ^ i) (π i)
    rw [hte] at t3
    have := prs i
    omega
  have far : L ≤ ℓ.D (π 0) (π m) + 402 * C := by
    have e0 : ℓ.D p0 (π 0) ≤ C := (h.toSC.pr_A a).diam h0 (by simpa using hπ 0)
    have e1 : ℓ.D (π m) pm ≤ C := (h.toSC.pr_A a).diam (by simpa using hπ m) h1
    have t1 := ℓ.D_tri p0 (π 0) pm
    have t2 := ℓ.D_tri (π 0) (π m) pm
    omega
  by_cases hyz : 20 * C < ℓ.D y z
  · -- the projections move once from `y` to `z`
    have later : ∀ i j : ℕ, i < j → 3 * C < ℓ.D (π i) y → ℓ.D (π j) z ≤ 3 * C := by
      intro i j hij hi
      induction j, hij using Nat.le_induction with
      | base =>
        have := key i
        push_cast
        omega
      | succ j _ ih =>
        have := key j
        have t1 := ℓ.D_tri y (π j) z
        have c := ℓ.D_comm y (π j)
        push_cast
        omega
    by_cases h0y : 3 * C < ℓ.D (π 0) y
    · by_cases hm0 : m = 0
      · subst hm0
        exact hm1 (pow_zero t)
      have a1 := later 0 1 (by omega) (by simpa using h0y)
      have a2 := later 0 m (by omega) (by simpa using h0y)
      have r := red 0
      have t1 := ℓ.D_tri (π 0) (π (1 : ℕ)) (π m)
      have t2 := ℓ.D_tri (π (1 : ℕ)) z (π m)
      have c := ℓ.D_comm (π m) z
      have e : (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) := by norm_num
      rw [e] at r
      omega
    · by_cases hall : ∃ i : ℕ, 3 * C < ℓ.D (π i) y
      · classical
        obtain ⟨i, hi, hmini⟩ : ∃ i : ℕ, 3 * C < ℓ.D (π i) y ∧ ∀ j < i, ℓ.D (π j) y ≤ 3 * C :=
          ⟨Nat.find hall, Nat.find_spec hall, fun j hj => not_lt.1 (Nat.find_min hall hj)⟩
        have hi0 : i ≠ 0 := by
          rintro rfl
          exact h0y (by simpa using hi)
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have a0 := hmini k (by omega)
        by_cases him : k + 1 < m
        · have a1 := later (k + 1) m him hi
          have a2 := later (k + 1) (k + 2) (by omega) hi
          have t1 := ℓ.D_tri (π 0) y (π m)
          have t2 := ℓ.D_tri y z (π m)
          have c := ℓ.D_comm (π m) z
          have t3 := ℓ.D_tri y (π k) z
          have c3 := ℓ.D_comm y (π k)
          have t4 := ℓ.D_tri y (π (k + 1 : ℕ)) z
          have t5 := ℓ.D_tri (π (k + 1 : ℕ)) (π (k + 2 : ℕ)) z
          have t6 := ℓ.D_tri y (π k) (π (k + 1 : ℕ))
          have r := red k
          have r' := red (k + 1 : ℕ)
          have cc := cont' k
          have e1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
          have e2 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
          rw [e1] at r cc
          rw [e2] at r'
          omega
        · -- all of `π 0, …, π (m-1)` are close to `y`
          have hm0 : m ≠ 0 := by
            rintro rfl
            exact hm1 (pow_zero t)
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
          have a1 := hmini n (by omega)
          have r := red n
          have t1 := ℓ.D_tri (π 0) y (π (n + 1 : ℕ))
          have t2 := ℓ.D_tri y (π n) (π (n + 1 : ℕ))
          have c := ℓ.D_comm y (π n)
          have e1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [e1] at r
          omega
      · push Not at hall
        have a1 := hall m
        have t1 := ℓ.D_tri (π 0) y (π m)
        have c := ℓ.D_comm (π m) y
        omega
  · -- backtracking at an extremal projection
    push Not at hyz
    have key' : ∀ i : ℤ, ℓ.D (π (i + 1)) z ≤ 3 * C ∨ ℓ.D (π i) z ≤ 23 * C := by
      intro i
      have := key i
      have t1 := ℓ.D_tri (π i) y z
      omega
    have back : ∀ i : ℤ, L ≤ 2 * ℓ.D (π i) z + 402 * C → False := by
      intro i hi
      have k1 := key' i
      have k2 := key' (i - 1)
      have p1 := prs i
      have p2 := prs (i - 1)
      have e1 : i - 1 + 1 = i := by ring
      rw [e1] at k2 p2
      have t1 := ℓ.D_tri (π i) (π (i + 1)) z
      have t2 := ℓ.D_tri (π i) (π (i - 1)) z
      have c2 := ℓ.D_comm (π i) (π (i - 1))
      have t3 := ℓ.D_tri (t ^ (i - 1)) (π (i - 1)) (t ^ (i + 1))
      have t4 := ℓ.D_tri (π (i - 1)) z (t ^ (i + 1))
      have t5 := ℓ.D_tri z (π (i + 1)) (t ^ (i + 1))
      have c5 := ℓ.D_comm z (π (i + 1))
      have e2 : ℓ.D (t ^ (i - 1)) (t ^ (i + 1)) = ℓ.D 1 (t * t) := by
        have := ℓ.D_mul (t ^ (i - 1)) 1 (t * t)
        rw [mul_one, ← mul_assoc, hte', hte', e1] at this
        exact this
      have ms := min_sq H hmin'
      omega
    have t1 := ℓ.D_tri (π 0) z (π m)
    have c := ℓ.D_comm (π m) z
    by_cases h2 : L ≤ 2 * ℓ.D (π 0) z + 402 * C
    · exact back 0 h2
    · exact back m (by omega)

/-- The metric of the quotient is invariant under left multiplication by images of `G`. -/
theorem quot_mul (u v w : G) :
    D' ((u * v : G) : G ⧸ N R₀) ((u * w : G) : G ⧸ N R₀) = D' (v : G ⧸ N R₀) (w : G ⧸ N R₀) := by
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, Len.D_mul]

/-- If `g τ₁ g⁻¹ = τ₂` only mod `N`, `g` reduced, `τ₁`, `τ₂` short, `τ₁` is conjugate into `E`. -/
theorem flip_short (h : SCR ℓ E R₀ B C L) {g τ₁ τ₂ : G}
    (h1 : ℓ.D 1 τ₁ ≤ C) (h2 : ℓ.D 1 τ₂ ≤ C)
    (hred : ℓ.D 1 g ≤ D' ((1 : G) : G ⧸ N R₀) (g : G ⧸ N R₀))
    (hn : g * τ₁ * g⁻¹ * τ₂⁻¹ ∈ N R₀) (hn1 : g * τ₁ * g⁻¹ * τ₂⁻¹ ≠ 1) :
    ∃ k : G, k⁻¹ * (g * τ₁ * g⁻¹) * k ∈ E := by
  have hbig := h.big
  obtain ⟨a, p0, p4, n0, n4, h04⟩ := h.toSC.gl (by omega) hn hn1 1
  rw [mul_one] at n4
  set τ := g * τ₁ * g⁻¹ with hτ
  obtain ⟨p1, n1⟩ := ℓ.exists_near (h.toSC.ne_A a) g
  obtain ⟨p2, n2⟩ := ℓ.exists_near (h.toSC.ne_A a) (g * τ₁)
  obtain ⟨p3, n3⟩ := ℓ.exists_near (h.toSC.ne_A a) τ
  have e1 : ℓ.D g (g * τ₁) = ℓ.D 1 τ₁ := by
    have := ℓ.D_mul g 1 τ₁
    rwa [mul_one] at this
  have e2 : ℓ.D (τ * τ₂⁻¹) τ = ℓ.D 1 τ₂ := by
    have := ℓ.D_mul (τ * τ₂⁻¹) 1 τ₂
    simpa using this
  have e3 : ℓ.D (g * τ₁) τ = ℓ.D g 1 := by
    have := ℓ.D_mul (g * τ₁ * g⁻¹) g 1
    simpa [hτ] using this
  have e4 : D' ((g * τ₁ : G) : G ⧸ N R₀) (τ : G ⧸ N R₀) =
      D' (g : G ⧸ N R₀) ((1 : G) : G ⧸ N R₀) := by
    have := quot_mul (ℓ := ℓ) (R₀ := R₀) (g * τ₁ * g⁻¹) g 1
    simpa [hτ] using this
  have c1 := ℓ.D_comm g 1
  have c2 := (Len.quot ℓ (N R₀)).D_comm (g : G ⧸ N R₀) ((1 : G) : G ⧸ N R₀)
  have r1 := h.red_proj hred n0 n1
  have r2 := h.red_proj (s := g * τ₁) (s' := τ) (by omega) n2 n3
  have l1 := h.lip n1 n2
  have l2 := h.lip n4 n3
  have t1 := ℓ.D_tri p0 p1 p4
  have t2 := ℓ.D_tri p1 p2 p4
  have t3 := ℓ.D_tri p2 p3 p4
  have c3 := ℓ.D_comm p4 p3
  have m1 : ℓ.Near (A E B (τ • a)) (g * τ₁) (τ * p1) := by
    have := (h.toSC.near_smul τ a).2 n1
    simpa [hτ] using this
  have m0 : ℓ.Near (A E B (τ • a)) τ (τ * p0) := by
    have := (h.toSC.near_smul τ a).2 n0
    simpa using this
  have d1 : ℓ.D (g * τ₁) (τ * p1) = ℓ.D g p1 := by
    have := ℓ.D_mul τ g p1
    rw [← this]
    simp [hτ]
  have d2 := ℓ.D_mul τ p1 p0
  have c4 := ℓ.D_comm p1 p0
  have t4 := ℓ.D_tri g (g * τ₁) p2
  have t5 := ℓ.D_tri g p2 p1
  have t6 := ℓ.D_tri (g * τ₁) g p1
  have t7 := ℓ.D_tri (g * τ₁) p1 p2
  have c5 := ℓ.D_comm p2 p1
  have c6 := ℓ.D_comm (g * τ₁) g
  have key : a = τ • a := h.two_contacts n2 n3 m1 m0 (by omega) (by omega) (by omega) (by omega)
  induction a using QuotientGroup.induction_on with
  | H k => exact ⟨k, smul_eq_iff.1 key.symm⟩

/-- If `B = E` is malnormal, `g ∉ E` shortest, `e₁ ≠ 1`, `e₂` short, `g e₁ g⁻¹ ≠ e₂` mod `N`. -/
theorem flip_axis (h : SCR ℓ E R₀ B C L) (hB : B = (E : Set G))
    (mal : ∀ k : G, ∀ e ∈ E, e ≠ 1 → k * e * k⁻¹ ∈ E → k ∈ E) {g e₁ e₂ : G}
    (he₁ : e₁ ∈ E) (he₂ : e₂ ∈ E) (he : e₁ ≠ 1) (hg : g ∉ E)
    (h1 : 2 * ℓ.D 1 e₁ ≤ L + C) (h2 : 2 * ℓ.D 1 e₂ ≤ L + C)
    (hmin : ∀ e ∈ E, ∀ e' ∈ E, ℓ.D 1 g ≤ D' (e : G ⧸ N R₀) ((g * e' : G) : G ⧸ N R₀))
    (hn : g * e₁ * g⁻¹ * e₂⁻¹ ∈ N R₀) : False := by
  have hbig := h.big
  have hn1 : g * e₁ * g⁻¹ * e₂⁻¹ ≠ 1 := by
    intro e
    apply hg
    refine mal g e₁ he₁ he ?_
    rw [mul_inv_eq_one.1 e]
    exact he₂
  obtain ⟨a, p0, p4, n0, n4, h04⟩ := h.toSC.gl (by omega) hn hn1 e₂
  rw [inv_mul_cancel_right] at n4
  set τ := g * e₁ * g⁻¹ with hτ
  have hτ2 : (τ : G ⧸ N R₀) = (e₂ : G ⧸ N R₀) := by
    have := mk_mul_of_mem _ hn e₂
    rwa [inv_mul_cancel_right] at this
  obtain ⟨p1, n1⟩ := ℓ.exists_near (h.toSC.ne_A a) 1
  obtain ⟨p2, n2⟩ := ℓ.exists_near (h.toSC.ne_A a) g
  obtain ⟨p3, n3⟩ := ℓ.exists_near (h.toSC.ne_A a) (g * e₁)
  have memE : ∀ x : G, x ∈ A E B ((1 : G) : G ⧸ E) ↔ x ∈ E := fun x => by
    rw [h.toSC.mem_A, hB]
    simp
  have memg : ∀ x : G, x ∈ A E B (g : G ⧸ E) ↔ g⁻¹ * x ∈ E := fun x => by
    rw [h.toSC.mem_A, hB]
    rfl
  have hne : ((1 : G) : G ⧸ E) ≠ (g : G ⧸ E) := by
    intro e
    exact hg (by simpa using QuotientGroup.eq.1 e)
  have e3 : ℓ.D (g * e₁) τ = ℓ.D g 1 := by
    have := ℓ.D_mul (g * e₁ * g⁻¹) g 1
    simpa [hτ] using this
  have e4 : D' ((g * e₁ : G) : G ⧸ N R₀) (τ : G ⧸ N R₀) =
      D' (g : G ⧸ N R₀) ((1 : G) : G ⧸ N R₀) := by
    have := quot_mul (ℓ := ℓ) (R₀ := R₀) (g * e₁ * g⁻¹) g 1
    simpa [hτ] using this
  have e5 : ℓ.D g (g * e₁) = ℓ.D 1 e₁ := by
    have := ℓ.D_mul g 1 e₁
    rwa [mul_one] at this
  have c1 := ℓ.D_comm g 1
  have c2 := (Len.quot ℓ (N R₀)).D_comm (g : G ⧸ N R₀) ((1 : G) : G ⧸ N R₀)
  have hred : ℓ.D 1 g ≤ D' ((1 : G) : G ⧸ N R₀) (g : G ⧸ N R₀) := by
    have := hmin 1 (one_mem _) 1 (one_mem _)
    rwa [mul_one] at this
  have l1 := h.lip n0 n1
  have l2 := h.lip n2 n3
  have c0 := ℓ.D_comm e₂ 1
  have t1 := ℓ.D_tri p0 p1 p4
  have t2 := ℓ.D_tri p1 p2 p4
  have t3 := ℓ.D_tri p2 p3 p4
  -- `g` is the projection of `1` to its coset, and `g e₁` the projection of `τ`
  have m1 : ℓ.Near (A E B (g : G ⧸ E)) 1 g := by
    refine ⟨(memg g).2 (by simp), fun q hq => ?_⟩
    have h3 := hmin 1 (one_mem _) _ ((memg q).1 hq)
    rw [mul_inv_cancel_left] at h3
    exact h3.trans (quot_D_le ℓ (N R₀) _ _)
  have m2 : ℓ.Near (A E B (g : G ⧸ E)) τ (g * e₁) := by
    refine ⟨(memg _).2 (by simpa using he₁), fun q hq => ?_⟩
    have h3 := hmin e₂ he₂ _ ((memg q).1 hq)
    rw [mul_inv_cancel_left, ← hτ2] at h3
    have h4 := quot_D_le ℓ (N R₀) τ q
    rw [ℓ.D_comm, e3]
    omega
  by_cases ha1 : a = ((1 : G) : G ⧸ E)
  · subst ha1
    have k1 : ℓ.Near (A E B ((1 : G) : G ⧸ E)) g 1 := by
      refine ⟨(memE 1).2 (one_mem _), fun q hq => ?_⟩
      have h3 := hmin q ((memE q).1 hq) 1 (one_mem _)
      rw [mul_one] at h3
      have h4 := quot_D_le ℓ (N R₀) q g
      have := ℓ.D_comm g q
      omega
    have k2 := (h.toSC.pr_A _).diam n1 (Len.near_self ((memE 1).2 (one_mem _)))
    have k3 := (h.toSC.pr_A _).diam k1 n2
    have k4 := h.toSC.small_A hne ((memg g).2 (by simp)) ((memg (g * e₁)).2 (by simpa using he₁))
      n2 n3
    have k5 := h.toSC.pr_A _ _ _ _ _ n3 n4
    have k6 := hmin p3 ((memE p3).1 n3.1) e₁ he₁
    have k7 := quot_D_le ℓ (N R₀) p3 (g * e₁)
    have k8 := ℓ.D_comm p3 (g * e₁)
    have k9 := ℓ.D_tri p1 1 p2
    omega
  by_cases ha2 : a = (g : G ⧸ E)
  · subst ha2
    have k0 := h.toSC.small_A (Ne.symm hne) ((memE e₂).2 he₂) ((memE 1).2 (one_mem _)) n0 n1
    have k1 := (h.toSC.pr_A _).diam n1 m1
    have k2 := (h.toSC.pr_A _).diam (Len.near_self ((memg g).2 (by simp))) n2
    have k3 := (h.toSC.pr_A _).diam n3
      (Len.near_self ((memg (g * e₁)).2 (by simpa using he₁)))
    have k4 := (h.toSC.pr_A _).diam m2 n4
    have k5 := ℓ.D_tri p1 g p2
    have k6 := ℓ.D_tri p3 (g * e₁) p4
    omega
  -- the remaining translates
  have r1 := h.red_proj hred n1 n2
  have r2 := h.red_proj (s := g * e₁) (s' := τ) (by omega) n3 n4
  have k0 := h.toSC.small_A ha1 ((memE e₂).2 he₂) ((memE 1).2 (one_mem _)) n0 n1
  have k1 := h.toSC.small_A ha2 ((memg g).2 (by simp)) ((memg (g * e₁)).2 (by simpa using he₁))
    n2 n3
  have b2 : ℓ.Near (A E B (τ • a)) (g * e₁) (τ * p2) := by
    have := (h.toSC.near_smul τ a).2 n2
    simpa [hτ] using this
  have b1 : ℓ.Near (A E B (τ • a)) τ (τ * p1) := by
    have := (h.toSC.near_smul τ a).2 n1
    simpa using this
  obtain ⟨w1, hw1⟩ := ℓ.exists_near (h.toSC.ne_A (g : G ⧸ E)) p1
  obtain ⟨w2, hw2⟩ := ℓ.exists_near (h.toSC.ne_A (g : G ⧸ E)) p4
  have k2 := h.toSC.small_A (Ne.symm ha2) n1.1 n4.1 hw1 hw2
  have k3 := h.toSC.behrstock n1 m1 n2 hw1
  have k4 := h.toSC.behrstock n4 m2 n3 hw2
  have t4 := ℓ.D_tri g w1 (g * e₁)
  have t5 := ℓ.D_tri w1 w2 (g * e₁)
  have c3 := ℓ.D_comm w2 (g * e₁)
  have c4 := ℓ.D_comm p4 p3
  have d1 : ℓ.D (g * e₁) (τ * p2) = ℓ.D g p2 := by
    have := ℓ.D_mul τ g p2
    rw [← this]
    simp [hτ]
  have d2 := ℓ.D_mul τ p2 p1
  have c5 := ℓ.D_comm p2 p1
  have t6 := ℓ.D_tri g (g * e₁) p3
  have t7 := ℓ.D_tri g p3 p2
  have t8 := ℓ.D_tri (g * e₁) g p2
  have t9 := ℓ.D_tri (g * e₁) p2 p3
  have c6 := ℓ.D_comm p3 p2
  have c7 := ℓ.D_comm (g * e₁) g
  have key : a = τ • a := h.two_contacts n3 n4 b2 b1 (by omega) (by omega) (by omega) (by omega)
  induction a using QuotientGroup.induction_on with
  | H k =>
    have h3 := smul_eq_iff.1 key.symm
    have h4 : k⁻¹ * g ∈ E := by
      refine mal _ e₁ he₁ he ?_
      simpa [hτ, mul_assoc] using h3
    exact ha2 (QuotientGroup.eq.2 h4)

end SCR

end PrimeOrderSubgroups
