/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PrimeOrderSubgroups.OfLine

/-!
# Words with long powers of a fixed element

Let `c` generate an axis. A `Word` is a two-sided infinite product `… y₀ c^(d₁) y₁ c^(d₂) …` in
which the letters `yᵢ` are short and are not powers of `c`, and the powers of `c` are long; `p i`
are its partial products.

* `Word.mid`: the partial products form a coarse line.
* `Word.on_line`: a translate of the axis to which two partial products have projections far apart
  is one of the translates along the word.
* `Word.adjacent`: two translates of the axis along the word which are close to each other are
  consecutive.
-/

@[expose] public section

namespace PrimeOrderSubgroups

universe u

variable {G : Type u} [Group G]

open SC

/-- The powers of the generator of an axis satisfy the conditions `SC` with trivial rotations. -/
theorem Axis.sc {ℓ : Len G} {c : G} {K C : ℕ} (h : Axis ℓ c K C) :
    SC ℓ (Subgroup.zpowers c) ⊥ (Subgroup.zpowers c : Set G) C 0 where
  ne := ⟨1, one_mem _⟩
  inv := fun e he b hb => mul_mem he hb
  pr := h.pr
  small := h.small
  le := bot_le
  nor := by
    intro e _ ρ hρ
    rw [Subgroup.mem_bot] at hρ ⊢
    rw [hρ]
    simp
  far := fun ρ hρ h1 => absurd (Subgroup.mem_bot.1 hρ) h1
  fin := by
    intro u n
    refine (((ℓ.fin n).image fun g => u * g).image
      fun g : G => (g : G ⧸ Subgroup.zpowers c)).subset ?_
    rintro _ ⟨g, b, rfl, hb, hD⟩
    refine ⟨g * b, ⟨u⁻¹ * (g * b), hD, by simp⟩, ?_⟩
    refine (QuotientGroup.eq.2 ?_).symm
    rw [inv_mul_cancel_left]
    exact hb

/-- A two-sided word `… y₀ c^(d₁) y₁ c^(d₂) …` with partial products `p` and long powers of `c`. -/
structure Word (ℓ : Len G) (c : G) (y : ℤ → G) (d : ℤ → ℤ) (p : ℤ → G) (Y C₀ Λ Λ' : ℕ) :
    Prop where
  /-- The powers of `c` satisfy the conditions `SC` with trivial rotations. -/
  sc : SC ℓ (Subgroup.zpowers c) ⊥ (Subgroup.zpowers c : Set G) C₀ 0
  /-- The recursion for the partial products. -/
  step : ∀ i, p (i + 1) = p i * y i * c ^ d (i + 1)
  /-- The letters are not powers of `c`. -/
  yE : ∀ i, y i ∉ Subgroup.zpowers c
  /-- The letters have length at most `Y`. -/
  yY : ∀ i, ℓ.D 1 (y i) ≤ Y
  /-- The powers of `c` in the word have length at least `Λ`. -/
  lo : ∀ i, Λ ≤ ℓ.D 1 (c ^ d i)
  /-- The powers of `c` in the word have length at most `Λ'`. -/
  hi : ∀ i, ℓ.D 1 (c ^ d i) ≤ Λ'
  /-- The powers of `c` are long compared with the letters. -/
  big : 100 * (Y + C₀ + 1) ≤ Λ

namespace Word

variable {ℓ : Len G} {c : G} {y : ℤ → G} {d : ℤ → ℤ} {p : ℤ → G} {Y C₀ Λ Λ' : ℕ}

/-- The coset of the powers of `c` which contains the `i`-th partial product. -/
abbrev κ (c : G) (p : ℤ → G) (i : ℤ) : G ⧸ Subgroup.zpowers c := (p i : G ⧸ Subgroup.zpowers c)

/-- The translate of the axis by a coset of the powers of `c`. -/
abbrev Z (c : G) (a : G ⧸ Subgroup.zpowers c) : Set G :=
  A (Subgroup.zpowers c) (Subgroup.zpowers c : Set G) a

/-- The recursion for the partial products, with shifted indices. -/
theorem step' (W : Word ℓ c y d p Y C₀ Λ Λ') (i : ℤ) : p i = p (i - 1) * y (i - 1) * c ^ d i := by
  have := W.step (i - 1)
  rwa [sub_add_cancel] at this

/-- The `i`-th partial product lies on the `i`-th translate of the axis. -/
theorem p_mem (W : Word ℓ c y d p Y C₀ Λ Λ') (i : ℤ) : p i ∈ Z c (κ c p i) := by
  rw [Z, W.sc.mem_A]
  change (p i)⁻¹ * p i ∈ Subgroup.zpowers c
  rw [inv_mul_cancel]
  exact one_mem _

/-- The `i`-th translate of the axis contains `p (i - 1) * y (i - 1)`. -/
theorem a_mem (W : Word ℓ c y d p Y C₀ Λ Λ') (i : ℤ) : p (i - 1) * y (i - 1) ∈ Z c (κ c p i) := by
  rw [Z, W.sc.mem_A]
  change (p i)⁻¹ * (p (i - 1) * y (i - 1)) ∈ Subgroup.zpowers c
  have : (p i)⁻¹ * (p (i - 1) * y (i - 1)) = c ^ (-d i) := by
    rw [W.step' i]
    group
  rw [this]
  exact Subgroup.zpow_mem_zpowers _ _

private theorem κ_ne (W : Word ℓ c y d p Y C₀ Λ Λ') (i : ℤ) : κ c p (i - 1) ≠ κ c p i := by
  intro e
  have h1 := QuotientGroup.eq.1 e
  rw [W.step' i] at h1
  have h2 : (p (i - 1))⁻¹ * (p (i - 1) * y (i - 1) * c ^ d i) = y (i - 1) * c ^ d i := by group
  rw [h2] at h1
  exact W.yE (i - 1) ((Subgroup.mul_mem_cancel_right _ (Subgroup.zpow_mem_zpowers _ _)).1 h1)

/-- The letter `y (i - 1)` moves the partial product `p (i - 1)` by at most `Y`. -/
theorem D_pa (W : Word ℓ c y d p Y C₀ Λ Λ') (i : ℤ) :
    ℓ.D (p (i - 1)) (p (i - 1) * y (i - 1)) ≤ Y := by
  have := ℓ.D_mul (p (i - 1)) 1 (y (i - 1))
  rw [mul_one] at this
  rw [this]
  exact W.yY _

/-- The distance from `p (i - 1) * y (i - 1)` to `p i` is the length of `c ^ d i`. -/
theorem D_ap (W : Word ℓ c y d p Y C₀ Λ Λ') (i : ℤ) :
    ℓ.D (p (i - 1) * y (i - 1)) (p i) = ℓ.D 1 (c ^ d i) := by
  have := ℓ.D_mul (p (i - 1) * y (i - 1)) 1 (c ^ d i)
  rwa [mul_one, ← W.step' i] at this

private theorem lip (W : Word ℓ c y d p Y C₀ Λ Λ') {a : G ⧸ Subgroup.zpowers c} {u v q q' : G}
    (hq : ℓ.Near (Z c a) u q) (hq' : ℓ.Near (Z c a) v q') : ℓ.D q q' ≤ ℓ.D u v + C₀ := by
  have := W.sc.pr_A a u v q q' hq hq'
  omega

/-- Projections of the corners before the `i`-th translate. -/
private theorem near_before (W : Word ℓ c y d p Y C₀ Λ Λ') : ∀ (n : ℕ) (i : ℤ) (q : G),
    ℓ.Near (Z c (κ c p i)) (p (i - 1 - n)) q → ℓ.D q (p (i - 1) * y (i - 1)) ≤ Y + 4 * C₀ := by
  have hbig := W.big
  intro n
  induction n with
  | zero =>
    intro i q hq
    have h1 := W.lip hq (Len.near_self (W.a_mem i))
    have h2 := W.D_pa i
    simp only [Nat.cast_zero, sub_zero] at h1
    omega
  | succ n ih =>
    intro i q hq
    have e : i - 1 - ((n + 1 : ℕ) : ℤ) = (i - 1) - 1 - n := by push_cast; ring
    rw [e] at hq
    obtain ⟨q', hq'⟩ := ℓ.exists_near (W.sc.ne_A (κ c p (i - 1))) (p (i - 1 - 1 - n))
    have h1 := ih (i - 1) q' hq'
    obtain ⟨u, hu⟩ := ℓ.exists_near (W.sc.ne_A (κ c p i)) q'
    obtain ⟨v, hv⟩ := ℓ.exists_near (W.sc.ne_A (κ c p (i - 1))) q
    have h2 := W.sc.behrstock hq hq' hu hv
    have hne := W.κ_ne i
    -- the projection of the previous translate
    obtain ⟨w, hw⟩ := ℓ.exists_near (W.sc.ne_A (κ c p i)) (p (i - 1))
    have h3 := W.sc.small_A hne.symm hq'.1 (W.p_mem (i - 1)) hu hw
    have h4 := W.lip hw (Len.near_self (W.a_mem i))
    have h5 := W.D_pa i
    -- the projection to the previous translate
    obtain ⟨w', hw'⟩ := ℓ.exists_near (W.sc.ne_A (κ c p (i - 1))) (p (i - 1) * y (i - 1))
    have h6 := W.sc.small_A hne hq.1 (W.a_mem i) hv hw'
    have h7 := W.lip (Len.near_self (W.p_mem (i - 1))) hw'
    have h8 := W.D_ap (i - 1)
    have h9 := W.lo (i - 1)
    have t1 := ℓ.D_tri q u (p (i - 1) * y (i - 1))
    have t2 := ℓ.D_tri u w (p (i - 1) * y (i - 1))
    have t3 := ℓ.D_tri (p (i - 1 - 1) * y (i - 1 - 1)) q' (p (i - 1))
    have t4 := ℓ.D_tri q' v (p (i - 1))
    have t5 := ℓ.D_tri v w' (p (i - 1))
    have c1 := ℓ.D_comm (p (i - 1 - 1) * y (i - 1 - 1)) q'
    have c2 := ℓ.D_comm w' (p (i - 1))
    omega

/-- Projections of the corners after the `i`-th translate. -/
private theorem near_after (W : Word ℓ c y d p Y C₀ Λ Λ') : ∀ (n : ℕ) (i : ℤ) (q : G),
    ℓ.Near (Z c (κ c p i)) (p (i + n)) q → ℓ.D q (p i) ≤ Y + 4 * C₀ := by
  have hbig := W.big
  intro n
  induction n with
  | zero =>
    intro i q hq
    have h1 := W.lip hq (Len.near_self (W.p_mem i))
    simp only [Nat.cast_zero, add_zero, ℓ.D_self] at h1
    omega
  | succ n ih =>
    intro i q hq
    have e : i + ((n + 1 : ℕ) : ℤ) = (i + 1) + n := by push_cast; ring
    rw [e] at hq
    obtain ⟨q', hq'⟩ := ℓ.exists_near (W.sc.ne_A (κ c p (i + 1))) (p (i + 1 + n))
    have h1 := ih (i + 1) q' hq'
    obtain ⟨u, hu⟩ := ℓ.exists_near (W.sc.ne_A (κ c p i)) q'
    obtain ⟨v, hv⟩ := ℓ.exists_near (W.sc.ne_A (κ c p (i + 1))) q
    have h2 := W.sc.behrstock hq hq' hu hv
    have hne := W.κ_ne (i + 1)
    have ha := W.a_mem (i + 1)
    have h5 := W.D_pa (i + 1)
    have h8 := W.D_ap (i + 1)
    have h9 := W.lo (i + 1)
    rw [add_sub_cancel_right] at hne ha h5 h8
    -- the projection of the next translate
    obtain ⟨w, hw⟩ := ℓ.exists_near (W.sc.ne_A (κ c p i)) (p i * y i)
    have h3 := W.sc.small_A hne hq'.1 ha hu hw
    have h4 := W.lip (Len.near_self (W.p_mem i)) hw
    -- the projection to the next translate
    obtain ⟨w', hw'⟩ := ℓ.exists_near (W.sc.ne_A (κ c p (i + 1))) (p i)
    have h6 := W.sc.small_A hne.symm hq.1 (W.p_mem i) hv hw'
    have h7 := W.lip hw' (Len.near_self ha)
    have t1 := ℓ.D_tri q u (p i)
    have t2 := ℓ.D_tri u w (p i)
    have t3 := ℓ.D_tri (p i * y i) v (p (i + 1))
    have t4 := ℓ.D_tri v q' (p (i + 1))
    have t5 := ℓ.D_tri v w' (p i * y i)
    have c1 := ℓ.D_comm (p i * y i) v
    have c2 := ℓ.D_comm w (p i)
    have c3 := ℓ.D_comm v q'
    omega

/-- Earlier partial products project near `p (i - 1) * y (i - 1)` on the `i`-th translate. -/
theorem before (W : Word ℓ c y d p Y C₀ Λ Λ') {m i : ℤ} (h : m < i) {q : G}
    (hq : ℓ.Near (Z c (κ c p i)) (p m) q) : ℓ.D q (p (i - 1) * y (i - 1)) ≤ Y + 4 * C₀ := by
  obtain ⟨n, hn⟩ := Int.le.dest (show m ≤ i - 1 by omega)
  refine W.near_before n i q ?_
  have : i - 1 - (n : ℤ) = m := by omega
  rwa [this]

/-- Partial products from the `i`-th one on project near `p i` on the `i`-th translate. -/
theorem after (W : Word ℓ c y d p Y C₀ Λ Λ') {m i : ℤ} (h : i ≤ m) {q : G}
    (hq : ℓ.Near (Z c (κ c p i)) (p m) q) : ℓ.D q (p i) ≤ Y + 4 * C₀ := by
  obtain ⟨n, rfl⟩ := Int.le.dest h
  exact W.near_after n i q hq

/-- The partial products do not backtrack by more than `2 * Y + 9 * C₀`. -/
theorem mid (W : Word ℓ c y d p Y C₀ Λ Λ') {i j m : ℤ} (hij : i ≤ j) (hjm : j ≤ m) :
    ℓ.D (p i) (p j) + ℓ.D (p j) (p m) ≤ ℓ.D (p i) (p m) + (2 * Y + 9 * C₀) := by
  have hbig := W.big
  rcases hij.eq_or_lt with rfl | hij
  · simp
  obtain ⟨q, hq⟩ := ℓ.exists_near (W.sc.ne_A (κ c p j)) (p i)
  obtain ⟨q', hq'⟩ := ℓ.exists_near (W.sc.ne_A (κ c p j)) (p m)
  have h1 := W.before hij hq
  have h2 := W.after hjm hq'
  have h3 := W.sc.pr_A _ _ _ _ _ hq hq'
  have h4 := W.D_ap j
  have h5 := W.lo j
  have t1 := ℓ.D_tri (p (j - 1) * y (j - 1)) q (p j)
  have t2 := ℓ.D_tri q q' (p j)
  have t3 := ℓ.D_tri (p i) q (p j)
  have t4 := ℓ.D_tri (p j) q' (p m)
  have c1 := ℓ.D_comm (p (j - 1) * y (j - 1)) q
  have c2 := ℓ.D_comm (p j) q'
  omega

/-- Consecutive partial products are at distance at most `Y + Λ'`. -/
theorem step_le (W : Word ℓ c y d p Y C₀ Λ Λ') (i : ℤ) : ℓ.D (p i) (p (i + 1)) ≤ Y + Λ' := by
  have h1 := W.D_pa (i + 1)
  have h2 := W.D_ap (i + 1)
  have h3 := W.hi (i + 1)
  rw [add_sub_cancel_right] at h1 h2
  have := ℓ.D_tri (p i) (p i * y i) (p (i + 1))
  omega

private theorem step_ge (W : Word ℓ c y d p Y C₀ Λ Λ') (i : ℤ) : Λ ≤ ℓ.D (p i) (p (i + 1)) + Y := by
  have h1 := W.D_pa (i + 1)
  have h2 := W.D_ap (i + 1)
  have h3 := W.lo (i + 1)
  rw [add_sub_cancel_right] at h1 h2
  have := ℓ.D_tri (p i * y i) (p i) (p (i + 1))
  have := ℓ.D_comm (p i * y i) (p i)
  omega

/-- Partial products `n` steps apart are at distance at most `n * (Y + Λ')`. -/
theorem dist_le (W : Word ℓ c y d p Y C₀ Λ Λ') (i : ℤ) (n : ℕ) :
    ℓ.D (p i) (p (i + n)) ≤ n * (Y + Λ') := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := W.step_le (i + n)
    have t := ℓ.D_tri (p i) (p (i + n)) (p (i + n + 1))
    have e : i + ((n + 1 : ℕ) : ℤ) = i + n + 1 := by push_cast; ring
    rw [e, Nat.succ_mul]
    omega

/-- Partial products `n` steps apart are at distance at least `n * (Λ - (3 * Y + 9 * C₀))`. -/
theorem dist_ge (W : Word ℓ c y d p Y C₀ Λ Λ') (i : ℤ) (n : ℕ) :
    n * (Λ - (3 * Y + 9 * C₀)) ≤ ℓ.D (p i) (p (i + n)) := by
  have hbig := W.big
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := W.step_ge (i + n)
    have h2 := W.mid (i := i) (j := i + n) (m := i + n + 1) (by omega) (by omega)
    have e : i + ((n + 1 : ℕ) : ℤ) = i + n + 1 := by push_cast; ring
    rw [e, Nat.succ_mul]
    omega

/-- Different partial products are at distance at least `Λ - (3 * Y + 9 * C₀)`. -/
theorem dist_ge' (W : Word ℓ c y d p Y C₀ Λ Λ') {i j : ℤ} (h : i < j) :
    Λ ≤ ℓ.D (p i) (p j) + (3 * Y + 9 * C₀) := by
  have h1 := W.step_ge i
  have h2 := W.mid (i := i) (j := i + 1) (m := j) (by omega) (by omega)
  omega

/-- The translates of the axis along the word are distinct. -/
theorem κ_inj (W : Word ℓ c y d p Y C₀ Λ Λ') {i j : ℤ} (h : i < j) : κ c p i ≠ κ c p j := by
  have hbig := W.big
  intro e
  have hne := W.κ_ne (i + 1)
  rw [add_sub_cancel_right] at hne
  obtain ⟨q, hq⟩ := ℓ.exists_near (W.sc.ne_A (κ c p (i + 1))) (p i)
  obtain ⟨q', hq'⟩ := ℓ.exists_near (W.sc.ne_A (κ c p (i + 1))) (p j)
  have h1 := W.before (by omega) hq
  have h2 := W.after (by omega) hq'
  have h3 := W.sc.small_A hne.symm (W.p_mem i) (by rw [e]; exact W.p_mem j) hq hq'
  have h4 := W.D_ap (i + 1)
  have h5 := W.lo (i + 1)
  rw [add_sub_cancel_right] at h1 h4
  have t1 := ℓ.D_tri (p i * y i) q (p (i + 1))
  have t2 := ℓ.D_tri q q' (p (i + 1))
  have c1 := ℓ.D_comm (p i * y i) q
  omega

/-- A translate on which the word has a large projection is one of those along the word. -/
theorem on_line (W : Word ℓ c y d p Y C₀ Λ Λ') {a : G ⧸ Subgroup.zpowers c} {i j : ℤ}
    (hij : i ≤ j) {q q' : G} (hq : ℓ.Near (Z c a) (p i) q) (hq' : ℓ.Near (Z c a) (p j) q')
    (hT : 20 * (Y + C₀ + 1) < ℓ.D q q') : ∃ k, i < k ∧ k ≤ j ∧ a = κ c p k := by
  have hbig := W.big
  by_contra hcon
  push Not at hcon
  obtain ⟨n, rfl⟩ := Int.le.dest hij
  choose ν hν using fun k : ℤ => ℓ.exists_near (W.sc.ne_A a) (p k)
  have hstep : ∀ k : ℕ, k < n → ℓ.D (ν (i + k)) (ν (i + k + 1)) ≤ Y + 2 * C₀ := by
    intro k hk
    have h1 := hcon (i + k + 1) (by omega) (by omega)
    have h2 := W.D_pa (i + k + 1)
    have ha := W.a_mem (i + k + 1)
    rw [add_sub_cancel_right] at h2 ha
    obtain ⟨w, hw⟩ := ℓ.exists_near (W.sc.ne_A a) (p (i + k) * y (i + k))
    have h3 := W.lip (hν (i + k)) hw
    have h4 := W.sc.small_A h1 ha (W.p_mem _) hw (hν (i + k + 1))
    have := ℓ.D_tri (ν (i + k)) w (ν (i + k + 1))
    omega
  have h0 := (W.sc.pr_A a).diam hq (hν i)
  have h1 := (W.sc.pr_A a).diam (hν (i + n)) hq'
  have t0 := ℓ.D_tri q (ν i) q'
  have t1 := ℓ.D_tri (ν i) (ν (i + n)) q'
  -- the first corner whose projection is far from the initial one
  classical
  have hex : ∃ k : ℕ, 2 * (Y + 2 * C₀) < ℓ.D (ν i) (ν (i + k)) := ⟨n, by omega⟩
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 2 * (Y + 2 * C₀) < ℓ.D (ν i) (ν (i + k)) ∧
      ∀ k' < k, ℓ.D (ν i) (ν (i + k')) ≤ 2 * (Y + 2 * C₀) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k' hk' => not_lt.1 (Nat.find_min hex hk')⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk1
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hkn : k + 1 ≤ n := by
    by_contra hc
    have := hk2 n (by omega)
    omega
  have h2 := hk2 k (by omega)
  have h3 := hstep k (by omega)
  have e : i + ((k + 1 : ℕ) : ℤ) = i + k + 1 := by push_cast; ring
  rw [e] at hk1
  have t2 := ℓ.D_tri (ν i) (ν (i + k)) (ν (i + k + 1))
  have hkn' : k + 1 < n := by
    by_contra hc
    obtain rfl : n = k + 1 := by omega
    rw [e] at h1 t1
    omega
  have h4 := hstep (k + 1) hkn'
  rw [e] at h4
  -- both `p (i+k+1)` and `p (i+k+2)` are close to the translate
  have close : ∀ m : ℤ, i ≤ m → m ≤ i + n → C₀ < ℓ.D (ν i) (ν m) → C₀ < ℓ.D (ν m) (ν (i + n)) →
      2 * ℓ.D (p m) (ν m) ≤ 2 * Y + 11 * C₀ := by
    intro m hm1 hm2 hm3 hm4
    have p1 := W.sc.pr_A a _ _ _ _ (hν i) (hν m)
    have p2 := W.sc.pr_A a _ _ _ _ (hν m) (hν (i + n))
    have p3 := W.mid hm1 hm2
    have s1 := ℓ.D_tri (p i) (ν i) (p (i + n))
    have s2 := ℓ.D_tri (ν i) (ν (i + n)) (p (i + n))
    have s3 := ℓ.D_tri (ν i) (ν m) (ν (i + n))
    have s4 := ℓ.D_comm (p m) (ν m)
    omega
  have t3 := ℓ.D_tri (ν i) (ν (i + k + 1)) (ν (i + n))
  have t4 := ℓ.D_tri (ν i) (ν (i + k + 1)) (ν (i + k + 1 + 1))
  have t5 := ℓ.D_tri (ν i) (ν (i + k + 1 + 1)) (ν (i + k + 1))
  have t6 := ℓ.D_tri (ν i) (ν (i + k + 1 + 1)) (ν (i + n))
  have c1 := ℓ.D_comm (ν (i + k + 1)) (ν (i + k + 1 + 1))
  have f1 := close (i + k + 1) (by omega) (by omega) (by omega) (by omega)
  have f2 := close (i + k + 1 + 1) (by omega) (by omega) (by omega) (by omega)
  have f3 := W.step_ge (i + k + 1)
  have t7 := ℓ.D_tri (p (i + k + 1)) (ν (i + k + 1)) (p (i + k + 1 + 1))
  have t8 := ℓ.D_tri (ν (i + k + 1)) (ν (i + k + 1 + 1)) (p (i + k + 1 + 1))
  have c2 := ℓ.D_comm (ν (i + k + 1 + 1)) (p (i + k + 1 + 1))
  omega

/-- Two translates along the word with points at distance at most `Y` are consecutive. -/
theorem adjacent (W : Word ℓ c y d p Y C₀ Λ Λ') {i j : ℤ} (hij : i < j) {u v : G}
    (hu : u ∈ Z c (κ c p i)) (hv : v ∈ Z c (κ c p j)) (huv : ℓ.D u v ≤ Y) : j = i + 1 := by
  have hbig := W.big
  by_contra hne
  obtain ⟨q, hq⟩ := ℓ.exists_near (W.sc.ne_A (κ c p (i + 1))) (p i)
  obtain ⟨q', hq'⟩ := ℓ.exists_near (W.sc.ne_A (κ c p (i + 1))) (p j)
  obtain ⟨w, hw⟩ := ℓ.exists_near (W.sc.ne_A (κ c p (i + 1))) u
  obtain ⟨w', hw'⟩ := ℓ.exists_near (W.sc.ne_A (κ c p (i + 1))) v
  have h1 := W.before (by omega) hq
  have h2 := W.after (by omega) hq'
  have h3 := W.sc.small_A (W.κ_inj (show i < i + 1 by omega)).symm (W.p_mem i) hu hq hw
  have h4 := W.sc.small_A (W.κ_inj (show i + 1 < j by omega)) hv (W.p_mem j) hw' hq'
  have h5 := W.lip hw hw'
  have h6 := W.D_ap (i + 1)
  have h7 := W.lo (i + 1)
  rw [add_sub_cancel_right] at h1 h6
  have t1 := ℓ.D_tri (p i * y i) q (p (i + 1))
  have t2 := ℓ.D_tri q w (p (i + 1))
  have t3 := ℓ.D_tri w w' (p (i + 1))
  have t4 := ℓ.D_tri w' q' (p (i + 1))
  have c1 := ℓ.D_comm (p i * y i) q
  omega

end Word

end PrimeOrderSubgroups
