/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PrimeOrderSubgroups.Words

/-!
# Overlaps of periodic words

Let the letters of a `Word` be equal to a fixed element `s` except at the multiples of `M`, and let
its exponents differ unless their indices are congruent modulo `M`. `Word.overlap` says that a
translate of the word by `g` follows the word only for a bounded length, unless `g` is a power of
the period `r`. A long overlap matches the translates of the axis along the two words (`capture`),
in order (`consec`), either in the same direction (`fwd`) or in the opposite one, which is
impossible in a group without elements of order two (`rev`). Two consecutive matches then determine
an exponent, hence `g`.

`wordN` and `wordZ` are the partial products of one-sided words and of periodic two-sided words.
-/

@[expose] public section

namespace PrimeOrderSubgroups

universe u

variable {G : Type u} [Group G]

open SC

namespace Word

variable {ℓ : Len G} {c : G} {y : ℤ → G} {d : ℤ → ℤ} {p : ℤ → G} {Y C₀ Λ Λ' : ℕ}

/-- When a translate of the word follows the word, the translates of the axis along the word are
translates of the axis along the translated word. -/
private theorem capture (W : Word ℓ c y d p Y C₀ Λ Λ') {g : G} {i₀ i₁ j₀ j₁ : ℤ}
    (h0 : ℓ.Near (Set.range p) (g * p j₀) (p i₀)) (h1 : ℓ.Near (Set.range p) (g * p j₁) (p i₁))
    {i : ℤ} (hi0 : i₀ + 2 ≤ i) (hi1 : i + 1 ≤ i₁) : ∃ j, κ c p i = g • κ c p j := by
  have hbig := W.big
  obtain ⟨n, hn⟩ := ℓ.exists_near (W.sc.ne_A (κ c p i)) (p i₀)
  obtain ⟨n', hn'⟩ := ℓ.exists_near (W.sc.ne_A (κ c p i)) (p i₁)
  obtain ⟨u, hu⟩ := ℓ.exists_near (W.sc.ne_A (κ c p i)) (g * p j₀)
  obtain ⟨u', hu'⟩ := ℓ.exists_near (W.sc.ne_A (κ c p i)) (g * p j₁)
  have b1 := W.before (by omega) hn
  have b2 := W.after (by omega) hn'
  have b3 := W.D_pa i
  have b4 := W.D_ap i
  have b5 := W.lo i
  have e1 : ℓ.D u n ≤ C₀ := by
    have p1 := W.sc.pr_A _ _ _ _ _ hu hn
    have p2 := h0.2 (p (i - 1)) ⟨_, rfl⟩
    have p3 := W.dist_ge' (show i₀ < i - 1 by omega)
    have t1 := ℓ.D_tri (g * p j₀) u (p (i - 1))
    have t2 := ℓ.D_tri u n (p (i - 1))
    have t3 := ℓ.D_tri n (p (i - 1) * y (i - 1)) (p (i - 1))
    have t4 := ℓ.D_tri (p i₀) n (p (i - 1))
    have c1 := ℓ.D_comm (p (i - 1) * y (i - 1)) (p (i - 1))
    have c2 := ℓ.D_comm n (p i₀)
    omega
  have e2 : ℓ.D u' n' ≤ C₀ := by
    have p1 := W.sc.pr_A _ _ _ _ _ hu' hn'
    have p2 := h1.2 (p i) ⟨_, rfl⟩
    have p3 := W.dist_ge' (show i < i₁ by omega)
    have t1 := ℓ.D_tri (g * p j₁) u' (p i)
    have t2 := ℓ.D_tri u' n' (p i)
    have t4 := ℓ.D_tri (p i) n' (p i₁)
    have c2 := ℓ.D_comm n' (p i)
    omega
  have t1 := ℓ.D_tri (p (i - 1) * y (i - 1)) n (p i)
  have t2 := ℓ.D_tri n u (p i)
  have t3 := ℓ.D_tri u u' (p i)
  have t4 := ℓ.D_tri u' n' (p i)
  have c1 := ℓ.D_comm (p (i - 1) * y (i - 1)) n
  have c2 := ℓ.D_comm n u
  have hv : ℓ.Near (Z c (g⁻¹ • κ c p i)) (p j₀) (g⁻¹ * u) := by
    have := (W.sc.near_smul g⁻¹ (κ c p i)).2 hu
    rwa [inv_mul_cancel_left] at this
  have hv' : ℓ.Near (Z c (g⁻¹ • κ c p i)) (p j₁) (g⁻¹ * u') := by
    have := (W.sc.near_smul g⁻¹ (κ c p i)).2 hu'
    rwa [inv_mul_cancel_left] at this
  have e3 := ℓ.D_mul g⁻¹ u u'
  rcases le_total j₀ j₁ with hj | hj
  · obtain ⟨k, -, -, hk⟩ := W.on_line hj hv hv' (by omega)
    exact ⟨k, by rw [← hk, smul_inv_smul]⟩
  · have c3 := ℓ.D_comm (g⁻¹ * u') (g⁻¹ * u)
    obtain ⟨k, -, -, hk⟩ := W.on_line hj hv' hv (by omega)
    exact ⟨k, by rw [← hk, smul_inv_smul]⟩

private theorem consec (W : Word ℓ c y d p Y C₀ Λ Λ') {g : G} {i j j' : ℤ}
    (h : κ c p i = g • κ c p j) (h' : κ c p (i + 1) = g • κ c p j') : j' = j + 1 ∨ j' = j - 1 := by
  have hu : g⁻¹ * p i ∈ Z c (κ c p j) := by
    rw [← W.sc.smul_A g, mul_inv_cancel_left, ← h]
    exact W.p_mem i
  have hv : g⁻¹ * (p i * y i) ∈ Z c (κ c p j') := by
    rw [← W.sc.smul_A g, mul_inv_cancel_left, ← h']
    have := W.a_mem (i + 1)
    rwa [add_sub_cancel_right] at this
  have hD : ℓ.D (g⁻¹ * p i) (g⁻¹ * (p i * y i)) ≤ Y := by
    have := W.D_pa (i + 1)
    rw [add_sub_cancel_right] at this
    rwa [ℓ.D_mul]
  rcases lt_trichotomy j j' with hj | hj | hj
  · exact Or.inl (W.adjacent hj hu hv hD)
  · subst hj
    exact absurd (h.trans h'.symm) (W.κ_inj (by omega))
  · right
    have := W.adjacent hj hv hu (by rwa [ℓ.D_comm])
    omega

private theorem mem_of_κ {g : G} {i j : ℤ} (h : κ c p i = g • κ c p j) :
    (p i)⁻¹ * (g * p j) ∈ Subgroup.zpowers c := by
  have e : g • κ c p j = ((g * p j : G) : G ⧸ Subgroup.zpowers c) := rfl
  rw [e] at h
  exact QuotientGroup.eq.1 h

private theorem fwd (W : Word ℓ c y d p Y C₀ Λ Λ') {s : G} (hs : s ∉ Subgroup.zpowers c)
    (mal : ∀ k : G, ∀ e ∈ Subgroup.zpowers c, e ≠ 1 → k * e * k⁻¹ ∈ Subgroup.zpowers c →
      k ∈ Subgroup.zpowers c) {g : G} {i j : ℤ} (h : κ c p i = g • κ c p j)
    (h' : κ c p (i + 1) = g • κ c p (j + 1)) (hi : y i = s) (hj : y j = s) : g * p j = p i := by
  have h1 := mem_of_κ h
  have h2 := mem_of_κ h'
  rw [W.step i, W.step j, hi, hj] at h2
  by_contra hne
  have h3 : s⁻¹ ∈ Subgroup.zpowers c := by
    refine mal s⁻¹ _ h1 (fun e => hne (inv_mul_eq_one.1 e).symm) ?_
    have e : s⁻¹ * ((p i)⁻¹ * (g * p j)) * s⁻¹⁻¹ = c ^ d (i + 1) *
        ((p i * s * c ^ d (i + 1))⁻¹ * (g * (p j * s * c ^ d (j + 1)))) * (c ^ d (j + 1))⁻¹ := by
      group
    rw [e]
    exact mul_mem (mul_mem (Subgroup.zpow_mem_zpowers _ _) h2)
      (inv_mem (Subgroup.zpow_mem_zpowers _ _))
  exact hs ((Subgroup.inv_mem_iff _).1 h3)

private theorem rev (W : Word ℓ c y d p Y C₀ Λ Λ') {s : G} (hs : s ∉ Subgroup.zpowers c)
    (mal : ∀ k : G, ∀ e ∈ Subgroup.zpowers c, e ≠ 1 → k * e * k⁻¹ ∈ Subgroup.zpowers c →
      k ∈ Subgroup.zpowers c) (hinv : ∀ t : G, t * t = 1 → t = 1) {g : G} {i j : ℤ}
    (h : κ c p i = g • κ c p j) (h' : κ c p (i + 1) = g • κ c p (j - 1)) (hi : y i = s)
    (hj : y (j - 1) = s) : False := by
  have h1 := mem_of_κ h
  have h2 := mem_of_κ h'
  rw [W.step i, hi] at h2
  rw [W.step' j, hj] at h1
  obtain ⟨f, hf⟩ : ∃ f, f = (p i)⁻¹ * (g * (p (j - 1) * s * c ^ d j)) * (c ^ d j)⁻¹ := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f', f' = c ^ d (i + 1) * ((p i * s * c ^ d (i + 1))⁻¹ * (g * p (j - 1))) :=
    ⟨_, rfl⟩
  have hfm : f ∈ Subgroup.zpowers c := by
    rw [hf]
    exact mul_mem h1 (inv_mem (Subgroup.zpow_mem_zpowers _ _))
  have hfm' : f' ∈ Subgroup.zpowers c := by
    rw [hf']
    exact mul_mem (Subgroup.zpow_mem_zpowers _ _) h2
  have key : s * f' * s = f := by
    rw [hf, hf']
    group
  have hsq : s * f' * (s * f') = f * f' := by
    rw [← key]
    group
  apply hs
  have hsf : s * f' ∈ Subgroup.zpowers c := by
    by_cases h3 : s * f' * (s * f') = 1
    · rw [hinv _ h3]
      exact one_mem _
    · refine mal (s * f') (s * f' * (s * f')) (by rw [hsq]; exact mul_mem hfm hfm') h3 ?_
      have e : s * f' * (s * f' * (s * f')) * (s * f')⁻¹ = f * f' := by
        rw [← hsq]
        group
      rw [e]
      exact mul_mem hfm hfm'
  exact (Subgroup.mul_mem_cancel_right _ hfm').1 hsf

/-- A translate of a periodic word by `g` follows it boundedly, unless `g` is a power of `r`. -/
theorem overlap (W : Word ℓ c y d p Y C₀ Λ Λ') (hc : ¬ IsOfFinOrder c) {s r : G} {M : ℕ}
    (hM : 20 ≤ M) (hs : s ∉ Subgroup.zpowers c)
    (mal : ∀ k : G, ∀ e ∈ Subgroup.zpowers c, e ≠ 1 → k * e * k⁻¹ ∈ Subgroup.zpowers c →
      k ∈ Subgroup.zpowers c) (hinv : ∀ t : G, t * t = 1 → t = 1)
    (hy : ∀ i : ℤ, ¬ (M : ℤ) ∣ i → y i = s) (hd : ∀ i j : ℤ, d i = d j → (M : ℤ) ∣ i - j)
    (hr : ∀ q i : ℤ, r ^ q * p i = p (i + M * q)) {g : G} (hg : g ∉ Subgroup.zpowers r)
    {i₀ i₁ j₀ j₁ : ℤ} (h0 : ℓ.Near (Set.range p) (g * p j₀) (p i₀))
    (h1 : ℓ.Near (Set.range p) (g * p j₁) (p i₁)) : ℓ.D (p i₀) (p i₁) ≤ 12 * (Y + Λ') := by
  -- the statement for increasing indices
  have main : ∀ i₀ i₁ j₀ j₁ : ℤ, i₀ ≤ i₁ → ℓ.Near (Set.range p) (g * p j₀) (p i₀) →
      ℓ.Near (Set.range p) (g * p j₁) (p i₁) → ℓ.D (p i₀) (p i₁) ≤ 12 * (Y + Λ') := by
    intro i₀ i₁ j₀ j₁ hi h0 h1
    by_contra hcon
    obtain ⟨n, rfl⟩ := Int.le.dest hi
    have hn : 12 < n := by
      by_contra hc
      have h2 := W.dist_le i₀ n
      have h3 : n * (Y + Λ') ≤ 12 * (Y + Λ') := Nat.mul_le_mul_right _ (not_lt.1 hc)
      omega
    have cap : ∀ i : ℤ, i₀ + 2 ≤ i → i ≤ i₀ + 10 → ∃ j, κ c p i = g • κ c p j := fun i h2 h3 =>
      W.capture h0 h1 h2 (by omega)
    choose! J hJ using cap
    have hJs : ∀ i : ℤ, i₀ + 2 ≤ i → i ≤ i₀ + 9 → J (i + 1) = J i + 1 ∨ J (i + 1) = J i - 1 :=
      fun i h2 h3 => W.consec (hJ i h2 (by omega)) (hJ (i + 1) (by omega) (by omega))
    have hJi : ∀ i : ℤ, i₀ + 2 ≤ i → i ≤ i₀ + 8 → J (i + 1 + 1) ≠ J i := by
      intro i h2 h3 e
      have h4 := hJ i h2 (by omega)
      have h5 := hJ (i + 1 + 1) (by omega) (by omega)
      rw [e, ← h4] at h5
      exact W.κ_inj (show i < i + 1 + 1 by omega) h5.symm
    -- a block of four consecutive regular letters
    have hMZ : (20 : ℤ) ≤ M := by exact_mod_cast hM
    have two : ∀ a b : ℤ, (M : ℤ) ∣ a → (M : ℤ) ∣ b → a < b → b < a + 20 → False := by
      intro a b ha hb hab hab'
      have := Int.le_of_dvd (by omega) (dvd_sub hb ha)
      omega
    obtain ⟨o, ho1, ho2, hreg⟩ : ∃ o : ℤ, i₀ + 2 ≤ o ∧ o ≤ i₀ + 6 ∧
        ∀ k : ℤ, 0 ≤ k → k ≤ 3 → ¬ (M : ℤ) ∣ o + k := by
      by_cases hc : ∀ k : ℤ, 0 ≤ k → k ≤ 3 → ¬ (M : ℤ) ∣ i₀ + 2 + k
      · exact ⟨i₀ + 2, le_rfl, by omega, hc⟩
      · push Not at hc
        obtain ⟨k, hk0, hk3, hk⟩ := hc
        refine ⟨i₀ + 6, by omega, le_rfl, fun k' hk0' hk3' hk' => ?_⟩
        exact two _ _ hk hk' (by omega) (by omega)
    have r0 := hreg 0 le_rfl (by omega)
    have r1 := hreg 1 (by omega) (by omega)
    have r2 := hreg 2 (by omega) (by omega)
    have r3 := hreg 3 (by omega) le_rfl
    rw [add_zero] at r0
    have a0 := hJ o (by omega) (by omega)
    have a1 := hJ (o + 1) (by omega) (by omega)
    have a2 := hJ (o + 1 + 1) (by omega) (by omega)
    have a3 := hJ (o + 1 + 1 + 1) (by omega) (by omega)
    have a4 := hJ (o + 1 + 1 + 1 + 1) (by omega) (by omega)
    have s0 := hJs o (by omega) (by omega)
    have s1 := hJs (o + 1) (by omega) (by omega)
    have s2 := hJs (o + 1 + 1) (by omega) (by omega)
    have s3 := hJs (o + 1 + 1 + 1) (by omega) (by omega)
    have i0 := hJi o (by omega) (by omega)
    have i1 := hJi (o + 1) (by omega) (by omega)
    have i2 := hJi (o + 1 + 1) (by omega) (by omega)
    have y0 := hy o r0
    have y1 := hy (o + 1) r1
    have y2 := hy (o + 1 + 1) (by rwa [add_assoc])
    have y3 := hy (o + 1 + 1 + 1) (by rwa [add_assoc, add_assoc])
    obtain ⟨a, ha⟩ : ∃ a, a = J o := ⟨_, rfl⟩
    rw [← ha] at a0 s0 i0
    -- two consecutive regular steps in the same direction
    have finish : ∀ i a : ℤ, κ c p i = g • κ c p a → κ c p (i + 1) = g • κ c p (a + 1) →
        κ c p (i + 1 + 1) = g • κ c p (a + 1 + 1) → y i = s → y (i + 1) = s → ¬ (M : ℤ) ∣ a →
        ¬ (M : ℤ) ∣ a + 1 → False := by
      intro i a k0 k1 k2 yi yi' ha ha'
      have f0 := W.fwd hs mal k0 k1 yi (hy a ha)
      have f1 := W.fwd hs mal k1 k2 yi' (hy (a + 1) ha')
      rw [W.step a, W.step i, hy a ha, yi, ← mul_assoc, ← mul_assoc, f0] at f1
      have f2 : d (a + 1) = d (i + 1) :=
        injective_zpow_iff_not_isOfFinOrder.2 hc (mul_left_cancel f1)
      obtain ⟨q, hq⟩ := hd _ _ f2
      have f3 := hr (-q) a
      have e : a + (M : ℤ) * -q = i := by
        have : (M : ℤ) * -q = -(M * q) := by ring
        omega
      rw [e, ← f0] at f3
      exact hg ⟨-q, mul_right_cancel f3⟩
    rcases s0 with s0 | s0
    · have s1' : J (o + 1 + 1) = a + 1 + 1 := by omega
      have s2' : J (o + 1 + 1 + 1) = a + 1 + 1 + 1 := by omega
      have s3' : J (o + 1 + 1 + 1 + 1) = a + 1 + 1 + 1 + 1 := by omega
      rw [s0] at a1
      rw [s1'] at a2
      rw [s2'] at a3
      rw [s3'] at a4
      by_cases ha0 : (M : ℤ) ∣ a ∨ (M : ℤ) ∣ a + 1
      · refine finish _ _ a2 a3 a4 y2 y3 (fun h => ?_) (fun h => ?_)
        · rcases ha0 with h' | h'
          · exact two _ _ h' h (by omega) (by omega)
          · exact two _ _ h' h (by omega) (by omega)
        · rcases ha0 with h' | h'
          · exact two _ _ h' h (by omega) (by omega)
          · exact two _ _ h' h (by omega) (by omega)
      · push Not at ha0
        exact finish _ _ a0 a1 a2 y0 y1 ha0.1 ha0.2
    · have s1' : J (o + 1 + 1) = a - 1 - 1 := by omega
      rw [s0] at a1
      rw [s1'] at a2
      by_cases ha0 : (M : ℤ) ∣ a - 1
      · refine W.rev hs mal hinv a1 a2 y1 (hy _ fun h => ?_)
        exact two _ _ h ha0 (by omega) (by omega)
      · exact W.rev hs mal hinv a0 a1 y0 (hy _ ha0)
  rcases le_total i₀ i₁ with hi | hi
  · exact main _ _ _ _ hi h0 h1
  · rw [ℓ.D_comm]
    exact main _ _ _ _ hi h1 h0

end Word

/-! ### The periodic word -/

/-- The partial products of a one-sided word, starting from `1`. -/
def wordN (c : G) (y : ℤ → G) (d : ℤ → ℤ) : ℕ → G
  | 0 => 1
  | n + 1 => wordN c y d n * y n * c ^ d (n + 1)

/-- The partial products of the two-sided word with period `M`. -/
def wordZ (c : G) (y : ℤ → G) (d : ℤ → ℤ) (M : ℕ) (i : ℤ) : G :=
  wordN c y d M ^ (i / M) * wordN c y d (i % M).toNat

/-- The partial products of a word with period `M` satisfy the recursion of a `Word`. -/
theorem wordZ_step {c : G} {y : ℤ → G} {d : ℤ → ℤ} {M : ℕ} (hM : 0 < M)
    (hy : ∀ i : ℤ, y (i % M) = y i) (hd : ∀ i : ℤ, d (i % M) = d i) (i : ℤ) :
    wordZ c y d M (i + 1) = wordZ c y d M i * y i * c ^ d (i + 1) := by
  have h0 : 0 ≤ i % M := Int.emod_nonneg _ (by omega)
  have h1 : i % M < M := Int.emod_lt_of_pos _ (by omega)
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le h0
  have hdiv := Int.mul_ediv_add_emod i M
  have hyi : y t = y i := by rw [← hy i, ht]
  have hstep : wordN c y d (t + 1) = wordN c y d t * y i * c ^ d (i + 1) := by
    have hdi : d ((t : ℤ) + 1) = d (i + 1) := by
      rw [← hd (i + 1), ← hd ((t : ℤ) + 1)]
      congr 1
      rw [← ht, Int.emod_add_emod]
    change wordN c y d t * y t * c ^ d (t + 1) = _
    rw [hyi, hdi]
  unfold wordZ
  by_cases hlt : t + 1 < M
  · have e1 : (i + 1) / (M : ℤ) = i / M := by
      rw [Int.ediv_eq_iff_of_pos (by omega)]
      constructor <;> nlinarith
    have e2 : (i + 1) % (M : ℤ) = (t + 1 : ℕ) := by
      have := Int.mul_ediv_add_emod (i + 1) M
      rw [e1] at this
      push_cast
      omega
    rw [e1, e2, ht, Int.toNat_natCast, Int.toNat_natCast, hstep]
    group
  · have hMt : M = t + 1 := by omega
    have e1 : (i + 1) / (M : ℤ) = i / M + 1 := by
      rw [Int.ediv_eq_iff_of_pos (by omega)]
      constructor <;> nlinarith
    have e2 : (i + 1) % (M : ℤ) = 0 := by
      have := Int.mul_ediv_add_emod (i + 1) M
      rw [e1, mul_add, mul_one] at this
      omega
    rw [e1, e2, ht, Int.toNat_natCast, zpow_add_one]
    have e3 : wordN c y d (0 : ℤ).toNat = 1 := rfl
    rw [e3, mul_one]
    have hM' : wordN c y d M = wordN c y d t * y i * c ^ d (i + 1) := by
      rw [hMt]
      exact hstep
    have e4 : wordN c y d M ^ (i / (M : ℤ)) * wordN c y d t * y i * c ^ d (i + 1) =
        wordN c y d M ^ (i / (M : ℤ)) * (wordN c y d t * y i * c ^ d (i + 1)) := by
      simp only [mul_assoc]
    rw [e4, ← hM']

/-- Powers of the product over one period shift the partial products by multiples of `M`. -/
theorem wordZ_period {c : G} {y : ℤ → G} {d : ℤ → ℤ} {M : ℕ} (hM : 0 < M) (q i : ℤ) :
    wordN c y d M ^ q * wordZ c y d M i = wordZ c y d M (i + M * q) := by
  unfold wordZ
  rw [Int.add_mul_ediv_left _ _ (by omega), Int.add_mul_emod_self_left, add_comm, zpow_add,
    mul_assoc]

end PrimeOrderSubgroups
