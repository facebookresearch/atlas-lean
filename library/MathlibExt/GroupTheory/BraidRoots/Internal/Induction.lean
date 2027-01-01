/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.StepTwo
public import MathlibExt.GroupTheory.BraidRoots.Internal.FixStructure
public import MathlibExt.GroupTheory.BraidRoots.Internal.Outer

/-!
# Roots of braids, given the case of periodic braids

The main result `roots_of_periodic` deduces conjugacy of braids with equal positive powers from the
coloured case in which the common power is an integer power of the full twist (`PeriodicCase`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroup hiding map_one map_mul map_inv
open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)

variable {n : ℕ}

/-- The full twist is central. -/
private theorem ftw_comm (b : BraidGroup n) : Commute b (ftw n) :=
  (CoxeterMatrix.ArtinGroup.Internal.centralTwist_commutes n b).symm

/-- For blocks of total size `n`, the full twist acts on block products as the full twist on the
blocks. -/
private theorem out_ftw {m : ℕ} {s : ℕ → ℕ} (hs : off s m = n) : Out n m s (ftw n) (ftw m) := by
  intro x
  rw [act_ftw, act_ftw, MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, cab_bd hs]

/-- A braid that commutes with every braid of the set preserves the common fixed subgroup. -/
private theorem fixd_of_comm {T : Set (BraidGroup n)} {b : BraidGroup n} (h : ∀ t ∈ T, Commute t b)
    {x : Fr n}
    (hx : x ∈ Fixd T) : act n b x ∈ Fixd T := by
  intro t ht
  rw [← act_mul, (h t ht).eq, act_mul, hx t ht]

private theorem two_le_blocks {m : ℕ} {s : ℕ → ℕ} (hs : off s m = n) (hm : 1 ≤ m)
    (h : ∃ x ∈ (cab n m s).range, Ess x) : 2 ≤ m := by
  by_contra hlt
  have hm1 : m = 1 := by omega
  subst hm1
  obtain ⟨x, hx, hx'⟩ := h
  apply hx'
  refine range_le_of_gen (K := Subgroup.zpowers (bd n)) ?_ hx
  intro i hi
  have e : gx 1 i = bd 1 := by
    rw [show i = 0 by omega]; simp [pp]
  rw [e, cab_bd hs]
  exact Subgroup.mem_zpowers _

/-- If two braids have equal `k`-th powers for `k > 0`, equal to an integer power of the full
twist, then for each colouring preserved by both there is a conjugating braid preserving it. -/
def PeriodicCase : Prop := ∀ (m k : ℕ) (x y : BraidGroup m) (z : ℤ), 0 < k → x ^ k = y ^ k →
  x ^ k = ftw m ^ z → ∀ c : Fin m → ℕ, (∀ i, c (fp m x i) = c i) → (∀ i, c (fp m y i) = c i) →
    ∃ g : BraidGroup m, (∀ i, c (fp m g i) = c i) ∧ g * x * g⁻¹ = y

/-- Assume `PeriodicCase` and uniqueness of roots of positive exponent up to conjugacy on fewer
strands. If `a ^ k = b ^ k` with `k > 0` and some positive power of this braid times an integer
power of the full twist fixes an essential element, then `a` and `b` are conjugate. -/
private theorem roots_case_one (HP : PeriodicCase) {k : ℕ} (hk : 0 < k)
    (IH : ∀ r < n, ∀ k, 0 < k → ∀ x y : BraidGroup r, x ^ k = y ^ k → IsConj x y)
    {a b : BraidGroup n}
    (h : a ^ k = b ^ k) {i : ℕ} {z : ℤ} (hi : 0 < i) (hF : ¬ Fx ((a ^ k) ^ i * ftw n ^ z)) :
    IsConj a b := by
  unfold Fx at hF
  push Not at hF
  obtain ⟨w, hw, hw'⟩ := hF
  set N := (a ^ k) ^ i * ftw n ^ z with hN
  obtain ⟨g, m, s, hm, h1, hs, hfix⟩ := exists_blocks n hw'.pos {N}
  have hK : 0 < k * i := Nat.mul_pos hk hi
  set N₁ := g * N * g⁻¹ with hN₁
  set a₁ := g * a * g⁻¹ with ha₁
  set b₁ := g * b * g⁻¹ with hb₁
  have hcj : cj g {N} = {N₁} := by
    ext t
    change g⁻¹ * t * g = N ↔ t = N₁
    rw [hN₁]
    constructor
    · intro e; rw [← e]; group
    · intro e; rw [e]; group
  rw [hcj] at hfix
  have hess : ∃ x ∈ (cab n m s).range, Ess x := by
    refine ⟨act n g w, ?_, act_ess.mpr hw'⟩
    rw [← hfix, ← hcj, mem_fixd_cj, act_inv_act]
    intro t ht
    rw [Set.mem_singleton_iff.mp ht]; exact hw
  have hm2 := two_le_blocks hs hm hess
  have hab₁ : a₁ ^ (k * i) = b₁ ^ (k * i) := by
    rw [ha₁, hb₁, conj_pow, conj_pow, pow_mul, pow_mul, h]
  have hNa : N₁ = a₁ ^ (k * i) * ftw n ^ z := by
    rw [hN₁, hN, ha₁, conj_pow, pow_mul]
    have : g * ((a ^ k) ^ i * ftw n ^ z) * g⁻¹ = g * (a ^ k) ^ i * (ftw n ^ z * g⁻¹) := by group
    rw [this, ← ((ftw_comm g⁻¹).zpow_right z).eq]
    group
  have haN : Commute a₁ N₁ := by
    rw [hNa]
    exact (Commute.self_pow _ _).mul_right ((ftw_comm a₁).zpow_right z)
  have hbN : Commute b₁ N₁ := by
    rw [hNa, hab₁]
    exact (Commute.self_pow _ _).mul_right ((ftw_comm b₁).zpow_right z)
  have hpres : ∀ d, Commute d N₁ → ∃ u, Out n m s d u := by
    intro d hd
    apply exists_out hs h1
    intro x
    rw [← hfix]
    refine fixd_of_comm ?_ ?_
    · intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hd.symm
    · rw [hfix]; exact ⟨x, rfl⟩
  obtain ⟨ua, hua⟩ := hpres a₁ haN
  obtain ⟨ub, hub⟩ := hpres b₁ hbN
  have hON : Out n m s N₁ 1 := by
    intro x
    rw [act_one]
    have : cab n m s x ∈ Fixd {N₁} := by rw [hfix]; exact ⟨x, rfl⟩
    exact this _ rfl
  have hper : ua ^ (k * i) = ftw m ^ (-z) := by
    have o := (hua.pow (k * i)).mul ((out_ftw hs).zpow z)
    rw [← hNa] at o
    have := o.unique hs h1 hON
    rw [zpow_neg, eq_inv_iff_mul_eq_one]; exact this
  have hpow : ua ^ (k * i) = ub ^ (k * i) :=
    (hua.pow (k * i)).unique hs h1 (hab₁ ▸ hub.pow (k * i))
  have hconj : IsConj a₁ b₁ := by
    refine colored_outer hs (k := k * i)
      (fun j hj => IH (s j) (block_lt hs h1 hm2 hj) _ hK) hua hub
      hON haN hbN hab₁ ?_ ?_
    · intro d hd
      have e : a₁ ^ (k * i) = N₁ * ftw n ^ (-z) := by rw [hNa, mul_assoc, ← zpow_add]; simp
      rw [e]
      exact hd.mul_right ((ftw_comm d).zpow_right _)
    · intro c hc₁ hc₂
      exact HP m (k * i) ua ub (-z) hK hpow hper c hc₁ hc₂
  exact ((isConj_iff.mpr ⟨g, rfl⟩).trans hconj).trans (isConj_iff.mpr ⟨g, rfl⟩).symm

/-- Assume uniqueness of roots of positive exponent up to conjugacy on fewer strands and
`a ^ k = b ^ k` with `k > 0`. If no positive power of this common power times an integer power of
the full twist fixes an essential element, but the actions agree on an essential element, then `a`
and `b` are conjugate. -/
private theorem roots_case_two {k : ℕ} (hk : 0 < k)
    (IH : ∀ r < n, ∀ k, 0 < k → ∀ x y : BraidGroup r, x ^ k = y ^ k → IsConj x y)
    {a b : BraidGroup n}
    (h : a ^ k = b ^ k) (hF : ∀ (i : ℕ) (z : ℤ), 0 < i → Fx ((a ^ k) ^ i * ftw n ^ z)) {x : Fr n}
    (hx : Ess x) (hab : act n a x = act n b x) : IsConj a b := by
  have hn : 1 ≤ n := hx.pos
  -- the conjugates of the difference by the powers of `b`
  let κ (j : ℕ) : BraidGroup n := (b ^ j)⁻¹ * (b⁻¹ * a) * b ^ j
  have hκ₀ : κ 0 = b⁻¹ * a := by simp [κ]
  have hκs : ∀ j, κ j * b = b * κ (j + 1) := by
    intro j
    simp only [κ]
    rw [pow_succ]; group
  have hcκ : ∀ j, Commute (a ^ k) (κ j) := by
    intro j
    have ca : Commute (a ^ k) a := (Commute.self_pow a k).symm
    have cb : Commute (a ^ k) b := by rw [h]; exact (Commute.self_pow b k).symm
    exact ((cb.pow_right j).inv_right.mul_right (cb.inv_right.mul_right ca)).mul_right
      (cb.pow_right j)
  have hper : ∀ j, κ (j + k) = κ j := by
    intro j
    have e : κ (j + k) = (b ^ k)⁻¹ * κ j * b ^ k := by
      simp only [κ]; rw [pow_add]; group
    rw [e, ← h, mul_assoc, ← (hcκ j).eq, inv_mul_cancel_left]
  have hess : ∀ j, ∃ y, y ∈ Fixd {κ j} ∧ Ess y := by
    intro j
    refine ⟨act n (b ^ j)⁻¹ x, ?_, act_ess.mpr hx⟩
    intro t ht
    rw [Set.mem_singleton_iff.mp ht]
    simp only [κ]
    rw [act_mul, act_mul, act_act_inv, act_mul, hab, act_inv_act]
  -- they have a common essential fixed element
  let T (q : ℕ) : Set (BraidGroup n) := {t | ∃ j < q, t = κ j}
  have hall : ∀ q, 0 < q → ∃ y, y ∈ Fixd (T q) ∧ Ess y := by
    intro q hq
    induction q with
    | zero => omega
    | succ q ih =>
      rcases Nat.eq_zero_or_pos q with rfl | hq'
      · obtain ⟨y, hy, hy'⟩ := hess 0
        refine ⟨y, ?_, hy'⟩
        rintro t ⟨j, hj, rfl⟩
        rw [show j = 0 by omega]; exact hy _ rfl
      · by_contra hno
        push Not at hno
        obtain ⟨y₁, hy₁, hy₁'⟩ := ih hq'
        obtain ⟨y₂, hy₂, hy₂'⟩ := hess q
        obtain ⟨S₁, hf₁, hS₁⟩ := fixd_fg hn (T q)
        obtain ⟨S₂, hf₂, hS₂⟩ := fixd_fg hn {κ q}
        have pres : ∀ U : Set (BraidGroup n), (∀ t ∈ U, Commute t (a ^ k)) →
            ∀ y, act n (a ^ k) y ∈ Fixd U ↔ y ∈ Fixd U := by
          intro U hU y
          constructor
          · intro hy
            have := fixd_of_comm (b := (a ^ k)⁻¹) (fun t ht => (hU t ht).inv_right) hy
            rwa [act_inv_act] at this
          · exact fixd_of_comm hU
        obtain ⟨i, z, hi, hi'⟩ := step_two hf₁ hf₂ hS₁ hS₂ (bd_mem _) (by
          intro y h₁ h₂
          have : y ∈ Fixd (T (q + 1)) := by
            rintro t ⟨j, hj, rfl⟩
            rcases Nat.lt_or_ge j q with h' | h'
            · exact h₁ _ ⟨j, h', rfl⟩
            · rw [show j = q by omega]; exact h₂ _ rfl
          exact not_not.mp (hno y this)) ⟨y₁, hy₁, hy₁'⟩ ⟨y₂, hy₂, hy₂'⟩
          (pres _ (by rintro t ⟨j, _, rfl⟩; exact (hcκ j).symm))
          (pres _ (by intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact (hcκ q).symm))
        exact hi' (hF i z hi)
  obtain ⟨y, hy, hy'⟩ := hall k hk
  have hTall : ∀ y, y ∈ Fixd (T k) → ∀ j, act n (κ j) y = y := by
    intro y hy j
    have : ∀ q j, j < k → κ (j + k * q) = κ j := by
      intro q j hj
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
    have e : κ j = κ (j % k) := by
      have := this (j / k) (j % k) (Nat.mod_lt _ hk)
      rwa [Nat.mod_add_div] at this
    rw [e]
    exact hy _ ⟨j % k, Nat.mod_lt _ hk, rfl⟩
  have hbT : ∀ y, y ∈ Fixd (T k) → act n b y ∈ Fixd (T k) := by
    rintro y hy t ⟨j, _, rfl⟩
    rw [← act_mul, hκs, act_mul, hTall y hy]
  have haT : ∀ y, y ∈ Fixd (T k) → act n a y = act n b y := by
    intro y hy
    have := hTall y hy 0
    rw [hκ₀, act_mul] at this
    rw [← this, act_act_inv, this]
  obtain ⟨g, m, s, hm, h1, hs, hfix⟩ := exists_blocks n hn (T k)
  have hm2 := two_le_blocks hs hm ⟨act n g y, by
    rw [← hfix, mem_fixd_cj, act_inv_act]; exact hy, act_ess.mpr hy'⟩
  have hin : ∀ x, act n g⁻¹ (cab n m s x) ∈ Fixd (T k) := by
    intro x
    rw [← mem_fixd_cj, hfix]; exact ⟨x, rfl⟩
  obtain ⟨u, hu⟩ := exists_out hs h1 (h := g * b * g⁻¹) (by
    intro x
    rw [← hfix, mem_fixd_cj, act_mul, act_mul, act_inv_act]
    exact hbT _ (hin x))
  have hu' : Out n m s (g * a * g⁻¹) u := by
    intro x
    rw [← hu x, act_mul, act_mul, act_mul, act_mul, haT _ (hin x)]
  have hpow : (g * a * g⁻¹) ^ k = (g * b * g⁻¹) ^ k := by rw [conj_pow, conj_pow, h]
  have hconj := same_outer hs (k := k)
    (fun j hj => IH (s j) (block_lt hs h1 hm2 hj) k hk) hu' hu hpow
  exact ((isConj_iff.mpr ⟨g, rfl⟩).trans hconj).trans (isConj_iff.mpr ⟨g, rfl⟩).symm

/-- Given `PeriodicCase`, braids with equal `k`-th powers for any `k > 0` are conjugate. -/
theorem roots_of_periodic (HP : PeriodicCase) (n : ℕ) : ∀ k, 0 < k → ∀ a b : BraidGroup n,
    a ^ k = b ^ k → IsConj a b := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro k hk a b h
  by_cases hn : n ≤ 1
  · -- there are no generators
    have triv : ∀ x : BraidGroup n, x = 1 := by
      intro x
      induction x using braid_induction with
      | h1 => rfl
      | hg k hk b ih => omega
      | hi k hk b ih => omega
    rw [triv a, triv b]
  by_cases hF : ∃ (i : ℕ) (z : ℤ), 0 < i ∧ ¬ Fx ((a ^ k) ^ i * ftw n ^ z)
  · obtain ⟨i, z, hi, hF⟩ := hF
    exact roots_case_one HP hk IH h hi hF
  · have hF' : ∀ (i : ℕ) (z : ℤ), 0 < i → Fx ((a ^ k) ^ i * ftw n ^ z) := by
      intro i z hi
      by_contra h'
      exact hF ⟨i, z, hi, h'⟩
    have he : Ess (el ((⟨0, by omega⟩ : Fin n), true) : Fr n) := gx_ess (by omega) (by omega) true
    rcases step_one hk h he with ⟨x, hx, hab⟩ | ⟨i, z, hi, h'⟩
    · exact roots_case_two hk IH h hF' hx hab
    · exact absurd (hF' i z hi) h'

end MathlibExt.GroupTheory.BraidRoots.Internal
