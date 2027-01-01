/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SmallCancellation.Internal.QuasiConvex

import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Positivity
import MathlibExt.GroupTheory.SmallCancellation.Internal.Orbits

/-!
# Displacements of isometries of hyperbolic spaces

This file relates the displacements of points under an isometry `g` and its powers. Main results:

* `GSpace.orbit_qc_log`: if `k ≤ ρ d(y, gᵏ y)` for all `k` and `y`, every point of a geodesic
  between `x` and `gᵏ x` is within `5 d(x, g x) + c` of some `gⁱ x` with `i ≤ k`, where `c` depends
  only on `δ` and `ρ`, and on `ρ` polylogarithmically;
* `PGSpace.quasi_center`: on a nonempty space with constant `δ`, if a positive power of `g` acts
  trivially, some point is moved by at most `4 δ + 2` by all powers of `g`;
* `GSpace.gen_rot`: let `δ ≥ 1` and `n > 0`, and let `M` act trivially. If any two points that an
  element `g ∉ M` with `gⁿ ∈ M` moves by at most `7 δ + 1` are within `B` of each other, then
  `d(x, y) ≤ B + d(x, g x) + d(y, g y)` for all points `x`, `y` and every such `g`;
* `GSpace.commutator_middle`: if `d(x, y) ≥ 20 s + 100 δ + 10`, where `s` is the sum of the
  displacements of `x` and `y` under `g` and `h`, then two points at distance at least
  `d(x, y) - 14 s - 80 δ - 8` are moved by at most `200 δ` by the commutator of `g` and `h` and by
  its conjugates by `g` and by `h`;
* `GSpace.near_axis`: if `k ≤ ρ d(y, gᵏ y)` for all `k` and `y`, every point `x` is within
  `2 d(x, g x) + Q + c` of every `Q`-quasi-convex set that contains a `⟨g⟩`-orbit, where `c` depends
  only on `δ` and `ρ`, and on `ρ` logarithmically.
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

namespace GSpace
variable {δ : ℕ} (S : GSpace Γ δ)

/-- **Midpoint lemma**: for `a = d(x, g x)` and `b = d(x, g² x)`, some vertex `y` at distance
`⌊a / 2⌋` from `x` is moved by `g` by at most `(b - a) + 1 + 4 δ`, where `b - a` is `0` if
`b < a`. -/
private theorem midpoint_disp (g : Γ) (x : S.V) :
    ∃ y, S.d x y = S.d x (S.act g x) / 2 ∧
      S.d y (S.act g y) ≤ (S.d x (S.act (g * g) x) - S.d x (S.act g x)) + 1 + 4 * δ := by
  obtain ⟨a, ha⟩ : ∃ a, S.d x (S.act g x) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, S.d x (S.act (g * g) x) = b := ⟨_, rfl⟩
  obtain ⟨y, hy1, hy2⟩ := S.d_geod x (S.act g x) (a / 2) (by omega)
  refine ⟨y, by omega, ?_⟩
  -- distances around `g x`
  have hgy : S.d (S.act g x) (S.act g y) = a / 2 := by rw [S.act_iso]; exact hy1
  have hgyg : S.d (S.act g y) (S.act g (S.act g x)) = a - a / 2 := by
    rw [S.act_iso]; rw [ha] at hy2; exact hy2
  have hg2 : S.act g (S.act g x) = S.act (g * g) x := (S.act_mul g g x).symm
  rw [hg2] at hgyg
  have hgg : S.d (S.act g x) (S.act (g * g) x) = a := by
    rw [← hg2, S.act_iso]; exact ha
  -- the tripod at `g x`
  obtain ⟨s, hs⟩ : ∃ s, s = min (a / 2) ((2 * a - b) / 2) := ⟨_, rfl⟩
  have hyx : S.d (S.act g x) y = a - a / 2 := by rw [S.d_comm]; rw [ha] at hy2; exact hy2
  obtain ⟨p, hp1, hp2⟩ := S.d_geod (S.act g x) y s (by omega)
  obtain ⟨q, hq1, hq2⟩ := S.d_geod (S.act g x) (S.act g y) s (by omega)
  have hpx : S.d (S.act g x) p + S.d p x = S.d (S.act g x) x := by
    apply S.between_trans (S.act g x) y x p
    · have := S.d_comm (S.act g x) x; have := S.d_comm y x; omega
    · omega
  have hqx : S.d (S.act g x) q + S.d q (S.act (g * g) x) = S.d (S.act g x) (S.act (g * g) x) := by
    apply S.between_trans (S.act g x) (S.act g y) (S.act (g * g) x) q
    · omega
    · omega
  have tri := S.tripod_thin (S.act g x) x (S.act (g * g) x) p q s hpx hqx hp1 hq1 (by
    have := S.d_comm (S.act g x) x
    have := S.d_tri x (S.act g x) (S.act (g * g) x)
    omega)
  have t1 := S.d_tri y p (S.act g y)
  have t2 := S.d_tri p q (S.act g y)
  have c1 := S.d_comm y p
  omega

/-- **Dichotomy**: either `d(x, g x) + 3 δ < d(x, g² x)`, or some vertex within `d(x, g x) / 2` of
`x` is moved by `g` by at most `7 δ + 1`. -/
theorem good_or_small (g : Γ) (x : S.V) :
    S.d x (S.act (g ^ 1) x) + 3 * δ < S.d x (S.act (g ^ 2) x) ∨
      ∃ y, S.d x y ≤ S.d x (S.act g x) / 2 ∧ S.d y (S.act g y) ≤ 7 * δ + 1 := by
  by_cases h : S.d x (S.act (g ^ 1) x) + 3 * δ < S.d x (S.act (g ^ 2) x)
  · exact Or.inl h
  · right
    obtain ⟨y, hy1, hy2⟩ := S.midpoint_disp g x
    rw [pow_one, pow_two] at h
    exact ⟨y, le_of_eq hy1, by omega⟩

private theorem disp_sq (G : Γ) (y : S.V) : S.d y (S.act (G * G) y) ≤ 2 * S.d y (S.act G y) := by
  have t := S.d_tri y (S.act G y) (S.act (G * G) y)
  have e : S.d (S.act G y) (S.act (G * G) y) = S.d y (S.act G y) := by
    rw [S.act_mul, S.act_iso]
  omega

private theorem disp_pow_add (g : Γ) (y : S.V) (a b : ℕ) :
    S.d y (S.act (g ^ (a + b)) y) ≤ S.d y (S.act (g ^ a) y) + S.d y (S.act (g ^ b) y) := by
  have t := S.d_tri y (S.act (g ^ a) y) (S.act (g ^ (a + b)) y)
  have e : S.d (S.act (g ^ a) y) (S.act (g ^ (a + b)) y) = S.d y (S.act (g ^ b) y) := by
    rw [pow_add, S.act_mul, S.act_iso]
  omega

/-- **Binary expansion**: if every `g ^ 2 ^ i` with `i < K` moves `y` by at most `c`, then every
`g ^ r` with `r < 2 ^ K` moves `y` by at most `K c`. -/
theorem disp_binary (g : Γ) (y : S.V) (c : ℕ) :
    ∀ K, (∀ i < K, S.d y (S.act (g ^ 2 ^ i) y) ≤ c) →
      ∀ r < 2 ^ K, S.d y (S.act (g ^ r) y) ≤ K * c := by
  intro K
  induction K with
  | zero =>
    intro _ r hr
    simp only [pow_zero, Nat.lt_one_iff] at hr
    subst hr
    simp [S.act_one, S.d_self]
  | succ K ih =>
    intro hb r hr
    have ih' := ih (fun i hi => hb i (by omega))
    by_cases hrK : r < 2 ^ K
    · have := ih' r hrK; rw [Nat.succ_mul]; omega
    · have hr' : r - 2 ^ K < 2 ^ K := by rw [pow_succ] at hr; omega
      have h1 := ih' (r - 2 ^ K) hr'
      have h2 := hb K (by omega)
      have h3 := S.disp_pow_add g y (2 ^ K) (r - 2 ^ K)
      rw [show 2 ^ K + (r - 2 ^ K) = r by omega] at h3
      rw [Nat.succ_mul]; omega

/-- **Doubling**: let `k ≤ ρ d(y, gᵏ y)` for all `k` and `y`, let `ρ (7 δ + 1) < 2 ^ i + m`, and let
`g ^ 2 ^ i'` move `y` by at most `(2 (i - i') + 1)(7 δ + 1)` for `i' ≤ i`. Then there are `j ≤ m`
and a vertex `y'` within `j (7 δ + 1)` of `y` such that the same bounds hold at `y'` with `i + j`
instead of `i`, and `G = g ^ 2 ^ (i + j + 1)` satisfies `d(y', G y') + 3 δ < d(y', G² y')` and
`d(y', G y') ≤ 2 (7 δ + 1)`. -/
private theorem doubling (g : Γ) (ρ : ℕ)
    (hgap : ∀ y : S.V, ∀ k : ℕ, k ≤ ρ * S.d y (S.act (g ^ k) y)) :
    ∀ m i y, ρ * (7 * δ + 1) < 2 ^ i + m →
      (∀ i' ≤ i, S.d y (S.act (g ^ 2 ^ i') y) ≤ (2 * (i - i') + 1) * (7 * δ + 1)) →
      ∃ j ≤ m, ∃ y', S.d y y' ≤ j * (7 * δ + 1) ∧
        (∀ i' ≤ i + j, S.d y' (S.act (g ^ 2 ^ i') y') ≤ (2 * (i + j - i') + 1) * (7 * δ + 1)) ∧
        S.d y' (S.act ((g ^ 2 ^ (i + j + 1)) ^ 1) y') + 3 * δ <
          S.d y' (S.act ((g ^ 2 ^ (i + j + 1)) ^ 2) y') ∧
        S.d y' (S.act (g ^ 2 ^ (i + j + 1)) y') ≤ 2 * (7 * δ + 1) := by
  intro m
  induction m with
  | zero =>
    intro i y hlt hy
    exfalso
    have h0 := hy i le_rfl
    rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.one_mul] at h0
    have := hgap y (2 ^ i)
    have : ρ * S.d y (S.act (g ^ 2 ^ i) y) ≤ ρ * (7 * δ + 1) := Nat.mul_le_mul_left _ h0
    omega
  | succ m ih =>
    intro i y hlt hy
    have hG : g ^ 2 ^ (i + 1) = g ^ 2 ^ i * g ^ 2 ^ i := by
      rw [pow_succ, pow_mul, sq]
    have h0 := hy i le_rfl
    rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.one_mul] at h0
    have hsq : S.d y (S.act (g ^ 2 ^ (i + 1)) y) ≤ 2 * (7 * δ + 1) := by
      rw [hG]; have := S.disp_sq (g ^ 2 ^ i) y; omega
    rcases S.good_or_small (g ^ 2 ^ (i + 1)) y with hgood | ⟨y₁, hy₁, hy₁'⟩
    · refine ⟨0, Nat.zero_le _, y, by simp [S.d_self], ?_, hgood, hsq⟩
      intro i' hi'; exact hy i' (by omega)
    · have h2 : 2 ^ i + 1 ≤ 2 ^ (i + 1) := by
        rw [pow_succ]; have := Nat.one_le_two_pow (n := i); omega
      have hyy : S.d y y₁ ≤ 7 * δ + 1 := by omega
      have hb₁ : ∀ i' ≤ i + 1, S.d y₁ (S.act (g ^ 2 ^ i') y₁) ≤
          (2 * (i + 1 - i') + 1) * (7 * δ + 1) := by
        intro i' hi'
        rcases Nat.lt_or_ge i' (i + 1) with hlt' | hge
        · have hb := hy i' (by omega)
          have t1 := S.d_tri y₁ y (S.act (g ^ 2 ^ i') y₁)
          have t2 := S.d_tri y (S.act (g ^ 2 ^ i') y) (S.act (g ^ 2 ^ i') y₁)
          have e := S.act_iso (g ^ 2 ^ i') y y₁
          have c := S.d_comm y₁ y
          have : (2 * (i + 1 - i') + 1) * (7 * δ + 1) =
              (2 * (i - i') + 1) * (7 * δ + 1) + 2 * (7 * δ + 1) := by
            rw [show i + 1 - i' = (i - i') + 1 by omega]; ring
          omega
        · have : i' = i + 1 := by omega
          subst this
          simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
          exact hy₁'
      obtain ⟨j, hj, y', h1, h2', h3, h4⟩ := ih (i + 1) y₁ (by omega) hb₁
      refine ⟨j + 1, by omega, y', ?_, ?_, ?_, ?_⟩
      · have t := S.d_tri y y₁ y'
        rw [Nat.succ_mul]; omega
      · intro i' hi'
        have := h2' i' (by omega)
        rwa [show i + 1 + j = i + (j + 1) by ring] at this
      · rwa [show i + 1 + j + 1 = i + (j + 1) + 1 by ring] at h3
      · rwa [show i + 1 + j + 1 = i + (j + 1) + 1 by ring] at h4

/-- **Quasi-convexity of orbits with a bound polylogarithmic in `ρ`**: if `k ≤ ρ d(y, gᵏ y)` for all
`k` and `y`, then for every vertex `x` there is `J` with `2 ^ J ≤ ρ (7 δ + 1) + 1` such that every
point of a geodesic between `x` and `gᵏ x` lies within
`5 d(x, g x) + 13 (J + 1)(2 J + 1)(7 δ + 1) + 50 δ + 6` of some `gⁱ x` with `i ≤ k`. -/
theorem orbit_qc_log (g : Γ) (ρ : ℕ) (hgap : ∀ y : S.V, ∀ k : ℕ, k ≤ ρ * S.d y (S.act (g ^ k) y))
    (x : S.V) :
    ∃ J : ℕ, 2 ^ J ≤ ρ * (7 * δ + 1) + 1 ∧ ∀ (k : ℕ) (q : S.V),
      S.d x q + S.d q (S.act (g ^ k) x) = S.d x (S.act (g ^ k) x) →
      ∃ i ≤ k, S.d q (S.act (g ^ i) x) ≤
        5 * S.d x (S.act g x) + 13 * ((J + 1) * ((2 * J + 1) * (7 * δ + 1))) + 50 * δ + 6 := by
  rcases S.good_or_small g x with hgood | ⟨y, hy1, hy2⟩
  · refine ⟨0, by simp, fun k q hq => ?_⟩
    obtain ⟨i, hi, hd⟩ := S.orbit_qc g x q hgood k hq
    refine ⟨i, hi, ?_⟩
    rw [pow_one] at hd
    omega
  · obtain ⟨j, -, y', hyy', hb, hgood', hsmall⟩ := S.doubling g ρ hgap (ρ * (7 * δ + 1) + 1) 0 y
      (by simp only [pow_zero]; omega) (by
        intro i' hi'
        have : i' = 0 := by omega
        subst this; simpa using hy2)
    simp only [Nat.zero_add] at hb hgood' hsmall
    have hJ : 2 ^ j ≤ ρ * (7 * δ + 1) := by
      have h1 := hb j le_rfl
      simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.one_mul] at h1
      have := hgap y' (2 ^ j)
      have : ρ * S.d y' (S.act (g ^ 2 ^ j) y') ≤ ρ * (7 * δ + 1) := Nat.mul_le_mul_left _ h1
      omega
    refine ⟨j, by omega, fun k q hq => ?_⟩
    obtain ⟨e, he⟩ : ∃ e, e = 2 ^ (j + 1) := ⟨_, rfl⟩
    rw [← he] at hgood' hsmall
    have hepos : 0 < e := he ▸ Nat.two_pow_pos _
    obtain ⟨K1, hK1⟩ : ∃ K1, K1 = (j + 1) * ((2 * j + 1) * (7 * δ + 1)) := ⟨_, rfl⟩
    have hK : ∀ r < e, S.d y' (S.act (g ^ r) y') ≤ K1 := by
      rw [hK1, he]
      apply S.disp_binary g y' _ (j + 1)
      intro i hi
      have h1 := hb i (by omega)
      have h2 : (2 * (j - i) + 1) * (7 * δ + 1) ≤ (2 * j + 1) * (7 * δ + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨u, r, hr, hk⟩ : ∃ u r, r < e ∧ k = e * u + r :=
      ⟨k / e, k % e, Nat.mod_lt _ hepos, (Nat.div_add_mod k e).symm⟩
    obtain ⟨E, hE⟩ : ∃ E, E = S.d x y' := ⟨_, rfl⟩
    have hEb : E ≤ S.d x (S.act g x) / 2 + j * (7 * δ + 1) := by
      have := S.d_tri x y y'; omega
    obtain ⟨B', hB'⟩ : ∃ B', B' = S.act (g ^ (e * u)) y' := ⟨_, rfl⟩
    have hB : S.d (S.act (g ^ k) x) B' ≤ E + K1 := by
      have t := S.d_tri (S.act (g ^ k) x) (S.act (g ^ k) y') B'
      have e1 : S.d (S.act (g ^ k) x) (S.act (g ^ k) y') = E := by rw [S.act_iso, hE]
      have e2 : S.d (S.act (g ^ k) y') B' = S.d (S.act (g ^ r) y') y' := by
        rw [hB', hk, pow_add, S.act_mul, S.act_iso]
      have h3 := hK r hr
      have c := S.d_comm (S.act (g ^ r) y') y'
      omega
    -- `q` is almost between `y'` and `B'`
    have hexc : S.d y' q + S.d q B' ≤ S.d y' B' + (2 * E + 2 * (E + K1)) := by
      have t1 := S.d_tri y' x q
      have t2 := S.d_tri q (S.act (g ^ k) x) B'
      have t3 := S.d_tri x y' (S.act (g ^ k) x)
      have t4 := S.d_tri y' B' (S.act (g ^ k) x)
      have c1 := S.d_comm y' x
      have c2 := S.d_comm B' (S.act (g ^ k) x)
      omega
    obtain ⟨q', hq'1, hq'2⟩ := S.d_geod y' B' (min (S.d y' q) (S.d y' B')) (min_le_right _ _)
    have hqq' := S.close_of_between y' B' q q' (2 * E + 2 * (E + K1)) 0 (2 * E + 2 * (E + K1))
      hexc (by omega) (by omega) (by omega)
    have hBu : B' = S.act ((g ^ e) ^ u) y' := by rw [hB', ← pow_mul]
    obtain ⟨j', hj', hd'⟩ := S.orbit_qc (g ^ e) y' q' hgood' u (by rw [← hBu]; omega)
    rw [pow_one] at hd'
    refine ⟨e * j', le_trans (Nat.mul_le_mul_left _ hj') (by omega), ?_⟩
    have t1 := S.d_tri q q' (S.act ((g ^ e) ^ j') y')
    have t2 := S.d_tri q (S.act ((g ^ e) ^ j') y') (S.act (g ^ (e * j')) x)
    have e3 : S.d (S.act ((g ^ e) ^ j') y') (S.act (g ^ (e * j')) x) = E := by
      rw [← pow_mul, S.act_iso, S.d_comm, hE]
    have hj1 : j * (7 * δ + 1) ≤ K1 := by
      rw [hK1]; exact Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    omega

/-- If `d(p, G p) + 3 δ < d(p, G² p)`, every power `Gᵏ` with `k ≥ 1` moves `p` at least as far as
`G`. -/
theorem good_mono (G : Γ) (p : S.V)
    (h3 : S.d p (S.act (G ^ 1) p) + 3 * δ < S.d p (S.act (G ^ 2) p)) :
    ∀ k, 1 ≤ k → S.d p (S.act (G ^ 1) p) ≤ S.d p (S.act (G ^ k) p) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have := S.orbit_fwd G p (by omega) k
    omega

/-- **Periodic elements have almost fixed points**: on a nonempty space, if `g ^ m` acts trivially
for some `m > 0`, some vertex is moved by `g` by at most `4 δ + 1`. -/
theorem periodic_almost_fixed (g : Γ) (m : ℕ) (hm : 0 < m) (hgm : ∀ v, S.act (g ^ m) v = v)
    (x : S.V) : ∃ v, S.d v (S.act g v) ≤ 4 * δ + 1 := by
  classical
  let f : S.V → ℕ := fun v => (Finset.range m).sup (fun i => S.d v (S.act (g ^ i) x))
  have hf : ∀ v i, i < m → S.d v (S.act (g ^ i) x) ≤ f v := fun v i hi =>
    Finset.le_sup (f := fun i => S.d v (S.act (g ^ i) x)) (Finset.mem_range.2 hi)
  have hf' : ∀ v k, (∀ i < m, S.d v (S.act (g ^ i) x) ≤ k) → f v ≤ k := fun v k h =>
    Finset.sup_le (fun i hi => h i (Finset.mem_range.1 hi))
  -- a vertex of minimal radius
  have hP : ∃ k, ∃ v, f v = k := ⟨_, x, rfl⟩
  obtain ⟨v₀, hv₀⟩ := Nat.find_spec hP
  have hmin : ∀ v, Nat.find hP ≤ f v := fun v => Nat.find_min' hP ⟨v, rfl⟩
  -- `g v₀` has radius at most that of `v₀`
  have hgv : f (S.act g v₀) ≤ f v₀ := by
    apply hf'
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have e : S.d (S.act g v₀) (S.act (g ^ 0) x) = S.d v₀ (S.act (g ^ (m - 1)) x) := by
        have h1 : S.act (g ^ 0) x = S.act g (S.act (g ^ (m - 1)) x) := by
          rw [← S.act_mul, ← pow_succ', show m - 1 + 1 = m by omega, hgm, pow_zero, S.act_one]
        rw [h1, S.act_iso]
      rw [e]; exact hf v₀ (m - 1) (by omega)
    · have e : S.d (S.act g v₀) (S.act (g ^ i) x) = S.d v₀ (S.act (g ^ (i - 1)) x) := by
        have h1 : S.act (g ^ i) x = S.act g (S.act (g ^ (i - 1)) x) := by
          rw [← S.act_mul, ← pow_succ', show i - 1 + 1 = i by omega]
        rw [h1, S.act_iso]
      rw [e]; exact hf v₀ (i - 1) (by omega)
  -- two centres are close
  refine ⟨v₀, ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = S.d v₀ (S.act g v₀) := ⟨_, rfl⟩
  obtain ⟨w, hw1, hw2⟩ := S.d_geod v₀ (S.act g v₀) (L / 2) (by omega)
  have hw : f w ≤ f v₀ - L / 2 + 2 * δ := by
    apply hf'
    intro i hi
    have f1 := S.hyp w (S.act (g ^ i) x) v₀ (S.act g v₀)
    have a1 := hf v₀ i hi
    have a2 := hf (S.act g v₀) i hi
    have c1 := S.d_comm w v₀
    have c2 := S.d_comm (S.act (g ^ i) x) (S.act g v₀)
    have c3 := S.d_comm (S.act (g ^ i) x) v₀
    simp only [max_def] at f1
    split_ifs at f1 <;> omega
  have := hmin w
  have a0 := hf v₀ 0 hm
  have a0' := hf (S.act g v₀) 0 hm
  have t0 := S.d_tri v₀ (S.act (g ^ 0) x) (S.act g v₀)
  have c0 := S.d_comm (S.act (g ^ 0) x) (S.act g v₀)
  omega

end GSpace

namespace PGSpace
variable {X : PGSpace Γ}

/-- **Quasi-centres**: on a nonempty space that satisfies the four-point condition with constant
`δ'`, if `g ^ m` acts trivially for some `m > 0`, some vertex is moved by at most `4 δ' + 2` by
every power of `g`. -/
theorem quasi_center (δ' : ℕ)
    (h4 : ∀ x y u v : X.V, X.d x y + X.d u v ≤ max (X.d x u + X.d y v) (X.d x v + X.d y u) + 2 * δ')
    (g : Γ) (m : ℕ) (hm : 0 < m) (hgm : ∀ x, X.act (g ^ m) x = x) (y : X.V) :
    ∃ x, ∀ i : ℕ, X.d x (X.act (g ^ i) x) ≤ 4 * δ' + 2 := by
  classical
  let f : X.V → ℕ := fun x => (Finset.range m).sup fun i => X.d x (X.act (g ^ i) y)
  have hf : ∀ x, ∀ i < m, X.d x (X.act (g ^ i) y) ≤ f x := fun x i hi =>
    Finset.le_sup (f := fun i => X.d x (X.act (g ^ i) y)) (Finset.mem_range.2 hi)
  have hf' : ∀ x b, (∀ i < m, X.d x (X.act (g ^ i) y) ≤ b) → f x ≤ b := fun x b h =>
    Finset.sup_le fun i hi => h i (Finset.mem_range.1 hi)
  have step : ∀ x, f (X.act g x) ≤ f x := by
    intro x
    apply hf'
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have e : X.act (g ^ 0) y = X.act g (X.act (g ^ (m - 1)) y) := by
        rw [← X.act_mul, ← pow_succ', show m - 1 + 1 = m by omega, hgm, pow_zero, X.act_one]
      rw [e, X.act_iso]
      exact hf x (m - 1) (by omega)
    · have e : X.act (g ^ i) y = X.act g (X.act (g ^ (i - 1)) y) := by
        rw [← X.act_mul, ← pow_succ', show i - 1 + 1 = i by omega]
      rw [e, X.act_iso]
      exact hf x (i - 1) (by omega)
  have steps : ∀ k x, f (X.act (g ^ k) x) ≤ f x := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, X.act_one]
    | succ k ih =>
      intro x
      rw [pow_succ', X.act_mul]
      exact le_trans (step _) (ih x)
  have finv : ∀ x, f (X.act g x) = f x := by
    intro x
    apply le_antisymm (step x)
    have := steps (m - 1) (X.act g x)
    rwa [← X.act_mul, ← pow_succ, show m - 1 + 1 = m by omega, hgm] at this
  have finvs : ∀ i x, f (X.act (g ^ i) x) = f x := by
    intro i
    induction i with
    | zero => intro x; rw [pow_zero, X.act_one]
    | succ i ih => intro x; rw [pow_succ', X.act_mul, finv, ih]
  have hex : ∃ r, ∃ x, f x = r := ⟨_, y, rfl⟩
  obtain ⟨x₀, hx₀⟩ := Nat.find_spec hex
  have hmin : ∀ x, Nat.find hex ≤ f x := fun x => Nat.find_min' hex ⟨x, rfl⟩
  have diam : ∀ x x', f x = Nat.find hex → f x' = Nat.find hex → X.d x x' ≤ 4 * δ' + 1 := by
    intro x x' hx hx'
    obtain ⟨w, hw1, hw2⟩ := X.d_geod x x' (X.d x x' / 2) (Nat.div_le_self _ _)
    have h0 : ∀ i < m, X.d w (X.act (g ^ i) y) + X.d x x' / 2 ≤ Nat.find hex + 2 * δ' := by
      intro i hi
      have q := h4 w (X.act (g ^ i) y) x x'
      have a1 : X.d x (X.act (g ^ i) y) ≤ Nat.find hex := hx ▸ hf x i hi
      have a2 : X.d x' (X.act (g ^ i) y) ≤ Nat.find hex := hx' ▸ hf x' i hi
      have c1 := X.d_comm w x
      have c2 := X.d_comm (X.act (g ^ i) y) x
      have c3 := X.d_comm (X.act (g ^ i) y) x'
      simp only [max_def] at q
      split_ifs at q <;> omega
    have hle : f w ≤ Nat.find hex + 2 * δ' - X.d x x' / 2 := by
      apply hf'
      intro i hi
      have := h0 i hi
      omega
    have := hmin w
    have := h0 0 hm
    omega
  refine ⟨x₀, fun i => ?_⟩
  have := diam x₀ (X.act (g ^ i) x₀) hx₀ (by rw [finvs]; exact hx₀)
  omega

end PGSpace

/-- `A m + B ≤ 2 ^ m` once `m ≥ 4 (A + B) + 8`. -/
private theorem lin_le_two_pow (A B m : ℕ) (hm : 4 * (A + B) + 8 ≤ m) : A * m + B ≤ 2 ^ m := by
  have hh : m ≤ 2 * (m / 2) + 1 := by omega
  have h1 : (m / 2) * (m / 2) ≤ 2 ^ m := by
    have a1 : m / 2 < 2 ^ (m / 2) := Nat.lt_two_pow_self
    have a2 : 2 ^ (m / 2) * 2 ^ (m / 2) ≤ 2 ^ m := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have a3 : (m / 2) * (m / 2) ≤ 2 ^ (m / 2) * 2 ^ (m / 2) := Nat.mul_le_mul a1.le a1.le
    omega
  have hm2 : 2 * (A + B) + 4 ≤ m / 2 := by omega
  have b1 : (m / 2) * (2 * (A + B) + 4) ≤ (m / 2) * (m / 2) := Nat.mul_le_mul_left _ hm2
  have e1 : (m / 2) * (2 * (A + B) + 4) = 2 * (A * (m / 2)) + 2 * (B * (m / 2)) + 4 * (m / 2) := by
    ring
  have e2 : A * m ≤ 2 * (A * (m / 2)) + A := by
    calc A * m ≤ A * (2 * (m / 2) + 1) := Nat.mul_le_mul_left A hh
      _ = 2 * (A * (m / 2)) + A := by ring
  have e3 : B ≤ B * (m / 2) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- **A Fekete-type lemma**: let `f : ℕ → ℕ` be subadditive with `f 0 = 0`. If
`k ≤ ρc (f k + A m + B)` whenever `f k ≤ 2 ^ m`, then `k ≤ ρc f k` for every `k`. -/
theorem fekete (f : ℕ → ℕ) (h0 : f 0 = 0) (hsub : ∀ a b, f (a + b) ≤ f a + f b) (ρc A B : ℕ)
    (hlow : ∀ k m, f k ≤ 2 ^ m → k ≤ ρc * (f k + A * m + B)) : ∀ k, k ≤ ρc * f k := by
  intro k
  have hmul : ∀ j, f (j * k) ≤ j * f k := by
    intro j
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      exact le_trans (hsub _ _) (by omega)
  by_contra hlt
  push Not at hlt
  obtain ⟨q, hq⟩ : ∃ q, q = 4 * (ρc * A + (ρc * (A * f k + B) + 1)) + 8 := ⟨_, rfl⟩
  have hlin := lin_le_two_pow (ρc * A) (ρc * (A * f k + B) + 1) q hq.ge
  have hfk : f k ≤ 2 ^ f k := Nat.lt_two_pow_self.le
  have hb : f (2 ^ q * k) ≤ 2 ^ (q + f k) := by
    rw [pow_add]
    exact le_trans (hmul _) (Nat.mul_le_mul_left (2 ^ q) hfk)
  have h1 := hlow (2 ^ q * k) (q + f k) hb
  have h2 := hmul (2 ^ q)
  have h3 : ρc * (f (2 ^ q * k) + A * (q + f k) + B) ≤
      ρc * (2 ^ q * f k + A * (q + f k) + B) := Nat.mul_le_mul_left _ (by omega)
  have h4 : 2 ^ q * (ρc * f k + 1) ≤ 2 ^ q * k := Nat.mul_le_mul_left _ hlt
  have e1 : ρc * (2 ^ q * f k + A * (q + f k) + B) =
      2 ^ q * (ρc * f k) + (ρc * A * q + ρc * (A * f k + B)) := by ring
  have e2 : 2 ^ q * (ρc * f k + 1) = 2 ^ q * (ρc * f k) + 2 ^ q := by ring
  omega

namespace GSpace
variable {δ : ℕ} (X : GSpace Γ δ)

/-- If `δ ≥ 1` and `d(x, h x) + 3 δ < d(x, h² x)`, then `m ≤ d(x, hᵐ x)` for every `m`. -/
theorem slope_one_of_good (hδ : 1 ≤ δ) (h : Γ) (x : X.V)
    (hgood : X.d x (X.act (h ^ 1) x) + 3 * δ < X.d x (X.act (h ^ 2) x)) :
    ∀ m : ℕ, m ≤ X.d x (X.act (h ^ m) x) := by
  rw [pow_one] at hgood
  obtain ⟨s, hs⟩ : ∃ s, s = X.d x (X.act h x) := ⟨_, rfl⟩
  rw [← hs] at hgood
  have step : ∀ i : ℕ, X.d (X.act (h ^ i) x) (X.act (h ^ (i + 1)) x) = s := by
    intro i
    rw [pow_succ, X.act_mul, X.act_iso]
    exact hs.symm
  have two : ∀ i : ℕ, X.d (X.act (h ^ i) x) (X.act (h ^ (i + 2)) x) =
      X.d x (X.act (h ^ 2) x) := by
    intro i
    rw [pow_add, X.act_mul, X.act_iso]
  have h2le : X.d x (X.act (h ^ 2) x) ≤ 2 * s := by
    have t := X.d_tri x (X.act h x) (X.act (h ^ 2) x)
    have e : X.d (X.act h x) (X.act (h ^ 2) x) = s := by
      rw [sq, X.act_mul, X.act_iso]; exact hs.symm
    omega
  have hsx : 3 * δ + 1 ≤ s := by omega
  intro m
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · omega
  have hl := X.chain_length (fun i => X.act (h ^ i) x) ((s - 2 * δ - 1) / 2) m
    (fun i h1 h2 => by
      have a1 := step (i - 1)
      have a2 := step i
      have a3 := two (i - 1)
      rw [show i - 1 + 1 = i by omega] at a1
      rw [show i - 1 + 2 = i + 1 by omega] at a3
      change X.d (X.act (h ^ (i - 1)) x) (X.act (h ^ i) x) +
          X.d (X.act (h ^ i) x) (X.act (h ^ (i + 1)) x) ≤
        X.d (X.act (h ^ (i - 1)) x) (X.act (h ^ (i + 1)) x) + 2 * ((s - 2 * δ - 1) / 2)
      omega)
    (fun i h1 h2 => by
      have a1 := step (i - 1)
      rw [show i - 1 + 1 = i by omega] at a1
      change 2 * ((s - 2 * δ - 1) / 2) + 2 * δ < X.d (X.act (h ^ (i - 1)) x) (X.act (h ^ i) x)
      omega) m le_rfl
  simp only [pow_zero, X.act_one] at hl
  have hsum : (Finset.range m).sum (fun i => X.d (X.act (h ^ i) x) (X.act (h ^ (i + 1)) x)) =
      m * s := by
    simp [step]
  rw [hsum] at hl
  have e1 : 2 * (m - 1) * ((s - 2 * δ - 1) / 2 + δ) ≤ (m - 1) * (s - 1) := by
    have : 2 * ((s - 2 * δ - 1) / 2 + δ) ≤ s - 1 := by omega
    calc 2 * (m - 1) * ((s - 2 * δ - 1) / 2 + δ) = (m - 1) * (2 * ((s - 2 * δ - 1) / 2 + δ)) := by
          ring
      _ ≤ (m - 1) * (s - 1) := Nat.mul_le_mul_left _ this
  have e2 : m * s = (m - 1) * (s - 1) + (m - 1) + s := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

/-- **Linear growth from far displacements**: if `δ ≥ 1` and `h` moves every vertex by more than
`7 δ + 1`, then `m ≤ d(x, hᵐ x)` for every `m` and every vertex `x`. -/
theorem slope_one_of_far (hδ : 1 ≤ δ) (h : Γ) (hfar : ∀ y, 7 * δ + 1 < X.d y (X.act h y))
    (x : X.V) : ∀ m : ℕ, m ≤ X.d x (X.act (h ^ m) x) := by
  rcases X.good_or_small h x with hg | ⟨y, -, hy⟩
  · exact X.slope_one_of_good hδ h x hg
  · exact absurd hy (by have := hfar y; omega)

/-- **Doubling**: on a nonempty space, either `d(x, G x) + 3 δ < d(x, G² x)` for some
`G = g ^ 2 ^ i` with `i ≤ K` and some vertex `x`, or some vertex is moved by every `g ^ 2 ^ i` with
`i ≤ K` by at most `(2 (K - i) + 1)(7 δ + 1)`. -/
theorem doubling_alt (g : Γ) (y : X.V) : ∀ K : ℕ,
    (∃ i ≤ K, ∃ x, X.d x (X.act ((g ^ 2 ^ i) ^ 1) x) + 3 * δ < X.d x (X.act ((g ^ 2 ^ i) ^ 2) x)) ∨
    ∃ x, ∀ i ≤ K, X.d x (X.act (g ^ 2 ^ i) x) ≤ (2 * (K - i) + 1) * (7 * δ + 1) := by
  intro K
  induction K with
  | zero =>
    rcases X.good_or_small (g ^ 2 ^ 0) y with hg | ⟨x, -, hx⟩
    · exact Or.inl ⟨0, le_rfl, y, hg⟩
    · right
      refine ⟨x, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      simpa using hx
  | succ K ih =>
    rcases ih with ⟨i, hi, x, hx⟩ | ⟨x, hx⟩
    · exact Or.inl ⟨i, by omega, x, hx⟩
    · rcases X.good_or_small (g ^ 2 ^ (K + 1)) x with hg | ⟨x', hxx', hx'⟩
      · exact Or.inl ⟨K + 1, le_rfl, x, hg⟩
      · right
        have hK := hx K le_rfl
        rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.one_mul] at hK
        have hsq : X.d x (X.act (g ^ 2 ^ (K + 1)) x) ≤ 2 * (7 * δ + 1) := by
          have e : g ^ 2 ^ (K + 1) = g ^ 2 ^ K * g ^ 2 ^ K := by rw [pow_succ, pow_mul, sq]
          rw [e, X.act_mul]
          have t := X.d_tri x (X.act (g ^ 2 ^ K) x) (X.act (g ^ 2 ^ K) (X.act (g ^ 2 ^ K) x))
          rw [X.act_iso] at t
          omega
        refine ⟨x', fun i hi => ?_⟩
        rcases Nat.eq_or_lt_of_le hi with h | h
        · subst h; rw [Nat.sub_self]; omega
        · have h1 := hx i (by omega)
          have t1 := X.d_tri x' x (X.act (g ^ 2 ^ i) x')
          have t2 := X.d_tri x (X.act (g ^ 2 ^ i) x) (X.act (g ^ 2 ^ i) x')
          rw [X.act_iso] at t2
          have c1 := X.d_comm x' x
          have e : (2 * (K + 1 - i) + 1) * (7 * δ + 1) =
              (2 * (K - i) + 1) * (7 * δ + 1) + 2 * (7 * δ + 1) := by
            rw [show K + 1 - i = (K - i) + 1 by omega]; ring
          omega

/-- On a nonempty space, some point has the least displacement under `h`, by
`exists_minimalFor_of_wellFoundedLT` and `MinimalFor.le` for the displacement. -/
theorem exists_min_disp (h : Γ) (y : X.V) :
    ∃ a, ∀ b, X.d a (X.act h a) ≤ X.d b (X.act h b) := by
  obtain ⟨a, ha⟩ := exists_minimalFor_of_wellFoundedLT (fun _ : X.V => True)
    (fun b => X.d b (X.act h b)) ⟨y, trivial⟩
  exact ⟨a, fun _ => ha.le trivial⟩

/-- **Linear growth at a point of least displacement**: if `a` has the least displacement `s` under
`h` and `s ≥ 6 δ + 3`, then `m (s - 6 δ - 2) ≤ d(a, hᵐ a)` for every `m`. -/
theorem min_disp_growth (h : Γ) (a : X.V) (hmin : ∀ b, X.d a (X.act h a) ≤ X.d b (X.act h b))
    (hs : 6 * δ + 3 ≤ X.d a (X.act h a)) :
    ∀ m : ℕ, m * (X.d a (X.act h a) - 6 * δ - 2) ≤ X.d a (X.act (h ^ m) a) := by
  -- the turn at `a` is small
  obtain ⟨y, -, hy⟩ := X.midpoint_disp h a
  have hmy := hmin y
  intro m
  refine (Nat.mul_le_mul_left m ?_).trans (X.orbit_lin h a ?_ m) <;> rw [pow_one, sq] <;> omega

end GSpace

namespace GSpace
variable {δ : ℕ}

/-- **Periodic elements at every displacement**: let `δ ≥ 1` and `n > 0`, let `M` act trivially, and
suppose that two points moved by at most `7 δ + 1` by an element outside `M` with `n`-th power in
`M` are always within `B` of each other. Then `d(x, y) ≤ B + d(x, g x) + d(y, g y)` for every such
element `g` and all points `x`, `y`. -/
theorem gen_rot (X : GSpace Γ δ) (hδ : 1 ≤ δ) {M : Subgroup Γ} (triv : ∀ g ∈ M, ∀ x, X.act g x = x)
    {n : ℕ} (hn : 0 < n) (B : ℕ)
    (small : ∀ (x y : X.V) (g : Γ), g ^ n ∈ M → g ∉ M → X.d x (X.act g x) ≤ 7 * δ + 1 →
      X.d y (X.act g y) ≤ 7 * δ + 1 → X.d x y ≤ B) (x y : X.V) (g : Γ) (hgn : g ^ n ∈ M)
    (hg : g ∉ M) : X.d x y ≤ B + (X.d x (X.act g x) + X.d y (X.act g y)) := by
  have near : ∀ w : X.V, ∃ w', X.d w w' ≤ X.d w (X.act g w) / 2 ∧
      X.d w' (X.act g w') ≤ 7 * δ + 1 := by
    intro w
    rcases X.good_or_small g w with h | h
    · exfalso
      have := X.slope_one_of_good hδ g w h n
      rw [triv _ hgn, X.d_self] at this
      omega
    · exact h
  obtain ⟨x', hx1, hx2⟩ := near x
  obtain ⟨y', hy1, hy2⟩ := near y
  have h := small x' y' g hgn hg hx2 hy2
  have t1 := X.d_tri x x' y
  have t2 := X.d_tri x' y' y
  have c := X.d_comm y' y
  omega

/-- Let `s` be the sum of the displacements of `x` and `y` under `g` and `h`, and let `p` be a point
between `x` and `y` at distance at least `3 s + 20 δ + 1` from both. Then `g h p` and `h g p` are
within `32 δ` of each other, and `h g p` has excess at most `12 δ` over the geodesics from `x` to
`y`. -/
private theorem commutator_pt (X : GSpace Γ δ) (x y p : X.V) (g h : Γ) (a b a' b' : ℕ)
    (ha : X.d x (X.act g x) = a) (hb : X.d y (X.act g y) = b)
    (ha' : X.d x (X.act h x) = a') (hb' : X.d y (X.act h y) = b')
    (hp : X.d x p + X.d p y = X.d x y) (h1 : 3 * (a + b + a' + b') + 20 * δ + 1 ≤ X.d x p)
    (h2 : 3 * (a + b + a' + b') + 20 * δ + 1 ≤ X.d p y) :
    X.d (X.act g (X.act h p)) (X.act h (X.act g p)) ≤ 32 * δ ∧
    X.d x (X.act h (X.act g p)) + X.d (X.act h (X.act g p)) y ≤ X.d x y + 12 * δ := by
  obtain ⟨m1, m2⟩ := X.pos_shift x p g
  obtain ⟨m3, m4⟩ := X.pos_shift_right p y g
  obtain ⟨m5, m6⟩ := X.pos_shift x p h
  obtain ⟨m7, m8⟩ := X.pos_shift_right p y h
  rw [ha] at m1 m2
  rw [hb] at m3 m4
  rw [ha'] at m5 m6
  rw [hb'] at m7 m8
  obtain ⟨g1, g2, g3⟩ := X.shift x y p g 0 (by omega) (by rw [ha]; omega)
    (by rw [hb]; omega) (by rw [ha, hb]; omega)
  obtain ⟨k1, k2, k3⟩ := X.shift x y p h 0 (by omega) (by rw [ha']; omega)
    (by rw [hb']; omega) (by rw [ha', hb']; omega)
  obtain ⟨u1, u2, u3⟩ := X.shift x y (X.act h p) g (6 * δ) (by omega)
    (by rw [ha]; clear m1 m2 m3 m4 g1 g2 g3 k1 k2 k3 m7 m8; omega)
    (by rw [hb]; clear m1 m2 m3 m4 g1 g2 g3 k1 k2 k3 m5 m6; omega)
    (by rw [ha, hb]; clear m1 m2 m3 m4 g1 g2 g3 k1 k2 k3 m5 m6 m7 m8; omega)
  obtain ⟨v1, v2, v3⟩ := X.shift x y (X.act g p) h (6 * δ) (by omega)
    (by rw [ha']; clear m5 m6 m7 m8 g1 g2 g3 k1 k2 k3 u1 u2 u3 m3 m4; omega)
    (by rw [hb']; clear m5 m6 m7 m8 g1 g2 g3 k1 k2 k3 u1 u2 u3 m1 m2; omega)
    (by rw [ha', hb']; clear m1 m2 m3 m4 g1 g2 g3 k1 k2 k3 m5 m6 m7 m8 u1 u2 u3; omega)
  clear m1 m2 m3 m4 m5 m6 m7 m8 h1 h2 ha hb ha' hb' hp g1 k1
  refine ⟨?_, by omega⟩
  have f := X.hyp x y (X.act g (X.act h p)) (X.act h (X.act g p))
  have s1 := X.d_comm (X.act h (X.act g p)) y
  have s2 := X.d_comm (X.act g (X.act h p)) y
  rcases le_max_iff.1 (le_refl (max (X.d x (X.act g (X.act h p)) + X.d y (X.act h (X.act g p)))
    (X.d x (X.act h (X.act g p)) + X.d y (X.act g (X.act h p))))) with hm | hm
  · have f' := le_trans f (Nat.add_le_add_right hm _)
    clear f hm
    omega
  · have f' := le_trans f (Nat.add_le_add_right hm _)
    clear f hm
    omega

/-- A point between `x` and `y` that is not nearer to `x` than `a`, nor nearer to `y` than `b`, has
excess at most `2 e + 8 δ` over the geodesics from `a` to `b`, if `a` and `b` have excess at most
`e` over the geodesics from `x` to `y`. -/
private theorem between_excess (X : GSpace Γ δ) (x y a b q : X.V) (e : ℕ)
    (hq : X.d x q + X.d q y = X.d x y) (ha : X.d x a + X.d a y ≤ X.d x y + e)
    (hb : X.d x b + X.d b y ≤ X.d x y + e) (h1 : X.d x a ≤ X.d x q) (h2 : X.d b y ≤ X.d q y) :
    X.d a q + X.d q b ≤ X.d a b + 2 * e + 8 * δ := by
  have g1 : X.d a q + X.d q y ≤ X.d a y + 4 * δ := by
    have f1 := X.hyp x y a q
    have c1 := X.d_comm q y
    have c2 := X.d_comm y a
    have t := X.d_tri q a y
    have c4 := X.d_comm q a
    simp only [max_def] at f1
    split_ifs at f1 <;> omega
  have g2 : X.d x q + X.d q b ≤ X.d x b + 4 * δ := by
    have f2 := X.hyp x y q b
    have c1 := X.d_comm q y
    have c3 := X.d_comm y b
    have t := X.d_tri x b q
    have c4 := X.d_comm b q
    simp only [max_def] at f2
    split_ifs at f2 <;> omega
  have t1 := X.d_tri x a b
  have t2 := X.d_tri x b y
  omega

/-- An element that moves `x` and `y` by at most `L` moves a point of excess at most `e` over the
geodesics from `x` to `y` by at most `3 L + 2 e + 2 δ`. -/
private theorem excess_disp (X : GSpace Γ δ) (x y p : X.V) (g : Γ) (e L : ℕ)
    (hp : X.d x p + X.d p y ≤ X.d x y + e) (h1 : X.d x (X.act g x) ≤ L)
    (h2 : X.d y (X.act g y) ≤ L) : X.d p (X.act g p) ≤ 3 * L + 2 * e + 2 * δ := by
  obtain ⟨m1, m2⟩ := X.pos_shift x p g
  obtain ⟨m3, m4⟩ := X.pos_shift_right p y g
  have := X.close_of_between x y p (X.act g p) e (2 * L + e) L (by omega) (by omega) (by omega)
    (by omega)
  omega

/-- If `d(x, y) ≥ 20 s + 100 δ + 10`, where `s` is the sum of the displacements of `x` and `y` under
`g` and `h`, then two points at distance at least `d(x, y) - 14 s - 80 δ - 8` are moved by at most
`200 δ` by the commutator `g h g⁻¹ h⁻¹` and by its conjugates by `g` and by `h`. -/
theorem commutator_middle (X : GSpace Γ δ) (x y : X.V) (g h : Γ) (a b a' b' : ℕ)
    (ha : X.d x (X.act g x) = a) (hb : X.d y (X.act g y) = b)
    (ha' : X.d x (X.act h x) = a') (hb' : X.d y (X.act h y) = b')
    (hD : 20 * (a + b + a' + b') + 100 * δ + 10 ≤ X.d x y) :
    ∃ q q', X.d x y ≤ X.d q q' + 14 * (a + b + a' + b') + 80 * δ + 8 ∧
      ∀ w, (w = g * h * g⁻¹ * h⁻¹ ∨ w = g * (g * h * g⁻¹ * h⁻¹) * g⁻¹ ∨
        w = h * (g * h * g⁻¹ * h⁻¹) * h⁻¹) →
        X.d q (X.act w q) ≤ 200 * δ ∧ X.d q' (X.act w q') ≤ 200 * δ := by
  obtain ⟨s, hs⟩ : ∃ s, s = a + b + a' + b' := ⟨_, rfl⟩
  rw [← hs] at hD ⊢
  obtain ⟨p, p1, p2⟩ := X.d_geod x y (4 * s + 30 * δ + 2) (by omega)
  obtain ⟨p', p1', p2'⟩ := X.d_geod x y (X.d x y - (4 * s + 30 * δ + 2)) (by omega)
  obtain ⟨q, q1, q2⟩ := X.d_geod x y (7 * s + 40 * δ + 4) (by omega)
  obtain ⟨q', q1', q2'⟩ := X.d_geod x y (X.d x y - (7 * s + 40 * δ + 4)) (by omega)
  refine ⟨q, q', ?_, ?_⟩
  · have t1 := X.d_tri x q y
    have t2 := X.d_tri q q' y
    omega
  obtain ⟨a1, a2⟩ := X.commutator_pt x y p g h a b a' b' ha hb ha' hb' (by omega) (by omega)
    (by omega)
  obtain ⟨b1, b2⟩ := X.commutator_pt x y p' g h a b a' b' ha hb ha' hb' (by omega) (by omega)
    (by omega)
  have posA : X.d x (X.act h (X.act g p)) ≤ 5 * s + 30 * δ + 2 ∧
      3 * s + 30 * δ + 2 ≤ X.d x (X.act h (X.act g p)) := by
    have m1 := X.pos_shift x p g
    have m2 := X.pos_shift x (X.act g p) h
    omega
  have posB : X.d (X.act h (X.act g p')) y ≤ 5 * s + 30 * δ + 2 ∧
      3 * s + 30 * δ + 2 ≤ X.d (X.act h (X.act g p')) y := by
    have m1 := X.pos_shift_right p' y g
    have m2 := X.pos_shift_right (X.act g p') y h
    omega
  set A := X.act h (X.act g p) with hA
  set B := X.act h (X.act g p') with hB
  set u := g * h * g⁻¹ * h⁻¹ with hu
  have uA : X.d A (X.act u A) ≤ 32 * δ := by
    have : X.act u A = X.act g (X.act h p) := by
      rw [hA, hu, ← X.act_mul, ← X.act_mul, ← X.act_mul]; congr 1; group
    rw [this, X.d_comm]; exact a1
  have uB : X.d B (X.act u B) ≤ 32 * δ := by
    have : X.act u B = X.act g (X.act h p') := by
      rw [hB, hu, ← X.act_mul, ← X.act_mul, ← X.act_mul]; congr 1; group
    rw [this, X.d_comm]; exact b1
  clear_value A B u
  clear a1 b1 p1 p2 p1' p2'
  -- a conjugate `c u c⁻¹` moves `c A` and `c B` little
  have conj : ∀ c, X.d x (X.act c x) + X.d y (X.act c y) ≤ s →
      X.d q (X.act (c * u * c⁻¹) q) ≤ 200 * δ ∧ X.d q' (X.act (c * u * c⁻¹) q') ≤ 200 * δ := by
    intro c hc
    have rA := X.d_tri x A y
    have rB := X.d_tri x B y
    obtain ⟨s1, -, -⟩ := X.shift x y A c (12 * δ) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨s2, -, -⟩ := X.shift x y B c (12 * δ) (by omega) (by omega) (by omega) (by omega)
    have m1 := X.pos_shift x A c
    have m2 := X.pos_shift_right B y c
    have cA : X.d (X.act c A) (X.act (c * u * c⁻¹) (X.act c A)) ≤ 32 * δ := by
      have : X.act (c * u * c⁻¹) (X.act c A) = X.act c (X.act u A) := by
        rw [← X.act_mul, ← X.act_mul]; congr 1; group
      rw [this, X.act_iso]; exact uA
    have cB : X.d (X.act c B) (X.act (c * u * c⁻¹) (X.act c B)) ≤ 32 * δ := by
      have : X.act (c * u * c⁻¹) (X.act c B) = X.act c (X.act u B) := by
        rw [← X.act_mul, ← X.act_mul]; congr 1; group
      rw [this, X.act_iso]; exact uB
    have e1 := X.between_excess x y (X.act c A) (X.act c B) q (18 * δ) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have e2 := X.between_excess x y (X.act c A) (X.act c B) q' (18 * δ) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have d1 := X.excess_disp _ _ q (c * u * c⁻¹) (44 * δ) (32 * δ) (by omega) cA cB
    have d2 := X.excess_disp _ _ q' (c * u * c⁻¹) (44 * δ) (32 * δ) (by omega) cA cB
    clear e1 e2 s1 s2 m1 m2 rA rB
    exact ⟨by omega, by omega⟩
  rintro w (rfl | rfl | rfl)
  · have := conj 1 (by simp only [X.act_one, X.d_self]; omega)
    simpa using this
  · exact conj g (by omega)
  · exact conj h (by omega)

end GSpace

/-- **Equal translation lengths**: let `f : ℕ → ℕ` be subadditive with `k ≤ ρ f k` for all `k`. If
`a b : ℕ` and `f (a * k)` and `f (b * k)` differ by at most a fixed constant for every `k`, then
`a = b`. -/
theorem trans_eq (f : ℕ → ℕ) (hsub : ∀ a b, f (a + b) ≤ f a + f b) (ρ : ℕ)
    (hlow : ∀ k, k ≤ ρ * f k) (a b G : ℕ) (h1 : ∀ k, f (b * k) ≤ f (a * k) + G)
    (h2 : ∀ k, f (a * k) ≤ f (b * k) + G) : a = b := by
  have hS : Subadditive (fun n => (f n : ℝ)) := by
    intro m k
    change (f (m + k) : ℝ) ≤ f m + f k
    exact_mod_cast hsub m k
  have hbdd : BddBelow (Set.range fun n => (f n : ℝ) / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hlim := hS.tendsto_lim hbdd
  set τ := hS.lim with hτ
  have hρ : 0 < ρ := by
    by_contra h0
    have h1' : ρ = 0 := by omega
    have h2' := hlow 1
    rw [h1', Nat.zero_mul] at h2'
    omega
  have hτpos : 0 < τ := by
    have : (1 : ℝ) / ρ ≤ τ := by
      apply ge_of_tendsto hlim
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      have h := hlow n
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
      rw [div_le_div_iff₀ hρ' hn', one_mul]
      have h' : (n : ℝ) ≤ ρ * f n := by exact_mod_cast h
      linarith
    have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
    have : 0 < (1 : ℝ) / ρ := by positivity
    linarith
  have key : ∀ c : ℕ, Filter.Tendsto (fun k : ℕ => (f (c * k) : ℝ) / k) Filter.atTop
      (nhds (c * τ)) := by
    intro c
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0
      have h3 : Filter.Tendsto (fun k : ℕ => (f 0 : ℝ) / k) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      simpa using h3
    · have h3 : Filter.Tendsto (fun k : ℕ => c * k) Filter.atTop Filter.atTop :=
        Filter.tendsto_id.const_mul_atTop' h0
      have h4 := (hlim.comp h3).const_mul (c : ℝ)
      refine h4.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with k hk
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      simp only [Function.comp, Nat.cast_mul]
      field_simp
  have le : ∀ c d : ℕ, (∀ k, f (c * k) ≤ f (d * k) + G) → c ≤ d := by
    intro c d h
    have h5 : Filter.Tendsto (fun k : ℕ => (f (d * k) : ℝ) / k + (G : ℝ) / k) Filter.atTop
        (nhds (d * τ + 0)) := (key d).add (tendsto_const_div_atTop_nhds_zero_nat _)
    have h6 : (c : ℝ) * τ ≤ d * τ + 0 := by
      refine le_of_tendsto_of_tendsto (key c) h5 ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hk'.le
      exact_mod_cast h k
    have h7 : (c : ℝ) ≤ d := by
      rw [add_zero] at h6
      exact le_of_mul_le_mul_right h6 hτpos
    exact_mod_cast h7
  exact le_antisymm (le a b h2) (le b a h1)

namespace GSpace
variable {δ : ℕ}

/-- **Distance to a quasi-convex set that contains an orbit**: if `k ≤ ρ d(y, gᵏ y)` for all `k` and
`y`, and `Y` is a `Q`-quasi-convex set that contains a `⟨g⟩`-orbit, then every vertex `x` is within
`2 d(x, g x) + J (7 δ + 1) + 40 δ + 4 + Q` of `Y`, for some `J` with `2 ^ J ≤ ρ (7 δ + 1) + 1`. -/
theorem near_axis (S : GSpace Γ δ) (g : Γ) (ρ : ℕ)
    (hgap : ∀ y : S.V, ∀ k : ℕ, k ≤ ρ * S.d y (S.act (g ^ k) y)) (x : S.V) (Y : Set S.V) (Q : ℕ)
    (hY : S.QConvex Y Q) (q₀ : S.V) (hq₀ : ∀ k : ℤ, S.act (g ^ k) q₀ ∈ Y) :
    ∃ J : ℕ, 2 ^ J ≤ ρ * (7 * δ + 1) + 1 ∧ ∃ y ∈ Y,
      S.d x y ≤ 2 * S.d x (S.act g x) + J * (7 * δ + 1) + 40 * δ + 4 + Q := by
  -- a nearby point where a power of `g` is good
  have step1 : ∃ J : ℕ, 2 ^ J ≤ ρ * (7 * δ + 1) + 1 ∧ ∃ (x' : S.V) (e : ℕ),
      S.d x' (S.act ((g ^ e) ^ 1) x') + 3 * δ < S.d x' (S.act ((g ^ e) ^ 2) x') ∧
      S.d x x' + 2 * S.d x' (S.act ((g ^ e) ^ 1) x') ≤
        2 * S.d x (S.act g x) + J * (7 * δ + 1) + 28 * δ + 4 := by
    rcases S.good_or_small g x with hgood | ⟨y, hy1, hy2⟩
    · refine ⟨0, by simp, x, 1, by simpa using hgood, ?_⟩
      rw [S.d_self]; simp only [pow_one]; omega
    · obtain ⟨j, -, y', hyy', hb, hgood', hsmall⟩ := S.doubling g ρ hgap (ρ * (7 * δ + 1) + 1) 0 y
        (by simp only [pow_zero]; omega) (by
          intro i' hi'
          have : i' = 0 := by omega
          subst this; simpa using hy2)
      simp only [Nat.zero_add] at hb hgood' hsmall
      have hJ : 2 ^ j ≤ ρ * (7 * δ + 1) := by
        have h1 := hb j le_rfl
        simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.one_mul] at h1
        have := hgap y' (2 ^ j)
        have : ρ * S.d y' (S.act (g ^ 2 ^ j) y') ≤ ρ * (7 * δ + 1) := Nat.mul_le_mul_left _ h1
        omega
      refine ⟨j, by omega, y', 2 ^ (j + 1), hgood', ?_⟩
      rw [pow_one]
      have t := S.d_tri x y y'
      omega
  obtain ⟨J, hJ, x', e, hgood, hx'⟩ := step1
  refine ⟨J, hJ, ?_⟩
  obtain ⟨G, hG⟩ : ∃ G, G = g ^ e := ⟨_, rfl⟩
  rw [← hG] at hgood hx'
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = S.d x' (S.act (G ^ 1) x') := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = S.d x' q₀ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = c + a₁ + 3 * δ + 1 := ⟨_, rfl⟩
  -- `x'` is almost between `G⁻ᵐ x'` and `Gᵐ x'`
  have hcen := S.orbit_center G x' hgood m (by omega)
  have hlin := S.orbit_lin G x' (by omega) m
  have ham : m ≤ S.d x' (S.act (G ^ m) x') := by
    refine le_trans ?_ hlin
    exact Nat.le_mul_of_pos_right _ (by omega)
  rw [← ha₁] at hgood hcen hx'
  obtain ⟨a, ha⟩ : ∃ a, a = S.d x' (S.act (G ^ m) x') := ⟨_, rfl⟩
  rw [← ha] at hcen ham
  have hG' : ∀ k : ℤ, S.act (G ^ k) q₀ ∈ Y := by
    intro k
    rw [hG, ← zpow_natCast, ← zpow_mul]; exact hq₀ _
  -- the four points
  have d1 : S.d (S.act (G ^ m)⁻¹ x') x' = a := by
    have := S.act_iso (G ^ m) (S.act (G ^ m)⁻¹ x') x'
    rw [S.act_cancel_inv] at this
    rw [← this, ha]
  have d2 : S.d (S.act (G ^ m)⁻¹ x') (S.act (G ^ m) x') = S.d x' (S.act (G ^ (2 * m)) x') := by
    have := S.act_iso (G ^ m) (S.act (G ^ m)⁻¹ x') (S.act (G ^ m) x')
    rw [S.act_cancel_inv, ← S.act_mul, ← pow_add, ← two_mul] at this
    rw [← this]
  have d3 : S.d (S.act (G ^ m)⁻¹ q₀) (S.act (G ^ m)⁻¹ x') = c := by
    rw [S.act_iso, S.d_comm, hc]
  have d4 : S.d (S.act (G ^ m) q₀) (S.act (G ^ m) x') = c := by
    rw [S.act_iso, S.d_comm, hc]
  have hu : S.act (G ^ m)⁻¹ q₀ ∈ Y := by
    have := hG' (-(m : ℤ)); rwa [zpow_neg, zpow_natCast] at this
  have hw : S.act (G ^ m) q₀ ∈ Y := by
    have := hG' (m : ℤ); rwa [zpow_natCast] at this
  obtain ⟨u, hu'⟩ : ∃ u, u = S.act (G ^ m)⁻¹ x' := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w, w = S.act (G ^ m) x' := ⟨_, rfl⟩
  obtain ⟨u', hu''⟩ : ∃ u', u' = S.act (G ^ m)⁻¹ q₀ := ⟨_, rfl⟩
  obtain ⟨w', hw''⟩ : ∃ w', w' = S.act (G ^ m) q₀ := ⟨_, rfl⟩
  rw [← hu'] at d1 d2 d3
  rw [← hw'] at d2 d4 ha
  rw [← hu''] at d3 hu
  rw [← hw''] at d4 hw
  have exc1 : S.d u' x' + a ≤ S.d u' w + (a₁ + 3 * δ) := by
    have f := S.hyp u' x' u w
    have c1 := S.d_comm x' u
    have t := S.d_tri u u' x'
    have c2 := S.d_comm u u'
    simp only [max_def] at f
    split_ifs at f <;> omega
  have exc2 : S.d u' x' + S.d x' w' ≤ S.d u' w' + (a₁ + 5 * δ) := by
    have f := S.hyp x' w' w u'
    have c1 := S.d_comm x' u'
    have c2 := S.d_comm w' u'
    have c3 := S.d_comm w u'
    have t := S.d_tri u' u x'
    have t2 := S.d_tri u u' x'
    have c4 := S.d_comm u u'
    have t3 := S.d_tri x' w' w
    simp only [max_def] at f
    split_ifs at f <;> omega
  obtain ⟨q, hq1, hq2⟩ := S.d_geod u' w' (min (S.d u' x') (S.d u' w')) (min_le_right _ _)
  have hxq := S.close_of_between u' w' x' q (a₁ + 5 * δ) 0 (a₁ + 5 * δ) exc2 (by omega)
    (by omega) (by omega)
  obtain ⟨y, hy, hqy⟩ := hY u' hu w' hw q (by omega)
  refine ⟨y, hy, ?_⟩
  have t1 := S.d_tri x x' y
  have t2 := S.d_tri x' q y
  omega

end GSpace

end MathlibExt.GroupTheory.SmallCancellation.Internal
