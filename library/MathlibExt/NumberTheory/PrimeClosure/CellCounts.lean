/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.GeometricCover
import MathlibExt.NumberTheory.PrimeClosure.BlockMass
import Mathlib.Tactic

/-!
# Sifted interval and mesh counts

There exists `C > 0` bounding the number of `Z`-rough integers in any one class modulo `q` in
`(s,s+H]` by `C H / (φ(q) log Z)` when `s ≥ 0`, `Z ≥ 2`, `1 ≤ q ≤ Z` and `H ≥ q² Z⁹`. Apply
the bound to intervals and to the cells of a mesh.
-/

open Real Finset
open scoped FourierTransform

namespace MathlibExt.NumberTheory.PrimeClosure

/-- Every finite set of positive `Z`-rough integers in a single residue class modulo `q` in
`(s,s+H]` has size at most `C H / (φ(q) log Z)` when `s ≥ 0`, `Z ≥ 2`, `1 ≤ q ≤ Z` and
`H ≥ q² Z⁹`. -/
@[expose] public def Counts (C : ℝ) : Prop :=
  ∀ {q : ℕ} [NeZero q] (r : ZMod q) {s H Z : ℝ}, 0 ≤ s → 2 ≤ Z → (q : ℝ) ≤ Z →
    (q : ℝ) ^ 2 * Z ^ 9 ≤ H →
    ∀ S : Finset ℕ, (∀ x ∈ S, x.IsRough ⌊Z⌋₊ ∧ s < x ∧ (x : ℝ) ≤ s + H ∧
      (x : ZMod q) = r) → (S.card : ℝ) ≤ C * H / (q.totient * log Z)

/-- There is an absolute positive constant for the sifted interval bound
`Counts`. -/
public theorem exists_counts : ∃ C, 0 < C ∧ Counts C := by
  obtain ⟨_, L, _, hl, h⟩ := sifted_progression
  obtain ⟨C, hc, hv⟩ := survival_primesLE
  refine ⟨2 * (1 + L) * C + 2, by positivity, ?_⟩
  intro q _ r s H Z hs hz hq hu S ht
  have hq₀ : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq₀
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq₀
  have hz₁ : 1 ≤ Z := by linarith
  have hz₀ : 0 < Z := by linarith
  have hlog := log_pos (show 1 < Z by linarith)
  have hh : 1 ≤ H := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hq₁) (one_le_pow₀ hz₁)) hu
  have hh₀ : 0 < H := by linarith
  rcases S.eq_empty_or_nonempty with h₀ | ⟨x, hx⟩
  · rw [h₀, card_empty, Nat.cast_zero]; positivity
  let A := ⌊s⌋₊ + 1
  let B := ⌊s + H⌋₊ + 1
  let T := sift (Ico A B) ⌊Z⌋₊.primesLE
  have hab : A ≤ B := Nat.succ_le_succ (Nat.floor_mono (by linarith))
  have hba : ((B - A : ℕ) : ℝ) ≤ 2 * H := by
    rw [Nat.cast_sub hab]
    unfold B A
    push_cast
    linarith [Nat.floor_le (show 0 ≤ s + H by linarith), Nat.lt_floor_add_one s]
  have hf {n : ℕ} (hn : n ∈ S) : n ∈ T ∧ (n : ZMod q) = r := by
    obtain ⟨hn, ha, hb, he⟩ := ht n hn
    have h₁ := (mem_rough (Y := Z)).mpr ⟨hn, Nat.le_floor hb⟩
    exact ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨(Nat.floor_lt hs).mpr ha,
      Nat.lt_succ_of_le (Nat.le_floor hb)⟩, (mem_filter.mp h₁).2⟩, he⟩
  have hr : IsUnit r := (hf hx).2 ▸
    sift_unit hq (ht x hx).1.pos (mem_filter.mp (hf hx).1).2
  let V := (∏ p ∈ ⌊Z⌋₊.primesLE, (1 - (p : ℝ)⁻¹)) / q.totient
  have h₁ : |(((T.filter (fun n : ℕ => (n : ZMod q) = r)).card : ℝ) -
      V * ((B - A : ℕ) : ℝ))| ≤ L * V * ((B - A : ℕ) : ℝ) + q * (Z ^ 4) ^ 2 * 2 := by
    simpa [V, T, Nat.card_Ico, -Complex.ofReal_prod, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Real.norm_eq_abs] using
      h A B (Nat.succ_pos _) hab r hr 0 Z hq 0
  have h₂ : (S.card : ℝ) ≤ (1 + L) * (V * ((B - A : ℕ) : ℝ)) + q * (Z ^ 4) ^ 2 * 2 := by
    refine (Nat.cast_le.mpr (card_le_card (t := T.filter fun n : ℕ => (n : ZMod q) = r)
      (fun _ hn => mem_filter.mpr (hf hn)))).trans ?_
    linarith [(le_abs_self _).trans h₁]
  have h₃ : V * ((B - A : ℕ) : ℝ) ≤ C / log Z / q.totient * (2 * H) :=
    mul_le_mul (div_le_div_of_nonneg_right (hv Z hz) hφ.le) hba (by positivity) (by positivity)
  have h₄ : q * (Z ^ 4) ^ 2 * 2 * (q.totient * log Z) ≤ 2 * H := by
    have ht : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hl : log Z ≤ Z := by linarith [log_le_sub_one_of_pos hz₀]
    calc
      _ ≤ q * (Z ^ 4) ^ 2 * 2 * (q * Z) := by gcongr
      _ = 2 * ((q : ℝ) ^ 2 * Z ^ 9) := by ring
      _ ≤ _ := by gcongr
  refine h₂.trans ((add_le_add (mul_le_mul_of_nonneg_left h₃ (by positivity))
    ((le_div_iff₀ (by positivity)).mpr h₄)).trans (le_of_eq ?_))
  ring

/-- Assume `Counts C`, `s ≥ 0`, `Z ≥ 2` and `H ≥ Z⁹`. A finite set of
`Z`-rough integers in `(s,s+H]` has cardinality at most `C H / log Z`,
by the bound at modulus one. -/
public theorem Counts.interval {C Z s H : ℝ} (hc : Counts C) (hs : 0 ≤ s)
    (hz : 2 ≤ Z) (hh : Z ^ 9 ≤ H) {S : Finset ℕ}
    (ht : ∀ x ∈ S, x.IsRough ⌊Z⌋₊ ∧ s < x ∧ (x : ℝ) ≤ s + H) :
    (S.card : ℝ) ≤ C * H / log Z := by
  simpa using hc (0 : ZMod 1) hs hz (by norm_num; linarith) (by simpa using hh :
    (↑(1 : ℕ) : ℝ) ^ 2 * Z ^ 9 ≤ H) S (fun x hx => ⟨(ht x hx).1, (ht x hx).2.1,
      (ht x hx).2.2, Subsingleton.elim ..⟩)

/-- Assume `Counts C`, `J > 0`, `2 ≤ Z ≤ Y`, `1 ≤ q ≤ Z` and `q² Z⁹ J ≤ P`. A side of nonunit
`Y`-rough numbers through `P` has cardinality at most `C P / log Z`. There is an assignment to
`J` equal cells placing each member within `P/J` of the left endpoint of its cell, with at
most `C (P/J) / (φ(q) log Z)` members of each residue class modulo `q` per cell. -/
public theorem Counts.cells {C Z Y P : ℝ} (hc : Counts C) {q J : ℕ}
    [NeZero q] (hj : 0 < J) (hz : 2 ≤ Z) (hq : (q : ℝ) ≤ Z) (hy : Z ≤ Y)
    (hh : (q : ℝ) ^ 2 * Z ^ 9 * J ≤ P) {S : Finset ℕ} (hs : Side Y P S) :
    (S.card : ℝ) ≤ C * P / log Z ∧
    ∃ u : ℕ → Fin J,
      (∀ x ∈ S, (x : ℝ) ≤ P ∧ |(x : ℝ) - P * (u x).val / J| ≤ P / J) ∧
      ∀ i r, (((S.filter fun x : ℕ => (u x, (x : ZMod q)) = (i, r)).card : ℕ) : ℝ) ≤
        C * (P / J) / (q.totient * log Z) := by
  have hj₁ : (1 : ℝ) ≤ J := by exact_mod_cast hj
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hz₀ : 0 < Z := by linarith
  have hp : Z ^ 9 ≤ P := le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀
    hq₁ (n := 2))) ((le_mul_of_one_le_right (by positivity) hj₁).trans hh)
  have hp₀ : 0 < P := (by positivity : 0 < Z ^ 9).trans_le hp
  constructor
  · apply hc.interval (s := 0) le_rfl hz hp
    intro x hx
    obtain ⟨h₁, _, h₂⟩ := hs x hx
    exact ⟨h₁.of_le (Nat.floor_mono hy), by exact_mod_cast h₁.pos, by simpa⟩
  let u (x : ℕ) : Fin J :=
    ⟨min (⌈(x : ℝ) * J / P⌉₊ - 1) (J - 1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
  have hu (x : ℕ) (hx : x ∈ S) : P * (u x).val / J < x ∧
      (x : ℝ) ≤ P * (u x).val / J + P / J := by
    have hx₀ := (hs x hx).1.pos
    have ht : ⌈(x : ℝ) * J / P⌉₊ ≤ J :=
      Nat.ceil_le.mpr ((div_le_iff₀ hp₀).mpr (by
        rw [mul_comm (J : ℝ)]
        exact mul_le_mul_of_nonneg_right (hs x hx).2.2 (by positivity)))
    have hh : 0 < (x : ℝ) * J / P := by positivity
    have he : (u x).val + 1 = ⌈(x : ℝ) * J / P⌉₊ := by
      have := Nat.one_le_ceil_iff.mpr hh
      unfold u
      dsimp
      omega
    have h₁ := (Nat.add_one_le_ceil_iff.mp he.le)
    have h₂ := Nat.le_of_ceil_le he.ge
    rw [lt_div_iff₀ hp₀, mul_comm _ P] at h₁
    rw [div_le_iff₀ hp₀, mul_comm _ P, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h₂
    exact ⟨(div_lt_iff₀ (by positivity)).mpr h₁, by
      rw [← add_div]; exact (le_div_iff₀ (by positivity)).mpr h₂⟩
  refine ⟨u, fun x hx => ⟨(hs x hx).2.2, ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂⟩ := hu x hx
    rw [abs_of_pos (sub_pos.mpr h₁)]
    linarith
  · intro i r
    refine hc r (s := P * i.val / J) (by positivity) hz hq
      ((le_div_iff₀ (by positivity)).mpr hh) _ ?_
    intro x hx
    obtain ⟨hxS, he⟩ := mem_filter.mp hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨(hs x hxS).1.of_le (Nat.floor_mono hy), (hu x hxS).1, (hu x hxS).2, rfl⟩

end MathlibExt.NumberTheory.PrimeClosure
