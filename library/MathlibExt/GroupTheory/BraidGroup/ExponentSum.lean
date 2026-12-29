/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.Forget
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Braids of exponent sum zero and their homomorphisms

On at least five strands, the braids of exponent sum zero are the commutator subgroup of the braid
group (see `commutator_eq_Ga`).

## Main definitions

* `Ga m`: the group of braids of exponent sum zero.
* `sq m g`: the full twist `g s_0² g⁻¹` of two strands.
* `sharp m x`: the product `x ^ KK m * zz m ^ (-2)`, which has exponent sum zero if `x` has exponent
  sum two.
* `inclTo hkm`: the homomorphism that adds `m - k` trivial strands on the right.
* `GHom m h`: the map `h` is multiplicative on `Ga m`.
* `GEnd m φ`: the map `φ` is an endomorphism of `Ga m` that keeps the permutations.

## Main statements

* `diff_pow`: powers of `a b⁻¹` for commuting `a` and `b`, in terms of `sharp`.
* `GEnd.mat_braided`: if the matrices of two braided differences of generators are the two
  elementary matrices, then the matrices of their images are different and satisfy the braid
  relation.
* `exists_disjoint`: on at least five strands, a full twist of two given strands that commutes with
  a given full twist of two other strands.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open FreeGroup (of)
open MatrixGroups
open scoped CongruenceSubgroup Pointwise

/-! ### Exponent sums -/

/- The braids of exponent sum zero. -/
def Ga (m : ℕ) : Subgroup (Br m) := (expo m).ker

theorem mem_Ga {m : ℕ} {g : Br m} : g ∈ Ga m ↔ expo m g = 1 := MonoidHom.mem_ker

instance instNormalGa (m : ℕ) : (Ga m).Normal := inferInstanceAs (expo m).ker.Normal

/- The exponent sum of the full twist. -/
def KK (m : ℕ) : ℕ := m * (m + 1)

theorem expo_tt {m : ℕ} : ∀ {k : ℕ}, k ≤ m → expo m (tt m k) = Multiplicative.ofAdd (k : ℤ)
  | 0, _ => by rw [tt, map_one]; rfl
  | k + 1, h => by
    rw [tt, map_mul, expo_s (by omega), expo_tt (by omega), ← ofAdd_add]
    congr 1
    push_cast; ring

theorem expo_sh {m : ℕ} (b : Br m) : expo (m + 1) (sh m b) = expo m b := by
  have : (expo (m + 1)).comp (sh m) = expo m := hom_ext fun k hk => by
    rw [MonoidHom.comp_apply, sh_s hk, expo_s (by omega), expo_s hk]
  exact DFunLike.congr_fun this b

theorem expo_zz (m : ℕ) : expo m (zz m) = Multiplicative.ofAdd (KK m : ℤ) := by
  induction m with
  | zero => simp [zz, tw, KK]
  | succ m ih =>
    rw [zz, map_mul] at ih
    rw [zz, map_mul, tw, map_mul, expo_tt le_rfl, expo_sh]
    calc _ = Multiplicative.ofAdd ((m + 1 : ℕ) : ℤ) * Multiplicative.ofAdd ((m + 1 : ℕ) : ℤ) *
        (expo m (tw m) * expo m (tw m)) := by
          rw [mul_mul_mul_comm]
      _ = _ := by
        rw [ih, ← ofAdd_add, ← ofAdd_add]
        congr 1
        simp only [KK]; push_cast; ring

theorem KK_pos {m : ℕ} (hm : 0 < m) : 0 < KK m := Nat.mul_pos hm (by omega)

theorem zz_zpow_inj {m : ℕ} (hm : 0 < m) {a b : ℤ} (h : zz m ^ a = zz m ^ b) : a = b := by
  have h1 := congrArg (expo m) h
  rw [map_zpow, map_zpow, expo_zz, ← ofAdd_zsmul, ← ofAdd_zsmul] at h1
  have h2 := Multiplicative.ofAdd.injective h1
  simp only [smul_eq_mul] at h2
  have h3 := KK_pos hm
  exact mul_right_cancel₀ (by positivity) h2

/- Normalise a braid to exponent sum zero, using a braid of exponent sum one. -/
theorem adjust_mem {m : ℕ} {τ : Br m} (hτ : expo m τ = Multiplicative.ofAdd 1) (g : Br m) :
    g * τ ^ (-(expo m g).toAdd) ∈ Ga m := by
  rw [mem_Ga, map_mul, map_zpow, hτ, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_neg, ofAdd_toAdd,
    mul_inv_cancel]

/-! ### Twists around two strands -/

/- The full twist of two strands, moved by `g`. -/
def sq (m : ℕ) (g : Br m) : Br m := g * (s m 0 * s m 0) * g⁻¹

theorem s_sq_mem (m k : ℕ) : s m k * s m k ∈ Pu m := by
  rw [mem_Pu]
  rcases lt_or_ge k m with h | h
  · rw [map_mul, nu_s h, Equiv.swap_mul_self]
  · rw [s_of_le h, one_mul, map_one]

theorem sq_mem (m : ℕ) (g : Br m) : sq m g ∈ Pu m := (instNormalPu m).conj_mem _ (s_sq_mem m 0) g

theorem sq_mul (m : ℕ) (g h : Br m) : sq m (g * h) = g * sq m h * g⁻¹ := by
  simp only [sq]; group

theorem sq_eq_of_commute {m : ℕ} {g h : Br m} (hc : Commute h (s m 0)) : sq m (g * h) = sq m g := by
  rw [sq_mul]
  congr 2
  rw [sq, (hc.mul_right hc).eq, mul_inv_cancel_right]

theorem expo_sq {m : ℕ} (hm : 0 < m) (g : Br m) : expo m (sq m g) = Multiplicative.ofAdd 2 := by
  rw [sq, map_mul, map_mul, map_mul, expo_s hm, map_inv, mul_comm (expo m g), mul_inv_cancel_right,
    ← ofAdd_add]
  rfl

/- The braid of exponent sum zero attached to a twist. -/
def sharp (m : ℕ) (x : Br m) : Br m := x ^ KK m * zz m ^ (-2 : ℤ)

theorem sharp_mem_Pu {m : ℕ} {x : Br m} (hx : x ∈ Pu m) : sharp m x ∈ Pu m :=
  mul_mem (pow_mem hx _) (zpow_mem (zz_mem m) _)

theorem sharp_mem_Ga {m : ℕ} {x : Br m} (hx : expo m x = Multiplicative.ofAdd 2) :
    sharp m x ∈ Ga m := by
  rw [mem_Ga, sharp, map_mul, map_pow, map_zpow, hx, expo_zz, ← ofAdd_nsmul, ← ofAdd_zsmul,
    ← ofAdd_add]
  simp only [nsmul_eq_mul, smul_eq_mul]
  rw [show ((KK m : ℕ) : ℤ) * 2 + -2 * (KK m : ℤ) = 0 by ring]
  rfl

theorem sharp_commute {m : ℕ} {x g : Br m} (h : Commute x g) : Commute (sharp m x) g :=
  (h.pow_left _).mul_left ((zz_comm g).zpow_left _)

theorem sharp_conj {m : ℕ} (g x : Br m) : sharp m (g * x * g⁻¹) = g * sharp m x * g⁻¹ := by
  rw [sharp, sharp, conj_pow]
  have := ((zz_comm g).zpow_left (-2 : ℤ)).eq
  calc g * x ^ KK m * g⁻¹ * zz m ^ (-2 : ℤ) = g * x ^ KK m * g⁻¹ * (zz m ^ (-2 : ℤ) * g) * g⁻¹ := by
        group
    _ = _ := by rw [this]; group

theorem expo_s_sq {m k : ℕ} (hk : k < m) : expo m (s m k * s m k) = Multiplicative.ofAdd 2 := by
  rw [map_mul, expo_s hk, ← ofAdd_add]; rfl

theorem s_mul_inv_mem {m i j : ℕ} (hi : i < m) (hj : j < m) : s m i * (s m j)⁻¹ ∈ Ga m := by
  rw [mem_Ga, map_mul, map_inv, expo_s hi, expo_s hj, mul_inv_cancel]

/- Powers of `a b⁻¹` for commuting braids `a` and `b`. -/
theorem diff_pow {m : ℕ} {a b : Br m} (h : Commute a b) :
    (a * b⁻¹) ^ (2 * KK m) = sharp m (a * a) * (sharp m (b * b))⁻¹ := by
  rw [(h.inv_right).mul_pow, pow_mul, pow_mul, sharp, sharp, pow_two, pow_two, mul_inv_rev,
    ← mul_assoc, mul_inv_cancel_right, ← mul_inv_rev, inv_pow]

/-! ### The braids on the first strands -/

/- The homomorphism that adds `m - k` trivial strands on the right. -/
def inclTo {k m : ℕ} (hkm : k ≤ m) : Br k →* Br m :=
  lift k (s m) (fun _ h => s_braid (by omega)) (fun _ _ h _ => s_comm h)

theorem inclTo_s {k m i : ℕ} (hkm : k ≤ m) (hi : i < k) : inclTo hkm (s k i) = s m i := lift_s hi

theorem nu_inclTo {k m : ℕ} (hkm : k ≤ m) (b : Br k) : nu m (inclTo hkm b) = nu k b := by
  have : (nu m).comp (inclTo hkm) = nu k := hom_ext fun i hi => by
    rw [MonoidHom.comp_apply, inclTo_s hkm hi, nu_s (by omega), nu_s hi]
  exact DFunLike.congr_fun this b

theorem expo_inclTo {k m : ℕ} (hkm : k ≤ m) (b : Br k) : expo m (inclTo hkm b) = expo k b := by
  have : (expo m).comp (inclTo hkm) = expo k := hom_ext fun i hi => by
    rw [MonoidHom.comp_apply, inclTo_s hkm hi, expo_s (by omega), expo_s hi]
  exact DFunLike.congr_fun this b

theorem inclTo_mem_Ga {k m : ℕ} (hkm : k ≤ m) {b : Br k} (hb : b ∈ Ga k) : inclTo hkm b ∈ Ga m := by
  rw [mem_Ga, expo_inclTo]; exact mem_Ga.1 hb

theorem inclTo_commute {k m : ℕ} (hkm : k ≤ m) {x : Br m} (h : ∀ i < k, Commute (s m i) x)
    (b : Br k) :
    Commute (inclTo hkm b) x := by
  induction b using induction_left with
  | one => rw [map_one]; exact Commute.one_left x
  | mul i hi g ih => rw [map_mul, inclTo_s hkm hi]; exact (h i hi).mul_left ih
  | inv i hi g ih => rw [map_mul, map_inv, inclTo_s hkm hi]; exact (h i hi).inv_left.mul_left ih

/- Three factors with a common denominator that commutes with the numerators. -/
theorem diff_triple {G : Type*} [Group G] {a b c : G} (ha : Commute a c) (hb : Commute b c) :
    a * c⁻¹ * (b * c⁻¹) * (a * c⁻¹) = a * b * a * (c⁻¹ * c⁻¹ * c⁻¹) := by
  have h1 : Commute c⁻¹ a := ha.symm.inv_left
  have h2 : Commute c⁻¹ b := hb.symm.inv_left
  calc a * c⁻¹ * (b * c⁻¹) * (a * c⁻¹) = a * (c⁻¹ * b) * c⁻¹ * (a * c⁻¹) := by
        simp only [mul_assoc]
    _ = a * b * ((c⁻¹ * c⁻¹) * a) * c⁻¹ := by rw [h2.eq]; simp only [mul_assoc]
    _ = _ := by rw [(h1.mul_left h1).eq]; simp only [mul_assoc]

/- The braid relation for two elements passes to their quotients by a commuting element. -/
theorem diff_braid {G : Type*} [Group G] {a b c : G} (h : a * b * a = b * a * b) (ha : Commute a c)
    (hb : Commute b c) :
    a * c⁻¹ * (b * c⁻¹) * (a * c⁻¹) = b * c⁻¹ * (a * c⁻¹) * (b * c⁻¹) := by
  rw [diff_triple ha hb, diff_triple hb ha, h]

/-! ### Homomorphisms defined on the braids of exponent sum zero -/

/- A map of braids that is multiplicative on the braids of exponent sum zero. (Its values
elsewhere are irrelevant.) -/
structure GHom (m : ℕ) {A : Type*} [Group A] (h : Br m → A) : Prop where
  mul : ∀ {g g'}, g ∈ Ga m → g' ∈ Ga m → h (g * g') = h g * h g'

namespace GHom

variable {m : ℕ} {A : Type*} [Group A] {h : Br m → A} (hh : GHom m h)

include hh

theorem one : h 1 = 1 := by
  have h1 := hh.mul (one_mem _) (one_mem _)
  rw [one_mul] at h1
  exact left_eq_mul.1 h1

theorem inv {g : Br m} (hg : g ∈ Ga m) : h g⁻¹ = (h g)⁻¹ := by
  have h1 := hh.mul (inv_mem hg) hg
  rw [inv_mul_cancel, hh.one] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

theorem conj {g x : Br m} (hg : g ∈ Ga m) (hx : x ∈ Ga m) :
    h (g * x * g⁻¹) = h g * h x * (h g)⁻¹ := by
  rw [hh.mul (mul_mem hg hx) (inv_mem hg), hh.mul hg hx, hh.inv hg]

theorem pow {g : Br m} (hg : g ∈ Ga m) (n : ℕ) : h (g ^ n) = h g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, hh.one]
  | succ n ih => rw [pow_succ, hh.mul (pow_mem hg n) hg, ih, pow_succ]

theorem commute {g x : Br m} (hg : g ∈ Ga m) (hx : x ∈ Ga m) (hc : Commute g x) :
    Commute (h g) (h x) := by
  rw [Commute, SemiconjBy, ← hh.mul hg hx, ← hh.mul hx hg, hc.eq]

end GHom

/-! ### Endomorphisms of the braids of exponent sum zero -/

/- A map of braids that is an endomorphism of the braids of exponent sum zero and keeps their
permutations. (Its values elsewhere are irrelevant.) -/
structure GEnd (m : ℕ) (φ : Br m → Br m) : Prop extends GHom m φ where
  nu : ∀ {g}, g ∈ Ga m → nu m (φ g) = BraidGroup.nu m g
  mem : ∀ {g}, g ∈ Ga m → φ g ∈ Ga m

namespace GEnd

variable {m : ℕ} {φ : Br m → Br m} (hφ : GEnd m φ)

include hφ

theorem mem_Pu {g : Br m} (hg : g ∈ Ga m) (hg' : g ∈ Pu m) : φ g ∈ Pu m := by
  rw [BraidGroup.mem_Pu, hφ.nu hg]; exact BraidGroup.mem_Pu.1 hg'

/- The matrices of the image agree with the matrices modulo two. -/
theorem mat_mod_two {g : Br m} (hg : g ∈ Ga m) (S : Finset ℕ) :
    ∃ e ∈ Γ(2), mat m (φ g) S = mat m g S * e := by
  have h1 : g⁻¹ * φ g ∈ Pu m := by
    rw [BraidGroup.mem_Pu, map_mul, map_inv, hφ.nu hg, inv_mul_cancel]
  refine ⟨_, mat_even h1 ((BraidGroup.nu m g)⁻¹ • S), ?_⟩
  rw [← mat_mul, mul_inv_cancel_left]

/- Transport of the matrices of pure braids by conjugation. -/
theorem mat_conj {g x : Br m} (hg : g ∈ Ga m) (hx : x ∈ Ga m) (hx' : x ∈ Pu m) (S : Finset ℕ) :
    mat m (φ (g * x * g⁻¹)) (BraidGroup.nu m g • S) =
      mat m (φ g) (BraidGroup.nu m g • S) * mat m (φ x) S *
        (mat m (φ g) (BraidGroup.nu m g • S))⁻¹ := by
  rw [hφ.mul (mul_mem hg hx) (inv_mem hg), hφ.mul hg hx, hφ.inv hg, BraidGroup.mat_conj]
  · rw [hφ.nu hg, inv_smul_smul]
  · rw [BraidGroup.mem_Pu.1 (hφ.mem_Pu hx hx'), one_smul]

/- If the matrices of two braided differences of generators at three positions are the two
elementary matrices, then the matrices of their images there are different and satisfy the braid
relation, and the first one has even trace. -/
theorem mat_braided {i j k : ℕ} (hi : i < m) (hj : j < m) (hk : k < m) {S : Finset ℕ}
    (hbr : s m i * s m j * s m i = s m j * s m i * s m j) (hik : Commute (s m i) (s m k))
    (hjk : Commute (s m j) (s m k)) (hSi : BraidGroup.nu m (s m i * (s m k)⁻¹) • S = S)
    (hSj : BraidGroup.nu m (s m j * (s m k)⁻¹) • S = S)
    (hU : mat m (s m i * (s m k)⁻¹) S = ModularGroup.T) (hV : mat m (s m j * (s m k)⁻¹) S = matV) :
    mat m (φ (s m i * (s m k)⁻¹)) S ≠ mat m (φ (s m j * (s m k)⁻¹)) S ∧
    mat m (φ (s m i * (s m k)⁻¹)) S * mat m (φ (s m j * (s m k)⁻¹)) S *
      mat m (φ (s m i * (s m k)⁻¹)) S = mat m (φ (s m j * (s m k)⁻¹)) S *
      mat m (φ (s m i * (s m k)⁻¹)) S * mat m (φ (s m j * (s m k)⁻¹)) S ∧
    Even (mat m (φ (s m i * (s m k)⁻¹)) S).1.trace := by
  have gi := s_mul_inv_mem hi hk
  have gj := s_mul_inv_mem hj hk
  obtain ⟨e, he2, he⟩ := hφ.mat_mod_two gi S
  obtain ⟨f, hf2, hf⟩ := hφ.mat_mod_two gj S
  obtain ⟨e1, e2, e3, e4⟩ := mem_Gamma_two_iff.1 he2
  obtain ⟨f1, _⟩ := mem_Gamma_two_iff.1 hf2
  obtain ⟨a1, a2, a3, a4⟩ := T_entries
  obtain ⟨b1, b2, b3, b4⟩ := matV_entries
  refine ⟨?_, ?_, ?_⟩
  · rw [he, hf, hU, hV]
    intro h
    have h1 := congrArg (fun z : SL(2, ℤ) => z 0 1) h
    simp only [mul01, a1, a2, b1, b2, one_mul, zero_mul, add_zero] at h1
    have h2 : Odd (e 0 1 + e 1 1) := e1.add_odd e4
    rw [h1] at h2
    exact (Int.not_even_iff_odd.2 h2) f1
  · have si : BraidGroup.nu m (φ (s m i * (s m k)⁻¹)) • S = S := by rw [hφ.nu gi, hSi]
    have sj : BraidGroup.nu m (φ (s m j * (s m k)⁻¹)) • S = S := by rw [hφ.nu gj, hSj]
    have sij : BraidGroup.nu m (φ (s m i * (s m k)⁻¹) * φ (s m j * (s m k)⁻¹)) • S = S := by
      rw [map_mul, mul_smul, sj, si]
    have sji : BraidGroup.nu m (φ (s m j * (s m k)⁻¹) * φ (s m i * (s m k)⁻¹)) • S = S := by
      rw [map_mul, mul_smul, si, sj]
    rw [← mat_mul_of_stab si, ← mat_mul_of_stab sij, ← mat_mul_of_stab sj, ← mat_mul_of_stab sji,
      ← hφ.mul gi gj, ← hφ.mul (mul_mem gi gj) gi, ← hφ.mul gj gi, ← hφ.mul (mul_mem gj gi) gj,
      diff_braid hbr hik hjk]
  · rw [he, hU, Matrix.trace_fin_two, mul00, mul11, a1, a2, a3, a4]
    simp only [one_mul, zero_mul, zero_add]
    exact (e3.add_even e2).add_odd e4

end GEnd

/-! ### Positions of the standard twists -/

theorem tt4_shift {m k : ℕ} (hm : 4 ≤ m) (hk : k < 3) :
    tt m 4 * s m (k + 1) * (tt m 4)⁻¹ = s m k := by
  rw [mul_inv_eq_iff_eq_mul]
  exact (tt_shift (by omega) hm).symm

theorem nu_tt4 {m k : ℕ} (hm : 4 ≤ m) (hk : k < 4) : nu m (tt m 4) (k + 1) = k := by
  rw [nu_tt_succ hm, ite_eq_left hk]

/- On at least five strands, conjugating `s_0²` by the second power of the shift of the generators
gives `s_2²`. -/
theorem sq_shift {m : ℕ} (hm : 4 ≤ m) :
    sq m ((tt m 4)⁻¹ * (tt m 4)⁻¹) = s m 2 * s m 2 := by
  have h1 := tt4_shift hm (show 0 < 3 by omega)
  have h2 := tt4_shift hm (show 1 < 3 by omega)
  have h3 : (tt m 4)⁻¹ * (s m 0 * s m 0) * tt m 4 = s m 1 * s m 1 := by
    rw [← h1]; group
  have h4 : (tt m 4)⁻¹ * (s m 1 * s m 1) * tt m 4 = s m 2 * s m 2 := by
    rw [← h2]; group
  calc sq m ((tt m 4)⁻¹ * (tt m 4)⁻¹) =
      (tt m 4)⁻¹ * ((tt m 4)⁻¹ * (s m 0 * s m 0) * tt m 4) * tt m 4 := by
        rw [sq, mul_inv_rev, inv_inv]; simp only [mul_assoc]
    _ = _ := by rw [h3, h4]

theorem nu_shift_zero {m : ℕ} (hm : 4 ≤ m) : nu m ((tt m 4)⁻¹ * (tt m 4)⁻¹) 0 = 2 := by
  rw [map_mul, map_inv, Equiv.Perm.mul_apply]
  have h1 : (nu m (tt m 4))⁻¹ 0 = 1 := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact (nu_tt4 hm (by omega)).symm
  have h2 : (nu m (tt m 4))⁻¹ 1 = 2 := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact (nu_tt4 hm (by omega)).symm
  rw [h1, h2]

theorem nu_shift_one {m : ℕ} (hm : 4 ≤ m) : nu m ((tt m 4)⁻¹ * (tt m 4)⁻¹) 1 = 3 := by
  rw [map_mul, map_inv, Equiv.Perm.mul_apply]
  have h1 : (nu m (tt m 4))⁻¹ 1 = 2 := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact (nu_tt4 hm (by omega)).symm
  have h2 : (nu m (tt m 4))⁻¹ 2 = 3 := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact (nu_tt4 hm (by omega)).symm
  rw [h1, h2]

/- Braids on the strands from position two on commute with the first generator. -/
theorem shsh_commute {k : ℕ} (v : Br k) : Commute (sh (k + 1) (sh k v)) (s (k + 1 + 1) 0) :=
  (s_zero_comm_sh_sh v).symm

theorem nu_shsh {k : ℕ} (v : Br k) (x : ℕ) :
    nu (k + 1 + 1) (sh (k + 1) (sh k v)) (x + 2) = nu k v x + 2 := by
  rw [show x + 2 = x + 1 + 1 from rfl, nu_sh_succ, nu_sh_succ]

theorem nu_shsh_zero {k : ℕ} (v : Br k) : nu (k + 1 + 1) (sh (k + 1) (sh k v)) 0 = 0 :=
  nu_sh_zero _

theorem nu_shsh_one {k : ℕ} (v : Br k) : nu (k + 1 + 1) (sh (k + 1) (sh k v)) 1 = 1 :=
  (nu_sh_succ (sh k v) 0).trans (by rw [nu_sh_zero])

/- On at least five strands, for a given twist and two strands that it does not involve, some twist
around these two strands commutes with the given one. -/
theorem exists_disjoint {m : ℕ} (hm : 4 ≤ m) (g : Br m) {r t : ℕ} (hr : r ≤ m) (ht : t ≤ m)
    (hrt : r ≠ t) (h1 : r ≠ nu m g 0) (h2 : r ≠ nu m g 1) (h3 : t ≠ nu m g 0)
    (h4 : t ≠ nu m g 1) :
    ∃ h, nu m h 0 = r ∧ nu m h 1 = t ∧ Commute (sq m g) (sq m h) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 + 1 := ⟨m - 2, by omega⟩
  have key : ∀ r ≤ k + 1 + 1, r ≠ nu (k + 1 + 1) g 0 → r ≠ nu (k + 1 + 1) g 1 →
      ∃ r', r' ≤ k ∧ nu (k + 1 + 1) g (r' + 2) = r := by
    intro r hr h1 h2
    have h5 : nu (k + 1 + 1) g ((nu (k + 1 + 1) g)⁻¹ r) = r := by simp
    have h6 : (nu (k + 1 + 1) g)⁻¹ r ≤ k + 1 + 1 := (nu_inv_le g).2 hr
    have h7 : (nu (k + 1 + 1) g)⁻¹ r ≠ 0 := fun h => h1 (by rw [← h5, h])
    have h8 : (nu (k + 1 + 1) g)⁻¹ r ≠ 1 := fun h => h2 (by rw [← h5, h])
    exact ⟨(nu (k + 1 + 1) g)⁻¹ r - 2, by omega, by rw [Nat.sub_add_cancel (by omega), h5]⟩
  obtain ⟨r', hr', hr''⟩ := key r hr h1 h2
  obtain ⟨t', ht', ht''⟩ := key t ht h3 h4
  obtain ⟨v, hv1, hv2⟩ := exists_nu_two hr' ht' (by rintro rfl; exact hrt (hr''.symm.trans ht''))
  refine ⟨g * sh (k + 1) (sh k v) * ((tt (k + 1 + 1) 4)⁻¹ * (tt (k + 1 + 1) 4)⁻¹), ?_, ?_, ?_⟩
  · rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, nu_shift_zero hm,
      show 2 = 0 + 2 from rfl]
    exact (congrArg _ ((nu_shsh v 0).trans (by rw [hv1]))).trans hr''
  · rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, nu_shift_one hm]
    exact (congrArg _ ((nu_shsh v 1).trans (by rw [hv2]))).trans ht''
  · rw [sq_mul, sq_shift hm]
    have h5 : sq (k + 1 + 1) g = g * sh (k + 1) (sh k v) * (s (k + 1 + 1) 0 * s (k + 1 + 1) 0) *
        (g * sh (k + 1) (sh k v))⁻¹ := (sq_eq_of_commute (shsh_commute v)).symm
    rw [h5]
    have h6 : Commute (s (k + 1 + 1) 0) (s (k + 1 + 1) 2) := s_comm (by omega)
    exact ((h6.mul_right h6).mul_left (h6.mul_right h6)).conj _

end MathlibExt.GroupTheory.BraidGroup
