/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import MathlibExt.Topology.MetricSpace.GeodesicSpace
public import MathlibExt.Topology.MetricSpace.GromovHyperbolic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.Center
public import MathlibExt.GroupTheory.FreeGroupHyperbolic

/-!
# Tame groups, dihedral pairs and infinite virtually cyclic groups

`IsTame N` requires separation by homomorphisms to `DihedralGroup N` and three identities.
`DihedralGroup N` itself is tame when `4 ∣ N`. Infinite virtually cyclic groups admit maps to the
infinite dihedral group with finite kernel and unit translation in the image.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

/-! ### Tame groups -/

/-- Separation by homomorphisms to the dihedral group and three explicit identities. -/
structure IsTame (N : ℕ) (P : Type*) [Group P] : Prop where
  pow_eq_one : ∀ x : P, x ^ N = 1
  half_comm : ∀ x y : P, x ^ (N / 2) * y = y * x ^ (N / 2)
  conj_three : ∀ x y : P,
    y ^ 3 * x * (y ^ 3)⁻¹ = (y * x * y⁻¹) * x⁻¹ * (y ^ 2 * x * (y ^ 2)⁻¹)
  separates : ∀ x y : P, (∀ f : P →* DihedralGroup N, f x = f y) → x = y

namespace IsTame

variable {N : ℕ} {P Q : Type*} [Group P] [Group Q]

/-- A group embedding in a tame group is tame. -/
theorem of_injective (hQ : IsTame N Q) (f : P →* Q) (hf : Function.Injective f) :
    IsTame N P where
  pow_eq_one x := hf (by simpa using hQ.pow_eq_one (f x))
  half_comm x y := hf (by simpa using hQ.half_comm (f x) (f y))
  conj_three x y := hf (by simpa using hQ.conj_three (f x) (f y))
  separates x y h := hf (hQ.separates _ _ fun g => h (g.comp f))

/-- A product of two tame groups is tame. -/
private theorem prod (hP : IsTame N P) (hQ : IsTame N Q) : IsTame N (P × Q) where
  pow_eq_one x := Prod.ext (hP.pow_eq_one x.1) (hQ.pow_eq_one x.2)
  half_comm x y := Prod.ext (hP.half_comm x.1 y.1) (hQ.half_comm x.2 y.2)
  conj_three x y := Prod.ext (hP.conj_three x.1 y.1) (hQ.conj_three x.2 y.2)
  separates _ _ h := Prod.ext (hP.separates _ _ fun g => h (g.comp (MonoidHom.fst P Q)))
    (hQ.separates _ _ fun g => h (g.comp (MonoidHom.snd P Q)))

/-- A trivial group is tame. -/
theorem of_subsingleton [Subsingleton P] : IsTame N P where
  pow_eq_one _ := Subsingleton.elim _ _
  half_comm _ _ := Subsingleton.elim _ _
  conj_three _ _ := Subsingleton.elim _ _
  separates _ _ _ := Subsingleton.elim _ _

/-- `DihedralGroup N` itself is tame when `4 ∣ N`. -/
private theorem dihedral (hN : 4 ∣ N) : IsTame N (DihedralGroup N) := by
  obtain ⟨k, hk⟩ := hN
  have hsr : ∀ (i : ZMod N) (m : ℕ), (DihedralGroup.sr i) ^ (2 * m) = 1 := by
    intro i m
    rw [pow_mul, pow_two, DihedralGroup.sr_mul_self, one_pow]
  have hr : ∀ (i : ZMod N) (m : ℕ),
      (DihedralGroup.r i) ^ m = DihedralGroup.r ((m : ZMod N) * i) := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, DihedralGroup.r_mul_r]; congr 1; push_cast; ring
  have hh : N / 2 = 2 * k := by omega
  have hz : (N : ZMod N) = 0 := ZMod.natCast_self _
  have hz' : (4 : ZMod N) * (k : ZMod N) = 0 := by
    have : ((4 * k : ℕ) : ZMod N) = 0 := by rw [← hk]; exact hz
    push_cast at this
    exact this
  refine ⟨?_, ?_, ?_, fun _ _ h => h (MonoidHom.id _)⟩
  · rintro (i | i)
    · rw [hr, hz, zero_mul, DihedralGroup.r_zero]
    · have h2 : (DihedralGroup.sr i) ^ N = (DihedralGroup.sr i) ^ (2 * (2 * k)) := by
        congr 1; omega
      rw [h2]
      exact hsr i _
  · intro x y
    rw [hh]
    rcases x with i | i
    · rw [hr]
      rcases y with j | j
      · simp only [DihedralGroup.r_mul_r]; congr 1; ring
      · simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
        congr 1
        push_cast
        linear_combination (-i) * hz'
    · rw [hsr]; simp
  · rintro (i | i) (j | j) <;>
      simp only [pow_succ, pow_zero, one_mul, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.inv_r,
        DihedralGroup.inv_sr] <;> congr 1 <;> ring

end IsTame

/-! ### Periodic quotients of elementary groups -/

/-- Reduction of the infinite dihedral group modulo `N`. -/
def reduceDihedral (N : ℕ) : DihedralGroup 0 →* DihedralGroup N where
  toFun
    | .r i => .r (ZMod.castHom (dvd_zero N) (ZMod N) i)
    | .sr i => .sr (ZMod.castHom (dvd_zero N) (ZMod N) i)
  map_one' := by
    change DihedralGroup.r (ZMod.castHom (dvd_zero N) (ZMod N) 0) = 1
    rw [map_zero, DihedralGroup.r_zero]
  map_mul' := by
    rintro (i | i) (j | j) <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, map_add, map_sub]

/-- The reduction modulo `N` sends the rotation by `i` to the rotation by `i` modulo `N`. -/
private theorem reduceDihedral_r (N : ℕ) (i : ℤ) :
    reduceDihedral N (DihedralGroup.r i) = DihedralGroup.r (i : ZMod N) :=
  congrArg DihedralGroup.r (map_intCast (ZMod.castHom (dvd_zero N) (ZMod N)) i)

/-- An element of `D_∞` killed by the reduction modulo `N` is a rotation by a multiple of `N`. -/
theorem eq_r_of_reduceDihedral_eq_one {N : ℕ} {x : DihedralGroup 0}
    (hx : reduceDihedral N x = 1) : ∃ k : ℤ, x = DihedralGroup.r (N * k) := by
  rcases x with i | i
  · obtain ⟨j, rfl⟩ : ∃ j : ℤ, (j : ZMod 0) = i := ⟨i, rfl⟩
    rw [reduceDihedral_r, ← DihedralGroup.r_zero] at hx
    have hi : (j : ZMod N) = 0 := by injection hx
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 hi
    exact ⟨k, congrArg DihedralGroup.r (by rw [hk]; rfl)⟩
  · exact absurd hx (by
      change DihedralGroup.sr _ ≠ _
      rw [← DihedralGroup.r_zero]; exact fun h => by cases h)

variable {N : ℕ} {E P : Type*} [Group E] [Group P]

/-- **Periodic quotient of an elementary group.** Let `θ : E →* D_∞` send `t` to the unit
translation, and let `ψ : E →* P` be injective on the kernel of `θ`, with `P` tame. Then every
element killed by `ψ` and by `θ` modulo `N` is a power of `t ^ N`. -/
private theorem mem_zpowers_of_ker {θ : E →* DihedralGroup 0} {ψ : E →* P} (hP : IsTame N P) {t : E}
    (ht : θ t = DihedralGroup.r 1) (hψ : ∀ f, θ f = 1 → ψ f = 1 → f = 1) {e : E}
    (h1 : ψ e = 1) (h2 : reduceDihedral N (θ e) = 1) : e ∈ Subgroup.zpowers (t ^ N) := by
  obtain ⟨k, hk⟩ := eq_r_of_reduceDihedral_eq_one h2
  have htk : θ ((t ^ N) ^ k) = DihedralGroup.r (N * k) := by
    rw [map_zpow, map_pow, ht, DihedralGroup.r_one_pow, DihedralGroup.r_zpow]
  have hψt : ψ ((t ^ N) ^ k) = 1 := by
    rw [map_zpow, map_pow, hP.pow_eq_one, one_zpow]
  have : e * ((t ^ N) ^ k)⁻¹ = 1 :=
    hψ _ (by rw [map_mul, map_inv, hk, htk, mul_inv_cancel])
      (by rw [map_mul, map_inv, h1, hψt, one_mul, inv_one])
  exact ⟨k, (mul_inv_eq_one.1 this).symm⟩

/-- If `θ t` is the unit translation of `D_∞`, then `θ (t ^ N)` reduces to `1` modulo `N`. -/
theorem reduceDihedral_theta_pow {θ : E →* DihedralGroup 0} {t : E}
    (ht : θ t = DihedralGroup.r 1) : reduceDihedral N (θ (t ^ N)) = 1 := by
  rw [map_pow, ht, DihedralGroup.r_one_pow]
  change reduceDihedral N (DihedralGroup.r ((N : ℤ) : ZMod 0)) = 1
  rw [reduceDihedral_r, Int.cast_natCast, ZMod.natCast_self, DihedralGroup.r_zero]

/-- If `θ t = r 1`, `P` is tame and `θ : E →* D_∞` and `ψ : E →* P` are jointly injective,
then `⟨t ^ N⟩` is normal in `E`. -/
theorem zpowers_pow_normal {θ : E →* DihedralGroup 0} {ψ : E →* P} (hP : IsTame N P) {t : E}
    (ht : θ t = DihedralGroup.r 1) (hψ : ∀ f, θ f = 1 → ψ f = 1 → f = 1) :
    (Subgroup.zpowers (t ^ N)).Normal := by
  refine ⟨fun x hx e => ?_⟩
  obtain ⟨k, rfl⟩ := hx
  refine mem_zpowers_of_ker hP ht hψ ?_ ?_
  · simp only [map_mul, map_inv, map_zpow, map_pow, hP.pow_eq_one, one_zpow, mul_one,
      mul_inv_cancel]
  · simp only [map_mul, map_inv, map_zpow, reduceDihedral_theta_pow ht, one_zpow, mul_one,
      mul_inv_cancel]

/-- If `θ t = r 1`, `P` is tame, `θ : E →* D_∞` and `ψ : E →* P` are jointly injective and
`4 ∣ N`, then `E ⧸ ⟨t ^ N⟩` is tame. -/
theorem isTame_quotient {θ : E →* DihedralGroup 0} {ψ : E →* P} (hP : IsTame N P)
    (hN : 4 ∣ N) {t : E} (ht : θ t = DihedralGroup.r 1)
    (hψ : ∀ f, θ f = 1 → ψ f = 1 → f = 1) :
    have := zpowers_pow_normal hP ht hψ
    IsTame N (E ⧸ Subgroup.zpowers (t ^ N)) := by
  have := zpowers_pow_normal hP ht hψ
  let φ : E →* P × DihedralGroup N := ψ.prod ((reduceDihedral N).comp θ)
  have hker : Subgroup.zpowers (t ^ N) ≤ φ.ker := by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    exact Prod.ext (by simp [φ, hP.pow_eq_one]) (reduceDihedral_theta_pow ht)
  refine (hP.prod (IsTame.dihedral hN)).of_injective (QuotientGroup.lift _ φ hker) ?_
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  induction x using QuotientGroup.induction_on with
  | H e =>
    rw [MonoidHom.mem_ker, QuotientGroup.lift_mk] at hx
    rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
    exact mem_zpowers_of_ker hP ht hψ (congrArg Prod.fst hx) (congrArg Prod.snd hx)

section CentralType

variable {N : ℕ} {E P : Type*} [Group E] [Group P]

/-- If `θ` and `ψ` have trivial common kernel, equal images under both maps imply equality. -/
private theorem eq_of_theta_psi {θ : E →* DihedralGroup 0} {ψ : E →* P}
    (hψ : ∀ f, θ f = 1 → ψ f = 1 → f = 1) {x y : E} (h1 : θ x = θ y) (h2 : ψ x = ψ y) :
    x = y := by
  have := hψ (x * y⁻¹) (by rw [map_mul, map_inv, h1, mul_inv_cancel])
    (by rw [map_mul, map_inv, h2, mul_inv_cancel])
  exact mul_inv_eq_one.1 this

/-- **The relator is of central type.** Suppose `θ : E →* D_∞` and `ψ : E →* P` are jointly
injective and `P` is tame for `N`. The `N`-th power of an element sent by `θ` to the unit
translation commutes with every element sent to a rotation. -/
theorem pow_central {θ : E →* DihedralGroup 0} {ψ : E →* P} (hP : IsTame N P)
    (hψ : ∀ f, θ f = 1 → ψ f = 1 → f = 1) {t e : E} (ht : θ t = DihedralGroup.r 1) {k : ZMod 0}
    (he : θ e = DihedralGroup.r k) : e * t ^ N * e⁻¹ = t ^ N :=
  eq_of_theta_psi hψ
    (by
      rw [map_mul, map_mul, map_inv, map_pow, ht, he, DihedralGroup.inv_r,
        DihedralGroup.r_one_pow, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r]
      congr 1; ring)
    (by rw [map_mul, map_mul, map_inv, map_pow, hP.pow_eq_one, mul_one, mul_inv_cancel])

/-- **The relator is of central type.** Suppose `θ : E →* D_∞` and `ψ : E →* P` are jointly
injective and `P` is tame for `N`. Elements sent by `θ` to a reflection invert the `N`-th power of
an element sent to the unit translation. -/
theorem pow_inverted {θ : E →* DihedralGroup 0} {ψ : E →* P} (hP : IsTame N P)
    (hψ : ∀ f, θ f = 1 → ψ f = 1 → f = 1) {t e : E} (ht : θ t = DihedralGroup.r 1) {k : ZMod 0}
    (he : θ e = DihedralGroup.sr k) : e * t ^ N * e⁻¹ = (t ^ N)⁻¹ :=
  eq_of_theta_psi hψ
    (by
      rw [map_mul, map_mul, map_inv, map_inv, map_pow, ht, he, DihedralGroup.inv_sr,
        DihedralGroup.r_one_pow, DihedralGroup.inv_r, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr]
      congr 1; ring)
    (by rw [map_mul, map_mul, map_inv, map_inv, map_pow, hP.pow_eq_one, mul_one, mul_inv_cancel,
      inv_one])

end CentralType

section DihedralPair

variable {E : Type*} [Group E]

/-- The integer of an element of `ZMod 0`. -/
abbrev zint : ZMod 0 →+* ℤ := ZMod.castHom (dvd_refl 0) ℤ

/-- The homomorphism `D_∞ →* E` sending the reflections `sr 0, sr 1` to elements `a,b` with
`a * a = b * b = 1`. -/
def dihedralPairHom (a b : E) (ha : a * a = 1) (hb : b * b = 1) :
    DihedralGroup 0 →* E where
  toFun
    | .r k => (a * b) ^ zint k
    | .sr k => a * (a * b) ^ zint k
  map_one' := by
    change (a * b) ^ zint 0 = 1
    simp
  map_mul' := by
    have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
    have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
    have hinv : a * (a * b) * a = (a * b)⁻¹ := by
      rw [mul_inv_rev, ha', hb', ← mul_assoc, ha, one_mul]
    have hconj : ∀ k : ℤ, a * (a * b) ^ k * a = (a * b) ^ (-k) := by
      intro k
      calc a * (a * b) ^ k * a = a * (a * b) ^ k * a⁻¹ := by rw [ha']
        _ = (a * (a * b) * a⁻¹) ^ k := (conj_zpow).symm
        _ = (a * b) ^ (-k) := by rw [ha', hinv, inv_zpow']
    have hswap : ∀ k : ℤ, (a * b) ^ k * a = a * (a * b) ^ (-k) := by
      intro k
      have h := hconj (-k)
      rw [neg_neg] at h
      calc (a * b) ^ k * a = (a * (a * b) ^ (-k) * a) * a := by rw [h]
        _ = a * (a * b) ^ (-k) * (a * a) := by simp only [mul_assoc]
        _ = a * (a * b) ^ (-k) := by rw [ha, mul_one]
    rintro (i | i) (j | j)
    · change (a * b) ^ zint (i + j) = (a * b) ^ zint i * (a * b) ^ zint j
      rw [map_add, zpow_add]
    · change a * (a * b) ^ zint (j - i) = (a * b) ^ zint i * (a * (a * b) ^ zint j)
      rw [← mul_assoc, hswap, mul_assoc, ← zpow_add, map_sub, sub_eq_neg_add]
    · change a * (a * b) ^ zint (i + j) = a * (a * b) ^ zint i * (a * b) ^ zint j
      rw [map_add, zpow_add, mul_assoc]
    · change (a * b) ^ zint (j - i) = a * (a * b) ^ zint i * (a * (a * b) ^ zint j)
      rw [← mul_assoc, hconj, ← zpow_add, map_sub, sub_eq_neg_add]

end DihedralPair

section DihedralPair2

variable {E : Type} [Group E]

/-- The value of `dihedralPairHom` on a rotation. -/
theorem dihedralPairHom_r (a b : E) (ha : a * a = 1) (hb : b * b = 1) (k : ZMod 0) :
    dihedralPairHom a b ha hb (DihedralGroup.r k) = (a * b) ^ zint k := rfl

/-- The value of `dihedralPairHom` on a reflection. -/
theorem dihedralPairHom_sr (a b : E) (ha : a * a = 1) (hb : b * b = 1) (k : ZMod 0) :
    dihedralPairHom a b ha hb (DihedralGroup.sr k) = a * (a * b) ^ zint k := rfl

/-- The integer of an element of `ZMod 0` determines it. -/
theorem zint_injective : Function.Injective zint := ZMod.castHom_injective ℤ

/-- Two involutions with product of infinite order generate an infinite dihedral group. -/
theorem dihedralPairHom_injective (a b : E) (ha : a * a = 1) (hb : b * b = 1)
    (hc : ¬ IsOfFinOrder (a * b)) : Function.Injective (dihedralPairHom a b ha hb) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  rw [MonoidHom.mem_ker] at hx
  rw [Subgroup.mem_bot]
  have hinj := injective_zpow_iff_not_isOfFinOrder.2 hc
  rcases x with k | k
  · rw [dihedralPairHom_r] at hx
    have hk : zint k = 0 := hinj (hx.trans (zpow_zero _).symm)
    have : k = 0 := zint_injective (hk.trans (map_zero zint).symm)
    rw [this, DihedralGroup.r_zero]
  · exfalso
    rw [dihedralPairHom_sr] at hx
    have ha2 : a = (a * b) ^ (-zint k) := by
      rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left hx
    have h2 : (a * b) ^ (-zint k + -zint k) = 1 := by
      rw [zpow_add, ← ha2, ha]
    have hk : -zint k + -zint k = 0 := hinj (h2.trans (zpow_zero _).symm)
    have hk0 : zint k = 0 := by omega
    rw [hk0, neg_zero, zpow_zero] at ha2
    apply hc
    rw [ha2, one_mul]
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by rw [pow_two]; exact hb⟩

end DihedralPair2

/-! ### Infinite virtually cyclic groups -/

section VirtuallyCyclicGroups

open Subgroup

section VirtuallyCyclic

variable {K : Type*} [Group K]

/-- For `c` of infinite order, `k ↦ c ^ k` identifies `Multiplicative ℤ` with `zpowers c`. -/
private noncomputable def zpowersEquiv (c : K) (hc : ¬ IsOfFinOrder c) :
    Multiplicative ℤ ≃* zpowers c :=
  MulEquiv.ofBijective
    ({ toFun := fun k => ⟨c ^ k.toAdd, zpow_mem_zpowers c _⟩
       map_one' := by ext; simp
       map_mul' := fun a b => by ext; simp [zpow_add] } : Multiplicative ℤ →* zpowers c)
    ⟨fun a b h => by
      have h' : c ^ a.toAdd = c ^ b.toAdd := congrArg Subtype.val h
      exact (injective_zpow_iff_not_isOfFinOrder.2 hc) h',
     fun ⟨x, k, hk⟩ => ⟨Multiplicative.ofAdd k, by ext; simpa using hk⟩⟩

/-- **Transfer to a central infinite cyclic subgroup.** If `c` has infinite order, commutes with
everything and `⟨c⟩` has finite index, there is a homomorphism `φ : K →* Multiplicative ℤ` with
finite kernel and `φ c ≠ 1`, given by `φ g = j` when `g ^ m = c ^ j` for the index `m` of `⟨c⟩`. -/
private theorem exists_hom_int_of_central (c : K) (hc : ¬ IsOfFinOrder c)
    (hcen : ∀ g : K, Commute c g)
    [hfin : (zpowers c).FiniteIndex] :
    ∃ φ : K →* Multiplicative ℤ, (φ.ker : Set K).Finite ∧ φ c ≠ 1 ∧
      ∀ (g : K) (j : ℤ), g ^ (zpowers c).index = c ^ j → φ g = Multiplicative.ofAdd j := by
  set C := zpowers c
  let ϕ : C →* Multiplicative ℤ := (zpowersEquiv c hc).symm.toMonoidHom
  have hϕinj : Function.Injective ϕ := (zpowersEquiv c hc).symm.injective
  have key : ∀ g : K, ∀ (k : ℕ) (g₀ : K), g₀⁻¹ * g ^ k * g₀ ∈ C →
      g₀⁻¹ * g ^ k * g₀ = g ^ k := by
    intro g k g₀ hk
    obtain ⟨j, hj⟩ := hk
    change c ^ j = g₀⁻¹ * g ^ k * g₀ at hj
    have hcomm : Commute (c ^ j) g₀ := (hcen g₀).zpow_left j
    have h2 : g ^ k = c ^ j := by
      rw [show g ^ k = g₀ * (g₀⁻¹ * g ^ k * g₀) * g₀⁻¹ by group, ← hj, ← hcomm.eq,
        mul_inv_cancel_right]
    rw [← hj, h2]
  refine ⟨MonoidHom.transfer ϕ, ?_, ?_, ?_⟩
  · -- the kernel meets `C` trivially, hence injects into the finite quotient `K ⧸ C`
    have hmem : ∀ g ∈ (MonoidHom.transfer ϕ).ker, g ^ C.index = 1 := by
      intro g hg
      rw [MonoidHom.mem_ker, MonoidHom.transfer_eq_pow ϕ g (key g)] at hg
      have := hϕinj (hg.trans (map_one ϕ).symm)
      exact congrArg Subtype.val this
    have hinj : Set.InjOn (fun g : K => (g : K ⧸ C)) ((MonoidHom.transfer ϕ).ker : Set K) := by
      intro a ha b hb hab
      rw [QuotientGroup.eq] at hab
      have hk : a⁻¹ * b ∈ (MonoidHom.transfer ϕ).ker :=
        (MonoidHom.transfer ϕ).ker.mul_mem ((MonoidHom.transfer ϕ).ker.inv_mem ha) hb
      obtain ⟨j, hj⟩ := hab
      change c ^ j = a⁻¹ * b at hj
      have h1 := hmem _ hk
      rw [← hj, ← zpow_natCast, ← zpow_mul] at h1
      have hidx : (C.index : ℤ) ≠ 0 := by exact_mod_cast hfin.index_ne_zero
      have hj0 : j = 0 := by
        have := (injective_zpow_iff_not_isOfFinOrder.2 hc) (h1.trans (zpow_zero c).symm)
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · exact absurd h hidx
      rw [hj0, zpow_zero] at hj
      exact inv_mul_eq_one.1 hj.symm
    exact Set.Finite.of_finite_image (Set.toFinite _) hinj
  · rw [MonoidHom.transfer_eq_pow ϕ c (key c)]
    intro h
    have := hϕinj (h.trans (map_one ϕ).symm)
    have h1 : c ^ (C.index : ℤ) = c ^ (0 : ℤ) := by
      simpa using congrArg Subtype.val this
    have := (injective_zpow_iff_not_isOfFinOrder.2 hc) h1
    exact hfin.index_ne_zero (by exact_mod_cast this)
  · intro g j hg
    rw [MonoidHom.transfer_eq_pow ϕ g (key g)]
    have e : (⟨g ^ C.index, MonoidHom.transfer_eq_pow_aux g (key g)⟩ : C) =
        zpowersEquiv c hc (Multiplicative.ofAdd j) := by
      ext
      change g ^ C.index = c ^ j
      exact hg
    rw [e]
    exact (zpowersEquiv c hc).symm_apply_apply _

end VirtuallyCyclic

section VirtuallyCyclic2

variable {G : Type*} [Group G]

/-- If the infinite cyclic subgroup `⟨c⟩` is normal in `G`, each `g : G` fixes or inverts `c` by
conjugation. -/
private theorem conj_eq_or_eq_inv {c : G} (hc : ¬ IsOfFinOrder c) (hN :
    (zpowers c).Normal) (g : G) :
    g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹ := by
  obtain ⟨k, hk⟩ := hN.conj_mem c (mem_zpowers c) g
  obtain ⟨l, hl⟩ := hN.conj_mem c (mem_zpowers c) g⁻¹
  change c ^ k = g * c * g⁻¹ at hk
  change c ^ l = g⁻¹ * c * g⁻¹⁻¹ at hl
  rw [inv_inv] at hl
  have e : c ^ (k * l) = c ^ (1 : ℤ) := by
    rw [zpow_mul, hk, conj_zpow, hl]
    group
  have hkl := (injective_zpow_iff_not_isOfFinOrder.2 hc) e
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hkl with h | h
  · left; rw [← hk, h, zpow_one]
  · right; rw [← hk, h, zpow_neg_one]

end VirtuallyCyclic2

section VirtuallyCyclic3

variable {K : Type*} [Group K]

/-- A homomorphism to `Multiplicative ℤ` that is not trivial can be divided by a nonzero generator
of its image. -/
private theorem exists_primitive_hom (φ : K →* Multiplicative ℤ) (c : K) (hc : φ c ≠ 1) :
    ∃ φ' : K →* Multiplicative ℤ, (∀ g, φ' g = 1 ↔ φ g = 1) ∧
      (∀ g h, φ g = (φ h)⁻¹ → φ' g = (φ' h)⁻¹) ∧ ∃ t, φ' t = Multiplicative.ofAdd 1 := by
  let S : AddSubgroup ℤ :=
    { carrier := Set.range fun g => (φ g).toAdd
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, by simp⟩
      zero_mem' := ⟨1, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨a⁻¹, by simp⟩ }
  obtain ⟨⟨a, ha⟩, hgen⟩ := (AddSubgroup.isAddCyclic S).exists_generator
  have hdvd : ∀ g, a ∣ (φ g).toAdd := by
    intro g
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen ⟨_, ⟨g, rfl⟩⟩)
    have hk' := congrArg Subtype.val hk
    simp only [AddSubgroup.coe_zsmul, smul_eq_mul] at hk'
    exact ⟨k, by rw [mul_comm]; exact hk'.symm⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hdvd c
    exact hc (by simpa using hk)
  obtain ⟨t, ht⟩ := ha
  let φ' : K →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd ((φ g).toAdd / a)
      map_one' := by simp
      map_mul' := fun g h => by
        obtain ⟨p, hp⟩ := hdvd g
        obtain ⟨q, hq⟩ := hdvd h
        simp only [map_mul, toAdd_mul, hp, hq, ← mul_add, ← ofAdd_add]
        rw [Int.mul_ediv_cancel_left _ ha0, Int.mul_ediv_cancel_left _ ha0,
          Int.mul_ediv_cancel_left _ ha0] }
  refine ⟨φ', fun g => ?_, fun g h hgh => ?_, t, ?_⟩
  · obtain ⟨p, hp⟩ := hdvd g
    change Multiplicative.ofAdd ((φ g).toAdd / a) = 1 ↔ φ g = 1
    rw [hp, Int.mul_ediv_cancel_left _ ha0]
    constructor
    · intro h
      have : p = 0 := by simpa using h
      rw [← ofAdd_toAdd (φ g), hp, this, mul_zero]; rfl
    · intro h
      have : a * p = 0 := by rw [← hp, h]; rfl
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 ha0
      · rw [h1]; rfl
  · change Multiplicative.ofAdd ((φ g).toAdd / a) = (Multiplicative.ofAdd ((φ h).toAdd / a))⁻¹
    obtain ⟨q, hq⟩ := hdvd h
    rw [hgh, toAdd_inv, hq, ← mul_neg, Int.mul_ediv_cancel_left _ ha0,
      Int.mul_ediv_cancel_left _ ha0, ofAdd_neg]
  · change Multiplicative.ofAdd ((φ t).toAdd / a) = Multiplicative.ofAdd 1
    simp only at ht
    rw [ht, Int.ediv_self ha0]

end VirtuallyCyclic3

section VirtuallyCyclic4

variable {G : Type*} [Group G]

/-- Rotations of `D_∞` indexed by integers. -/
private def rZ : Multiplicative ℤ →* DihedralGroup 0 where
  toFun k := DihedralGroup.r (Int.castRingHom (ZMod 0) k.toAdd)
  map_one' := by simp [DihedralGroup.r_zero]
  map_mul' a b := by simp [DihedralGroup.r_mul_r]

private theorem rZ_eq_one {k : Multiplicative ℤ} (h : rZ k = 1) : k = 1 := by
  have h' : DihedralGroup.r (Int.castRingHom (ZMod 0) k.toAdd) = DihedralGroup.r 0 := by
    rw [DihedralGroup.r_zero]; exact h
  have h0 : Int.castRingHom (ZMod 0) k.toAdd = 0 := by injection h'
  have : k.toAdd = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd k.toAdd 0).1 (by simpa using h0)
    simpa using this
  rw [← ofAdd_toAdd k, this]; rfl

private theorem rZ_ofAdd_one : rZ (Multiplicative.ofAdd 1) = DihedralGroup.r 1 := by
  simp [rZ]

/-- **Infinite virtually cyclic groups map to `D_∞` with finite kernel.** If `c` has infinite
order and `⟨c⟩` is a normal subgroup of finite index of `G`, there is a homomorphism
`θ : G →* D_∞` with finite kernel and an element `t` with `θ t = r 1`. -/
private theorem exists_dihedral_hom {c : G} (hc : ¬ IsOfFinOrder c) (hN : (zpowers c).Normal)
    [hfin : (zpowers c).FiniteIndex] :
    ∃ θ : G →* DihedralGroup 0, (θ.ker : Set G).Finite ∧ ∃ t, θ t = DihedralGroup.r 1 := by
  classical
  set Gp := Subgroup.centralizer ({c} : Set G) with hGp
  have hmem : ∀ g, g ∈ Gp ↔ g * c * g⁻¹ = c := by
    intro g
    rw [Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro h
      rw [h.eq, mul_inv_cancel_right]
    · intro h
      change g * c = c * g
      calc g * c = (g * c * g⁻¹) * g := by group
        _ = c * g := by rw [h]
  have hcGp : c ∈ Gp := (hmem c).2 (by group)
  set c' : Gp := ⟨c, hcGp⟩
  have hc' : ¬ IsOfFinOrder c' := fun h => hc (by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, congrArg Subtype.val hpow⟩)
  have hcen : ∀ g : Gp, Commute c' g := by
    intro g
    have := (hmem g.1).1 g.2
    apply Subtype.ext
    change c * g.1 = g.1 * c
    calc c * g.1 = (g.1 * c * g.1⁻¹) * g.1 := by rw [this]
      _ = g.1 * c := by group
  have hfin' : (zpowers c').FiniteIndex := by
    have : ((zpowers c).subgroupOf Gp).FiniteIndex := inferInstance
    have h2 : (zpowers c).subgroupOf Gp = zpowers c' := by
      ext x
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext (by simpa using hk)⟩
      · rintro ⟨k, rfl⟩; exact ⟨k, by simp [c']⟩
    rwa [h2] at this
  obtain ⟨φ, hker, hc1, hform⟩ := exists_hom_int_of_central c' hc' hcen
  obtain ⟨φ', hker', hinv', t, ht⟩ := exists_primitive_hom φ c' hc1
  -- elements inverting `c` normalise `Gp` and invert `φ`
  have hinvc : ∀ s : G, s * c * s⁻¹ = c⁻¹ → s⁻¹ * c * s = c⁻¹ := by
    intro s hs
    have : c = s⁻¹ * c⁻¹ * s := by rw [← hs]; group
    calc s⁻¹ * c * s = (s⁻¹ * c⁻¹ * s)⁻¹ := by group
      _ = c⁻¹ := by rw [← this]
  have hconj : ∀ s : G, s * c * s⁻¹ = c⁻¹ → ∀ g : Gp, s * g.1 * s⁻¹ ∈ Gp := by
    intro s hs g
    rw [hmem]
    have hg := (hmem g.1).1 g.2
    have hs' := hinvc s hs
    calc s * g.1 * s⁻¹ * c * (s * g.1 * s⁻¹)⁻¹ = s * (g.1 * (s⁻¹ * c * s) * g.1⁻¹) * s⁻¹ := by
          group
      _ = s * (g.1 * c * g.1⁻¹)⁻¹ * s⁻¹ := by rw [hs']; group
      _ = c := by
        rw [hg]
        calc s * c⁻¹ * s⁻¹ = (s * c * s⁻¹)⁻¹ := by group
          _ = c := by rw [hs, inv_inv]
  have hsign : ∀ s : G, (hs : s * c * s⁻¹ = c⁻¹) → ∀ g : Gp,
      φ ⟨s * g.1 * s⁻¹, hconj s hs g⟩ = (φ g)⁻¹ := by
    intro s hs g
    have : (zpowers c').Normal := by
      refine ⟨fun x hx y => ?_⟩
      obtain ⟨k, rfl⟩ := hx
      change y * c' ^ k * y⁻¹ ∈ zpowers c'
      rw [← ((hcen y).zpow_left k).eq, mul_inv_cancel_right]
      exact zpow_mem_zpowers c' k
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 ((zpowers c').pow_index_mem g)
    rw [hform g j hj.symm, ← ofAdd_neg]
    apply hform
    apply Subtype.ext
    have hj' : g.1 ^ (zpowers c').index = c ^ j := by
      have := congrArg Subtype.val hj
      simpa using this.symm
    simp only [SubmonoidClass.coe_pow, Subgroup.coe_zpow]
    rw [conj_pow, hj', ← conj_zpow, hs, inv_zpow']
  have hφ'mul : ∀ (x y : Gp), φ' (x * y) = φ' x * φ' y := fun x y => map_mul φ' x y
  by_cases hall : ∀ g : G, g ∈ Gp
  · -- `c` is central: `θ g = r (φ' g)`
    let e : G →* Gp :=
      { toFun := fun g => ⟨g, hall g⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine ⟨rZ.comp (φ'.comp e), ?_, t.1, ?_⟩
    · apply (hker.image Gp.subtype).subset
      intro g hg
      refine ⟨⟨g, hall g⟩, ?_, rfl⟩
      exact (hker' _).1 (rZ_eq_one hg)
    · change rZ (φ' ⟨t.1, hall t.1⟩) = DihedralGroup.r 1
      rw [show (⟨t.1, hall t.1⟩ : Gp) = t from rfl, ht, rZ_ofAdd_one]
  · push Not at hall
    obtain ⟨s, hsn⟩ := hall
    have hs : s * c * s⁻¹ = c⁻¹ := by
      rcases conj_eq_or_eq_inv hc hN s with h | h
      · exact absurd ((hmem s).2 h) hsn
      · exact h
    have hinvConj : ∀ g : G, g ∉ Gp → g * c * g⁻¹ = c⁻¹ := by
      intro g hg
      rcases conj_eq_or_eq_inv hc hN g with h | h
      · exact absurd ((hmem g).2 h) hg
      · exact h
    have hs' := hinvc s hs
    have hsg : ∀ g : G, g ∉ Gp → s⁻¹ * g ∈ Gp := by
      intro g hg
      rw [hmem]
      calc s⁻¹ * g * c * (s⁻¹ * g)⁻¹ = s⁻¹ * (g * c * g⁻¹) * s := by group
        _ = s⁻¹ * c⁻¹ * s := by rw [hinvConj g hg]
        _ = (s⁻¹ * c * s)⁻¹ := by group
        _ = c := by rw [hs', inv_inv]
    have hsinv : s⁻¹ * c * s⁻¹⁻¹ = c⁻¹ := by rw [inv_inv]; exact hs'
    have hss : s * s ∈ Gp := by
      rw [hmem]
      calc s * s * c * (s * s)⁻¹ = s * (s * c * s⁻¹) * s⁻¹ := by group
        _ = s * c⁻¹ * s⁻¹ := by rw [hs]
        _ = (s * c * s⁻¹)⁻¹ := by group
        _ = c := by rw [hs, inv_inv]
    have F₁ : ∀ x : Gp, φ' ⟨s⁻¹ * x.1 * s⁻¹⁻¹, hconj s⁻¹ hsinv x⟩ = (φ' x)⁻¹ :=
      fun x => hinv' _ _ (hsign s⁻¹ hsinv x)
    have F₂ : ∀ x : Gp, φ' ⟨s * x.1 * s⁻¹, hconj s hs x⟩ = (φ' x)⁻¹ :=
      fun x => hinv' _ _ (hsign s hs x)
    have F3 : φ' ⟨s * s, hss⟩ = 1 := by
      have h1 := hsign s hs ⟨s * s, hss⟩
      have e : (⟨s * (s * s) * s⁻¹, hconj s hs ⟨s * s, hss⟩⟩ : Gp) = ⟨s * s, hss⟩ :=
        Subtype.ext (by group)
      rw [e] at h1
      have h2 : φ ⟨s * s, hss⟩ * φ ⟨s * s, hss⟩ = 1 :=
        calc φ ⟨s * s, hss⟩ * φ ⟨s * s, hss⟩ = (φ ⟨s * s, hss⟩)⁻¹ * φ ⟨s * s, hss⟩ :=
              congrArg (· * φ ⟨s * s, hss⟩) h1
          _ = 1 := inv_mul_cancel _
      have h3 : Multiplicative.toAdd (φ ⟨s * s, hss⟩) = 0 := by
        have := congrArg Multiplicative.toAdd h2
        simp only [toAdd_mul, toAdd_one] at this
        omega
      exact (hker' _).2 (by rw [← ofAdd_toAdd (φ _), h3]; rfl)
    let srZ : Multiplicative ℤ → DihedralGroup 0 := fun k =>
      DihedralGroup.sr (Int.castRingHom (ZMod 0) k.toAdd)
    have rsr : ∀ a b, rZ a * srZ b = srZ (b * a⁻¹) := by
      intro a b
      simp only [rZ, srZ, MonoidHom.coe_mk, OneHom.coe_mk, DihedralGroup.r_mul_sr, toAdd_mul,
        toAdd_inv, map_add, map_neg, sub_eq_add_neg]
    have srr : ∀ a b, srZ a * rZ b = srZ (a * b) := by
      intro a b
      simp only [rZ, srZ, MonoidHom.coe_mk, OneHom.coe_mk, DihedralGroup.sr_mul_r, toAdd_mul,
        map_add]
    have srsr : ∀ a b, srZ a * srZ b = rZ (a⁻¹ * b) := by
      intro a b
      simp only [rZ, srZ, MonoidHom.coe_mk, OneHom.coe_mk, DihedralGroup.sr_mul_sr, toAdd_mul,
        toAdd_inv, map_add, map_neg, sub_eq_neg_add]
    let θf : G → DihedralGroup 0 := fun g =>
      if hg : g ∈ Gp then rZ (φ' ⟨g, hg⟩) else srZ (φ' ⟨s⁻¹ * g, hsg g hg⟩)
    have θmul : ∀ g h, θf (g * h) = θf g * θf h := by
      intro g h
      by_cases hg : g ∈ Gp <;> by_cases hh : h ∈ Gp
      · have hgh : g * h ∈ Gp := Gp.mul_mem hg hh
        simp only [θf, dite_eq_left hg, dite_eq_left hh, dite_eq_left hgh, ← map_mul]
        rfl
      · have hgh : g * h ∉ Gp := fun h' => hh (by
          have := Gp.mul_mem (Gp.inv_mem hg) h'
          rwa [inv_mul_cancel_left] at this)
        simp only [θf, dite_eq_left hg, dite_eq_right hh, dite_eq_right hgh]
        rw [rsr]
        congr 1
        have e : (⟨s⁻¹ * (g * h), hsg _ hgh⟩ : Gp) =
            ⟨s⁻¹ * g * s⁻¹⁻¹, hconj s⁻¹ hsinv ⟨g, hg⟩⟩ * ⟨s⁻¹ * h, hsg h hh⟩ :=
          Subtype.ext (by simp only [Subgroup.coe_mul]; group)
        rw [e, map_mul, F₁ ⟨g, hg⟩, mul_comm]
      · have hgh : g * h ∉ Gp := fun h' => hg (by
          have := Gp.mul_mem h' (Gp.inv_mem hh)
          rwa [mul_inv_cancel_right] at this)
        simp only [θf, dite_eq_right hg, dite_eq_left hh, dite_eq_right hgh]
        rw [srr]
        congr 1
        have e : (⟨s⁻¹ * (g * h), hsg _ hgh⟩ : Gp) = ⟨s⁻¹ * g, hsg g hg⟩ * ⟨h, hh⟩ :=
          Subtype.ext (by simp only [Subgroup.coe_mul]; group)
        rw [e, map_mul]
      · have hgh : g * h ∈ Gp := by
          rw [hmem]
          calc g * h * c * (g * h)⁻¹ = g * (h * c * h⁻¹) * g⁻¹ := by group
            _ = (g * c * g⁻¹)⁻¹ := by rw [hinvConj h hh]; group
            _ = c := by rw [hinvConj g hg, inv_inv]
        simp only [θf, dite_eq_right hg, dite_eq_right hh, dite_eq_left hgh]
        rw [srsr]
        congr 1
        have e : (⟨g * h, hgh⟩ : Gp) = ⟨s * (s⁻¹ * g) * s⁻¹, hconj s hs ⟨s⁻¹ * g, hsg g hg⟩⟩ *
            ⟨s * s, hss⟩ * ⟨s⁻¹ * h, hsg h hh⟩ :=
          Subtype.ext (by simp only [Subgroup.coe_mul]; group)
        rw [e, map_mul, map_mul, F3, mul_one]
        congr 1
        exact F₂ ⟨s⁻¹ * g, hsg g hg⟩
    refine ⟨{ toFun := θf
              map_one' := by
                simp only [θf, dite_eq_left Gp.one_mem]
                exact (congrArg rZ (map_one φ')).trans (map_one rZ)
              map_mul' := θmul }, ?_, t.1, ?_⟩
    · apply (hker.image Gp.subtype).subset
      intro g hg
      change θf g = 1 at hg
      by_cases hgp : g ∈ Gp
      · refine ⟨⟨g, hgp⟩, ?_, rfl⟩
        simp only [θf, dite_eq_left hgp] at hg
        exact (hker' _).1 (rZ_eq_one hg)
      · simp only [θf, dite_eq_right hgp, srZ] at hg
        exact absurd hg (by rw [← DihedralGroup.r_zero]; exact fun h => by cases h)
    · change θf t.1 = DihedralGroup.r 1
      simp only [θf, dite_eq_left t.2]
      rw [show (⟨t.1, t.2⟩ : Gp) = t from rfl, ht, rZ_ofAdd_one]

end VirtuallyCyclic4

/-- **Infinite virtually cyclic groups map to `D_∞` with finite kernel**, hitting the unit
translation. -/
theorem exists_dihedral_hom_of_isVirtuallyCyclic (G : Type*) [Group G] [Group.IsVirtuallyCyclic G]
    [Infinite G] :
    ∃ θ : G →* DihedralGroup 0, (θ.ker : Set G).Finite ∧ ∃ t, θ t = DihedralGroup.r 1 := by
  obtain ⟨H, hcyc, hfi, hnorm⟩ :=
    Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal G
  obtain ⟨c', hc'⟩ := hcyc.exists_generator
  have hH : zpowers c'.1 = H := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩; exact H.zpow_mem c'.2 k
    · intro hx
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hc' ⟨x, hx⟩)
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  have hHinf : Infinite H := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Finite G := (Subgroup.finite_iff_finite_and_finiteIndex (H := H)).2 ⟨hfin, hfi⟩
    exact not_finite G
  have hc : ¬ IsOfFinOrder c'.1 := by
    intro h
    have hfin : Finite (zpowers c'.1) := by
      apply Nat.finite_of_card_ne_zero
      rw [Nat.card_zpowers]
      exact h.orderOf_pos.ne'
    rw [hH] at hfin
    exact not_finite H
  have hN : (zpowers c'.1).Normal := by rw [hH]; exact hnorm
  have : (zpowers c'.1).FiniteIndex := by rw [hH]; exact hfi
  exact exists_dihedral_hom hc hN

end VirtuallyCyclicGroups

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
