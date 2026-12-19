/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Defs
public import MathlibExt.GroupTheory.QuasivarietyMaximalSubquasivarietiesKourovka14Problem25
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Ring

/-!
# Bases of the quasi-identities of finite groups (Kourovka Notebook Problem 6.43)

Kourovka Problem 6.43 asks whether a uniform bound on the number of unknowns suffices
when axiomatizing the quasi-identities common to all finite groups. We construct a
counterexample for each proposed bound `m`.

We use triangular matrices with diagonal `(1,t,1)`. In a product of such groups over the rationals,
identify constant central entries of 2-adic norm at most one with the identity. Restrict the 2-adic
norms of the diagonals to be powers of two whose exponents are linear forms in `m + 1` parameters.
For any `m` elements there is a coordinate at which all their diagonals are 2-adic units. Reduction
there detects 2-integrality; reduction at large primes detects equality of any two coordinates of
a central element.

On the other hand, the diagonals can be chosen in pairs whose entries sum, over all pairs, to
`1/2` at every coordinate. This makes a transvection a product of commuting conjugates of its
square. In a finite group such an element has odd order and hence the same centralizer as its
square, which fails in our quotient.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 6.43 (D. M.
Smirnov) (not read; unverified). UnsolvedMath record UM-00700386 (`KOU-6.43`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Quasi-identities are `QuasiIdentity` of the Kourovka 14.25 module (premises and a conclusion, words
in `q.n` unknowns, each equation `u = v` written `u v⁻¹ = 1`). A basis in at most `m` variables is a
set `B` of quasi-identities in at most `m` unknowns, each true in all finite groups, such that every
group (in `Type`) satisfying `B` satisfies every quasi-identity true in all finite groups.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FiniteGroupsQuasiIdentityBasisKourovka6Problem43Wanted

open MathlibExt.GroupTheory.QuasivarietyMaximalSubquasivarietiesKourovka14Problem25Wanted
  (QuasiIdentity Models)

/-- Kourovka 6.43 (D. M. Smirnov): the quasi-identities holding in all finite groups have a basis in
finitely many variables: for some `m`, a set `B` of quasi-identities in at most `m` unknowns, each
holding in all finite groups, implies (in every group) every quasi-identity holding in all finite
groups. -/
def finiteGroupsQuasiIdentitiesBoundedVariableBasis : Prop :=
  ∃ (m : ℕ) (B : Set QuasiIdentity), (∀ q ∈ B, q.n ≤ m) ∧
    (∀ q ∈ B, ∀ (F : Type) [Group F] [Finite F], q.HoldsIn F) ∧
    ∀ (G : Type) [Group G], Models B G → ∀ q : QuasiIdentity,
      (∀ (F : Type) [Group F] [Finite F], q.HoldsIn F) → q.HoldsIn G

noncomputable section

-- Coordinates of the matrix with rows (1,x,z), (0,t,y), (0,0,1).
@[ext] private structure Tri (R : Type) [CommRing R] where
  t : Rˣ
  x : R
  y : R
  z : R

namespace Tri

variable {R S : Type} [CommRing R] [CommRing S]

private instance instOneTri : One (Tri R) := ⟨⟨1, 0, 0, 0⟩⟩
private instance instMulTri : Mul (Tri R) :=
  ⟨fun a b => ⟨a.t * b.t, b.x + a.x * b.t, a.y + a.t * b.y, a.z + b.z + a.x * b.y⟩⟩
private instance instInvTri : Inv (Tri R) :=
  ⟨fun a => ⟨a.t⁻¹, -a.x * ↑a.t⁻¹, -↑a.t⁻¹ * a.y, a.x * ↑a.t⁻¹ * a.y - a.z⟩⟩

private theorem one_def : (1 : Tri R) = ⟨1, 0, 0, 0⟩ := rfl
private theorem mul_def (a b : Tri R) :
    a * b = ⟨a.t * b.t, b.x + a.x * b.t, a.y + a.t * b.y, a.z + b.z + a.x * b.y⟩ := rfl
private theorem inv_def (a : Tri R) :
    a⁻¹ = ⟨a.t⁻¹, -a.x * ↑a.t⁻¹, -↑a.t⁻¹ * a.y, a.x * ↑a.t⁻¹ * a.y - a.z⟩ := rfl

private instance instGroupTri : Group (Tri R) where
  mul_assoc a b c := by ext1 <;> simp [mul_def, mul_assoc] <;> ring
  one_mul a := by simp [mul_def, one_def]
  mul_one a := by simp [mul_def, one_def]
  inv_mul_cancel a := by simp [mul_def, inv_def, one_def, mul_assoc]

private instance instFiniteTri [Finite R] : Finite (Tri R) :=
  Finite.of_injective (fun g : Tri R => (g.t, g.x, g.y, g.z)) (by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Tri.ext h.1 h.2.1 h.2.2.1 h.2.2.2)

private def central (r : R) : Tri R := ⟨1, 0, 0, r⟩

private def map (f : R →+* S) : Tri R →* Tri S where
  toFun a := ⟨Units.map f.toMonoidHom a.t, f a.x, f a.y, f a.z⟩
  map_one' := by simp [one_def]
  map_mul' a b := by simp [mul_def]

private theorem map_central (f : R →+* S) (r : R) : map f (central r) = central (f r) := by
  simp [map, central]

private def scale (d : R) : Tri R →* Tri R where
  toFun a := ⟨a.t, d * a.x, d * a.y, d ^ 2 * a.z⟩
  map_one' := by simp [one_def]
  map_mul' a b := by ext1 <;> simp [mul_def] <;> ring

private theorem scale_central (d r : R) : scale d (central r) = central (d ^ 2 * r) := by
  simp [scale, central]

-- Quotient by constant central entries from an additive subgroup.
private def diagonal (I : Type) (A : AddSubgroup R) : Subgroup (I → Tri R) where
  carrier := {x | ∃ r ∈ A, ∀ i, x i = central r}
  one_mem' := ⟨0, A.zero_mem, fun _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
    refine ⟨r + s, A.add_mem hr hs, fun i => ?_⟩
    simp [hx, hy, mul_def, central]
  inv_mem' := by
    rintro x ⟨r, hr, hx⟩
    refine ⟨-r, A.neg_mem hr, fun i => ?_⟩
    simp [hx, inv_def, central]

private instance instNormalDiagonal (I : Type) (A : AddSubgroup R) : (diagonal I A).Normal := by
  apply Subgroup.normal_of_le_center
  rintro x ⟨r, _, hx⟩
  refine Subgroup.mem_center_iff.mpr fun y => funext fun i => ?_
  simp [hx, central, mul_def, add_comm]

private theorem map_injective (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro a b h
  exact Tri.ext (Units.ext (hf (congrArg (fun g => (g.t : S)) h)))
    (hf (congrArg x h)) (hf (congrArg y h)) (hf (congrArg z h))

private theorem eq_of_reductions {p : ℕ} [Fact p.Prime] {a b : Tri ℤ_[p]}
    (h : ∀ k, map (PadicInt.toZModPow k) a = map (PadicInt.toZModPow k) b) : a = b := by
  apply Tri.ext
  · exact Units.ext (PadicInt.ext_of_toZModPow.mp fun k =>
      congrArg (fun g => (g.t : ZMod (p ^ k))) (h k))
  · exact PadicInt.ext_of_toZModPow.mp fun k => congrArg x (h k)
  · exact PadicInt.ext_of_toZModPow.mp fun k => congrArg y (h k)
  · exact PadicInt.ext_of_toZModPow.mp fun k => congrArg z (h k)

-- An assignment lifts to the integral triangular group as soon as each generator does.
private theorem integral_lift {p : ℕ} [Fact p.Prime] {J : Type} (f : FreeGroup J →* Tri ℚ_[p])
    (ht : ∀ j, ‖((f (FreeGroup.of j)).t : ℚ_[p])‖ = 1)
    (hx : ∀ j, ‖(f (FreeGroup.of j)).x‖ ≤ 1) (hy : ∀ j, ‖(f (FreeGroup.of j)).y‖ ≤ 1)
    (hz : ∀ j, ‖(f (FreeGroup.of j)).z‖ ≤ 1) :
    ∃ g : FreeGroup J →* Tri ℤ_[p], ∀ w, map PadicInt.Coe.ringHom (g w) = f w := by
  let t (j : J) : ℤ_[p] := ⟨(f (FreeGroup.of j)).t, (ht j).le⟩
  have hu (j : J) : IsUnit (t j) := PadicInt.isUnit_iff.mpr (ht j)
  let a (j : J) : Tri ℤ_[p] := ⟨(hu j).unit, ⟨_, hx j⟩, ⟨_, hy j⟩, ⟨_, hz j⟩⟩
  refine ⟨FreeGroup.lift a, ?_⟩
  suffices (map PadicInt.Coe.ringHom).comp (FreeGroup.lift a) = f from DFunLike.congr_fun this
  apply FreeGroup.ext_hom
  intro j
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  exact Tri.ext (Units.ext rfl) rfl rfl rfl

end Tri

open Tri Filter

private def integral : AddSubgroup ℚ :=
  (PadicInt.subring 2).toAddSubgroup.comap (Rat.castHom ℚ_[2]).toAddMonoidHom

private abbrev Valid (q : QuasiIdentity) :=
  ∀ (F : Type) [Group F] [Finite F], q.HoldsIn F

private theorem valid_hom {q : QuasiIdentity} (hq : Valid q) {F : Type} [Group F] [Finite F]
    (f : FreeGroup (Fin q.n) →* F) (h : ∀ w ∈ q.premises, f w = 1) : f q.conclusion = 1 := by
  have he (w) : f w = FreeGroup.lift (f ∘ FreeGroup.of) w := FreeGroup.lift_unique f (fun _ => rfl)
  rw [he]
  exact hq F _ fun w hw => (he w).symm.trans (h w hw)

-- Reduce modulo every power of p, killing the same central element in both coordinates.
private theorem integral_pair {p : ℕ} [Fact p.Prime] {q : QuasiIdentity} (hq : Valid q)
    (f : Bool → FreeGroup (Fin q.n) →* Tri ℤ_[p])
    (h : ∀ w ∈ q.premises, ∃ r, ∀ b, f b w = central r) :
    ∃ r, ∀ b, f b q.conclusion = central r := by
  have red (k : ℕ) : ∃ r, ∀ b, Tri.map (PadicInt.toZModPow k) (f b q.conclusion) = central r := by
    let D := diagonal Bool (⊤ : AddSubgroup (ZMod (p ^ k)))
    let g := MonoidHom.pi fun b => (Tri.map (PadicInt.toZModPow k)).comp (f b)
    have hD : g q.conclusion ∈ D := by
      rw [← QuotientGroup.eq_one_iff]
      apply valid_hom hq ((QuotientGroup.mk' D).comp g)
      intro w hw
      obtain ⟨r, hr⟩ := h w hw
      apply (QuotientGroup.eq_one_iff (N := D) (g w)).mpr
      exact ⟨PadicInt.toZModPow k r, AddSubgroup.mem_top _, fun b => by
        simp [g, hr, map_central]⟩
    obtain ⟨r, _, hr⟩ := hD
    exact ⟨r, hr⟩
  refine ⟨(f false q.conclusion).z, fun b => eq_of_reductions fun k => ?_⟩
  obtain ⟨r, hr⟩ := red k
  rw [hr, map_central, show PadicInt.toZModPow k (f false q.conclusion).z = r from
    congrArg Tri.z (hr false)]

private theorem large_prime_lift {J : Type} [Finite J] (f : FreeGroup J →* Tri ℚ) :
    ∀ᶠ p : ℕ in atTop, ∀ _ : Fact p.Prime, ∃ g : FreeGroup J →* Tri ℤ_[p],
      ∀ w, Tri.map PadicInt.Coe.ringHom (g w) = Tri.map (Rat.castHom ℚ_[p]) (f w) := by
  have bound (r : J → ℚ) : ∀ᶠ p : ℕ in atTop, ∀ j, ¬p ∣ (r j).den := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [eventually_gt_atTop (r j).den] with p hp
    exact fun h => hp.not_ge (Nat.le_of_dvd (r j).den_pos h)
  let a j := f (FreeGroup.of j)
  filter_upwards [bound (fun j => (a j).t), bound (fun j => ↑(a j).t⁻¹),
    bound (fun j => (a j).x), bound (fun j => (a j).y), bound (fun j => (a j).z)]
    with p ht hi hx hy hz
  intro hp
  refine integral_lift ((Tri.map (Rat.castHom ℚ_[p])).comp f) (fun j => ?_)
    (fun j => Padic.norm_rat_le_one (hx j)) (fun j => Padic.norm_rat_le_one (hy j))
    (fun j => Padic.norm_rat_le_one (hz j))
  change ‖((↑(a j).t : ℚ) : ℚ_[p])‖ = 1
  refine le_antisymm (Padic.norm_rat_le_one (ht j)) ?_
  have h := Padic.norm_rat_le_one (p := p) (hi j)
  rw [Units.val_inv_eq_inv_val, Rat.cast_inv, norm_inv] at h
  exact (inv_le_one₀ (norm_pos_iff.mpr (by exact_mod_cast (a j).t.ne_zero))).mp h

-- Two coordinates agree in the conclusion: a large prime makes both assignments integral.
private theorem rational_pair {q : QuasiIdentity} (hq : Valid q)
    (f : Bool → FreeGroup (Fin q.n) →* Tri ℚ)
    (h : ∀ w ∈ q.premises, ∃ r, ∀ b, f b w = central r) :
    ∃ r, ∀ b, f b q.conclusion = central r := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_all.mpr fun b => large_prime_lift (f b))
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes N
  let : Fact p.Prime := ⟨hp'⟩
  choose g hg using fun b => hN p hp b inferInstance
  have he : ∀ w ∈ q.premises, ∃ r, ∀ b, g b w = central r := by
    intro w hw
    obtain ⟨r, hr⟩ := h w hw
    refine ⟨(g false w).z, fun b => map_injective PadicInt.Coe.ringHom
      (fun _ _ => PadicInt.ext) ?_⟩
    rw [hg, hr, map_central, map_central]
    exact congrArg central (congrArg Tri.z ((hg false w).trans (by rw [hr, map_central]))).symm
  obtain ⟨s, hs⟩ := integral_pair hq g he
  have hh (b) := (hg b q.conclusion).symm.trans (by rw [hs, map_central])
  refine ⟨(f false q.conclusion).z, fun b => map_injective (Rat.castHom ℚ_[p])
    Rat.cast_injective ?_⟩
  rw [hh, map_central]
  exact congrArg central (congrArg Tri.z (hh false)).symm

-- After scaling by 2^k, reduction modulo 2^(2k) kills a central term precisely when
-- its original value was 2-integral.
private theorem scaled_central (k : ℕ) (a : Tri ℤ_[2]) (r : ℚ)
    (he : Tri.map PadicInt.Coe.ringHom a = central (((2 : ℚ_[2]) ^ k) ^ 2 * (r : ℚ_[2]))) :
    Tri.map (PadicInt.toZModPow (k * 2)) a = 1 ↔ r ∈ integral := by
  have hz : (a.z : ℚ_[2]) = (2 : ℚ_[2]) ^ (k * 2) * r := by
    rw [pow_mul]
    exact congrArg Tri.z he
  have ha : a = central a.z := by
    apply map_injective PadicInt.Coe.ringHom (fun _ _ => PadicInt.ext)
    rw [he, map_central, PadicInt.Coe.ringHom_apply, hz, pow_mul]
  have hinj : Function.Injective (central (R := ZMod (2 ^ (k * 2)))) := fun _ _ h =>
    congrArg Tri.z h
  rw [ha, map_central, show (1 : Tri (ZMod (2 ^ (k * 2)))) = central 0 from rfl,
    hinj.eq_iff,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  change (↑(2 : ℕ) : ℤ_[2]) ^ (k * 2) ∣ a.z ↔ ‖(r : ℚ_[2])‖ ≤ 1
  constructor
  · rintro ⟨u, hu⟩
    rw [hu, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, Nat.cast_ofNat] at hz
    rw [← mul_left_cancel₀ (pow_ne_zero _ (two_ne_zero : (2 : ℚ_[2]) ≠ 0)) hz]
    exact u.2
  · intro hr
    let u : ℤ_[2] := ⟨_, hr⟩
    refine ⟨u, PadicInt.ext ?_⟩
    change (a.z : ℚ_[2]) = ((↑((↑(2 : ℕ) : ℤ_[2]) ^ (k * 2) * u)) : ℚ_[2])
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, Nat.cast_ofNat]
    exact hz

private theorem integral_conclusion {q : QuasiIdentity} (hq : Valid q)
    (f : FreeGroup (Fin q.n) →* Tri ℚ) (ht : ∀ j, ‖((↑(f (FreeGroup.of j)).t : ℚ) : ℚ_[2])‖ = 1)
    (h : ∀ w ∈ q.premises, ∃ r ∈ integral, f w = central r)
    {r : ℚ} (hr : f q.conclusion = central r) : r ∈ integral := by
  let u := (Tri.map (Rat.castHom ℚ_[2])).comp f
  let a j := u (FreeGroup.of j)
  have small (v : Fin q.n → ℚ_[2]) (d : ℚ_[2]) (hd : ‖d‖ < 1) :
      ∀ᶠ k : ℕ in atTop, ∀ j, ‖d ^ k * v j‖ ≤ 1 := by
    refine eventually_all.mpr fun j => ?_
    have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hd).mul_const ‖v j‖
    rw [zero_mul] at htend
    simpa only [norm_mul, norm_pow] using htend.eventually_le_const zero_lt_one
  have htwo : ‖(2 : ℚ_[2])‖ < 1 := by simpa using Padic.norm_p_lt_one (p := 2)
  have hfour : ‖(2 : ℚ_[2]) ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) htwo (by decide)
  obtain ⟨k, hx, hy, hz⟩ := ((small (fun j => (a j).x) 2 htwo).and
    ((small (fun j => (a j).y) 2 htwo).and (small (fun j => (a j).z) (2 ^ 2) hfour))).exists
  obtain ⟨g, hg⟩ := integral_lift ((scale (2 ^ k)).comp u) ht hx hy (fun j => by
    change ‖((2 : ℚ_[2]) ^ k) ^ 2 * (a j).z‖ ≤ 1
    rw [pow_right_comm]
    exact hz j)
  have key (w) (s : ℚ) (hs : f w = central s) :
      Tri.map (PadicInt.toZModPow (k * 2)) (g w) = 1 ↔ s ∈ integral := by
    apply scaled_central
    simp only [hg, u, MonoidHom.comp_apply, hs, map_central, scale_central]
    rfl
  apply (key _ _ hr).mp
  apply valid_hom hq ((Tri.map (PadicInt.toZModPow (k * 2))).comp g)
  intro w hw
  obtain ⟨s, hs, he⟩ := h w hw
  exact (key w s he).mpr hs

-- The marked index allows one pair of diagonal entries to have sum 1/2 rather than zero.
private structure Coord (m : ℕ) where
  weight : Fin (m + 1) → ℤ
  mark : Fin (m + 1)
  high : 1 < weight mark

private abbrev Ambient (m : ℕ) := Coord m → Tri ℚ

private def admissible (m : ℕ) : Subgroup (Ambient m) where
  carrier := {x | ∃ L : (Fin (m + 1) → ℤ) →ₗ[ℤ] ℤ,
    ∀ i, ‖((↑(x i).t : ℚ) : ℚ_[2])‖ = (2 : ℝ) ^ L i.weight}
  one_mem' := ⟨0, fun i => by simp [one_def]⟩
  mul_mem' := by
    rintro x y ⟨L, hL⟩ ⟨M, hM⟩
    refine ⟨L + M, fun i => ?_⟩
    simp [mul_def, norm_mul, hL, hM, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  inv_mem' := by
    rintro x ⟨L, hL⟩
    exact ⟨-L, fun i => by simp [inv_def, Units.val_inv_eq_inv_val, hL, zpow_neg]⟩

private abbrev project (m : ℕ) := QuotientGroup.mk' (diagonal (Coord m) integral)

private abbrev witness (m : ℕ) := (admissible m).map (project m)

-- The common kernel of at most m forms has a nonzero integral point. Change its sign
-- if necessary and double it to get a marked coordinate of weight at least two.
private theorem unit_coordinate {m n : ℕ} (hn : n ≤ m) (x : Fin n → Ambient m)
    (hx : ∀ j, x j ∈ admissible m) : ∃ i, ∀ j, ‖((↑(x j i).t : ℚ) : ℚ_[2])‖ = 1 := by
  choose L hL using (show ∀ j, ∃ L : (Fin (m + 1) → ℤ) →ₗ[ℤ] ℤ,
    ∀ i, ‖((↑(x j i).t : ℚ) : ℚ_[2])‖ = (2 : ℝ) ^ L i.weight from hx)
  let f : (Fin (m + 1) → ℤ) →ₗ[ℤ] Fin n → ℤ := LinearMap.pi L
  have hf : ¬Function.Injective f := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at h
    omega
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨u, v, huv, hne⟩ := hf
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  obtain ⟨w, hw, hwj⟩ : ∃ w, f w = 0 ∧ 1 < w j := by
    rcases lt_or_gt_of_ne hj with h | h
    · exact ⟨v - u + (v - u), by simp [huv], by simp; omega⟩
    · exact ⟨u - v + (u - v), by simp [huv], by simp; omega⟩
  refine ⟨⟨w, j, hwj⟩, fun k => ?_⟩
  rw [hL]
  change (2 : ℝ) ^ (f w k) = 1
  simp [hw]

private theorem holds_small (m : ℕ) {q : QuasiIdentity} (hn : q.n ≤ m) (hq : Valid q) :
    q.HoldsIn (witness m) := by
  intro a ha
  choose x hx hxa using fun j => Subgroup.mem_map.mp (a j).property
  obtain ⟨i, hi⟩ := unit_coordinate hn x hx
  let f (s : Coord m) := (Pi.evalMonoidHom (fun _ => Tri ℚ) s).comp (FreeGroup.lift x)
  have lift_eq (w : FreeGroup (Fin q.n)) : project m (FreeGroup.lift x w) =
      (FreeGroup.lift a w).val := by
    have h : (project m).comp (FreeGroup.lift x) =
        (witness m).subtype.comp (FreeGroup.lift a) := by
      apply FreeGroup.ext_hom
      intro j
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact hxa j
    exact DFunLike.congr_fun h w
  have hp (w) (hw : w ∈ q.premises) : ∃ r ∈ integral, ∀ s, f s w = central r := by
    apply (QuotientGroup.eq_one_iff (N := diagonal (Coord m) integral) (FreeGroup.lift x w)).mp
    exact (lift_eq w).trans (congrArg Subtype.val (ha w hw))
  obtain ⟨r, hr⟩ : ∃ r, ∀ s, f s q.conclusion = central r := by
    refine ⟨(f i q.conclusion).z, fun s => ?_⟩
    have h (w) (hw : w ∈ q.premises) : ∃ r, ∀ b : Bool, f (if b then s else i) w = central r := by
      obtain ⟨r, _, he⟩ := hp w hw
      exact ⟨r, fun _ => he _⟩
    obtain ⟨r, he⟩ := rational_pair hq (fun b => f (if b then s else i)) h
    rw [show f i q.conclusion = central r from he false]
    exact he true
  have ht (j) : ‖((↑(f i (FreeGroup.of j)).t : ℚ) : ℚ_[2])‖ = 1 := by simp [f, hi]
  have hri : r ∈ integral := integral_conclusion hq (f i) ht (fun w hw => by
    obtain ⟨s, hs, he⟩ := hp w hw
    exact ⟨s, hs, he i⟩) (hr i)
  apply Subtype.ext
  rw [← lift_eq]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨r, hri, hr⟩

-- In a finite group a product of commuting conjugates of a² cannot have order larger
-- than that of a². If the product is a, then a is a power of a².
private theorem centralizer_finite {F I : Type} [Group F] [Finite F] (a b : F) (t : I → F)
    (l : List I) (hb : Commute (a ^ 2) b)
    (hc : ∀ i j, Commute (t i * a ^ 2 * (t i)⁻¹) (t j * a ^ 2 * (t j)⁻¹))
    (ha : (l.map (fun i => t i * a ^ 2 * (t i)⁻¹)).prod = a) : Commute a b := by
  let u i := t i * a ^ 2 * (t i)⁻¹
  have hpow (r : List I) : (r.map u).prod ^ orderOf (a ^ 2) = 1 := by
    induction r with
    | nil => simp
    | cons i r ih =>
      have hi : Commute (u i) (r.map u).prod := by
        apply Commute.list_prod_right
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        exact hc i j
      rw [List.map_cons, List.prod_cons, hi.mul_pow, ih, mul_one]
      simp [u, conj_pow, pow_orderOf_eq_one]
  have hp := hpow l
  change (l.map u).prod = a at ha
  rw [ha] at hp
  have hle : orderOf a ≤ orderOf (a ^ 2) :=
    Nat.le_of_dvd (orderOf_pos _) (orderOf_dvd_of_pow_eq_one hp)
  have hodd : ¬2 ∣ orderOf a := by
    intro h
    rw [orderOf_pow_of_dvd (by decide) h] at hle
    have := orderOf_pos a
    omega
  have he : (a ^ 2) ^ (orderOf a / 2 + 1) = a := by
    rw [← pow_mul, show 2 * (orderOf a / 2 + 1) = orderOf a + 1 by omega,
      pow_succ, pow_orderOf_eq_one, one_mul]
  exact he ▸ hb.pow_left (orderOf a / 2 + 1)

-- Encode the order argument as a single implication between finitely many word equations.
private theorem centralizer_rule {G I : Type} [Group G] [Finite I]
    (hG : ∀ q, Valid q → q.HoldsIn G) (a b : G) (t : I → G) (l : List I)
    (hb : Commute (a ^ 2) b)
    (hc : ∀ i j, Commute (t i * a ^ 2 * (t i)⁻¹) (t j * a ^ 2 * (t j)⁻¹))
    (ha : (l.map (fun i => t i * a ^ 2 * (t i)⁻¹)).prod = a) : Commute a b := by
  classical
  let _ := Fintype.ofFinite I
  let e := Fintype.equivFin (Bool ⊕ I)
  let A := FreeGroup.of (e (.inl false))
  let B := FreeGroup.of (e (.inl true))
  let T (i : I) := FreeGroup.of (e (.inr i))
  let U i := T i * A ^ 2 * (T i)⁻¹
  let C (ij : I × I) := U ij.1 * U ij.2 / (U ij.2 * U ij.1)
  let R := insert (A ^ 2 * B / (B * A ^ 2)) (insert ((l.map U).prod / A) (Set.range C))
  have hR : R.Finite := ((Set.finite_range _).insert _).insert _
  let q : QuasiIdentity := ⟨_, hR.toFinset.toList, A * B / (B * A)⟩
  have premises (H : Type) [Group H] (f : FreeGroup (Fin (Fintype.card (Bool ⊕ I))) →* H) :
      (∀ w ∈ q.premises, f w = 1) ↔ Commute (f A ^ 2) (f B) ∧
        (l.map (fun i => f (T i) * f A ^ 2 * (f (T i))⁻¹)).prod = f A ∧
        ∀ i j, Commute (f (T i) * f A ^ 2 * (f (T i))⁻¹)
          (f (T j) * f A ^ 2 * (f (T j))⁻¹) := by
    simp only [q, R, Finset.mem_toList, Set.Finite.mem_toFinset, Set.forall_mem_insert,
      Set.forall_mem_range]
    simp [C, U, Commute, SemiconjBy, map_list_prod, Function.comp_def, div_eq_one]
  have hq : Valid q := by
    intro F _ _ x hx
    let f := FreeGroup.lift x
    obtain ⟨hb', ha', hc'⟩ := (premises F f).mp hx
    change f (A * B / (B * A)) = 1
    rw [map_div, map_mul, map_mul, div_eq_one]
    exact (centralizer_finite _ _ _ l hb' hc' ha').eq
  let x := (Sum.elim (fun c : Bool => if c then b else a) t) ∘ e.symm
  let f := FreeGroup.lift x
  have hA : f A = a := by simp [f, x, A]
  have hB : f B = b := by simp [f, x, B]
  have hT (i) : f (T i) = t i := by simp [f, x, T]
  have h : f (A * B / (B * A)) = 1 := by
    apply hG q hq x
    apply (premises G f).mpr
    simp only [hA, hB, hT]
    exact ⟨hb, ha, hc⟩
  rw [map_div, map_mul, map_mul, div_eq_one, hA, hB] at h
  exact h

private abbrev Index (m : ℕ) := Fin (m + 1) × Bool

-- Both entries of each pair have norm 2^weight, even at the marked index: there
-- 1/2 has strictly smaller norm than the term from which it is subtracted.
private def entry {m : ℕ} (i : Coord m) (j : Index m) : ℚ :=
  let s := (2 : ℚ) ^ (-i.weight j.1)
  if j.2 then s else (if i.mark = j.1 then 1 / 2 else 0) - s

private theorem half_norm : ‖((1 / 2 : ℚ) : ℚ_[2])‖ = 2 := by
  have h : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
  simp [h]

private theorem entry_norm {m : ℕ} (i : Coord m) (j : Index m) :
    ‖(entry i j : ℚ_[2])‖ = (2 : ℝ) ^ i.weight j.1 := by
  let s := (2 : ℚ) ^ (-i.weight j.1)
  have hs : ‖(s : ℚ_[2])‖ = (2 : ℝ) ^ i.weight j.1 := by
    have h : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
    simp [s, norm_zpow, h, zpow_neg]
  unfold entry
  split
  · exact hs
  split
  · next h =>
      rw [← hs]
      symm
      apply Padic.norm_eq_of_norm_add_lt_left
      rw [Rat.cast_sub, add_sub_cancel, half_norm, hs]
      have hh : 1 < i.weight j.1 := h ▸ i.high
      simpa using zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hh
  · simpa [s] using hs

private def unitEntry {m : ℕ} (i : Coord m) (j : Index m) : ℚˣ :=
  Units.mk0 (entry i j) (by
    intro h
    have hn := entry_norm i j
    rw [h, Rat.cast_zero, norm_zero] at hn
    exact (zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) hn.symm)

private theorem entry_sum {m : ℕ} (i : Coord m) : ∑ j : Index m, entry i j = 1 / 2 := by
  rw [Fintype.sum_prod_type]
  simp [entry]

private def upper {m : ℕ} (y : Coord m → ℚ) : Ambient m := fun i => ⟨1, 0, y i, 0⟩

private def root {m : ℕ} (y : Coord m → ℚ) : witness m :=
  ⟨project m (upper y), Subgroup.mem_map.mpr ⟨upper y, ⟨0, by simp [upper]⟩, rfl⟩⟩

private theorem root_mul {m : ℕ} (y z : Coord m → ℚ) : root y * root z = root (y + z) := by
  apply Subtype.ext
  change project m (upper y) * project m (upper z) = project m (upper (y + z))
  rw [← map_mul]
  exact congrArg (project m) (funext fun i => by simp [upper, mul_def])

private def conjugator {m : ℕ} (j : Index m) : witness m :=
  let t : Ambient m := fun i => ⟨unitEntry i j, 0, 0, 0⟩
  ⟨project m t, Subgroup.mem_map.mpr ⟨t, ⟨LinearMap.proj j.1, fun i => entry_norm i j⟩, rfl⟩⟩

private theorem conjugate_root {m : ℕ} (j : Index m) :
    conjugator j * root (1 : Coord m → ℚ) ^ 2 * (conjugator j)⁻¹ =
      root (fun i => 2 * entry i j) := by
  rw [pow_two, root_mul]
  apply Subtype.ext
  let t : Ambient m := fun i => ⟨unitEntry i j, 0, 0, 0⟩
  change project m t * project m (upper (1 + 1)) * (project m t)⁻¹ =
    project m (upper (fun i => 2 * entry i j))
  rw [← map_inv, ← map_mul, ← map_mul]
  apply congrArg (project m)
  funext i
  norm_num [t, upper, mul_def, inv_def, unitEntry, mul_comm]

private theorem product_roots {m : ℕ} (l : List (Index m)) :
    (l.map (fun j => root (fun i => 2 * entry i j))).prod =
      root (fun i => 2 * (l.map (entry i)).sum) := by
  induction l with
  | nil =>
    apply Subtype.ext
    change (1 : (Ambient m) ⧸ diagonal (Coord m) integral) =
      project m (upper (fun i => 2 * (([] : List (Index m)).map (entry i)).sum))
    rw [← map_one (project m)]
    exact congrArg (project m) (funext fun i => by simp [upper, one_def])
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, ih, root_mul]
    exact congrArg root (funext fun i => by simp [mul_add])

private def cross (m : ℕ) : Ambient m := fun _ => ⟨1, 1 / 2, 0, 0⟩

private def other (m : ℕ) : witness m :=
  ⟨project m (cross m), Subgroup.mem_map.mpr ⟨cross m, ⟨0, by simp [cross]⟩, rfl⟩⟩

private theorem commute_iff (m : ℕ) (y : ℚ) :
    Commute (root (fun _ : Coord m => y)) (other m) ↔ (1 / 2 : ℚ) * y ∈ integral := by
  let u := upper (fun _ : Coord m => y)
  unfold Commute SemiconjBy
  rw [← Subtype.val_inj]
  change project m u * project m (cross m) = project m (cross m) * project m u ↔ _
  rw [← map_mul, ← map_mul, eq_comm]
  refine (QuotientGroup.eq_iff_div_mem (N := diagonal (Coord m) integral)
    (x := cross m * u) (y := u * cross m)).trans ?_
  have he (i : Coord m) : ((cross m * u) / (u * cross m)) i = central ((1 / 2 : ℚ) * y) := by
    simp [div_eq_mul_inv, u, cross, upper, mul_def, inv_def, central]
  constructor
  · rintro ⟨r, hr, h⟩
    let i : Coord m := ⟨fun _ => 2, 0, by decide⟩
    have hr' : (1 / 2 : ℚ) * y = r := congrArg Tri.z ((he i).symm.trans (h i))
    exact hr'.symm ▸ hr
  · exact fun h => ⟨_, h, he⟩

private theorem fails_rule (m : ℕ) (hG : ∀ q, Valid q → q.HoldsIn (witness m)) : False := by
  let a := root (1 : Coord m → ℚ)
  have hb : Commute (a ^ 2) (other m) := by
    rw [show a ^ 2 = root (fun _ : Coord m => 1 + 1) by rw [pow_two]; exact root_mul _ _,
      commute_iff]
    change ‖(((1 / 2 : ℚ) * (1 + 1) : ℚ) : ℚ_[2])‖ ≤ 1
    norm_num
  have hc (i j : Index m) : Commute (conjugator i * a ^ 2 * (conjugator i)⁻¹)
      (conjugator j * a ^ 2 * (conjugator j)⁻¹) := by
    unfold a Commute SemiconjBy
    rw [conjugate_root, conjugate_root, root_mul, root_mul, add_comm]
  let l : List (Index m) := Finset.univ.toList
  have ha : (l.map (fun j => conjugator j * a ^ 2 * (conjugator j)⁻¹)).prod = a := by
    unfold a
    simp_rw [conjugate_root]
    rw [product_roots]
    apply congrArg root
    funext i
    simp [l, entry_sum]
  have h := (commute_iff m 1).mp (centralizer_rule hG a (other m) conjugator l hb hc ha)
  rw [mul_one] at h
  change ‖((1 / 2 : ℚ) : ℚ_[2])‖ ≤ 1 at h
  rw [half_norm] at h
  norm_num at h

end

/-- **The quasi-identities of finite groups have no basis in finitely many variables.**
For every nonnegative integer $m$, even the set of all quasi-identities in at most $m$ variables
valid in every finite group fails to imply, over groups, all the quasi-identities valid in every
finite group. Thus no subset of these bounded-variable implications is a basis. Here a
quasi-identity asserts that whenever a finite list of group words evaluates to the identity,
another specified word does too, for every assignment of the variables.

This gives a negative answer to
[Kourovka Problem 6.43](finite-groups-quasi-identities-bounded-v.md), attributed to
A. K. Rumyantsev.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 6.43
(D. M. Smirnov) (not read; unverified); resolution: A. K. Rumyantsev, Quasiidentities of finite
groups, Algebra and Logic 19 (1980), 297-311, https://doi.org/10.1007/BF01674472
(not read; unverified).
-/
public theorem finiteGroupsQuasiIdentitiesBoundedVariableBasis_refuted :
    ¬ finiteGroupsQuasiIdentitiesBoundedVariableBasis := by
  rintro ⟨m, B, bound, valid, basis⟩
  have hB : Models B (witness m) := fun q hq => holds_small m (bound q hq) (valid q hq)
  exact fails_rule m (basis _ hB)

end MathlibExt.GroupTheory.FiniteGroupsQuasiIdentityBasisKourovka6Problem43Wanted
