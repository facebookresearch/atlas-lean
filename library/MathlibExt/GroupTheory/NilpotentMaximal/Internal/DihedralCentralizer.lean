/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.PrimeDegree
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.NumberTheory.LegendreSymbol.Basic
import MathlibExt.GroupTheory.DicksonPGL2Wild

/-!
# Identification on the projective line
-/

namespace NilpotentMaximal.Internal

open SimplyReducible (rep deg)

/-! ## Affine transformations of the projective line -/

open OnePoint

namespace ProjLine

/- A faithful action on the projective line over `ZMod p`, with a translation `x` and an element
`w` that interchanges `∞` and `0`. -/
structure Pre {p : ℕ} {G : Type*} [Group G] (ρ : G →* Equiv.Perm (OnePoint (ZMod p)))
    (x w : G) : Prop where
  inj : Function.Injective ρ
  xinf : ρ x ∞ = ∞
  xcoe : ∀ t : ZMod p, ρ x (t : OnePoint (ZMod p)) = ((t + 1 : ZMod p) : OnePoint (ZMod p))
  aff : ∀ g, ρ g ∞ = ∞ → ∃ i : ℕ, g * x * g⁻¹ = x ^ i
  card : 2 * Nat.card G = p * (p ^ 2 - 1)
  winf : ρ w ∞ = ((0 : ZMod p) : OnePoint (ZMod p))
  wzero : ρ w ((0 : ZMod p) : OnePoint (ZMod p)) = ∞

/- The data that identify the group: the element `w` is an involution and inverts the common
stabilizer of `∞` and `0`. -/
structure Data {p : ℕ} {G : Type*} [Group G] (ρ : G →* Equiv.Perm (OnePoint (ZMod p)))
    (x w : G) : Prop extends Pre ρ x w where
  wsq : w * w = 1
  winv : ∀ g, ρ g ∞ = ∞ → ρ g ((0 : ZMod p) : OnePoint (ZMod p))
      = ((0 : ZMod p) : OnePoint (ZMod p)) →
    w * g * w⁻¹ = g⁻¹

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
  {ρ : G →* Equiv.Perm (OnePoint (ZMod p))} {x w : G}

omit hp [Finite G] in
lemma Pre.xpow_inf (D : Pre ρ x w) (n : ℕ) : ρ (x ^ n) ∞ = ∞ := by
  rw [map_pow]
  exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self D.xinf n

omit [Finite G] in
lemma Pre.xpow_coe (D : Pre ρ x w) (n : ℕ) (t : ZMod p) :
    ρ (x ^ n) (t : OnePoint (ZMod p)) = ((t + n : ZMod p) : OnePoint (ZMod p)) := by
  have h : Function.Semiconj (fun u : ZMod p ↦ (u : OnePoint (ZMod p))) (· + 1) (ρ x) :=
    fun u ↦ (D.xcoe u).symm
  rw [map_pow, Equiv.Perm.coe_pow]
  simpa only [add_right_iterate_apply, nsmul_one] using (h.iterate_right n t).symm

omit hp in
lemma coe_inj' {a b : ZMod p} : (a : OnePoint (ZMod p)) = b ↔ a = b := OnePoint.coe_eq_coe

omit [Finite G] in
/- Elements fixing `∞` act by affine maps. -/
lemma Pre.affine (D : Pre ρ x w) {g : G} (hg : ρ g ∞ = ∞) :
    ∃ a b : ZMod p, a ≠ 0 ∧ ∀ t : ZMod p, ρ g (t : OnePoint (ZMod p)) =
      ((a * t + b : ZMod p) : OnePoint (ZMod p)) := by
  obtain ⟨i, hi⟩ := D.aff g hg
  have hne : ∀ t : ZMod p, ρ g (t : OnePoint (ZMod p)) ≠ ∞ := by
    intro t ht
    rw [← hg] at ht
    exact OnePoint.coe_ne_infty t ((ρ g).injective ht)
  obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.mp (hne 0)
  have hstep : ∀ n : ℕ, ρ g ((n : ZMod p) : OnePoint (ZMod p)) =
      ((i * n + b : ZMod p) : OnePoint (ZMod p)) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, ← hb, mul_zero, zero_add]
    | succ n ih =>
      have h1 : g * x = x ^ i * g := by rw [← hi]; group
      have h2 : ρ (g * x) ((n : ZMod p) : OnePoint (ZMod p)) =
          ρ (x ^ i * g) ((n : ZMod p) : OnePoint (ZMod p)) := by rw [h1]
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        D.xcoe, ih, D.xpow_coe] at h2
      rw [Nat.cast_succ, h2]
      congr 1; ring
  have hall : ∀ t : ZMod p, ρ g (t : OnePoint (ZMod p)) =
      ((i * t + b : ZMod p) : OnePoint (ZMod p)) := by
    intro t
    have := hstep t.val
    rwa [ZMod.natCast_zmod_val] at this
  refine ⟨i, b, ?_, hall⟩
  intro h0
  have h1 := hall 0
  have h2 := hall 1
  rw [h0, zero_mul] at h1 h2
  have := (ρ g).injective (h1.trans h2.symm)
  exact zero_ne_one (coe_inj'.mp this)

/- The stabilizer of the two points `∞` and `0`. -/
def stab (ρ : G →* Equiv.Perm (OnePoint (ZMod p))) : Subgroup G where
  carrier := {g | ρ g ∞ = ∞ ∧ ρ g ((0 : ZMod p) : OnePoint (ZMod p))
      = ((0 : ZMod p) : OnePoint (ZMod p))}
  mul_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [Set.mem_ofPred_eq, map_mul, Equiv.Perm.mul_apply]
    rw [h3, h4]
    exact ⟨h1, h2⟩
  one_mem' := by simp
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq, map_inv]
    exact ⟨by rw [Equiv.Perm.inv_eq_iff_eq, h1], by rw [Equiv.Perm.inv_eq_iff_eq, h2]⟩

omit [Finite G] in
lemma mem_stab {g : G} : g ∈ stab ρ ↔ ρ g ∞ = ∞ ∧
    ρ g ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : ZMod p) : OnePoint (ZMod p)) := Iff.rfl

omit [Finite G] in
lemma Pre.linear (D : Pre ρ x w) {g : G} (hg : g ∈ stab ρ) :
    ∃ a : ZMod p, a ≠ 0 ∧ ∀ t : ZMod p, ρ g (t : OnePoint (ZMod p)) =
      ((a * t : ZMod p) : OnePoint (ZMod p)) := by
  obtain ⟨a, b, ha, h⟩ := D.affine hg.1
  have h0 := h 0
  rw [hg.2, mul_zero, zero_add] at h0
  have hb : b = 0 := (coe_inj'.mp h0).symm
  refine ⟨a, ha, fun t ↦ ?_⟩
  rw [h t, hb, add_zero]

omit [Finite G] in
/- The two point stabilizer has order `(p - 1) / 2`. -/
lemma Pre.card_stab (D : Pre ρ x w) : 2 * Nat.card (stab ρ) = p - 1 := by
  classical
  let _ : MulAction G (OnePoint (ZMod p)) := MulAction.compHom _ ρ
  have hsmul : ∀ (g : G) (u : OnePoint (ZMod p)), g • u = ρ g u := fun g u ↦ rfl
  let z : OnePoint (ZMod p) × OnePoint (ZMod p) := (∞, ((0 : ZMod p) : OnePoint (ZMod p)))
  have hstab : MulAction.stabilizer G z = stab ρ := by
    ext g
    rw [MulAction.mem_stabilizer_iff, mem_stab]
    change (g • ∞, g • _) = _ ↔ _
    rw [Prod.mk.injEq]
    rfl
  have horb : MulAction.orbit G z = {u | u.1 ≠ u.2} := by
    ext ⟨u, v⟩
    rw [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, hg⟩
      have h1 : g • (∞ : OnePoint (ZMod p)) = u := congrArg Prod.fst hg
      have h2 : g • ((0 : ZMod p) : OnePoint (ZMod p)) = v := congrArg Prod.snd hg
      rw [← h1, ← h2]
      intro h3
      exact OnePoint.infty_ne_coe _ ((MulAction.injective g) h3)
    · intro huv
      -- Choose an element that moves `∞` to `u`
      have hu : ∃ g1 : G, ρ g1 ∞ = u := by
        by_cases h1 : u = ∞
        · exact ⟨1, by simp [h1]⟩
        · obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.mp h1
          refine ⟨x ^ c.val * w, ?_⟩
          rw [map_mul, Equiv.Perm.mul_apply, D.winf, D.xpow_coe, zero_add,
            ZMod.natCast_zmod_val, hc]
      obtain ⟨g1, hg1⟩ := hu
      have hv : (ρ g1)⁻¹ v ≠ ∞ := by
        intro h2
        rw [Equiv.Perm.inv_eq_iff_eq, hg1] at h2
        exact huv h2.symm
      obtain ⟨i, hi⟩ := OnePoint.ne_infty_iff_exists.mp hv
      refine ⟨g1 * x ^ i.val, ?_⟩
      change (_ • ∞, _ • _) = _
      rw [hsmul, hsmul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, D.xpow_inf, hg1,
        D.xpow_coe, zero_add, ZMod.natCast_zmod_val, hi]
      exact Prod.ext rfl ((ρ g1).apply_symm_apply v)
  have hcard : Nat.card (MulAction.orbit G z) * Nat.card (MulAction.stabilizer G z) =
      Nat.card G := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G z)
  have hp1 : Nat.card (OnePoint (ZMod p)) = p + 1 := by
    rw [show Nat.card (OnePoint (ZMod p)) = Nat.card (Option (ZMod p)) from rfl, Finite.card_option,
      Nat.card_zmod]
  have : Fintype (OnePoint (ZMod p)) := Fintype.ofFinite _
  have hoff : Nat.card (MulAction.orbit G z) = (p + 1) * p := by
    rw [horb]
    have e1 : {u : OnePoint (ZMod p) × OnePoint (ZMod p) | u.1 ≠ u.2} =
        ((Finset.univ : Finset (OnePoint (ZMod p))).offDiag : Set _) := by
      ext u; simp
    rw [e1, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.offDiag_card, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hp1]
    have : (p + 1) * (p + 1) = (p + 1) * p + (p + 1) := by ring
    omega
  rw [hstab] at hcard
  have hcard' : (p + 1) * p * Nat.card (stab ρ) = Nat.card G := by
    rw [← hoff]
    exact hcard
  have h1 := D.card
  rw [← hcard'] at h1
  have hp1 := hp.out.one_lt
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have h2 : p ^ 2 - 1 = (p + 1) * m := by
    rw [hm]
    have : (m + 1) ^ 2 = (m + 1 + 1) * m + 1 := by ring
    omega
  rw [h2] at h1
  have h3 : (p + 1) * p * (2 * Nat.card (stab ρ)) = (p + 1) * p * m := by
    calc _ = 2 * ((p + 1) * p * Nat.card (stab ρ)) := by ring
      _ = p * ((p + 1) * m) := h1
      _ = _ := by ring
  have h4 := Nat.eq_of_mul_eq_mul_left (by positivity) h3
  omega

omit [Finite G] in
/- The multiplications in the group are those by nonzero squares. -/
lemma Pre.isSquare_iff (D : Pre ρ x w) {a : ZMod p} (ha : a ≠ 0) :
    IsSquare a ↔ ∃ g ∈ stab ρ, ∀ t : ZMod p, ρ g (t : OnePoint (ZMod p)) =
      ((a * t : ZMod p) : OnePoint (ZMod p)) := by
  classical
  choose f hf0 hf using fun g : stab ρ ↦ D.linear g.2
  let φ : stab ρ →* (ZMod p)ˣ := MonoidHom.mk' (fun g ↦ Units.mk0 (f g) (hf0 g)) (by
    intro g g'
    ext
    simp only [Units.val_mk0, Units.val_mul]
    have h1 := hf (g * g') 1
    rw [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, hf, hf, mul_one, mul_one] at h1
    exact (coe_inj'.mp h1).symm)
  have hφ : ∀ g, ((φ g : (ZMod p)ˣ) : ZMod p) = f g := fun g ↦ rfl
  have hinj : Function.Injective φ := by
    intro g g' hgg
    have h1 : f g = f g' := by rw [← hφ, hgg, hφ]
    apply Subtype.ext
    apply D.inj
    ext u
    induction u using OnePoint.rec with
    | infty => rw [g.2.1, g'.2.1]
    | coe t => rw [hf, hf, h1]
  have hcard : 2 * Nat.card φ.range = p - 1 := by
    rw [← D.card_stab, Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]
  have hidx : φ.range.index = 2 := by
    have h1 := Subgroup.card_mul_index φ.range
    rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units, ← hcard, mul_comm] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
  constructor
  · rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := by rintro rfl; exact ha (by rw [hu, mul_zero])
    obtain ⟨g, hg⟩ := Subgroup.sq_mem_of_index_two hidx (Units.mk0 u hu0)
    refine ⟨g, g.2, fun t ↦ ?_⟩
    have h1 : f g = a := by
      rw [← hφ, hg]
      simp [hu, sq]
    rw [hf, h1]
  · rintro ⟨g, hg, h⟩
    have h1 : f ⟨g, hg⟩ = a := by
      have h2 := hf ⟨g, hg⟩ 1
      rw [h 1, mul_one, mul_one] at h2
      exact (coe_inj'.mp h2).symm
    rw [ZMod.euler_criterion p ha, ← h1, ← hφ, ← Units.val_pow_eq_pow_val, ← map_pow]
    have h2 : p / 2 = Nat.card (stab ρ) := by have := D.card_stab; omega
    rw [h2, pow_card_eq_one', map_one, Units.val_one]

end ProjLine

/-! ## The permutation exchanging zero and infinity -/

open OnePoint

namespace ProjLine

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
  {ρ : G →* Equiv.Perm (OnePoint (ZMod p))} {x w : G}

omit [Finite G] in
lemma isSquare_mul_iff {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hp2 : p ≠ 2) :
    IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  rw [ZMod.euler_criterion p ha, ZMod.euler_criterion p hb,
    ZMod.euler_criterion p (mul_ne_zero ha hb),
    mul_pow]
  have hne : (-1 : ZMod p) ≠ 1 := by
    have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.out.two_le hp2.symm⟩
    exact ZMod.neg_one_ne_one
  rcases ZMod.pow_div_two_eq_neg_one_or_one p ha with h1 | h1 <;>
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hb with h2 | h2 <;> rw [h1, h2] <;> simp [hne]

omit [Finite G] in
lemma Data.exists_fun (D : Data ρ x w) : ∃ W : ZMod p → ZMod p, ∀ t, t ≠ 0 → W t ≠ 0 ∧
    ρ w (t : OnePoint (ZMod p)) = ((W t : ZMod p) : OnePoint (ZMod p)) := by
  have h1 : ∀ t : ZMod p, t ≠ 0 → ∃ u : ZMod p, u ≠ 0 ∧
      ρ w (t : OnePoint (ZMod p)) = ((u : ZMod p) : OnePoint (ZMod p)) := by
    intro t ht
    have h2 : ρ w (t : OnePoint (ZMod p)) ≠ ∞ := by
      rw [← D.wzero]
      intro h
      exact ht (coe_inj'.mp ((ρ w).injective h))
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp h2
    refine ⟨u, ?_, hu.symm⟩
    rintro rfl
    rw [← D.winf] at hu
    exact OnePoint.infty_ne_coe t ((ρ w).injective hu)
  choose! W hW using h1
  exact ⟨W, hW⟩

variable {W : ZMod p → ZMod p}

omit [Finite G] in
lemma Data.fun_fun (D : Data ρ x w)
    (hW : ∀ t, t ≠ 0 → W t ≠ 0 ∧ ρ w (t : OnePoint (ZMod p)) = ((W t : ZMod p) : OnePoint (ZMod p)))
    {t : ZMod p} (ht : t ≠ 0) : W (W t) = t := by
  have h1 : ρ (w * w) (t : OnePoint (ZMod p)) = t := by rw [D.wsq, map_one]; rfl
  rw [map_mul, Equiv.Perm.mul_apply, (hW t ht).2, (hW _ (hW t ht).1).2] at h1
  exact coe_inj'.mp h1

omit [Finite G] in
/- The function `W` is semi-invariant under multiplication by squares. -/
lemma Data.fun_mul (D : Data ρ x w)
    (hW : ∀ t, t ≠ 0 → W t ≠ 0 ∧ ρ w (t : OnePoint (ZMod p)) = ((W t : ZMod p) : OnePoint (ZMod p)))
    {a t : ZMod p} (ha : a ≠ 0) (hsq : IsSquare a) (ht : t ≠ 0) : a * W (a * t) = W t := by
  obtain ⟨g, hg, h⟩ := (D.isSquare_iff ha).mp hsq
  have h1 : g * w * g = w := by
    have h2 := D.winv g hg.1 hg.2
    have h3 : w * g = g⁻¹ * w := by rw [← h2]; group
    rw [mul_assoc, h3]; group
  have h2 : ρ (g * w * g) (t : OnePoint (ZMod p)) = ρ w t := by rw [h1]
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h,
    (hW _ (mul_ne_zero ha ht)).2, h, (hW t ht).2] at h2
  exact coe_inj'.mp h2

omit [Finite G] in
/- The relation that comes from the decomposition of `w x ^ b w`. -/
lemma Data.identity (D : Data ρ x w)
    (hW : ∀ t, t ≠ 0 → W t ≠ 0 ∧ ρ w (t : OnePoint (ZMod p)) = ((W t : ZMod p) : OnePoint (ZMod p)))
    {b : ZMod p} (hb : b ≠ 0) : ∃ a : ZMod p, a ≠ 0 ∧ IsSquare a ∧ a * W (-W (-b)) = -W b ∧
      ∀ s, s ≠ 0 → s + W (-b) ≠ 0 → W (W (s + W (-b)) + b) = a * W s + W b := by
  have hb' : -b ≠ 0 := neg_ne_zero.mpr hb
  set d := W b with hd
  set f := W (-b) with hf
  have hd0 : d ≠ 0 := (hW b hb).1
  have hf0 : f ≠ 0 := (hW (-b) hb').1
  -- translations
  have hτ : ∀ c : ZMod p, ∃ y : G, ρ y ∞ = ∞ ∧ ∀ t : ZMod p, ρ y (t : OnePoint (ZMod p)) =
      ((t + c : ZMod p) : OnePoint (ZMod p)) := fun c ↦
    ⟨x ^ c.val, D.xpow_inf _, fun t ↦ by rw [D.xpow_coe, ZMod.natCast_zmod_val]⟩
  obtain ⟨yb, hyb1, hyb2⟩ := hτ b
  obtain ⟨yd, hyd1, hyd2⟩ := hτ (-d)
  obtain ⟨yf, hyf1, hyf2⟩ := hτ f
  have hwb : ρ w (b : OnePoint (ZMod p)) = (d : OnePoint (ZMod p)) := (hW b hb).2
  have hwf : ρ w (f : OnePoint (ZMod p)) = ((-b : ZMod p) : OnePoint (ZMod p)) := by
    rw [(hW f hf0).2, hf, D.fun_fun hW hb']
  have hm : yd * (w * yb * w) * yf * w ∈ stab ρ := by
    rw [mem_stab]
    simp only [map_mul, Equiv.Perm.mul_apply]
    constructor
    · rw [D.winf, hyf2, zero_add, hwf, hyb2, neg_add_cancel, D.wzero, hyd1]
    · rw [D.wzero, hyf1, D.winf, hyb2, zero_add, hwb, hyd2, add_neg_cancel]
  obtain ⟨a, ha, h⟩ := D.linear hm
  have hsq : IsSquare a := (D.isSquare_iff ha).mpr ⟨_, hm, h⟩
  -- the value of `w yb w` at `s + f`
  have hval : ∀ s : ZMod p, s ≠ 0 → ρ (w * yb * w) ((s + f : ZMod p) : OnePoint (ZMod p)) =
      ((a * W s + d : ZMod p) : OnePoint (ZMod p)) := by
    intro s hs
    have h1 := h (W s)
    simp only [map_mul, Equiv.Perm.mul_apply] at h1
    rw [(hW _ (hW s hs).1).2, D.fun_fun hW hs, hyf2] at h1
    have h2 : ρ yd ((a * W s + d : ZMod p) : OnePoint (ZMod p)) =
        ((a * W s : ZMod p) : OnePoint (ZMod p)) := by
      rw [hyd2, add_neg_cancel_right]
    rw [← h2] at h1
    simp only [map_mul, Equiv.Perm.mul_apply]
    exact (ρ yd).injective h1
  refine ⟨a, ha, hsq, ?_, fun s hs hsf ↦ ?_⟩
  · have h1 := hval (-f) (neg_ne_zero.mpr hf0)
    rw [neg_add_cancel] at h1
    simp only [map_mul, Equiv.Perm.mul_apply] at h1
    rw [D.wzero, hyb1, D.winf] at h1
    have h2 := coe_inj'.mp h1
    linear_combination -h2
  · have h1 := hval s hs
    simp only [map_mul, Equiv.Perm.mul_apply] at h1
    rw [(hW _ hsf).2, hyb2] at h1
    have hne : W (s + f) + b ≠ 0 := by
      intro h0
      have h2 : W (s + f) = -b := by linear_combination h0
      have h3 : W (W (s + f)) = f := by rw [h2]
      rw [D.fun_fun hW hsf] at h3
      exact hs (by linear_combination h3)
    rw [(hW _ hne).2] at h1
    exact coe_inj'.mp h1

omit [Finite G] in
/- For a prime `p ≠ 2` there is a nonsquare `n` with `n - 1` a nonzero square. -/
lemma exists_nonsquare (hp2 : p ≠ 2) :
    ∃ y : ZMod p, y ≠ 0 ∧ IsSquare y ∧ y + 1 ≠ 0 ∧ ¬ IsSquare (y + 1) := by
  classical
  by_contra hcon
  push Not at hcon
  -- then every natural number is a square
  have hall : ∀ n : ℕ, IsSquare (n : ZMod p) := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      rw [Nat.cast_succ]
      by_cases h0 : (n : ZMod p) = 0
      · rw [h0, zero_add]; exact ⟨1, by simp⟩
      · by_cases h1 : (n : ZMod p) + 1 = 0
        · rw [h1]; exact ⟨0, by simp⟩
        · exact hcon _ h0 ih h1
  have hall' : ∀ a : ZMod p, IsSquare a := fun a ↦ by
    have := hall a.val
    rwa [ZMod.natCast_zmod_val] at this
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  exact ha (hall' a)

omit [Finite G] in
/- For a prime `p ≠ 2`, under `Data ρ x w` the involution acts on nonzero `t` as `t ↦ c / t`,
with `c ≠ 0` and `-c` a square. -/
theorem Data.exists_const (D : Data ρ x w) (hp2 : p ≠ 2) : ∃ c : ZMod p, c ≠ 0 ∧ IsSquare (-c) ∧
    ∀ t : ZMod p, t ≠ 0 → ρ w (t : OnePoint (ZMod p)) = ((c / t : ZMod p) : OnePoint (ZMod p)) := by
  obtain ⟨W, hW⟩ := D.exists_fun
  obtain ⟨y, hy0, hysq, hn0, hnsq⟩ := exists_nonsquare hp2
  set n := y + 1 with hn
  set c1 := W 1 with hc1
  set c2 := n * W n with hc2
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hc10 : c1 ≠ 0 := (hW 1 h10).1
  have hc20 : c2 ≠ 0 := mul_ne_zero hn0 (hW n hn0).1
  have hWsq : ∀ t, t ≠ 0 → IsSquare t → W t = c1 / t := by
    intro t ht hts
    have h1 := D.fun_mul hW ht hts h10
    rw [mul_one] at h1
    rw [eq_div_iff ht, mul_comm, h1]
  have hWns : ∀ t, t ≠ 0 → ¬ IsSquare t → W t = c2 / t := by
    intro t ht hts
    have h2 : IsSquare (t * n⁻¹) := by
      rw [isSquare_mul_iff ht (inv_ne_zero hn0) hp2, isSquare_inv]
      exact ⟨fun h ↦ absurd h hts, fun h ↦ absurd h hnsq⟩
    have h1 := D.fun_mul hW (mul_ne_zero ht (inv_ne_zero hn0)) h2 hn0
    rw [inv_mul_cancel_right₀ hn0] at h1
    rw [eq_div_iff ht, hc2, ← h1]
    field_simp
  have key : c1 = c2 ∧ IsSquare (-c1) := by
    obtain ⟨a, ha, hasq, h1, h2⟩ := D.identity hW h10
    by_cases hneg : IsSquare (-1 : ZMod p)
    · have hf : W (-1) = -c1 := by
        rw [hWsq _ (neg_ne_zero.mpr h10) hneg]; ring
      rw [hf, neg_neg, hc1, D.fun_fun hW h10, mul_one, ← hc1] at h1
      have hc1sq : IsSquare c1 := by
        have h3 : c1 = -1 * a := by rw [h1]; ring
        rw [h3]; exact hneg.mul hasq
      refine ⟨?_, h1 ▸ hasq⟩
      -- specialise the identity
      have hs0 : c1 * n / y ≠ 0 := div_ne_zero (mul_ne_zero hc10 hn0) hy0
      have hsf : c1 * n / y + W (-1) = c1 / y := by rw [hf, hn]; field_simp; ring
      have hsns : ¬ IsSquare (c1 * n / y) := by
        rw [div_eq_mul_inv, isSquare_mul_iff (mul_ne_zero hc10 hn0) (inv_ne_zero hy0) hp2,
          isSquare_mul_iff hc10 hn0 hp2, isSquare_inv]
        tauto
      have h3 := h2 _ hs0 (by rw [hsf]; exact div_ne_zero hc10 hy0)
      have h4 : W (c1 / y) = y := by
        rw [← hWsq y hy0 hysq, D.fun_fun hW hy0]
      rw [hsf, h4, ← hn, hWns n hn0 hnsq, hWns _ hs0 hsns, h1, ← hc1] at h3
      have h5 : c2 / n = -c1 * (c2 / (c1 * n / y)) + c1 := h3
      field_simp at h5
      have h6 : n * c1 = n * c2 := by
        rw [hn] at h5 ⊢
        linear_combination -h5
      exact mul_left_cancel₀ hn0 h6
    · have hf : W (-1) = -c2 := by
        rw [hWns _ (neg_ne_zero.mpr h10) hneg]; ring
      rw [hf, neg_neg, ← hc1] at h1
      have hc2ns : ¬ IsSquare c2 := by
        intro hcs
        rw [hWsq _ hc20 hcs] at h1
        have h3 : a = -1 * c2 := by
          field_simp at h1
          rw [h1]; ring
        have h4 : (-1 : ZMod p) = a * c2⁻¹ := by rw [h3]; field_simp
        exact hneg (h4 ▸ hasq.mul (isSquare_inv.mpr hcs))
      rw [hWns _ hc20 hc2ns, div_self hc20, mul_one] at h1
      have hc1ns : ¬ IsSquare c1 := by
        intro hcs
        have h4 : (-1 : ZMod p) = a * c1⁻¹ := by rw [h1]; field_simp
        exact hneg (h4 ▸ hasq.mul (isSquare_inv.mpr hcs))
      refine ⟨?_, h1 ▸ hasq⟩
      have h3 := D.fun_fun hW h10
      rw [← hc1, hWns _ hc10 hc1ns, div_eq_one_iff_eq hc10] at h3
      exact h3.symm
  refine ⟨c1, hc10, key.2, fun t ht ↦ ?_⟩
  rw [(hW t ht).2]
  by_cases hts : IsSquare t
  · rw [hWsq t ht hts]
  · rw [hWns t ht hts, key.1]

end ProjLine

/-! ## The special linear action -/

open OnePoint Matrix

namespace ProjLine

variable {p : ℕ} [hp : Fact p.Prime]

/- The action of `SL₂` on the projective line. -/
noncomputable def slHom (p : ℕ) [Fact p.Prime] :
    SpecialLinearGroup (Fin 2) (ZMod p) →* Equiv.Perm (OnePoint (ZMod p)) :=
  (MulAction.toPermHom (GL (Fin 2) (ZMod p)) (OnePoint (ZMod p))).comp SpecialLinearGroup.toGL

lemma slHom_infty (A : SpecialLinearGroup (Fin 2) (ZMod p)) :
    slHom p A ∞ = if A.1 1 0 = 0 then ∞
      else ((A.1 0 0 / A.1 1 0 : ZMod p) : OnePoint (ZMod p)) := by
  change (SpecialLinearGroup.toGL A) • (∞ : OnePoint (ZMod p)) = _
  rw [OnePoint.smul_infty_eq_ite]
  rfl

lemma slHom_coe (A : SpecialLinearGroup (Fin 2) (ZMod p)) (t : ZMod p) :
    slHom p A (t : OnePoint (ZMod p)) = if A.1 1 0 * t + A.1 1 1 = 0 then ∞ else
      (((A.1 0 0 * t + A.1 0 1) / (A.1 1 0 * t + A.1 1 1) : ZMod p) : OnePoint (ZMod p)) := by
  change (SpecialLinearGroup.toGL A) • (t : OnePoint (ZMod p)) = _
  rw [OnePoint.smul_some_eq_ite]
  rfl

lemma slHom_ker : (slHom p).ker = Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod p)) := by
  ext A
  rw [MonoidHom.mem_ker, Matrix.SpecialLinearGroup.mem_center_iff]
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by rw [← det_fin_two]; exact A.2
  constructor
  · intro h
    have h1 := congrArg (fun f : Equiv.Perm (OnePoint (ZMod p)) ↦ f ∞) h
    have h2 := congrArg (fun f : Equiv.Perm (OnePoint (ZMod p))
        ↦ f ((0 : ZMod p) : OnePoint (ZMod p))) h
    have h3 := congrArg (fun f : Equiv.Perm (OnePoint (ZMod p))
        ↦ f ((1 : ZMod p) : OnePoint (ZMod p))) h
    simp only [Equiv.Perm.one_apply] at h1 h2 h3
    have hc : A.1 1 0 = 0 := by
      by_contra hne
      rw [slHom_infty, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h1
      exact OnePoint.coe_ne_infty _ h1
    rw [hc, mul_zero, sub_zero] at hdet
    have hd : A.1 1 1 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hdet; exact zero_ne_one hdet
    rw [slHom_coe, hc, zero_mul, zero_add, ite_eq_right_iff.mpr fun h ↦ absurd h hd] at h2 h3
    have h4 := OnePoint.coe_eq_coe.mp h2
    have h5 := OnePoint.coe_eq_coe.mp h3
    rw [mul_zero, zero_add, div_eq_iff hd, zero_mul] at h4
    rw [h4, mul_one, add_zero, div_eq_iff hd, one_mul] at h5
    refine ⟨A.1 0 0, ?_, ?_⟩
    · rw [Fintype.card_fin, sq]
      conv_lhs => rw [h5]
      rw [h5] at hdet
      exact hdet
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h4, hc, h5]
  · rintro ⟨c, hc2, hc⟩
    have h00 : A.1 0 0 = c := by rw [← hc]; simp
    have h01 : A.1 0 1 = 0 := by rw [← hc]; simp
    have h10 : A.1 1 0 = 0 := by rw [← hc]; simp
    have h11 : A.1 1 1 = c := by rw [← hc]; simp
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [Fintype.card_fin, sq, mul_zero] at hc2
      exact zero_ne_one hc2
    ext u
    induction u using OnePoint.rec with
    | infty => rw [slHom_infty, h10]; simp
    | coe t =>
      rw [slHom_coe, h00, h01, h10, h11, zero_mul, zero_add, add_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc0, mul_div_cancel_left₀ _ hc0]
      rfl

variable {G : Type*} [Group G] [Finite G]
  {ρ : G →* Equiv.Perm (OnePoint (ZMod p))} {x w : G}

/- Affine maps with a square slope lie in the image of `SL₂`. -/
lemma affine_mem_range {f : Equiv.Perm (OnePoint (ZMod p))} (hf : f ∞ = ∞) {a b : ZMod p}
    (ha : a ≠ 0) (hsq : IsSquare a)
    (h : ∀ t : ZMod p, f (t : OnePoint (ZMod p)) = ((a * t + b : ZMod p) : OnePoint (ZMod p))) :
    f ∈ (slHom p).range := by
  obtain ⟨u, hu⟩ := hsq
  have hu0 : u ≠ 0 := by rintro rfl; exact ha (by rw [hu, mul_zero])
  have hdet : (!![u, b * u⁻¹; 0, u⁻¹] : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := by
    rw [det_fin_two_of, mul_zero, sub_zero, mul_inv_cancel₀ hu0]
  obtain ⟨A, hA⟩ : ∃ A : SpecialLinearGroup (Fin 2) (ZMod p), A.1 = !![u, b * u⁻¹; 0, u⁻¹] :=
    ⟨⟨_, hdet⟩, rfl⟩
  have h00 : A.1 0 0 = u := by rw [hA]; rfl
  have h01 : A.1 0 1 = b * u⁻¹ := by rw [hA]; rfl
  have h10 : A.1 1 0 = 0 := by rw [hA]; rfl
  have h11 : A.1 1 1 = u⁻¹ := by rw [hA]; rfl
  refine ⟨A, ?_⟩
  ext v
  induction v using OnePoint.rec with
  | infty => rw [slHom_infty, hf, h10]; simp
  | coe t =>
    rw [slHom_coe, h, h00, h01, h10, h11]
    have h1 : (0 : ZMod p) * t + u⁻¹ ≠ 0 := by rw [zero_mul, zero_add]; exact inv_ne_zero hu0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    congr 1
    rw [zero_mul, zero_add, hu]
    field_simp

omit [Finite G] in
/- **Recognition of `PSL₂(p)`** from its action on the projective line. -/
theorem Data.nonempty_mulEquiv (D : Data ρ x w) (hp2 : p ≠ 2)
    (hcard : Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) / 2) :
    Nonempty (G ≃* ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) := by
  classical
  obtain ⟨c, hc0, hcsq, hc⟩ := D.exists_const hp2
  have hxr : ∀ n : ℕ, ρ (x ^ n) ∈ (slHom p).range := fun n ↦
    affine_mem_range (D.xpow_inf n) one_ne_zero ⟨1, by simp⟩ (b := n) fun t ↦ by
      rw [D.xpow_coe, one_mul]
  have hwr : ρ w ∈ (slHom p).range := by
    obtain ⟨v, hv⟩ := hcsq
    have hv0 : v ≠ 0 := by
      rintro rfl; rw [mul_zero, neg_eq_zero] at hv; exact hc0 hv
    have hdet : (!![0, c * v⁻¹; v⁻¹, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := by
      have h1 : c = -(v * v) := by linear_combination -hv
      rw [det_fin_two_of, h1]
      field_simp
      ring
    obtain ⟨A, hA⟩ : ∃ A : SpecialLinearGroup (Fin 2) (ZMod p), A.1 = !![0, c * v⁻¹; v⁻¹, 0] :=
      ⟨⟨_, hdet⟩, rfl⟩
    have h00 : A.1 0 0 = 0 := by rw [hA]; rfl
    have h01 : A.1 0 1 = c * v⁻¹ := by rw [hA]; rfl
    have h10 : A.1 1 0 = v⁻¹ := by rw [hA]; rfl
    have h11 : A.1 1 1 = 0 := by rw [hA]; rfl
    refine ⟨A, ?_⟩
    ext u
    induction u using OnePoint.rec with
    | infty =>
      rw [slHom_infty, D.winf, h00, h10]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (inv_ne_zero hv0), zero_div]
    | coe t =>
      rw [slHom_coe, h00, h01, h10, h11]
      by_cases ht : t = 0
      · subst ht; rw [D.wzero]; simp
      · rw [hc t ht, add_zero, ite_eq_right_iff.mpr fun h ↦
          absurd h (mul_ne_zero (inv_ne_zero hv0) ht)]
        congr 1
        field_simp
        ring
  -- elements that fix `∞`
  have hfix : ∀ g, ρ g ∞ = ∞ → ρ g ∈ (slHom p).range := by
    intro g hg
    obtain ⟨a, b, ha, h⟩ := D.affine hg
    refine affine_mem_range hg ha ?_ h
    have hm : (x ^ b.val)⁻¹ * g ∈ stab ρ := by
      rw [mem_stab]
      simp only [map_mul, map_inv, Equiv.Perm.mul_apply]
      constructor
      · rw [hg, Equiv.Perm.inv_eq_iff_eq, D.xpow_inf]
      · rw [h, Equiv.Perm.inv_eq_iff_eq, D.xpow_coe, ZMod.natCast_zmod_val, mul_zero]
    refine (D.isSquare_iff ha).mpr ⟨_, hm, fun t ↦ ?_⟩
    simp only [map_mul, map_inv, Equiv.Perm.mul_apply]
    rw [h, Equiv.Perm.inv_eq_iff_eq, D.xpow_coe, ZMod.natCast_zmod_val]
  have hle : ρ.range ≤ (slHom p).range := by
    rintro _ ⟨g, rfl⟩
    by_cases hg : ρ g ∞ = ∞
    · exact hfix g hg
    · obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.mp hg
      have h1 : ρ (w * (x ^ b.val)⁻¹ * g) ∞ = ∞ := by
        simp only [map_mul, map_inv, Equiv.Perm.mul_apply]
        rw [← hb]
        have : (ρ (x ^ b.val))⁻¹ (b : OnePoint (ZMod p)) = ((0 : ZMod p) : OnePoint (ZMod p)) := by
          rw [Equiv.Perm.inv_eq_iff_eq, D.xpow_coe, ZMod.natCast_zmod_val, zero_add]
        rw [this, D.wzero]
      have h2 : g = x ^ b.val * w⁻¹ * (w * (x ^ b.val)⁻¹ * g) := by group
      rw [h2, map_mul, map_mul, map_inv]
      exact mul_mem (mul_mem (hxr _) (inv_mem hwr)) (hfix _ h1)
  -- compare orders
  let e1 : G ≃* ρ.range := MonoidHom.ofInjective D.inj
  let e2 : ProjectiveSpecialLinearGroup (Fin 2) (ZMod p) ≃* (slHom p).range :=
    (QuotientGroup.quotientMulEquivOfEq (slHom_ker (p := p)).symm).trans
      (QuotientGroup.quotientKerEquivRange (slHom p))
  have hc1 : Nat.card ρ.range = Nat.card (slHom p).range := by
    rw [← Nat.card_congr e1.toEquiv, ← Nat.card_congr e2.toEquiv, hcard, ← D.card,
      Nat.mul_div_cancel_left _ two_pos]
  have heq : ρ.range = (slHom p).range :=
    Subgroup.eq_of_le_of_card_ge hle hc1.ge
  exact ⟨e1.trans ((MulEquiv.subgroupCongr heq).trans e2.symm)⟩

end ProjLine

/-! ## Constructing the permutation representation -/

open Finset BurnsidePaqb OnePoint

namespace DihedralOrder

variable {G : Type} [Group G] [Fintype G] {r s : G} {h k : ℕ} {ε : ℤ} {q : ℕ} {Φ : Irr G}
  {F : G → ℤ}

/- The group acts on the projective line over `ZMod q`. -/
theorem Steinberg.exists_pre (K : Steinberg r s h k ε q Φ F) [hqf : Fact q.Prime]
    (hG : IsSimpleGroup G) :
    ∃ (ρ : G →* Equiv.Perm (OnePoint (ZMod q))) (x w : G), ProjLine.Pre ρ x w := by
  classical
  have hq1 := hqf.out.one_lt
  have hcard := K.card_sylows
  have : Fintype (Sylow q G) := Fintype.ofFinite _
  obtain ⟨P₀, P₁, hne⟩ : ∃ P₀ P₁ : Sylow q G, P₀ ≠ P₁ := by
    have : 1 < Fintype.card (Sylow q G) := by rw [← Nat.card_eq_fintype_card, hcard]; omega
    exact Fintype.exists_pair_of_one_lt_card this
  -- a generator of `P₀`
  have hP₀ : Nat.card (P₀ : Subgroup G) = q := K.card_sylow P₀
  obtain ⟨⟨x, hxP⟩, hx⟩ := exists_prime_orderOf_dvd_card' (G := (P₀ : Subgroup G)) q (by rw [hP₀])
  have hxq : orderOf x = q := by rwa [Subgroup.orderOf_mk] at hx
  have hx1 : x ≠ 1 := ne_one_of_orderOf hqf.out hxq
  have hxP' : x ∈ P₀ := hxP
  have hgen : ∀ y ∈ P₀, ∃ i : ℕ, y = x ^ i := by
    intro y hy
    have h1 : (P₀ : Subgroup G) = Subgroup.zpowers x := by
      symm
      refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxP) ?_
      rw [Nat.card_zpowers, hxq, hP₀]
    have h2 : y ∈ Subgroup.zpowers x := by rw [← h1]; exact hy
    obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers.mpr h2)
    exact ⟨i, hi.symm⟩
  have hxsm : ∀ i : ℕ, x ^ i • P₀ = P₀ := by
    intro i
    rw [Sylow.smul_eq_iff_mem_normalizer]
    exact Subgroup.le_normalizer (pow_mem hxP i)
  -- the coordinates
  let e0 : OnePoint (ZMod q) → Sylow q G := fun u ↦
    OnePoint.elim u P₀ fun t : ZMod q ↦ x ^ t.val • P₁
  have he0 : e0 ∞ = P₀ := rfl
  have he1 : ∀ t : ZMod q, e0 (t : OnePoint (ZMod q)) = x ^ t.val • P₁ := fun t ↦ rfl
  have hpow : ∀ i j : ℕ, (i : ZMod q) = j → x ^ i = x ^ j := by
    intro i j hij
    rw [pow_eq_pow_iff_modEq, hxq]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hij
  have hfix : ∀ i : ℕ, x ^ i • P₁ = P₁ → (i : ZMod q) = 0 := by
    intro i hi
    by_contra h0
    apply hne
    refine K.eq_of_smul ?_ (pow_mem hxP' i) hi
    intro h1
    apply h0
    rw [ZMod.natCast_eq_zero_iff, ← hxq]
    exact orderOf_dvd_of_pow_eq_one h1
  have hinj : Function.Injective e0 := by
    intro u v huv
    induction u using OnePoint.rec with
    | infty =>
      induction v using OnePoint.rec with
      | infty => rfl
      | coe t =>
        exfalso
        rw [he0, he1] at huv
        apply hne
        have h2 : x ^ t.val • P₀ = x ^ t.val • P₁ := (hxsm t.val).trans huv
        exact smul_left_cancel _ h2
    | coe t =>
      induction v using OnePoint.rec with
      | infty =>
        exfalso
        rw [he0, he1] at huv
        apply hne
        have h2 : x ^ t.val • P₀ = x ^ t.val • P₁ := (hxsm t.val).trans huv.symm
        exact smul_left_cancel _ h2
      | coe t' =>
        rw [he1, he1] at huv
        congr 1
        have h1 : x ^ ((t - t').val) • P₁ = P₁ := by
          have h2 : x ^ (t'.val + (t - t').val) = x ^ t.val := by
            apply hpow
            push_cast
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            ring
          rw [pow_add] at h2
          have h3 : x ^ t'.val • (x ^ (t - t').val • P₁) = x ^ t'.val • P₁ := by
            rw [smul_smul, h2, huv]
          exact smul_left_cancel _ h3
        have h2 := hfix _ h1
        rw [ZMod.natCast_zmod_val] at h2
        exact sub_eq_zero.mp h2
  have hbij : Function.Bijective e0 := by
    have : Fintype (OnePoint (ZMod q)) := Fintype.ofFinite _
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard,
      show Nat.card (OnePoint (ZMod q)) = Nat.card (Option (ZMod q)) from rfl, Finite.card_option,
      Nat.card_zmod]
  let e : OnePoint (ZMod q) ≃ Sylow q G := Equiv.ofBijective e0 hbij
  let ρ : G →* Equiv.Perm (OnePoint (ZMod q)) :=
    (e.symm.permCongrHom : Equiv.Perm (Sylow q G) →* Equiv.Perm (OnePoint (ZMod q))).comp
      (MulAction.toPermHom G (Sylow q G))
  have hρ : ∀ g u, e0 (ρ g u) = g • e0 u := by
    intro g u
    change e (e.symm (g • e u)) = g • e u
    rw [Equiv.apply_symm_apply]
  have hρ' : ∀ g u v, g • e0 u = e0 v → ρ g u = v := fun g u v huv ↦ hinj ((hρ g u).trans huv)
  -- an element that interchanges the two points
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P₀ P₁
  have hg' : g⁻¹ • P₀ ≠ P₀ := by
    intro h1
    apply hne
    rw [← hg, ← h1, smul_inv_smul, h1]
  obtain ⟨u, hu⟩ := hbij.2 (g⁻¹ • P₀)
  have hu' : u ≠ ∞ := by rintro rfl; exact hg' hu.symm
  obtain ⟨c, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hu'
  rw [he1] at hu
  obtain ⟨n, hn, hGc, hq2, hn0⟩ := K.exists_nat
  refine ⟨ρ, x, g * x ^ c.val, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- faithful
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases hG.eq_bot_or_eq_top_of_normal ρ.ker with h1 | h1
    · exact h1
    · exfalso
      have h2 : ρ x = 1 := MonoidHom.mem_ker.mp (h1 ▸ Subgroup.mem_top x)
      have h3 := hρ x ((0 : ZMod q) : OnePoint (ZMod q))
      rw [h2, Equiv.Perm.one_apply, he1, ZMod.val_zero, pow_zero, one_smul] at h3
      have h4 := hfix 1 (by rw [pow_one]; exact h3.symm)
      rw [Nat.cast_one] at h4
      exact one_ne_zero h4
  · refine hρ' _ _ _ ?_
    rw [he0]
    simpa using hxsm 1
  · intro t
    refine hρ' _ _ _ ?_
    rw [he1, he1, smul_smul, ← pow_succ']
    congr 1
    apply hpow
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  · intro y hy
    have h1 := hρ y ∞
    rw [hy, he0] at h1
    have h2 : y * x * y⁻¹ ∈ P₀ := by
      have h3 : y ∈ Subgroup.normalizer ((P₀ : Subgroup G) : Set G) :=
        Sylow.smul_eq_iff_mem_normalizer.mp h1.symm
      exact (Subgroup.mem_normalizer_iff.mp h3 x).mp hxP
    exact hgen _ h2
  · rw [hGc]
    have h1 : q ^ 2 - 1 = 4 * h * n := by omega
    rw [h1]; ring
  · refine hρ' _ _ _ ?_
    rw [he0, he1, mul_smul, hxsm, hg, ZMod.val_zero, pow_zero, one_smul]
  · refine hρ' _ _ _ ?_
    rw [he0, he1, ZMod.val_zero, pow_zero, one_smul, mul_smul, hu, smul_inv_smul]

end DihedralOrder

/-! ## Passing to projective coordinates -/

open Finset BurnsidePaqb OnePoint

namespace DihedralOrder

variable {G : Type} [Group G] [Fintype G] {r s : G} {h k : ℕ} {ε : ℤ} {q : ℕ} {Φ : Irr G}
  {F : G → ℤ}

/- The interchanging element can be chosen to be an involution that inverts the two point
stabilizer. -/
theorem Steinberg.exists_data (K : Steinberg r s h k ε q Φ F) [hqf : Fact q.Prime]
    {ρ : G →* Equiv.Perm (OnePoint (ZMod q))} {x w₀ : G} (D : ProjLine.Pre ρ x w₀) :
    ∃ w : G, ProjLine.Data ρ x w := by
  classical
  have h8 := K.h8
  have hq := K.hq
  have hA := D.card_stab
  -- a common criterion
  have hswap : ∀ m : ℕ, Odd m → ρ (w₀ ^ m) ∞ = ((0 : ZMod q) : OnePoint (ZMod q)) ∧
      ρ (w₀ ^ m) ((0 : ZMod q) : OnePoint (ZMod q)) = ∞ := by
    rintro m ⟨n, rfl⟩
    induction n with
    | zero => simp [D.winf, D.wzero]
    | succ n ih =>
      have e : w₀ ^ (2 * (n + 1) + 1) = w₀ ^ (2 * n + 1) * (w₀ * w₀) := by group
      rw [e, map_mul, map_mul]
      simp only [Equiv.Perm.mul_apply, D.winf, D.wzero]
      exact ih
  have hsq : w₀ * w₀ ∈ ProjLine.stab ρ := by
    rw [ProjLine.mem_stab]
    simp only [map_mul, Equiv.Perm.mul_apply, D.winf, D.wzero, and_self]
  -- the two point stabilizer is commutative
  have hcomm : ∀ a ∈ ProjLine.stab ρ, ∀ b ∈ ProjLine.stab ρ, a * b = b * a := by
    intro a ha b hb
    obtain ⟨α, _, hα⟩ := D.linear ha
    obtain ⟨β, _, hβ⟩ := D.linear hb
    apply D.inj
    ext u
    induction u using OnePoint.rec with
    | infty => simp only [map_mul, Equiv.Perm.mul_apply, ha.1, hb.1]
    | coe t =>
      simp only [map_mul, Equiv.Perm.mul_apply, hα, hβ]
      congr 1; ring
  rcases K.hε with hε | hε
  · -- `q = 2 h + 1`: the stabilizer is a cyclic `2`-group
    have hAcard : Nat.card (ProjLine.stab ρ) = h := by rw [hε] at hq; omega
    choose f hf0 hf using fun g : ProjLine.stab ρ ↦ D.linear g.2
    have hfmul : ∀ g g', f (g * g') = f g * f g' := by
      intro g g'
      have h1 := hf (g * g') 1
      rw [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, hf, hf, mul_one, mul_one] at h1
      exact (ProjLine.coe_inj'.mp h1).symm
    have hfinj : ∀ g g', f g = f g' → g = g' := by
      intro g g' h1
      apply Subtype.ext
      apply D.inj
      ext u
      induction u using OnePoint.rec with
      | infty => rw [g.2.1, g'.2.1]
      | coe t => rw [hf, hf, h1]
    let φ : ProjLine.stab ρ →* (ZMod q)ˣ := MonoidHom.mk' (fun g ↦ Units.mk0 (f g) (hf0 g)) (by
      intro g g'; ext; exact hfmul g g')
    have hφinj : Function.Injective φ := by
      intro g g' h1
      exact hfinj g g' (congrArg Units.val h1)
    have hcyc : IsCyclic (ProjLine.stab ρ) := isCyclic_of_injective φ hφinj
    obtain ⟨y, hy⟩ := hcyc.exists_generator
    have hyo : orderOf (y : G) = h := by
      rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hy, hAcard]
    have hh2 : h / 2 * 2 = h := by have := K.setup.h4; omega
    -- the involution of the stabilizer
    set t : G := (y : G) ^ (h / 2) with ht
    have htA : t ∈ ProjLine.stab ρ := pow_mem y.2 _
    have ht1 : t * t = 1 := by rw [ht, ← pow_add, ← mul_two, hh2, ← hyo, pow_orderOf_eq_one]
    have ht2 : t ≠ 1 := by
      intro h1
      have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
      omega
    have hinvo : ∀ b : ProjLine.stab ρ, (b : G) * b = 1 → (b : G) ≠ 1 → f b = -1 := by
      intro b hb1 hb2
      have h1 : f b * f b = 1 := by
        rw [← hfmul]
        have h2 : b * b = 1 := Subtype.ext hb1
        have h3 := hf 1 1
        rw [Subgroup.coe_one, map_one, Equiv.Perm.one_apply, mul_one] at h3
        rw [h2]
        exact (ProjLine.coe_inj'.mp h3).symm
      rcases mul_self_eq_one_iff.mp h1 with h2 | h2
      · exfalso
        apply hb2
        have h3 := hf 1 1
        rw [Subgroup.coe_one, map_one, Equiv.Perm.one_apply, mul_one] at h3
        have h4 : b = 1 := hfinj b 1 (h2.trans (ProjLine.coe_inj'.mp h3))
        rw [h4]; rfl
      · exact h2
    have hw₀t : w₀ * t * w₀⁻¹ = t := by
      have hmem : w₀ * t * w₀⁻¹ ∈ ProjLine.stab ρ := by
        rw [ProjLine.mem_stab]
        have e1 : (ρ w₀)⁻¹ ∞ = ((0 : ZMod q) : OnePoint (ZMod q)) := by
          rw [Equiv.Perm.inv_eq_iff_eq, D.wzero]
        have e2 : (ρ w₀)⁻¹ ((0 : ZMod q) : OnePoint (ZMod q)) = ∞ := by
          rw [Equiv.Perm.inv_eq_iff_eq, D.winf]
        simp only [map_mul, map_inv, Equiv.Perm.mul_apply, e1, e2, htA.1, htA.2, D.winf, D.wzero,
          and_self]
      have h1 := hinvo ⟨_, hmem⟩ (by
        change w₀ * t * w₀⁻¹ * (w₀ * t * w₀⁻¹) = 1
        have : w₀ * t * w₀⁻¹ * (w₀ * t * w₀⁻¹) = w₀ * (t * t) * w₀⁻¹ := by group
        rw [this, ht1]; group) (by
        change w₀ * t * w₀⁻¹ ≠ 1
        intro h2
        apply ht2
        have : t = w₀⁻¹ * (w₀ * t * w₀⁻¹) * w₀ := by group
        rw [this, h2]; group)
      have h2 := hinvo ⟨t, htA⟩ ht1 ht2
      exact congrArg Subtype.val (hfinj _ _ (h1.trans h2.symm))
    -- move the involution to the centre of the dihedral group
    obtain ⟨u, hu⟩ := isConj_iff.mp (K.setup.involution t ht1 ht2).symm
    have hcent : ∀ g : G, g * t * g⁻¹ = t → 1 * (u * g * u⁻¹) ∈ Subgroup.zpowers r ∨
        s * (u * g * u⁻¹) ∈ Subgroup.zpowers r := by
      intro g hg
      rw [← K.setup.mem_centralizer, Subgroup.mem_centralizer_iff]
      intro v hv
      rw [Set.mem_singleton_iff] at hv
      subst hv
      change r ^ (h / 2) * _ = _ * r ^ (h / 2)
      rw [← hu]
      have hg' : g * t = t * g := by
        have := mul_inv_eq_iff_eq_mul.mp hg
        exact this
      calc u * t * u⁻¹ * (u * g * u⁻¹) = u * (t * g) * u⁻¹ := by group
        _ = u * (g * t) * u⁻¹ := by rw [hg']
        _ = _ := by group
    have hrefl : ∀ v : G, s * v ∈ Subgroup.zpowers r → v * v = 1 ∧
        ∀ i : ℤ, v * r ^ i * v⁻¹ = r ^ (-i) := by
      intro v hv
      obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hv
      have hv' : v = s * r ^ a := by rw [ha, ← mul_assoc, K.setup.sq, one_mul]
      refine ⟨by rw [hv']; exact (K.setup.reflection a).1, fun i ↦ ?_⟩
      rw [hv', ← K.setup.conj_zpow]
      have : s * r ^ a * r ^ i * (s * r ^ a)⁻¹ = s * (r ^ a * r ^ i * (r ^ a)⁻¹) * s⁻¹ := by group
      rw [this, ← _root_.zpow_add, add_comm, _root_.zpow_add, mul_inv_cancel_right]
    have hyr : u * (y : G) * u⁻¹ ∈ Subgroup.zpowers r := by
      rcases hcent y (by
        rw [ht, ← pow_succ', pow_succ, mul_inv_cancel_right]) with h1 | h1
      · rwa [one_mul] at h1
      · exfalso
        have h2 := (hrefl _ h1).1
        have h3 : orderOf (u * (y : G) * u⁻¹) ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq, h2])
        rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, hyo] at h3
        have := Nat.le_of_dvd two_pos h3
        omega
    have hAr : ∀ g ∈ ProjLine.stab ρ, u * g * u⁻¹ ∈ Subgroup.zpowers r := by
      intro g hg
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hy ⟨g, hg⟩)
      have h1 : g = (y : G) ^ i := by rw [← Subgroup.coe_zpow, hi]
      rw [h1, ← _root_.conj_zpow]
      exact Subgroup.zpow_mem _ hyr i
    have hw₀r : s * (u * w₀ * u⁻¹) ∈ Subgroup.zpowers r := by
      rcases hcent w₀ hw₀t with h1 | h1
      · exfalso
        rw [one_mul] at h1
        -- then `w₀` lies in the stabilizer
        have h2 : (ProjLine.stab ρ).map (MulAut.conj u).toMonoidHom = Subgroup.zpowers r := by
          refine Subgroup.eq_of_le_of_card_ge ?_ ?_
          · rintro _ ⟨g, hg, rfl⟩
            exact hAr g hg
          · rw [Nat.card_zpowers, K.setup.order,
              Subgroup.card_map_of_injective (MulAut.conj u).injective, hAcard]
        rw [← h2] at h1
        obtain ⟨g, hg, hgw⟩ := h1
        have h3 : g = w₀ := by
          have : u * g * u⁻¹ = u * w₀ * u⁻¹ := hgw
          simpa using this
        rw [h3] at hg
        have h4 := hg.1
        rw [D.winf] at h4
        exact OnePoint.coe_ne_infty _ h4
      · exact h1
    obtain ⟨e1, e2⟩ := hrefl _ hw₀r
    refine ⟨w₀, { D with wsq := ?_, winv := ?_ }⟩
    · have : w₀ * w₀ = u⁻¹ * (u * w₀ * u⁻¹ * (u * w₀ * u⁻¹)) * u := by group
      rw [this, e1]; group
    · intro g hg1 hg2
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hAr g ⟨hg1, hg2⟩)
      have h1 := e2 i
      rw [hi, _root_.zpow_neg, hi] at h1
      have h2 : u * w₀ * u⁻¹ * (u * g * u⁻¹) * (u * w₀ * u⁻¹)⁻¹ = u * (w₀ * g * w₀⁻¹) * u⁻¹ := by
        group
      have h3 : (u * g * u⁻¹)⁻¹ = u * g⁻¹ * u⁻¹ := by group
      rw [h2, h3] at h1
      simpa using h1
  · -- `q = 2 h - 1`: the stabilizer has odd order
    have hAcard : Nat.card (ProjLine.stab ρ) = h - 1 := by rw [hε] at hq; omega
    have hodd : Odd (h - 1) := by
      have := K.setup.h4
      rw [Nat.odd_iff]; omega
    obtain ⟨hw1, hw2⟩ := hswap _ hodd
    set w := w₀ ^ (h - 1) with hw
    have hwsq : w * w = 1 := by
      have h1 : (⟨w₀ * w₀, hsq⟩ : ProjLine.stab ρ) ^ (h - 1) = 1 := by
        rw [← hAcard]; exact pow_card_eq_one'
      have h2 : (w₀ * w₀) ^ (h - 1) = 1 := congrArg Subtype.val h1
      rw [hw, ← h2, (Commute.refl w₀).mul_pow]
    have hwne : w ≠ 1 := by
      intro h1
      rw [h1, map_one, Equiv.Perm.one_apply] at hw1
      exact OnePoint.infty_ne_coe _ hw1
    have hword : orderOf w = 2 := by
      have := orderOf_eq_prime (p := 2) (by rw [sq, hwsq]) hwne
      exact this
    have hwinv : w⁻¹ = w := inv_eq_of_mul_eq_one_left hwsq
    refine ⟨w, { D with winf := hw1, wzero := hw2, wsq := hwsq, winv := ?_ }⟩
    intro g hg1 hg2
    have hg : g ∈ ProjLine.stab ρ := ⟨hg1, hg2⟩
    have hg' : w * g * w⁻¹ ∈ ProjLine.stab ρ := by
      rw [ProjLine.mem_stab, hwinv]
      simp only [map_mul, Equiv.Perm.mul_apply, hw1, hw2, hg1, hg2, and_self]
    have hc := hcomm _ hg _ hg'
    have h1 : g * (w * g * w⁻¹) * w = w * (g * (w * g * w⁻¹)) := by
      rw [hwinv]
      have e1 : g * (w * g * w) * w = g * (w * g) * (w * w) := by group
      have e2 : w * (g * (w * g * w)) = w * (w * g * w * g) := by
        rw [hwinv] at hc; rw [hc]
      have e3 : w * (w * g * w * g) = (w * w) * g * w * g := by group
      rw [e1, e2, e3, hwsq]; group
    have hord : Odd (orderOf (g * (w * g * w⁻¹))) := by
      have h2 : orderOf (g * (w * g * w⁻¹)) ∣ h - 1 := by
        rw [← hAcard]
        exact Subgroup.orderOf_dvd_natCard _ (mul_mem hg hg')
      exact hodd.of_dvd_nat h2
    have h2 := K.eq_one_of_commute hord hword h1
    exact eq_inv_of_mul_eq_one_right h2

end DihedralOrder

/-! ## Identification of the group -/

open Finset BurnsidePaqb

namespace DihedralOrder

variable {G : Type} [Group G] [Fintype G] {r s : G} {h : ℕ}

omit [Fintype G] in
/-- A finite simple group with `Setup r s h`, `h = 2 ^ k` and `4h ∤ |G|` is isomorphic to `PSL₂`
over `ZMod p` for some prime `p`. -/
public theorem Setup.nonempty_mulEquiv [Finite G] (H : Setup r s h) {k : ℕ} (hk : h = 2 ^ k)
    (hodd : ¬ 4 * h ∣ Nat.card G) (hG : IsSimpleGroup G) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime,
      Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨ε, Φ, X, hε, hΦ, -, huniq, hco, hval, hdeg, hcard⟩ := exists_steinberg H hk hodd
  choose F hF using exists_int_charFun H hε huniq hco hval hdeg
  have K : Steinberg r s h k ε (deg (rep Φ)) Φ F :=
    { setup := H
      hk := hk
      hε := hε
      hq := hdeg
      card := by rw [hcard, hdeg]
      char := hF
      one := by
        have h1 := hF 1
        rw [Irr.charFun_one] at h1
        exact_mod_cast h1.symm
      val := fun i hi ↦ by
        have h1 := hF (r ^ i)
        rw [hval i hi] at h1
        exact_mod_cast h1.symm
      ne := hΦ }
  have hp : Fact (deg (rep Φ)).Prime := ⟨K.prime_q⟩
  obtain ⟨ρ, x, w₀, D₀⟩ := K.exists_pre hG
  obtain ⟨w, D⟩ := K.exists_data D₀
  have hp2 : deg (rep Φ) ≠ 2 := by
    intro h2
    have h3 := K.odd_q
    rw [h2] at h3
    exact absurd h3 (by decide)
  refine ⟨deg (rep Φ), hp, D.nonempty_mulEquiv hp2 ?_⟩
  rw [MetaMathlibExt.Dickson.card_projectiveSpecialLinearGroup_fin_two (deg (rep Φ))
    (ZMod (deg (rep Φ))) hp2,
    ZMod.card]

end DihedralOrder

end NilpotentMaximal.Internal
