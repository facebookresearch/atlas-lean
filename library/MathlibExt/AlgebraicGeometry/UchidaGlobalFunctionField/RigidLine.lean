/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Rigidity
import MathlibExt.NumberTheory.DirichletCharacter.GaloisCharacter

/-!
# Rigid elements outside a line are strictly rigid

Let `ℓ` be a prime and `c : F → V` a map from a field to a commutative group with `v ^ ℓ = 1` for
every `v`. Suppose that `c` is multiplicative on nonzero elements, that `c (-1) = 1`, and that every
nonzero `x` with `c x ≠ 1` satisfies `c (1 + x) = c x ^ j` for some `j`. Then two nonzero elements
with independent classes cannot both be non-strict, i.e. both have `c (1 + x) ∉ {1, c x}`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

section PowVal

variable {V : Type*} [CommGroup V] {ℓ : ℕ}

/-- `a` and `b` are independent modulo `ℓ`: for `m` and `n` in `ZMod ℓ`, `a ^ m.val * b ^ n.val = 1`
only if `m = 0` and `n = 0`. -/
def IndepMod (ℓ : ℕ) (a b : V) : Prop :=
  ∀ m n : ZMod ℓ, a ^ m.val * b ^ n.val = 1 → m = 0 ∧ n = 0

private theorem pow_val_add (hV : ∀ v : V, v ^ ℓ = 1) [NeZero ℓ] (v : V) (a b : ZMod ℓ) :
    v ^ (a + b).val = v ^ a.val * v ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ (hV v), pow_add]

private theorem pow_val_mul (hV : ∀ v : V, v ^ ℓ = 1) (v : V) (a b : ZMod ℓ) :
    v ^ (a * b).val = (v ^ a.val) ^ b.val := by
  rw [ZMod.val_mul, ← pow_eq_pow_mod _ (hV v), pow_mul]

private theorem pow_val_neg (hV : ∀ v : V, v ^ ℓ = 1) [NeZero ℓ] (v : V) (a : ZMod ℓ) :
    v ^ (-a).val = (v ^ a.val)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← pow_val_add hV, neg_add_cancel, ZMod.val_zero, pow_zero]

private theorem pow_val_one (hV : ∀ v : V, v ^ ℓ = 1) (v : V) :
    v ^ (1 : ZMod ℓ).val = v := by
  rw [← Nat.cast_one, MetaMathlibExt.DirichletGalois.pow_val_natCast (hV v), pow_one]

private theorem coord_eq (hV : ∀ v : V, v ^ ℓ = 1) [NeZero ℓ] {a b : V} (h : IndepMod ℓ a b)
    {m n m' n' : ZMod ℓ} (e : a ^ m.val * b ^ n.val = a ^ m'.val * b ^ n'.val) :
    m = m' ∧ n = n' := by
  have := h (m - m') (n - n') (by
    rw [sub_eq_add_neg, sub_eq_add_neg, pow_val_add hV, pow_val_add hV, pow_val_neg hV,
      pow_val_neg hV]
    calc a ^ m.val * (a ^ m'.val)⁻¹ * (b ^ n.val * (b ^ n'.val)⁻¹)
        = (a ^ m.val * b ^ n.val) * (a ^ m'.val * b ^ n'.val)⁻¹ := by rw [mul_inv]; ac_rfl
      _ = 1 := by rw [e, mul_inv_cancel])
  exact ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2⟩

end PowVal

section RigidLine

variable {F V : Type*} [Field F] [CommGroup V] {ℓ : ℕ} [Fact ℓ.Prime]

/-- `c` is multiplicative on nonzero elements, `c (-1) = 1`, every `v : V` has `v ^ ℓ = 1`, and
`c (1 + x)` is a power of `c x` for every nonzero `x` with `c x ≠ 1`. -/
structure IsRigidClassMap (c : F → V) (ℓ : ℕ) : Prop where
  map_mul : ∀ x y : F, x ≠ 0 → y ≠ 0 → c (x * y) = c x * c y
  map_neg_one : c (-1) = 1
  pow_eq_one : ∀ v : V, v ^ ℓ = 1
  rigid : ∀ x : F, x ≠ 0 → c x ≠ 1 → ∃ j : ℕ, c (1 + x) = c x ^ j

variable {c : F → V}

-- For a rigid class map, `u + v ≠ 0` and the class of `u + v`, when `u` and `v` are nonzero and
-- have distinct classes.
private theorem sum_class (hc : IsRigidClassMap c ℓ) {u v : F} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : c u ≠ c v) : u + v ≠ 0 ∧ ∃ j : ZMod ℓ, c (u + v) = c v * (c u * (c v)⁻¹) ^ j.val := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  set x := u / v with hx
  have hx0 : x ≠ 0 := div_ne_zero hu hv
  have hcx : c x = c u * (c v)⁻¹ := by
    have := hc.map_mul x v hx0 hv
    rw [hx, div_mul_cancel₀ u hv] at this
    rw [this, mul_inv_cancel_right]
  have hcx1 : c x ≠ 1 := by
    rw [hcx]
    intro h
    exact huv (mul_inv_eq_one.mp h)
  have h1x : 1 + x ≠ 0 := by
    intro h
    apply hcx1
    rw [show x = -1 by linear_combination h, hc.map_neg_one]
  have huv' : u + v = v * (1 + x) := by rw [hx]; field_simp; ring
  obtain ⟨j, hj⟩ := hc.rigid x hx0 hcx1
  refine ⟨by rw [huv']; exact mul_ne_zero hv h1x, (j : ZMod ℓ), ?_⟩
  rw [huv', hc.map_mul v _ hv h1x, hj, ← hcx, MetaMathlibExt.DirichletGalois.pow_val_natCast
    (hc.pow_eq_one _)]

-- The three-term system.
private theorem three_term (hc : IsRigidClassMap c ℓ) {u v : F} (hu : u ≠ 0) (hv : v ≠ 0)
    (hind : IndepMod ℓ (c u) (c v)) {a b : ZMod ℓ} (ha : c (1 + u) = c u ^ a.val)
    (hb : c (1 + v) = c v ^ b.val) :
    u + v ≠ 0 ∧ ∃ j₁ j₂ e d : ZMod ℓ, a * j₁ = 1 - j₂ ∧ 1 - j₁ = b * j₂ ∧
      1 - j₂ = (1 - e) * d ∧ b * j₂ = e * d ∧
      c (u + v) = c u ^ (1 - e).val * c v ^ e.val ∧ c (1 + (u + v)) = c (u + v) ^ d.val := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hV := hc.pow_eq_one
  -- a basic consequence of independence
  have hne : ∀ m : ZMod ℓ, c u ^ m.val ≠ c v := by
    intro m h
    have := (hind m (-1) (by rw [pow_val_neg hV, pow_val_one hV, h, mul_inv_cancel])).2
    exact one_ne_zero (neg_eq_zero.mp this)
  have hne' : ∀ m : ZMod ℓ, c v ^ m.val ≠ c u := by
    intro m h
    have := (hind (-1) m (by rw [pow_val_neg hV, pow_val_one hV, h, inv_mul_cancel])).1
    exact one_ne_zero (neg_eq_zero.mp this)
  have hu1 : c u ≠ 1 := by
    intro h
    have := (hind 1 0 (by rw [pow_val_one hV, h, ZMod.val_zero, pow_zero, one_mul])).1
    exact one_ne_zero this
  have hv1 : c v ≠ 1 := by
    intro h
    have := (hind 0 1 (by rw [pow_val_one hV, h, ZMod.val_zero, pow_zero, one_mul])).2
    exact one_ne_zero this
  have h1u : 1 + u ≠ 0 := by
    intro h
    apply hu1
    rw [show u = -1 by linear_combination h, hc.map_neg_one]
  have h1v : 1 + v ≠ 0 := by
    intro h
    apply hv1
    rw [show v = -1 by linear_combination h, hc.map_neg_one]
  have hvu : c v ≠ c u := fun h => hne' 1 (by rw [pow_val_one hV]; exact h)
  -- coordinates of a quotient power
  have conv : ∀ (X Y : V) (m j : ZMod ℓ),
      Y * (X ^ m.val * Y⁻¹) ^ j.val = X ^ (m * j).val * Y ^ (1 - j).val := by
    intro X Y m j
    rw [mul_pow, inv_pow, ← pow_val_mul hV, sub_eq_add_neg, pow_val_add hV, pow_val_one hV,
      pow_val_neg hV]
    ac_rfl
  -- the class of `u + v`
  obtain ⟨huv0, e, he⟩ := sum_class hc hv hu hvu
  rw [add_comm] at huv0
  have hcuv : c (u + v) = c u ^ (1 - e).val * c v ^ e.val := by
    rw [add_comm, he]
    have := conv (c v) (c u) 1 e
    rw [one_mul, pow_val_one hV] at this
    rw [this, mul_comm]
  have hcuv1 : c (u + v) ≠ 1 := by
    intro h
    rw [hcuv] at h
    have := hind (1 - e) e h
    exact one_ne_zero (by linear_combination this.1 + this.2)
  -- `1 + u + v` expanded as `(1 + u) + v`
  obtain ⟨-, j₁, hj₁⟩ := sum_class hc h1u hv (by rw [ha]; exact hne a)
  rw [ha, conv] at hj₁
  -- `1 + u + v` expanded as `(1 + v) + u`
  obtain ⟨-, j₂, hj₂⟩ := sum_class hc h1v hu (by rw [hb]; exact hne' b)
  rw [hb, conv] at hj₂
  -- `1 + u + v` expanded as `1 + (u + v)`
  obtain ⟨d', hd'⟩ := hc.rigid (u + v) huv0 hcuv1
  set d : ZMod ℓ := (d' : ZMod ℓ)
  have hd : c (1 + (u + v)) = c (u + v) ^ d.val := by
    rw [hd', MetaMathlibExt.DirichletGalois.pow_val_natCast (hV _)]
  have hd2 : c (1 + (u + v)) = c u ^ ((1 - e) * d).val * c v ^ (e * d).val := by
    rw [hd, hcuv, mul_pow, pow_val_mul hV, pow_val_mul hV]
  have e1 : (1 + u) + v = 1 + (u + v) := by ring
  have e2 : (1 + v) + u = 1 + (u + v) := by ring
  rw [e1] at hj₁
  rw [e2] at hj₂
  have k1 := coord_eq hV hind (hj₁.symm.trans hj₂ |>.trans (mul_comm _ _))
  have k2 := coord_eq hV hind (hj₂.symm.trans hd2 |> fun h => (mul_comm _ _).trans h)
  refine ⟨huv0, j₁, j₂, e, d, k1.1, k1.2, k2.1, k2.2, hcuv, hd⟩

-- Algebra of the three-term system.
private theorem system_algebra {a b j₁ j₂ e d : ZMod ℓ} (h1 : a * j₁ = 1 - j₂)
    (h2 : 1 - j₁ = b * j₂) (h3 : 1 - j₂ = (1 - e) * d) (h4 : b * j₂ = e * d)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    e ≠ 1 ∧ d ≠ 0 ∧ d ≠ 1 ∧ d * ((1 - a) * (1 - b)) = (1 - d) * (a * (1 - b) + b * (1 - a)) := by
  have hd : d = 1 - j₂ + b * j₂ := by linear_combination -h3 - h4
  have hj₂ : j₂ = 1 - a * j₁ := by linear_combination h1
  have hj₁ : j₁ * (1 - a * b) = 1 - b := by
    rw [hj₂] at h2
    linear_combination -h2
  refine ⟨fun he => ?_, fun hd0 => ?_, fun hd1 => ?_, ?_⟩
  · rw [he, sub_self, zero_mul] at h3
    have hj₂1 : j₂ = 1 := by linear_combination -h3
    rw [hj₂1, sub_self] at h1
    have hj₁0 : j₁ = 0 := (mul_eq_zero.mp h1).resolve_left ha0
    rw [hj₁0, hj₂1] at h2
    exact hb1 (by linear_combination -h2)
  · rw [hd0, mul_zero] at h3 h4
    have hj₂1 : j₂ = 1 := by linear_combination -h3
    rw [hj₂1, mul_one] at h4
    exact hb0 h4
  · have : j₂ * (b - 1) = 0 := by linear_combination hd1 - hd
    have hj₂0 : j₂ = 0 := (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hb1)
    rw [hj₂0] at h1 h2
    have hj₁1 : j₁ = 1 := by linear_combination -h2
    rw [hj₁1] at h1
    exact ha1 (by linear_combination h1)
  · rw [hd, hj₂]
    linear_combination (1 - b) * a * hj₁

-- For a prime `ℓ` and a rigid class map `c`, two nonzero elements with independent classes cannot
-- both be nonstrict, that is, both have `c (1 + x) ∉ {1, c x}`.
theorem false_of_indepMod_of_nonstrict (hc : IsRigidClassMap c ℓ) {s w : F} (hs : s ≠ 0)
    (hw : w ≠ 0) (hind : IndepMod ℓ (c w) (c s)) (hs0 : c (1 + s) ≠ 1) (hs1 : c (1 + s) ≠ c s)
    (hw0 : c (1 + w) ≠ 1) (hw1 : c (1 + w) ≠ c w) : False := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hV := hc.pow_eq_one
  have hcs1 : c s ≠ 1 := fun h => one_ne_zero
    (hind 0 1 (by rw [pow_val_one hV, h, ZMod.val_zero, pow_zero, one_mul])).2
  have hcw1 : c w ≠ 1 := fun h => one_ne_zero
    (hind 1 0 (by rw [pow_val_one hV, h, ZMod.val_zero, pow_zero, mul_one])).1
  have Jval : ∀ x : F, x ≠ 0 → c x ≠ 1 → c (1 + x) ≠ 1 → c (1 + x) ≠ c x →
      ∃ a : ZMod ℓ, c (1 + x) = c x ^ a.val ∧ a ≠ 0 ∧ a ≠ 1 := by
    intro x hx hcx h0 h1
    obtain ⟨j, hj⟩ := hc.rigid x hx hcx
    refine ⟨(j : ZMod ℓ), by rw [MetaMathlibExt.DirichletGalois.pow_val_natCast (hV _)]; exact hj,
      fun h => h0 ?_, fun h => h1 ?_⟩
    · rw [hj, ← MetaMathlibExt.DirichletGalois.pow_val_natCast (hV _), h, ZMod.val_zero, pow_zero]
    · rw [hj, ← MetaMathlibExt.DirichletGalois.pow_val_natCast (hV _), h, pow_val_one hV]
  obtain ⟨b, hb, hb0, hb1⟩ := Jval s hs hcs1 hs0 hs1
  obtain ⟨a₀, ha₀, ha₀0, ha₀1⟩ := Jval w hw hcw1 hw0 hw1
  let ρ : ZMod ℓ → ZMod ℓ := fun x => x / (1 - x)
  set σ := ρ b with hσdef
  set τ := ρ a₀ with hτdef
  let z : ℕ → F := fun k => w + k * s
  have key : ∀ k : ℕ, z k ≠ 0 ∧ IndepMod ℓ (c (z k)) (c s) ∧
      ∃ a : ZMod ℓ, c (1 + z k) = c (z k) ^ a.val ∧ a ≠ 0 ∧ a ≠ 1 ∧ ρ a = k * σ + τ := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa [z] using hw, by simpa [z] using hind, a₀, by simpa [z] using ha₀, ha₀0,
        ha₀1, by simp [τ]⟩
    | succ k ih =>
      obtain ⟨hz0, hzind, a, ha, ha0, ha1, hρ⟩ := ih
      obtain ⟨hsum0, j₁, j₂, e, d, h1, h2, h3, h4, hcl, hd⟩ := three_term hc hz0 hs hzind ha hb
      obtain ⟨he1, hd0, hd1, hρd⟩ := system_algebra h1 h2 h3 h4 ha0 ha1 hb0 hb1
      have hzk : z (k + 1) = z k + s := by simp only [z]; push_cast; ring
      refine ⟨by rw [hzk]; exact hsum0, ?_, d, by rw [hzk]; exact hd, hd0, hd1, ?_⟩
      · intro m n hmn
        rw [hzk, hcl, mul_pow, ← pow_val_mul hV, ← pow_val_mul hV, mul_assoc,
          ← pow_val_add hV] at hmn
        have := hzind _ _ hmn
        have hm : m = 0 := (mul_eq_zero.mp this.1).resolve_left (sub_ne_zero.mpr (Ne.symm he1))
        refine ⟨hm, ?_⟩
        have h2' := this.2
        rw [hm, mul_zero, zero_add] at h2'
        exact h2'
      · have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
        have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb1)
        have h1d : 1 - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd1)
        have : ρ d = ρ a + ρ b := by
          simp only [ρ]
          rw [div_add_div _ _ h1a h1b, div_eq_div_iff h1d (mul_ne_zero h1a h1b)]
          linear_combination hρd
        rw [this, hρ, ← hσdef]
        push_cast
        ring
  have hσ : σ ≠ 0 := div_ne_zero hb0 (sub_ne_zero.mpr (Ne.symm hb1))
  obtain ⟨-, -, a, -, ha0, ha1, hρ⟩ := key ((-τ / σ).val)
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hσ, neg_add_cancel] at hρ
  exact ha0 ((div_eq_zero_iff.mp hρ).resolve_right (sub_ne_zero.mpr (Ne.symm ha1)))

end RigidLine

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
