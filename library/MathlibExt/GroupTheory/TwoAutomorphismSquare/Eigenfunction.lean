/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TwoAutomorphismSquare.OddWords
public import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# A class function invariant under an isolated involution

Let `t` be an involution of a finite group `H` whose products with its conjugates all have odd
order, and let `w ≠ t` be another involution commuting with `t`. Suppose that, in the centralizers
of `w` and of `t * w`, the products of `t` with its conjugates lie in a normal subgroup of odd order
(`CentralModOddAt`). Then `exists_invariant` gives a nonzero class function with values in `ℤ_[2]`
that is invariant under multiplication by `t` and vanishes at `1`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.TwoAutomorphismSquare

/-! ### Involutions with products of odd order -/

section Involutions
variable {H : Type*} [Group H] {t w : H}

/-- **Inverse of an element with trivial square.** If an element $x$ of a group satisfies $x^2 = 1$,
then $x^{-1} = x$. This is a corollary of Mathlib's `inv_eq_of_mul_eq_one_left`. -/
theorem inv_eq_self_of_sq_eq_one {x : H} (hx : x ^ 2 = 1) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_left (by rw [← pow_two, hx])

/-- **An involution inverts its products with involutions.** If two elements $t$ and $s$ of a group
satisfy $t^2 = s^2 = 1$, then $t (t s) t^{-1} = (t s)^{-1}$. -/
theorem conj_mul_eq_inv {s : H} (ht : t ^ 2 = 1) (hs : s ^ 2 = 1) :
    t * (t * s) * t⁻¹ = (t * s)⁻¹ := by
  rw [mul_inv_rev, inv_eq_self_of_sq_eq_one ht, inv_eq_self_of_sq_eq_one hs, ← mul_assoc,
    ← pow_two, ht, one_mul]

/-- **Involutions whose product has odd order are conjugate.** Let $t$ and $s$ be elements of a
group with $t^2 = s^2 = 1$ whose product $ts$ has odd order. Then $(ts)^l \, t \, (ts)^{-l} = s$ for
some natural number $l$. -/
theorem exists_pow_conj_eq {s : H} (ht : t ^ 2 = 1) (hs : s ^ 2 = 1)
    (ho : Odd (orderOf (t * s))) : ∃ l : ℕ, (t * s) ^ l * t * ((t * s) ^ l)⁻¹ = s := by
  obtain ⟨l, hl⟩ := ho
  refine ⟨l, ?_⟩
  have ht2 : t * t = 1 := by rw [← pow_two, ht]
  have h1 : (t * s) ^ l * (t * s) ^ l = (t * s)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_add, ← pow_succ, ← two_mul, ← hl, pow_orderOf_eq_one]
  calc (t * s) ^ l * t * ((t * s) ^ l)⁻¹
      = (t * s) ^ l * t * (t * (t * s) ^ l * t⁻¹) := by
        rw [← conj_pow (a := t), conj_mul_eq_inv ht hs, inv_pow]
    _ = (t * s) ^ l * (t * t) * (t * s) ^ l * t⁻¹ := by group
    _ = ((t * s) ^ l * (t * s) ^ l) * t⁻¹ := by rw [ht2, mul_one]
    _ = s := by
      rw [h1, mul_inv_rev, inv_eq_self_of_sq_eq_one hs, inv_eq_self_of_sq_eq_one ht, mul_assoc,
        ht2, mul_one]

-- An element of odd order inverted by `t` is a product of `t` and a conjugate of `t`.
private theorem exists_eq_mul_conj {r : H} (hr : Odd (orderOf r)) (htr : t * r * t⁻¹ = r⁻¹)
    (ht : t ^ 2 = 1) : ∃ l : ℕ, r = t * (r ^ l * t * (r ^ l)⁻¹) := by
  obtain ⟨l, hl⟩ := hr
  refine ⟨l, ?_⟩
  have h2 : (r ^ l)⁻¹ * (r ^ l)⁻¹ = r := by
    rw [← mul_inv_rev, inv_eq_iff_mul_eq_one, ← pow_add, ← pow_succ, ← two_mul, ← hl,
      pow_orderOf_eq_one]
  calc r = (t * r ^ l * t⁻¹) * (r ^ l)⁻¹ := by rw [← conj_pow, htr, inv_pow, h2]
    _ = t * (r ^ l * t * (r ^ l)⁻¹) := by rw [inv_eq_self_of_sq_eq_one ht]; group

private theorem odd_orderOf_conj_mul_conj (hO : ∀ h, Odd (orderOf (t * (h * t * h⁻¹)))) (g h : H) :
    Odd (orderOf ((g * t * g⁻¹) * (h * t * h⁻¹))) := by
  have h1 : (g * t * g⁻¹) * (h * t * h⁻¹) =
      g * (t * ((g⁻¹ * h) * t * (g⁻¹ * h)⁻¹)) * g⁻¹ := by group
  rw [h1, orderOf_conj]
  exact hO _

-- The product of a conjugate of `t` with `w` is conjugate to `t * w * r`, where `r` is an element
-- of odd order that commutes with `t * w` and is inverted by `t`.
private theorem exists_conj_mul_eq (ht : t ^ 2 = 1) (hw : w ^ 2 = 1) (hc : Commute t w)
    (hO : ∀ h, Odd (orderOf (t * (h * t * h⁻¹)))) (h : H) :
    ∃ k r : H, (h * t * h⁻¹) * w = k * (t * w * r) * k⁻¹ ∧ Odd (orderOf r) ∧
      Commute (t * w) r ∧ t * r * t⁻¹ = r⁻¹ := by
  have hw2 : w * w = 1 := by rw [← pow_two, hw]
  have hwi := inv_eq_self_of_sq_eq_one hw
  obtain ⟨i, hi⟩ : ∃ i, i = h * t * h⁻¹ := ⟨_, rfl⟩
  have hi2 : i ^ 2 = 1 := hi ▸ (by rw [conj_pow, ht, mul_one, mul_inv_cancel])
  obtain ⟨c, hcdef⟩ : ∃ c, c = i * w := ⟨_, rfl⟩
  rw [← hi, ← hcdef]
  have hicw : i = c * w := by rw [hcdef, mul_assoc, hw2, mul_one]
  have hic : i * c * i⁻¹ = c⁻¹ := by rw [hcdef]; exact conj_mul_eq_inv hi2 hw
  have hwc : w * c * w⁻¹ = c⁻¹ := by
    rw [hcdef, mul_inv_rev, hwi, inv_eq_self_of_sq_eq_one hi2, mul_assoc, mul_assoc, hw2, mul_one]
  -- `c ^ 2` is a product of two conjugates of `t`, so `c` is the product of an element `v` with
  -- `v ^ 2 = 1` and an element `r` of odd order, both powers of `c`
  have hc2 : Odd (orderOf (c ^ 2)) := by
    have : c ^ 2 = (h * t * h⁻¹) * ((w * h) * t * (w * h)⁻¹) := by
      rw [pow_two, hcdef, hi, mul_inv_rev, hwi]; group
    rw [this]
    exact odd_orderOf_conj_mul_conj hO _ _
  obtain ⟨j, hj⟩ := id hc2
  have hcm : c ^ (2 * (2 * j + 1)) = 1 := by rw [pow_mul, ← hj, pow_orderOf_eq_one]
  obtain ⟨v, hv⟩ : ∃ v, v = c ^ (2 * j + 1) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = c ^ (2 * j + 2) := ⟨_, rfl⟩
  have hv2 : v ^ 2 = 1 := by rw [hv, ← pow_mul, mul_comm, hcm]
  have hcvr : c = v * r := by
    rw [hv, hr, ← pow_add, show 2 * j + 1 + (2 * j + 2) = 2 * (2 * j + 1) + 1 by ring, pow_succ,
      hcm, one_mul]
  have hro : Odd (orderOf r) := by
    rw [hr, show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul]
    exact hc2.of_dvd_nat (orderOf_pow_dvd _)
  have hvw : Commute v w := by
    have : w * v * w⁻¹ = v⁻¹ := by rw [hv, ← conj_pow, hwc, inv_pow]
    rw [inv_eq_self_of_sq_eq_one hv2] at this
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  have hvw2 : (v * w) ^ 2 = 1 := by rw [hvw.mul_pow, hv2, hw, one_mul]
  -- `v * w` is a conjugate of `t`
  have hvwt : v * w = (c ^ j * h) * t * (c ^ j * h)⁻¹ := by
    have h2 : i * (c ^ j)⁻¹ = c ^ j * i := by
      rw [← inv_pow, ← hic, conj_pow, inv_eq_self_of_sq_eq_one hi2, ← mul_assoc, ← mul_assoc,
        ← pow_two, hi2, one_mul]
    have h3 : (c ^ j * h) * t * (c ^ j * h)⁻¹ = c ^ j * (i * (c ^ j)⁻¹) := by rw [hi]; group
    rw [h3, h2, hicw, hv, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_succ, two_mul]
  -- it is conjugate to `t` in the centralizer of `w`
  obtain ⟨l, hl⟩ := exists_pow_conj_eq ht hvw2 (by rw [hvwt]; exact hO _)
  obtain ⟨k, hk⟩ : ∃ k, k = (t * (v * w)) ^ l := ⟨_, rfl⟩
  rw [← hk] at hl
  have hkw : k * w * k⁻¹ = w := by
    have : Commute k w := hk ▸ (hc.mul_left (hvw.mul_left (Commute.refl w))).pow_left l
    rw [this.eq, mul_inv_cancel_right]
  have hconj : k * (t * w) * k⁻¹ = v := by
    calc k * (t * w) * k⁻¹ = (k * t * k⁻¹) * (k * w * k⁻¹) := by group
      _ = v := by rw [hl, hkw, mul_assoc, hw2, mul_one]
  have hvr : Commute v r := by rw [hv, hr]; exact (Commute.refl c).pow_pow _ _
  refine ⟨k, k⁻¹ * r * k, ?_, ?_, ?_, ?_⟩
  · calc c = k * (t * w) * k⁻¹ * r := by rw [hconj]; exact hcvr
      _ = _ := by group
  · have := orderOf_conj k⁻¹ r
    rw [inv_inv] at this
    rwa [this]
  · have h1 : t * w = k⁻¹ * v * k := by rw [← hconj]; group
    change t * w * (k⁻¹ * r * k) = k⁻¹ * r * k * (t * w)
    calc t * w * (k⁻¹ * r * k) = k⁻¹ * (v * r) * k := by rw [h1]; group
      _ = _ := by rw [hvr.eq, h1]; group
  · have h2 : (v * w) * r * (v * w)⁻¹ = r⁻¹ := by
      calc (v * w) * r * (v * w)⁻¹ = v * (w * r * w⁻¹) * v⁻¹ := by group
        _ = (v * r * v⁻¹)⁻¹ := by rw [hr, ← conj_pow (a := w), hwc]; group
        _ = r⁻¹ := by rw [hvr.eq, mul_inv_cancel_right]
    calc t * (k⁻¹ * r * k) * t⁻¹ = k⁻¹ * ((k * t * k⁻¹) * r * (k * t * k⁻¹)⁻¹) * k := by group
      _ = (k⁻¹ * r * k)⁻¹ := by rw [hl, h2]; group

end Involutions

/-! ### A trace argument -/

section Trace
variable {K : Type*} [Field K] [CharZero K] {H : Type*} [Group H] [Fintype H]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

-- If the average of the conjugates of an involution fixes a vector, so does the involution: on the
-- space of such vectors, the involution and the identity have the same trace.
private theorem apply_eq_self_of_sum_conj (ρ : Representation K H V) {t : H} (ht : t ^ 2 = 1)
    {v : V} (hv : ∑ h, ρ (h * t * h⁻¹) v = (Fintype.card H : K) • v) : ρ t v = v := by
  classical
  have hcard : (Fintype.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let Z : V →ₗ[K] V := ∑ h, ρ (h * t * h⁻¹)
  have hZ : ∀ g, Z * ρ g = ρ g * Z := by
    intro g
    simp only [Z, Finset.sum_mul, Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_).symm
    rw [← map_mul, ← map_mul, Equiv.coe_mulLeft]
    congr 1
    group
  let E : Submodule K V := LinearMap.ker (Z - (Fintype.card H : K) • LinearMap.id)
  have hE : ∀ x, x ∈ E ↔ Z x = (Fintype.card H : K) • x := by
    intro x
    simp [E, LinearMap.mem_ker, sub_eq_zero]
  have hEg : ∀ g, ∀ x ∈ E, ρ g x ∈ E := by
    intro g x hx
    rw [hE] at hx ⊢
    have := LinearMap.congr_fun (hZ g) x
    simp only [mul_apply_eq_comp] at this
    rw [this, hx, map_smul]
  let σ : H → (E →ₗ[K] E) := fun g => (ρ g).restrict (hEg g)
  have hσ : ∀ g x, ((σ g x : E) : V) = ρ g x := fun g x => rfl
  have hσmul : ∀ g h, σ (g * h) = σ g * σ h := by intro g h; ext x; simp [hσ]
  have hσone : σ 1 = 1 := by ext x; simp [hσ]
  have htr : ∀ h, LinearMap.trace K E (σ (h * t * h⁻¹)) = LinearMap.trace K E (σ t) := by
    intro h
    rw [hσmul, hσmul, mul_assoc, LinearMap.trace_mul_comm, mul_assoc, ← hσmul h⁻¹ h,
      inv_mul_cancel, hσone, mul_one]
  have hsum : ∑ h, σ (h * t * h⁻¹) = (Fintype.card H : K) • (1 : E →ₗ[K] E) := by
    ext x
    simpa [Z, hσ] using (hE x).mp x.2
  have h1 : LinearMap.trace K E (σ t) = Module.finrank K E := by
    have := congrArg (LinearMap.trace K E) hsum
    rw [map_sum] at this
    simp only [htr] at this
    exact mul_left_cancel₀ hcard (by simpa using this)
  -- the projection onto the eigenspace of `σ t` for `-1` has trace zero
  have ht1 : σ t * σ t = 1 := by rw [← hσmul, ← pow_two, ht, hσone]
  let p : E →ₗ[K] E := (2 : K)⁻¹ • (1 - σ t)
  have hp : IsIdempotentElem p := by
    have h2 : (1 - σ t) * (1 - σ t) = (2 : K) • (1 - σ t) := by
      rw [mul_sub, sub_mul, sub_mul, ht1, two_smul, one_mul, mul_one, one_mul]
      abel
    change (2 : K)⁻¹ • (1 - σ t) * ((2 : K)⁻¹ • (1 - σ t)) = (2 : K)⁻¹ • (1 - σ t)
    rw [smul_mul_smul_comm, h2, smul_smul]
    norm_num
  have hp0 : p = 0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hp).mp (by simp [p, h1])
  have h3 : σ t = 1 := by
    have : (1 : E →ₗ[K] E) - σ t = 0 := (smul_eq_zero.mp hp0).resolve_left (by norm_num)
    exact (sub_eq_zero.mp this).symm
  have hvE : v ∈ E := by
    rw [hE]
    simpa [Z] using hv
  simpa [hσ] using congrArg Subtype.val (LinearMap.congr_fun h3 ⟨v, hvE⟩)

end Trace

/-! ### Sums over the conjugates of an involution -/

section ConjSum
variable {H : Type*} [Group H] [Fintype H] {e : H → ℤ_[2]} {t u : H}

-- The sum of the translates of `e` by the conjugates of `u`.
private noncomputable def conjSum (e : H → ℤ_[2]) (u x : H) : ℤ_[2] :=
  ∑ k : H, e ((k * u * k⁻¹)⁻¹ * x)

private theorem conjSum_conj (he : ∀ g h, e (h * g * h⁻¹) = e g) (u g h : H) :
    conjSum e u (h * g * h⁻¹) = conjSum e u g := by
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun k => ?_
  rw [← he _ h⁻¹, Equiv.coe_mulLeft]
  congr 1
  group

private theorem conjSum_one (he0 : ∀ g, Even (orderOf g) → e g = 0) (hu : u ^ 2 = 1) (hu1 : u ≠ 1) :
    conjSum e u 1 = 0 := by
  refine Finset.sum_eq_zero fun k _ => he0 _ ?_
  rw [mul_one, orderOf_inv, orderOf_conj, orderOf_eq_prime hu hu1]
  exact even_two

private theorem sum_conjSum (e : H → ℤ_[2]) (u : H) :
    ∑ x, conjSum e u x = (Fintype.card H : ℤ_[2]) * ∑ g, e g := by
  unfold conjSum
  rw [Finset.sum_comm]
  have : ∀ k : H, ∑ x, e ((k * u * k⁻¹)⁻¹ * x) = ∑ g, e g := fun k =>
    Fintype.sum_equiv (Equiv.mulLeft (k * u * k⁻¹)⁻¹) _ _ fun x => rfl
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open Classical in
-- `conjSum e u x` pairs `e` with the class function counting the `k` that conjugate `u * g` to `x`.
private theorem sum_mul_card_eq_conjSum (he : ∀ g h, e (h * g * h⁻¹) = e g) (u x : H) :
    ∑ g, e g * (∑ k : H, if k * (u * g) * k⁻¹ = x then (1 : ℤ_[2]) else 0) = conjSum e u x := by
  unfold conjSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (u⁻¹ * k⁻¹ * x * k)]
  · rw [ite_eq_left (by group), mul_one, ← he _ k]
    congr 1
    group
  · intro g _ hg
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact hg (by group)
  · simp

-- The conjugates `k * u * k⁻¹` are constant on the left cosets of a subgroup commuting with `u`.
private theorem card_dvd_conjSum (e : H → ℤ_[2]) (x : H) {C : Subgroup H}
    (hC : ∀ c ∈ C, Commute c u) :
    ((Nat.card C : ℕ) : ℤ_[2]) ∣ conjSum e u x := by
  classical
  unfold conjSum
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun k : H => (k : H ⧸ C))]
  refine Finset.dvd_sum fun q _ => ?_
  obtain ⟨k0, rfl⟩ := QuotientGroup.mk_surjective q
  rw [Finset.sum_congr rfl (g := fun _ => e ((k0 * u * k0⁻¹)⁻¹ * x)), Finset.sum_const]
  · have : (Finset.univ.filter fun k : H => (k : H ⧸ C) = (k0 : H ⧸ C)).card = Nat.card C := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_bij' (fun k hk => (⟨k0⁻¹ * k, ?_⟩ : C)) (fun c _ => k0 * c) ?_ ?_ ?_ ?_
      · have h2 := (Finset.mem_filter.mp hk).2
        rwa [eq_comm, QuotientGroup.eq] at h2
      · intro k hk; exact Finset.mem_univ _
      · intro c _
        rw [Finset.mem_filter, eq_comm, QuotientGroup.eq]
        exact ⟨Finset.mem_univ _, by simp⟩
      · intro k hk; simp
      · intro c _; simp
    rw [this, nsmul_eq_mul]
    exact Dvd.intro _ rfl
  · intro k hk
    have h2 := (Finset.mem_filter.mp hk).2
    rw [eq_comm, QuotientGroup.eq] at h2
    have h3 : k * u * k⁻¹ = k0 * ((k0⁻¹ * k) * u * (k0⁻¹ * k)⁻¹) * k0⁻¹ := by group
    rw [h3, (hC _ h2).eq, mul_inv_cancel_right]

/-- **Products with conjugates in the centralizer of an element.** The predicate on two elements $t$
and $u$ of a group $H$ that the centralizer $C_H(u)$ has a normal subgroup $M$ of odd order with
$t \cdot c t c^{-1} \in M$ for every $c \in C_H(u)$. -/
def CentralModOddAt (t u : H) : Prop :=
  ∃ M : Subgroup H, Odd (Nat.card M) ∧ (∀ m ∈ M, Commute u m) ∧
    (∀ c, Commute u c → ∀ m ∈ M, c * m * c⁻¹ ∈ M) ∧ ∀ c, Commute u c → t * (c * t * c⁻¹) ∈ M

-- Replacing `t` by a conjugate does not change `conjSum e (t * u)`.
private theorem conjSum_conj_mul (ht : t ^ 2 = 1) (hu : u ^ 2 = 1) (hc : Commute t u)
    (hO : ∀ h, Odd (orderOf (t * (h * t * h⁻¹)))) (hM : CentralModOddAt t (t * u))
    (he : ∀ g h, e (h * g * h⁻¹) = e g)
    (he4 : ∀ (u : H) (a : ℕ), u ^ 2 ^ a = 1 → ∀ M : Subgroup H, Odd (Nat.card M) →
      (∀ c, Commute u c → ∀ m ∈ M, c * m * c⁻¹ ∈ M) → (∀ m ∈ M, Commute u m) →
      ∀ n ∈ M, ∀ F : H → ℤ_[2], (∀ g h, F (h * g * h⁻¹) = F g) →
        ∑ g, e g * F (u * n * g) = ∑ g, e g * F (u * g)) (h x : H) :
    conjSum e ((h * t * h⁻¹) * u) x = conjSum e (t * u) x := by
  classical
  obtain ⟨M, hMo, hMc, hMn, hMt⟩ := hM
  obtain ⟨k, r, h1, h2, h3, h4⟩ := exists_conj_mul_eq ht hu hc hO h
  have hr : r ∈ M := by
    obtain ⟨l, hl⟩ := exists_eq_mul_conj h2 h4 ht
    rw [hl]
    exact hMt _ (h3.pow_right l)
  let F : H → ℤ_[2] := fun g => ∑ k : H, if k * g * k⁻¹ = x then (1 : ℤ_[2]) else 0
  have hF : ∀ g h, F (h * g * h⁻¹) = F g := by
    intro g h
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun k => ?_
    simp only [Equiv.coe_mulRight]
    congr 2
    group
  have h5 := he4 (t * u) 1 (by rw [pow_one, hc.mul_pow, ht, hu, one_mul]) M hMo hMn hMc r hr F hF
  rw [← sum_mul_card_eq_conjSum he, ← sum_mul_card_eq_conjSum he, ← h5, h1]
  refine (Fintype.sum_equiv (MulAut.conj k).toEquiv _ _ fun g => ?_).symm
  change e g * F (t * u * r * g) = e (k * g * k⁻¹) * F (k * (t * u * r) * k⁻¹ * (k * g * k⁻¹))
  rw [he, ← hF _ k]
  congr 2
  group

-- Summing over the conjugates of `t` turns `conjSum e u` into `conjSum e (t * u)`.
private theorem sum_conjSum_translate (x : H)
    (hr : ∀ h, conjSum e ((h * t * h⁻¹) * u) x = conjSum e (t * u) x) :
    ∑ h : H, conjSum e u ((h * t * h⁻¹)⁻¹ * x) =
      (Fintype.card H : ℤ_[2]) * conjSum e (t * u) x := by
  have h1 : ∑ h : H, conjSum e u ((h * t * h⁻¹)⁻¹ * x) =
      ∑ h : H, conjSum e ((h * t * h⁻¹) * u) x := by
    unfold conjSum
    rw [Finset.sum_comm, Finset.sum_comm (f := fun h k : H =>
      e ((k * ((h * t * h⁻¹) * u) * k⁻¹)⁻¹ * x))]
    refine Finset.sum_congr rfl fun k _ =>
      Fintype.sum_equiv (Equiv.mulLeft k⁻¹) _ _ fun h => ?_
    rw [Equiv.coe_mulLeft]
    congr 1
    group
  rw [h1, Finset.sum_congr rfl fun h _ => hr h]
  simp

/-- **A class function invariant under an involution.** Let $t$ and $w$ be commuting elements of a
finite group $H$ with $t^2 = w^2 = 1$, $w \ne 1$ and $w \ne t$. Suppose that $t \cdot h t h^{-1}$
has odd order for every $h \in H$, and that, both for $u = w$ and for $u = tw$, the centralizer
$C_H(u)$ has a normal subgroup of odd order that contains $t \cdot c t c^{-1}$ for every
$c \in C_H(u)$. Let $C$ be a subgroup of $H$ whose elements commute with $t$ and with $w$. Then
there is a function $a : H \to \mathbb{Z}_2$ with the following properties:

* $a$ is constant on conjugacy classes, and $a(1) = 0$;
* $\sum_{g \in H} a(g) = 2 |H| \varepsilon$ for some unit $\varepsilon$ of $\mathbb{Z}_2$;
* $a(t x) = a(x)$ for all $x \in H$;
* $|C|$ divides $a(x)$ in $\mathbb{Z}_2$ for all $x \in H$. -/
theorem exists_invariant {w : H} (ht : t ^ 2 = 1) (hw : w ^ 2 = 1) (hw1 : w ≠ 1) (hwt : w ≠ t)
    (hc : Commute t w) (hO : ∀ h, Odd (orderOf (t * (h * t * h⁻¹))))
    (hM1 : CentralModOddAt t (t * w)) (hM2 : CentralModOddAt t w) {C : Subgroup H}
    (hCt : ∀ c ∈ C, Commute c t) (hCw : ∀ c ∈ C, Commute c w) :
    ∃ a : H → ℤ_[2], (∀ g h, a (h * g * h⁻¹) = a g) ∧ a 1 = 0 ∧
      (∃ ε : ℤ_[2], ‖ε‖ = 1 ∧ ∑ g, a g = 2 * (Fintype.card H : ℤ_[2]) * ε) ∧
      (∀ x, a (t * x) = a x) ∧ ∀ x, ((Nat.card C : ℕ) : ℤ_[2]) ∣ a x := by
  obtain ⟨e, he, he1, he0, he4⟩ := exists_oddClassFunction H
  have hti := inv_eq_self_of_sq_eq_one ht
  have htw2 : (t * w) ^ 2 = 1 := by rw [hc.mul_pow, ht, hw, one_mul]
  have htw1 : t * w ≠ 1 := fun h => hwt (by rw [← hti]; exact eq_inv_of_mul_eq_one_right h)
  have httw : t * (t * w) = w := by rw [← mul_assoc, ← pow_two, ht, one_mul]
  have r1 := conjSum_conj_mul ht hw hc hO hM1 he he4
  have r2 := conjSum_conj_mul ht htw2 ((Commute.refl t).mul_right hc) hO
    (by rw [httw]; exact hM2) he he4
  let a : H → ℤ_[2] := fun x => conjSum e w x + conjSum e (t * w) x
  have hZ : ∀ x, ∑ h : H, a ((h * t * h⁻¹)⁻¹ * x) = (Fintype.card H : ℤ_[2]) * a x := by
    intro x
    simp only [a, Finset.sum_add_distrib]
    rw [sum_conjSum_translate x (fun h => r1 h x), sum_conjSum_translate x (fun h => r2 h x), httw]
    ring
  refine ⟨a, ?_, ?_, ⟨∑ g, e g, he1, ?_⟩, ?_, ?_⟩
  · intro g h
    simp only [a, conjSum_conj he]
  · simp only [a, conjSum_one he0 hw hw1, conjSum_one he0 htw2 htw1, add_zero]
  · simp only [a, Finset.sum_add_distrib, sum_conjSum]
    ring
  · let b : MonoidAlgebra ℚ_[2] H :=
      .ofCoeff (Finsupp.equivFunOnFinite.symm fun x => ((a x : ℤ_[2]) : ℚ_[2]))
    have hb : ∀ x, b.coeff x = ((a x : ℤ_[2]) : ℚ_[2]) := fun x => rfl
    have h1 := apply_eq_self_of_sum_conj (Representation.leftRegular ℚ_[2] H) ht (v := b) (by
      ext x
      have := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) (hZ x)
      simpa [hb, Representation.coeff_ofMulAction, Finsupp.finsetSum_apply, mul_assoc] using this)
    intro x
    have h2 := congrArg (fun z : MonoidAlgebra ℚ_[2] H => z.coeff x) h1
    simp only [Representation.coeff_ofMulAction, hb, hti, smul_eq_mul] at h2
    exact Subtype.ext h2
  · exact fun x => dvd_add (card_dvd_conjSum e x hCw)
      (card_dvd_conjSum e x fun c hc' => (hCt c hc').mul_right (hCw c hc'))

end ConjSum

end MathlibExt.GroupTheory.TwoAutomorphismSquare
