/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PrimeOrderSubgroups.Loxodromic

/-!
# Axes of elements of infinite order

An axis (`Axis`) is the set of powers of an element `c` of infinite order which form a coarse line
and a malnormal subgroup, such that every other translate of it has a small projection to it. The
main result, `exists_axis`, says that in a hyperbolic group with the torsion condition `Good`,
every element `z` of infinite order is a power of the generator of an axis.

The generator is found in the commensurator `comm z` of the powers of `z`. This subgroup contains
the powers of `z` with finite index (`comm_finite_index`), has no torsion (`comm_torsionfree`), and
has a centre of finite index (`comm_conj_eq`). The transfer to the centre embeds it in a
commutative group, and it is cyclic (`comm_cyclic`).
-/

@[expose] public section

namespace PrimeOrderSubgroups

universe u

variable {G : Type u} [Group G]

/-- The commensurator of an infinite cyclic subgroup. -/
private def comm (z : G) : Subgroup G where
  carrier := {g | ∃ n m : ℤ, n ≠ 0 ∧ m ≠ 0 ∧ g * z ^ n * g⁻¹ = z ^ m}
  mul_mem' := by
    rintro a b ⟨n, m, hn, hm, h⟩ ⟨n', m', hn', hm', h'⟩
    refine ⟨n' * n, m * m', mul_ne_zero hn' hn, mul_ne_zero hm hm', ?_⟩
    have e1 : b * z ^ (n' * n) * b⁻¹ = z ^ (m' * n) := by
      rw [zpow_mul, ← conj_zpow, h', ← zpow_mul]
    have e2 : a * z ^ (m' * n) * a⁻¹ = z ^ (m * m') := by
      rw [mul_comm m' n, zpow_mul, ← conj_zpow, h, ← zpow_mul]
    have : a * b * z ^ (n' * n) * (a * b)⁻¹ = a * (b * z ^ (n' * n) * b⁻¹) * a⁻¹ := by group
    rw [this, e1, e2]
  one_mem' := ⟨1, 1, one_ne_zero, one_ne_zero, by simp⟩
  inv_mem' := by
    rintro a ⟨n, m, hn, hm, h⟩
    refine ⟨m, n, hm, hn, ?_⟩
    rw [← h]
    group

private theorem mem_comm {z g : G} :
    g ∈ comm z ↔ ∃ n m : ℤ, n ≠ 0 ∧ m ≠ 0 ∧ g * z ^ n * g⁻¹ = z ^ m := Iff.rfl

private theorem mem_comm_pos {z g : G} (h : g ∈ comm z) :
    ∃ n m : ℤ, 0 < n ∧ m ≠ 0 ∧ g * z ^ n * g⁻¹ = z ^ m := by
  obtain ⟨n, m, hn, hm, h⟩ := h
  rcases lt_or_gt_of_ne hn with h0 | h0
  · refine ⟨-n, -m, by omega, by omega, ?_⟩
    rw [zpow_neg, zpow_neg, ← h]
    group
  · exact ⟨n, m, h0, hm, h⟩

private theorem self_mem_comm (z : G) : z ∈ comm z :=
  ⟨1, 1, one_ne_zero, one_ne_zero, by group⟩

/-- The commensurator stays in a bounded neighbourhood of the line. -/
private theorem comm_bounded {ℓ : Len G} {δ : ℕ} (H : ℓ.Hyp δ) {z : G} (hz : ¬ IsOfFinOrder z) :
    ∃ M, ∀ g ∈ comm z, ∃ j : ℤ, ℓ.D g (z ^ j) ≤ M := by
  obtain ⟨K, hK⟩ := line_zpow H hz
  have hA : (Subgroup.zpowers z : Set G) = Set.range fun i : ℤ => z ^ i := rfl
  have hpr : ℓ.PR (Subgroup.zpowers z : Set G) (4 * (2 * K + δ) + 5 * δ + 2) := by
    rw [hA]
    exact (hK.qc H).pr H
  set C := 4 * (2 * K + δ) + 5 * δ + 2 with hC
  refine ⟨K + 2 * C, fun g hg => ?_⟩
  obtain ⟨n, m, hn, hm, h⟩ := mem_comm_pos hg
  obtain ⟨N, hN⟩ := growth ℓ hz (2 * ℓ.D g 1 + C)
  have hconj : ∀ k : ℤ, g * z ^ (n * k) = z ^ (m * k) * g := by
    intro k
    rw [zpow_mul, zpow_mul, ← h, conj_zpow]
    group
  have hne : (Subgroup.zpowers z : Set G).Nonempty := ⟨1, one_mem _⟩
  obtain ⟨p, hp⟩ := ℓ.exists_near hne (g * z ^ (n * -(N : ℤ)))
  obtain ⟨q, hq⟩ := ℓ.exists_near hne (g * z ^ (n * (N : ℤ)))
  obtain ⟨y, hy⟩ := ℓ.exists_near hne g
  have hNn : (N : ℤ) ≤ n * N := by nlinarith [Int.natCast_nonneg (n := N)]
  have g1 := hN (n * -(N : ℤ)) (by rw [mul_neg, abs_neg, abs_of_nonneg (by omega)]; exact hNn)
  have g2 := hN (n * (N : ℤ)) (by rw [abs_of_nonneg (by omega)]; exact hNn)
  have a1 := hp.2 _ (Subgroup.zpow_mem_zpowers z (m * -(N : ℤ)))
  have a2 := hq.2 _ (Subgroup.zpow_mem_zpowers z (m * (N : ℤ)))
  have a3 := hy.2 1 (one_mem _)
  have b1 : ℓ.D (g * z ^ (n * -(N : ℤ))) (z ^ (m * -(N : ℤ))) = ℓ.D g 1 := by
    have := ℓ.D_mul (z ^ (m * -(N : ℤ))) g 1
    rwa [mul_one, ← hconj] at this
  have b2 : ℓ.D (g * z ^ (n * (N : ℤ))) (z ^ (m * (N : ℤ))) = ℓ.D g 1 := by
    have := ℓ.D_mul (z ^ (m * (N : ℤ))) g 1
    rwa [mul_one, ← hconj] at this
  have b3 : ℓ.D (g * z ^ (n * -(N : ℤ))) g = ℓ.D (z ^ (n * -(N : ℤ))) 1 := by
    have := ℓ.D_mul g (z ^ (n * -(N : ℤ))) 1
    rwa [mul_one] at this
  have b4 : ℓ.D g (g * z ^ (n * (N : ℤ))) = ℓ.D 1 (z ^ (n * (N : ℤ))) := by
    have := ℓ.D_mul g 1 (z ^ (n * (N : ℤ)))
    rwa [mul_one] at this
  have b5 := ℓ.D_mul g (z ^ (n * -(N : ℤ))) (z ^ (n * (N : ℤ)))
  have b6 := hK.mid (n * -(N : ℤ)) 0 (n * (N : ℤ)) (by nlinarith) (by nlinarith)
  simp only [zpow_zero] at b6
  have p1 := hpr _ _ _ _ hp hy
  have p2 := hpr _ _ _ _ hy hq
  have t1 := ℓ.D_tri (g * z ^ (n * -(N : ℤ))) p g
  have t2 := ℓ.D_tri p y g
  have t3 := ℓ.D_tri g y (g * z ^ (n * (N : ℤ)))
  have t4 := ℓ.D_tri y q (g * z ^ (n * (N : ℤ)))
  have t5 := ℓ.D_tri (g * z ^ (n * -(N : ℤ))) p (g * z ^ (n * (N : ℤ)))
  have t6 := ℓ.D_tri p q (g * z ^ (n * (N : ℤ)))
  have t7 := ℓ.D_tri p y q
  have c1 := ℓ.D_comm y g
  have c2 := ℓ.D_comm q (g * z ^ (n * (N : ℤ)))
  have c3 := ℓ.D_comm (z ^ (n * -(N : ℤ))) 1
  obtain ⟨j, hj⟩ := hy.1
  have hj : z ^ j = y := hj
  refine ⟨j, ?_⟩
  rw [hj]
  omega

private theorem comm_finite_index {ℓ : Len G} {δ : ℕ} (H : ℓ.Hyp δ) {z : G}
    (hz : ¬ IsOfFinOrder z) : ((Subgroup.zpowers z).subgroupOf (comm z)).FiniteIndex := by
  obtain ⟨M, hM⟩ := comm_bounded H hz
  have hfin : Finite {x : comm z // ℓ.l (x : G) ≤ M} :=
    Set.Finite.to_subtype ((ℓ.fin M).preimage (f := fun x : comm z => (x : G))
      Subtype.val_injective.injOn)
  have : Finite (comm z ⧸ (Subgroup.zpowers z).subgroupOf (comm z)) := by
    refine Finite.of_surjective (α := {x : comm z // ℓ.l (x : G) ≤ M})
      (fun x => ((x : comm z) : comm z ⧸ (Subgroup.zpowers z).subgroupOf (comm z))) ?_
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨j, hj⟩ := hM _ (inv_mem g.2)
      have hzj : z ^ j ∈ comm z := zpow_mem (self_mem_comm z) j
      refine ⟨⟨g * ⟨z ^ j, hzj⟩, ?_⟩, ?_⟩
      · have : ℓ.D ((g : G)⁻¹) (z ^ j) = ℓ.l ((g : G) * z ^ j) := by simp [Len.D]
        change ℓ.l ((g : G) * z ^ j) ≤ M
        omega
      · refine (QuotientGroup.eq.2 ?_).symm
        rw [inv_mul_cancel_left]
        change z ^ j ∈ Subgroup.zpowers z
        exact Subgroup.zpow_mem_zpowers z j
  exact Subgroup.finiteIndex_of_finite_quotient

private theorem conj_iter {g z : G} {n m : ℤ} (h : g * z ^ n * g⁻¹ = z ^ m) (i : ℕ) :
    g ^ i * z ^ (n ^ i) * (g ^ i)⁻¹ = z ^ (m ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e1 : g ^ (i + 1) * z ^ (n ^ (i + 1)) * (g ^ (i + 1))⁻¹ =
        g * (g ^ i * z ^ (n ^ (i + 1)) * (g ^ i)⁻¹) * g⁻¹ := by
      rw [pow_succ' g i]
      group
    have e2 : g ^ i * z ^ (n ^ (i + 1)) * (g ^ i)⁻¹ = z ^ (m ^ i * n) := by
      rw [pow_succ, zpow_mul, ← conj_zpow, ih, ← zpow_mul]
    rw [e1, e2, mul_comm, zpow_mul, ← conj_zpow, h, ← zpow_mul, pow_succ']

/-- By `orderOf_zpow'`, nonzero powers of an element of infinite order have infinite order. -/
theorem inf_zpow {z : G} (hz : ¬ IsOfFinOrder z) {n : ℤ} (hn : n ≠ 0) :
    ¬ IsOfFinOrder (z ^ n) := by
  rw [← orderOf_eq_zero_iff, orderOf_zpow' z hn, orderOf_eq_zero_iff.mpr hz, Nat.zero_div]

/-- The commensurator of an element of infinite order is torsion free. -/
private theorem comm_torsionfree (hG : Good G) {z : G} (hz : ¬ IsOfFinOrder z) {t : G}
    (ht : t ∈ comm z) (hf : IsOfFinOrder t) : t = 1 := by
  by_contra h1
  obtain ⟨n, m, hn, hm, h⟩ := ht
  obtain ⟨hp, hp2⟩ := hG.prime t h1 hf
  have hodd : Odd (orderOf t) := hp.odd_of_ne_two hp2
  have h2 := conj_iter h (orderOf t)
  rw [pow_orderOf_eq_one] at h2
  have h3 : n ^ orderOf t = m ^ orderOf t :=
    injective_zpow_iff_not_isOfFinOrder.2 hz (by simpa using h2)
  have h4 : n = m := hodd.strictMono_pow.injective h3
  subst h4
  have h5 : z ^ n * t * (z ^ n)⁻¹ ∈ Subgroup.zpowers t := by
    have : z ^ n * t * (z ^ n)⁻¹ = t := by
      have h6 : t * z ^ n = z ^ n * t := mul_inv_eq_iff_eq_mul.1 h
      rw [← h6, mul_inv_cancel_right]
    rw [this]
    exact Subgroup.mem_zpowers t
  have h6 := hG.maln' h1 hf h5
  have h7 : IsOfFinOrder (z ^ n) := hf.of_mem_zpowers h6
  exact inf_zpow hz hn h7

private theorem comm_pow_mem {ℓ : Len G} {δ : ℕ} (H : ℓ.Hyp δ) {z : G} (hz : ¬ IsOfFinOrder z)
    {g : G} (hg : g ∈ comm z) : ∃ i : ℕ, 0 < i ∧ ∃ j : ℤ, g ^ i = z ^ j := by
  have := comm_finite_index H hz
  obtain ⟨i, hi, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := (Subgroup.zpowers z).subgroupOf (comm z)) this.index_ne_zero ⟨g, hg⟩
  obtain ⟨j, hj⟩ := h
  exact ⟨i, hi, j, hj.symm⟩

/-- Elements of the commensurator centralise the powers of `z` which they conjugate to powers. -/
private theorem comm_conj_eq {ℓ : Len G} {δ : ℕ} (H : ℓ.Hyp δ) (hG : Good G) {z : G}
    (hz : ¬ IsOfFinOrder z) {g : G} (hg : g ∈ comm z) {n m : ℤ}
    (h : g * z ^ n * g⁻¹ = z ^ m) : n = m := by
  have hinj := injective_zpow_iff_not_isOfFinOrder.2 hz
  obtain ⟨i, hi, j, hj⟩ := comm_pow_mem H hz hg
  by_cases hj0 : j = 0
  · rw [hj0, zpow_zero] at hj
    have : g = 1 := comm_torsionfree hG hz hg (isOfFinOrder_iff_pow_eq_one.2 ⟨i, hi, hj⟩)
    subst this
    exact hinj (by simpa using h)
  have h2 := conj_iter h i
  rw [hj, ← zpow_add, ← zpow_neg, ← zpow_add] at h2
  have h3 : n ^ i = m ^ i := by
    have := hinj h2
    omega
  have h4 : |n| = |m| := by
    have := congrArg abs h3
    rw [abs_pow, abs_pow] at this
    exact (pow_left_inj₀ (abs_nonneg n) (abs_nonneg m) hi.ne').1 this
  rcases abs_eq_abs.1 h4 with h5 | h5
  · exact h5
  -- an inversion would invert a power of `g`
  have h6 : g * z ^ (j * n) * g⁻¹ = z ^ (j * n) := by
    have e : g * z ^ j * g⁻¹ = z ^ j := by
      rw [← hj, mul_inv_eq_iff_eq_mul, ← pow_succ, ← pow_succ']
    rw [zpow_mul, ← conj_zpow, e]
  have h7 : g * z ^ (n * j) * g⁻¹ = z ^ (m * j) := by
    rw [zpow_mul, ← conj_zpow, h, ← zpow_mul]
  rw [mul_comm j n, h7] at h6
  have h8 := hinj h6
  have h9 : m = n := mul_right_cancel₀ hj0 h8
  exact h9.symm

/-- The commensurator of an element of infinite order is cyclic. -/
private theorem comm_cyclic {ℓ : Len G} {δ : ℕ} (H : ℓ.Hyp δ) (hG : Good G) {z : G}
    (hz : ¬ IsOfFinOrder z) : ∃ c, comm z = Subgroup.zpowers c := by
  have hfi := comm_finite_index H hz
  set Z := (Subgroup.zpowers z).subgroupOf (comm z) with hZ
  have htf : ∀ t : comm z, IsOfFinOrder t → t = 1 := by
    intro t ht
    have : IsOfFinOrder (t : G) := by
      rw [← Submonoid.isOfFinOrder_coe] at ht
      exact ht
    exact Subtype.ext (comm_torsionfree hG hz t.2 this)
  have hcen : Z.normalCore ≤ Subgroup.center (comm z) := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨a, ha⟩ : ∃ a : ℤ, z ^ a = (x : G) := by
      have := Subgroup.normalCore_le Z hx
      exact this
    obtain ⟨b, hb⟩ : ∃ b : ℤ, z ^ b = (g : G) * x * (g : G)⁻¹ := hx g
    have := comm_conj_eq H hG hz g.2 (n := a) (m := b) (by rw [ha, hb])
    subst this
    rw [ha] at hb
    refine Subtype.ext ?_
    change (g : G) * x = x * g
    exact (eq_mul_inv_iff_mul_eq.1 hb).symm
  have hcfi : (Subgroup.center (comm z)).FiniteIndex := Subgroup.finiteIndex_of_le hcen
  have hinj : Function.Injective (MonoidHom.transferCenterPow (comm z)) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have h1 : x ^ (Subgroup.center (comm z)).index = 1 := by
      have := congrArg Subtype.val hx
      rwa [MonoidHom.transferCenterPow_apply] at this
    exact htf x (isOfFinOrder_iff_pow_eq_one.2
      ⟨_, Nat.pos_of_ne_zero hcfi.index_ne_zero, h1⟩)
  have hcomm : ∀ x y : comm z, x * y = y * x := by
    intro x y
    apply hinj
    rw [map_mul, map_mul]
    exact Subtype.ext ((Subgroup.mem_center_iff.1
      (MonoidHom.transferCenterPow (comm z) y).2 _))
  let : CommGroup (comm z) := { (inferInstance : Group (comm z)) with mul_comm := hcomm }
  have hcycZ : IsCyclic Z := by
    have : IsCyclic (Subgroup.zpowers z) := inferInstance
    have hle : Subgroup.zpowers z ≤ comm z := Subgroup.zpowers_le.2 (self_mem_comm z)
    exact isCyclic_of_injective (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hle).injective
  let f : comm z →* Z :=
    { toFun := fun x => ⟨x ^ Z.index, Subgroup.pow_index_mem Z x⟩
      map_one' := Subtype.ext (one_pow _)
      map_mul' := fun x y => Subtype.ext (mul_pow x y _) }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro x hx
    exact htf x (isOfFinOrder_iff_pow_eq_one.2
      ⟨_, Nat.pos_of_ne_zero hfi.index_ne_zero, congrArg Subtype.val hx⟩)
  have : IsCyclic (comm z) := isCyclic_of_injective f hf
  obtain ⟨c, hc⟩ := this.exists_generator
  refine ⟨c, le_antisymm ?_ (Subgroup.zpowers_le.2 c.2)⟩
  intro g hg
  obtain ⟨i, hi⟩ := hc ⟨g, hg⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- An axis: the powers of `c` form a malnormal coarse line whose translates overlap little. -/
structure Axis (ℓ : Len G) (c : G) (K C : ℕ) : Prop where
  /-- The generator has infinite order. -/
  inf : ¬ IsOfFinOrder c
  /-- The subgroup is malnormal. -/
  mal : ∀ k : G, ∀ e ∈ Subgroup.zpowers c, e ≠ 1 → k * e * k⁻¹ ∈ Subgroup.zpowers c →
    k ∈ Subgroup.zpowers c
  /-- The powers of `c` form a coarse line. -/
  line : ℓ.Line (fun i : ℤ => c ^ i) K
  /-- Nearest-point projection to the subgroup has the property `Len.PR`. -/
  pr : ℓ.PR (Subgroup.zpowers c : Set G) C
  /-- Other translates have small projections to the subgroup. -/
  small : ∀ g ∉ Subgroup.zpowers c, ∀ b ∈ (Subgroup.zpowers c : Set G),
    ∀ b' ∈ (Subgroup.zpowers c : Set G), ∀ p q, ℓ.Near (Subgroup.zpowers c : Set G) (g * b) p →
    ℓ.Near (Subgroup.zpowers c : Set G) (g * b') q → ℓ.D p q ≤ C

/-- The powers of the generator of an axis have infinite order, except `1`. -/
theorem Axis.torsionfree {ℓ : Len G} {c : G} {K C : ℕ} (h : Axis ℓ c K C) :
    ∀ e ∈ Subgroup.zpowers c, IsOfFinOrder e → e = 1 := by
  rintro _ ⟨i, rfl⟩ he
  have he : IsOfFinOrder (c ^ i) := he
  by_contra h1
  refine inf_zpow h.inf (n := i) ?_ he
  rintro rfl
  exact h1 (zpow_zero c)

/-- The projection property `Len.PR` is monotone in the constant. -/
theorem PR_mono {ℓ : Len G} {B : Set G} {C C' : ℕ} (h : ℓ.PR B C) (hC : C ≤ C') : ℓ.PR B C' := by
  intro u v p q hp hq
  have := h u v p q hp hq
  omega

/-- In a hyperbolic group with `Good`, every element of infinite order lies on an axis. -/
theorem exists_axis {ℓ : Len G} {δ : ℕ} (H : ℓ.Hyp δ) (hG : Good G) {z : G}
    (hz : ¬ IsOfFinOrder z) : ∃ c K C, z ∈ Subgroup.zpowers c ∧ Axis ℓ c K C := by
  obtain ⟨c, hc⟩ := comm_cyclic H hG hz
  have hzc : z ∈ Subgroup.zpowers c := hc ▸ self_mem_comm z
  have hcz : c ∈ comm z := hc ▸ Subgroup.mem_zpowers c
  have hcinf : ¬ IsOfFinOrder c := fun h => hz (h.of_mem_zpowers hzc)
  have hmal : ∀ k : G, ∀ e ∈ Subgroup.zpowers c, e ≠ 1 → k * e * k⁻¹ ∈ Subgroup.zpowers c →
      k ∈ Subgroup.zpowers c := by
    intro k e he he1 hk
    rw [← hc] at he hk ⊢
    obtain ⟨i, hi, j, hj⟩ := comm_pow_mem H hz he
    obtain ⟨i', hi', j', hj'⟩ := comm_pow_mem H hz hk
    have hj0 : j ≠ 0 := by
      rintro rfl
      exact he1 (comm_torsionfree hG hz he
        (isOfFinOrder_iff_pow_eq_one.2 ⟨i, hi, by simpa using hj⟩))
    have hj0' : j' ≠ 0 := by
      rintro rfl
      have := comm_torsionfree hG hz hk
        (isOfFinOrder_iff_pow_eq_one.2 ⟨i', hi', by simpa using hj'⟩)
      exact he1 (by simpa using this)
    refine ⟨j * i', j' * i, mul_ne_zero hj0 (by omega), mul_ne_zero hj0' (by omega), ?_⟩
    rw [zpow_mul, zpow_mul, ← hj, ← hj', zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul,
      conj_pow, mul_comm i i']
  obtain ⟨K, hK⟩ := line_zpow H hcinf
  obtain ⟨T, hT⟩ := overlap H hcinf
  have hpr : ℓ.PR (Subgroup.zpowers c : Set G) (4 * (2 * K + δ) + 5 * δ + 2) :=
    (hK.qc H).pr H
  refine ⟨c, K, max (4 * (2 * K + δ) + 5 * δ + 2) T, hzc, hcinf, hmal, hK,
    PR_mono hpr (le_max_left _ _), ?_⟩
  intro g hg b hb b' hb' p q hp hq
  by_contra hcon
  obtain ⟨n, m, hn, hm, h⟩ := hT g b hb b' hb' p q hp hq
    (lt_of_le_of_lt (le_max_right _ _) (not_le.1 hcon))
  refine hg (hmal g (c ^ n) (Subgroup.zpow_mem_zpowers c n) ?_ ?_)
  · intro e
    exact hn (injective_zpow_iff_not_isOfFinOrder.2 hcinf (by simpa using e))
  · rw [h]
    exact Subgroup.zpow_mem_zpowers c m

end PrimeOrderSubgroups
