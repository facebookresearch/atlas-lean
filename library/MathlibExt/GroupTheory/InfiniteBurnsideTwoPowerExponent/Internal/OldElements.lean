/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.LiftConj
import Mathlib.Tactic

/-!
# Lifting finite subgroups and their index-two extensions

Assume a full stage with `ESConst`, `4 ∣ n` and `τ * (10 * ρ) ≤ L / 4`. Finite subgroups
consisting of images of finite-order elements lift isomorphically. A finite subgroup not admitting
such a lift determines a unique class modulo the relators.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside DihedralGroup

variable {Γ Q : Type*} [Group Γ] [Group Q]

/-- An element of a quotient with a finite-order lift. -/
def Old (π : Γ →* Q) (x : Q) : Prop := ∃ u : Γ, IsOfFinOrder u ∧ π u = x

/-- A section of `π` on the given subgroup. -/
def SplitsOn (π : Γ →* Q) (S : Subgroup Q) : Prop := ∃ σ : S →* Γ, ∀ x : S, π (σ x) = x

private theorem finite_rotation {a : ZMod 0} (h : IsOfFinOrder (r a)) : r a = 1 := by
  obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  rw [r_pow, ← r_zero] at he
  have hzero := r.inj he
  have hm' : (m : ZMod 0) ≠ 0 := by exact_mod_cast hm.ne'
  rw [(mul_eq_zero.mp hzero).resolve_right hm', r_zero]

private theorem finite_dihedral {a : DihedralGroup 0} (h : IsOfFinOrder a) :
    a = 1 ∨ ∃ i, a = sr i := by
  cases a with
  | r i => exact .inl (finite_rotation h)
  | sr i => exact .inr ⟨i, rfl⟩

/-- An injective restriction of a homomorphism admits a section over subgroups of its image. -/
theorem section_of_image (π : Γ →* Q) (S : Subgroup Q) (R : Subgroup Γ)
    (im : S ≤ R.map π) (ker : ∀ x ∈ R, π x = 1 → x = 1) : SplitsOn π S := by
  have h : ∀ x : S, ∃ y ∈ R, π y = x := fun x => im x.2
  choose f hf hπ using h
  have hm : ∀ a b, f (a * b) = f a * f b := by
    intro a b
    apply mul_inv_eq_one.mp
    apply ker _ (R.mul_mem (hf _) (R.inv_mem (R.mul_mem (hf _) (hf _))))
    rw [map_mul, map_inv, map_mul, hπ, hπ, hπ, Subgroup.coe_mul, mul_inv_cancel]
  exact ⟨MonoidHom.mk' f hm, hπ⟩

namespace EStageFull

variable {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}
  (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ) [(rel d n L).Normal]

local notation "π" => QuotientGroup.mk' (rel d n L)

include hS hC

variable {E : Subgroup Γ} {θ : E →* DihedralGroup 0} {t : E}
  {P : Type*} [Group P] {ψ : E →* P}

omit hS hC in
private theorem finite_of_square (hn : 0 < n) (hP : IsTame n P)
    (hψ : ∀ a, θ a = 1 → ψ a = 1 → a = 1) {a : E} (ha : θ a * θ a = 1) :
    IsOfFinOrder (a : Γ) := by
  have h : θ (a ^ 2) = θ 1 := by rw [pow_two, map_mul, ha, map_one]
  have h' := IsCanonical.pow_eq_of_theta hP hψ h
  rw [one_pow, ← pow_mul] at h'
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * n, by omega, by simpa using congrArg Subtype.val h'⟩

private theorem lift_rotation (hE : IsEClass d n L E) (ht : θ t = r 1) (hP : IsTame n P)
    (hψ : ∀ a, θ a = 1 → ψ a = 1 → a = 1) {u v : E} (he : π u = π v) :
    ∃ k : ℤ, u * v⁻¹ = (t ^ n) ^ k := by
  have h : ((u * v⁻¹ : E) : Γ) ∈ rel d n L := by
    apply (QuotientGroup.eq_one_iff _).1
    change π ((u : Γ) * (v : Γ)⁻¹) = 1
    rw [map_mul, map_inv, he, mul_inv_cancel]
  have h' := hS.mem_rotE_of_rel hC hE h (u * v⁻¹).2
  rw [hS.rotE_eq_zpowers hC hE hP hψ ht] at h'
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h'
  exact ⟨k, Subtype.ext (by simpa using hk.symm)⟩

private theorem rotation_old (h4 : 4 ∣ n) (hE : IsEClass d n L E)
    (ht : θ t = r 1) (hP : IsTame n P) (hψ : ∀ a, θ a = 1 → ψ a = 1 → a = 1)
    {u : E} {i : ZMod 0} (hu : θ u = r i) (ho : Old π (π u)) :
    ∃ a : E, θ a = 1 ∧ π a = π u := by
  obtain ⟨v, hv, ev⟩ := ho
  obtain ⟨w, hw, hwf, hwπ⟩ := hS.finite_lift_in_class hC h4 hE hv
    (by rw [ev]; exact ⟨u, u.2, rfl⟩)
  let a : E := ⟨w, hw⟩
  have h : π a = π u := hwπ.trans ev
  obtain ⟨k, hk⟩ := hS.lift_rotation hC hE ht hP hψ h
  have ht' : θ a = r ((n : ZMod 0) * (Int.cast k : ZMod 0) + i) := by
    have e : a = (t ^ n) ^ k * u := by rw [← hk, inv_mul_cancel_right]
    rw [e, map_mul, map_zpow, map_pow, ht, hu, r_one_pow, r_zpow, r_mul_r]
  have ha : IsOfFinOrder a := by
    obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp hwf
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, Subtype.ext (by simpa [a] using h1)⟩
  have hf : IsOfFinOrder (θ a) := by
    obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by rw [← map_pow, h1, map_one]⟩
  rw [ht'] at hf
  exact ⟨a, ht'.trans (finite_rotation hf), h⟩

/-- A common element of two inequivalent class images has a finite-order lift. -/
theorem old_of_two_classes {E F : EAxisId d n L} (hne : ∀ k ∈ rel d n L, E ≠ ecj hS.lhyp k F)
    {x : Γ ⧸ rel d n L} (he : x ∈ E.1.map π) (hf : x ∈ F.1.map π) : Old π x := by
  obtain ⟨g, rfl⟩ := (show Function.Surjective π from QuotientGroup.mk_surjective) x
  have fixes : ∀ A : EAxisId d n L, π g ∈ A.1.map π → EFixes hS.lhyp g A := by
    rintro A ⟨u, hu, e⟩
    have hk : u * g⁻¹ ∈ rel d n L := by
      apply (QuotientGroup.eq_one_iff _).1
      change π (u * g⁻¹) = 1
      rw [map_mul, map_inv, e, mul_inv_cancel]
    refine ⟨_, hk, ?_⟩
    rw [ecj_ecj, inv_mul_cancel_right]
    exact Subtype.ext (conjS_eq_of_mem hu)
  have fin : ∀ {A B : Subgroup Γ}, IsEClass d n L A → IsEClass d n L B → A ≠ B →
      ∀ w ∈ A, w ∈ B → IsOfFinOrder w := by
    intro A B hA hB hne' w ha hb
    by_contra h
    exact hne' (hS.eclass_eq_of_mem hC.toEConst hA hB ha hb fun m hm e =>
      h (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, e⟩))
  obtain ⟨k, hk, a, -, b, -, hh⟩ := hS.fixed_pair_even hC (fixes E he) (fixes F hf) hne
  rcases hh with ⟨w, hwe, hwf, hw⟩ | ⟨B, hB, hne', -, w, hwb, hwf, hw, -⟩
  · refine ⟨w, fin E.2 (ecj hS.lhyp k F).2 (fun h => hne k hk (Subtype.ext h)) w hwe hwf, ?_⟩
    have e : π (g * w⁻¹) = 1 := (QuotientGroup.eq_one_iff _).2 hw
    rw [map_mul, map_inv, mul_inv_eq_one] at e
    exact e.symm
  · refine ⟨w, fin hB (ecj hS.lhyp k F).2 hne' w hwb hwf, ?_⟩
    have e : π (w * g⁻¹) = 1 := (QuotientGroup.eq_one_iff _).2 hw
    rwa [map_mul, map_inv, mul_inv_eq_one] at e

/-- An element without a finite-order lift confines all its transporters to one class image. -/
theorem mem_class_of_not_old {E : EAxisId d n L} {x g : Γ ⧸ rel d n L}
    (hx : x ∈ E.1.map π) (hnew : ¬ Old π x) (h : g⁻¹ * x * g ∈ E.1.map π) : g ∈ E.1.map π := by
  obtain ⟨v, rfl⟩ := (show Function.Surjective π from QuotientGroup.mk_surjective) g
  by_cases he : EFixes hS.lhyp v E
  · obtain ⟨l, hl, hle⟩ := hS.mem_of_fixes hC he
    exact ⟨_, hle, by rw [map_mul, show π l = 1 from (QuotientGroup.eq_one_iff l).2 hl, one_mul]⟩
  apply (hnew (hS.old_of_two_classes hC (F := ecj hS.lhyp v E)
    (fun k hk e => he ⟨k, hk, e.symm⟩) hx ?_)).elim
  obtain ⟨u, hu, e⟩ := h
  exact ⟨v * u * v⁻¹, mem_conjS.mpr (by simpa [mul_assoc] using hu), by
    rw [map_mul, map_mul, map_inv, e]; group⟩

/-- When `4 ∣ n`, a subgroup of a class image consisting of old elements admits a section. -/
private theorem splitsOn_class (h4 : 4 ∣ n) {E : Subgroup Γ} (hE : IsEClass d n L E)
    {S : Subgroup (Γ ⧸ rel d n L)} (hs : S ≤ E.map π) (ho : ∀ x ∈ S, Old π x) : SplitsOn π S := by
  obtain ⟨θ, ⟨t, ht⟩, P, _, ψ, hP, hψ⟩ := hS.canon E hE
  have repr : ∃ i : ZMod 0, ∀ x ∈ S, ∃ u : E, π u = x ∧ (θ u = 1 ∨ θ u = sr i) := by
    by_cases h : ∃ v : E, π v ∈ S ∧ ∃ i, θ v = sr i
    · obtain ⟨v, hv, i, hi⟩ := h
      refine ⟨i, ?_⟩
      intro x hx
      obtain ⟨a, ha, ea⟩ := hs hx
      let u : E := ⟨a, ha⟩
      have eu : π u = x := ea
      rcases hθ : θ u with j | j
      · obtain ⟨b, hb, e⟩ := hS.rotation_old hC h4 hE ht hP hψ hθ (eu.symm ▸ ho x hx)
        exact ⟨b, e.trans eu, .inl hb⟩
      · have hr : θ (u * v) = r (i - j) := by rw [map_mul, hθ, hi, sr_mul_sr]
        have hh : π ((u * v : E) : Γ) ∈ S := by
          rw [Subgroup.coe_mul, map_mul, eu]; exact S.mul_mem hx hv
        obtain ⟨b, hb, e⟩ := hS.rotation_old hC h4 hE ht hP hψ hr (ho _ hh)
        refine ⟨b * v⁻¹, ?_, .inr ?_⟩
        · rw [Subgroup.coe_mul, map_mul, e, Subgroup.coe_mul, map_mul, Subgroup.coe_inv, map_inv,
            mul_inv_cancel_right, eu]
        · rw [map_mul, map_inv, hb, hi, one_mul, inv_eq_of_mul_eq_one_right (sr_mul_self _)]
    · refine ⟨0, ?_⟩
      intro x hx
      obtain ⟨a, ha, ea⟩ := hs hx
      let u : E := ⟨a, ha⟩
      have eu : π u = x := ea
      rcases hθ : θ u with j | j
      · obtain ⟨b, hb, e⟩ := hS.rotation_old hC h4 hE ht hP hψ hθ (eu.symm ▸ ho x hx)
        exact ⟨b, e.trans eu, .inl hb⟩
      · exact (h ⟨u, by rw [eu]; exact hx, j, hθ⟩).elim
  obtain ⟨i, hi⟩ := repr
  let R : Subgroup E := {
    carrier := {a | θ a = 1 ∨ θ a = sr i}
    one_mem' := .inl (map_one _)
    mul_mem' := by
      intro a b ha hb
      change θ (a * b) = 1 ∨ θ (a * b) = sr i
      rcases ha with h | h <;> rcases hb with h' | h' <;> simp [h, h']
    inv_mem' := by
      intro a ha
      change θ a⁻¹ = 1 ∨ θ a⁻¹ = sr i
      rcases ha with h | h <;> simp [h]
  }
  have him : S ≤ R.map ((π).comp E.subtype) := by
    intro x hx
    obtain ⟨u, e, hu⟩ := hi x hx
    exact ⟨u, hu, e⟩
  have ker : ∀ a ∈ R, π a = 1 → a = 1 := by
    intro a ha h
    have hf : IsOfFinOrder (a : Γ) := finite_of_square hC.pos hP hψ (by
      rcases ha with h1 | h1
      · rw [h1, one_mul]
      · rw [h1, sr_mul_self])
    by_contra hne
    have hr := hS.mem_rotE_of_rel hC hE ((QuotientGroup.eq_one_iff _).mp h) a.2
    have hne' : (a : Γ) ≠ 1 := fun h' => hne (Subtype.ext h')
    obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
    exact rotE_pow_ne_one (hS.canon E hE) hC.even hC.pos hr hne' m hm h1
  obtain ⟨σ, hσ⟩ := section_of_image _ _ _ him ker
  exact ⟨E.subtype.comp σ, hσ⟩

/-- When `4 ∣ n` and `τ * (10 * ρ) ≤ L / 4`, the quotient map admits a section on every finite
subgroup consisting of old elements. -/
theorem splitsOn_old (h4 : 4 ∣ n) (hsmall : τ * (10 * ρ) ≤ L / 4)
    (S : Subgroup (Γ ⧸ rel d n L)) [Finite S] (ho : ∀ x ∈ S, Old π x) : SplitsOn π S := by
  rcases hS.finite_subgroup_quotient hC hsmall S with ⟨E, hE, hs⟩ | ⟨R, hR, hinj⟩
  · exact hS.splitsOn_class hC h4 hE hs ho
  · exact section_of_image π S R hR.ge hinj

/-- Suppose `4 ∣ n`. If a new element in a class image squares into an old subgroup of that image,
an element of square one centralising the class image translates its coset to old elements. -/
theorem adjust_coset (h4 : 4 ∣ n) {E : Subgroup Γ} (hE : IsEClass d n L E)
    {S : Subgroup (Γ ⧸ rel d n L)} (hs : S ≤ E.map π) (ho : ∀ x ∈ S, Old π x)
    {s : Γ ⧸ rel d n L} (hmem : s ∈ E.map π) (hne : ¬ Old π s) (h2 : s * s ∈ S) :
    ∃ z : Γ ⧸ rel d n L, z * z = 1 ∧ (∀ x ∈ E.map π, Commute z x) ∧
      ∀ x ∈ S, Old π (z * s * x) := by
  obtain ⟨θ, ⟨t, ht⟩, P, _, ψ, hP, hψ⟩ := hS.canon E hE
  obtain ⟨w, hw, ew⟩ := hmem
  let u : E := ⟨w, hw⟩
  have eu : π u = s := ew
  obtain ⟨i, hi⟩ : ∃ i : ZMod 0, θ u = r i := by
    rcases h : θ u with i | i
    · exact ⟨_, rfl⟩
    · exact (hne ⟨u, finite_of_square hC.pos hP hψ (by rw [h, sr_mul_self]), eu⟩).elim
  have hh : Old π (π ((u * u : E) : Γ)) := by
    rw [Subgroup.coe_mul, map_mul, eu]; exact ho _ h2
  obtain ⟨a, ha, ea⟩ := hS.rotation_old hC h4 hE ht hP hψ
    (show θ (u * u) = r (i + i) by rw [map_mul, hi, r_mul_r]) hh
  obtain ⟨k, hk⟩ := hS.lift_rotation hC hE ht hP hψ ea.symm
  let b := t ^ k
  let z := b ^ (n / 2)
  have hz : z * z = (t ^ n) ^ k := by
    dsimp [z, b]
    rw [← pow_two, ← pow_mul, Nat.div_mul_cancel hC.even.two_dvd, ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast]
  have hθ : θ z = θ u := by
    have hθ' := congrArg θ (hz.trans hk.symm)
    simp only [map_mul, map_inv, ha, inv_one, mul_one, hi, r_mul_r] at hθ'
    obtain ⟨j, hj⟩ : ∃ j, θ z = r j := by
      dsimp [z, b]; rw [map_pow, map_zpow, ht, r_zpow, r_pow]; exact ⟨_, rfl⟩
    rw [hj, r_mul_r] at hθ'
    rw [hj, hi]
    have h' : j + j = i + i := r.inj hθ'
    exact congrArg r (show j = i from by rw [← two_mul, ← two_mul] at h';
                                          exact mul_left_cancel₀ (by norm_num) h')
  have hzπ : π z * π z = 1 := by
    have htπ : π ((t : Γ) ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr
      (hS.pow_t_mem_rel hC.toEConst hE hP hψ ht)
    rw [← map_mul, ← Subgroup.coe_mul, hz, Subgroup.coe_zpow, Subgroup.coe_pow, map_zpow,
      htπ, one_zpow]
  refine ⟨(π z)⁻¹, by rw [← mul_inv_rev, hzπ, inv_one], ?_, ?_⟩
  · intro x hx
    let B : E.map π := ⟨π b, b, b.2, rfl⟩
    let X : E.map π := ⟨x, hx⟩
    have h := congrArg Subtype.val ((hS.isTame_map_mk hC hE h4).half_comm B X)
    apply Commute.inv_left
    rw [show (z : Γ) = (b : Γ) ^ (n / 2) by simp [z], map_pow]
    exact h
  · intro x hx
    obtain ⟨v, hv, e⟩ := ho x hx
    obtain ⟨y, hy, hfin, he⟩ := hS.finite_lift_in_class hC h4 hE hv (by rw [e]; exact hs hx)
    let c : E := ⟨y, hy⟩
    have hfc : IsOfFinOrder (θ c) := by
      obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      have hmc : c ^ m = 1 := Subtype.ext (by simpa [c] using h1)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by rw [← map_pow, hmc, map_one]⟩
    refine ⟨(z⁻¹ * u * c : E), finite_of_square hC.pos hP hψ ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, hθ, inv_mul_cancel, one_mul]
      rcases finite_dihedral hfc with h | ⟨j, h⟩
      · rw [h, one_mul]
      · rw [h, sr_mul_self]
    · rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv, eu,
        show π c = x from he.trans e]

/-- When `4 ∣ n`, the image of a class has a dihedral coordinate in which precisely the
identity and the reflections correspond to elements admitting finite-order lifts. -/
theorem class_coordinate (h4 : 4 ∣ n) {E : Subgroup Γ} (hE : IsEClass d n L E) :
    ∃ θ : E.map π →* DihedralGroup n, (∃ u, θ u = r 1) ∧ ∀ x : E.map π,
      Old π x ↔ θ x = 1 ∨ ∃ i, θ x = sr i := by
  obtain ⟨θ, ⟨t, ht⟩, P, _, ψ, hP, hψ⟩ := hS.canon E hE
  let f := (reduceDihedral n).comp θ
  have same : ∀ u v : E, π u = π v → f u = f v := by
    intro u v h
    obtain ⟨k, hk⟩ := hS.lift_rotation hC hE ht hP hψ h
    have ht' : f (t ^ n) = 1 := reduceDihedral_theta_pow ht
    apply mul_inv_eq_one.mp
    rw [← map_inv, ← map_mul, hk, map_zpow, ht', one_zpow]
  have surj : ∀ x : E.map π, ∃ u : E, π u = x := by
    rintro ⟨x, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  choose lift hl using surj
  let φ : E.map π →* DihedralGroup n := MonoidHom.mk' (fun x => f (lift x)) (by
    intro x y
    rw [← map_mul]
    apply same
    rw [hl, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, hl, hl])
  have eq : ∀ x : E.map π, ∀ u : E, π u = x → φ x = reduceDihedral n (θ u) := by
    intro x u e
    exact same _ _ ((hl x).trans e.symm)
  refine ⟨φ, ⟨(π).subgroupMap E t, ?_⟩, fun x => ?_⟩
  · rw [eq _ t rfl, ht]; change r (ZMod.castHom _ _ 1) = _; rw [map_one]
  constructor
  · rintro ⟨v, hv, ev⟩
    obtain ⟨w, hw, hfin, he⟩ := hS.finite_lift_in_class hC h4 hE hv (by rw [ev]; exact x.2)
    let u : E := ⟨w, hw⟩
    have hf : IsOfFinOrder (θ u) := by
      obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      have e' : u ^ m = 1 := Subtype.ext (by simpa [u] using e)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by rw [← map_pow, e', map_one]⟩
    rw [eq _ u (he.trans ev)]
    rcases finite_dihedral hf with h | ⟨i, hi⟩
    · exact .inl (by rw [h, map_one])
    · right; rw [hi]; exact ⟨_, rfl⟩
  · rw [eq _ _ (hl x)]
    intro h
    rcases hθ : θ (lift x) with i | i
    · rw [hθ] at h
      have he : reduceDihedral n (θ (lift x)) = 1 := by
        rw [hθ]
        rcases h with h | ⟨j, h⟩
        · exact h
        · cases h
      obtain ⟨k, hk⟩ := eq_r_of_reduceDihedral_eq_one he
      let w := lift x * ((t ^ n) ^ k)⁻¹
      have hw : θ w = 1 := by
        dsimp [w]
        rw [map_mul, map_inv, map_zpow, map_pow, ht, r_one_pow, r_zpow, hk, mul_inv_cancel]
      have hπ : π ((t : Γ) ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr
        (hS.pow_t_mem_rel hC.toEConst hE hP hψ ht)
      refine ⟨w, finite_of_square hC.pos hP hψ (by rw [hw, one_mul]), ?_⟩
      unfold w
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow, Subgroup.coe_pow, map_mul,
        map_inv, map_zpow, hπ, one_zpow, inv_one, mul_one, hl]
    · exact ⟨lift x, finite_of_square hC.pos hP hψ (by rw [hθ, sr_mul_self]), hl x⟩

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
