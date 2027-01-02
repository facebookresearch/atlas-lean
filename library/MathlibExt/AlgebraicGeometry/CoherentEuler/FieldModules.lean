/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.TwoChart

/-!
# Finitely generated subgroups of a field

For a subgroup `M` of a field, `mulStab M` is the ring of the elements that multiply `M` into
itself, and `FGo A M` says that `M` is contained in the span over the subring `A` of a finite subset
of `M`. This does not say that `A` multiplies `M` into itself. If it does, that is, if
`A ≤ mulStab M`, then `FGo A M` says that `M` is a finitely generated `A`-module. Let
`M₀` and `M₁` be subgroups of `M₂` such that `A` multiplies `M₀`, `M₁` and `M₂` into themselves. Let
`g ≠ 0` be an element such that `g` multiplies `M₀` and `M₂` into themselves, `g⁻¹` multiplies `M₁`
and `M₂` into themselves, and powers of `g` and of `g⁻¹` multiply each element of `M₂` into `M₀` and
into `M₁`.

* `FGo.inf`: if `A` is Noetherian and `M₀` and `M₁` are finitely generated over rings contained in
  `A[g]` and in `A[g⁻¹]`, then `M₀ ⊓ M₁` is finitely generated over `A`.
* `FGo.exists_bound`: if `M₂` is finitely generated over a ring contained in `A[g, g⁻¹]`, then
  `M₂ = M₀ + g ^ c M₁` for all large `c`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.TwoChart

variable {L : Type*} [Field L]

-- The multipliers of a subgroup.
def mulStab (M : AddSubgroup L) : Subring L where
  carrier := {c | ∀ s ∈ M, c * s ∈ M}
  mul_mem' ha hb s hs := by rw [mul_assoc]; exact ha _ (hb s hs)
  one_mem' s hs := by rwa [one_mul]
  add_mem' ha hb s hs := by rw [add_mul]; exact add_mem (ha s hs) (hb s hs)
  zero_mem' s _ := by rw [zero_mul]; exact zero_mem _
  neg_mem' ha s hs := by rw [neg_mul]; exact neg_mem (ha s hs)

-- The subgroup `M` is contained in the span over the subring `A` of a finite subset of `M`. If
-- `A ≤ mulStab M`, this says that `M` is a finitely generated `A`-module.
def FGo (A : Subring L) (M : AddSubgroup L) : Prop :=
  ∃ S : Finset L, (S : Set L) ⊆ M ∧ ∀ G : AddSubgroup L, (S : Set L) ⊆ G → A ≤ mulStab G → M ≤ G

private theorem closure_le_mulStab {A : Subring L} {T : Set L} {G : AddSubgroup L}
    (hA : A ≤ mulStab G) (hT : T ⊆ mulStab G) : Subring.closure (A ∪ T) ≤ mulStab G :=
  Subring.closure_le.2 (Set.union_subset hA hT)

-- A stable subgroup as a submodule.
private def toSub (A : Subring L) (M : AddSubgroup L) (h : A ≤ mulStab M) : Submodule A L :=
  { M with smul_mem' := fun a s hs ↦ h a.2 s hs }

variable {A : Subring L} {M M₀ M₁ M₂ : AddSubgroup L} {g : L}

-- Multiplication by a multiplier.
private def mulL (h : A ≤ mulStab M) (hg : g ∈ mulStab M) : Module.End A (toSub A M h) :=
  (LinearMap.mulLeft A g).restrict fun s hs ↦ hg s hs

private theorem FGo.fgBy {A₀ : Subring L} (h : A ≤ mulStab M) (hg : g ∈ mulStab M)
    (hA₀ : A₀ ≤ Subring.closure (A ∪ {g})) (hM : FGo A₀ M) : FGBy (mulL h hg) := by
  classical
  obtain ⟨S, hS, hS'⟩ := hM
  let S' : Finset (toSub A M h) := S.attach.image fun s ↦ ⟨s.1, hS s.2⟩
  refine ⟨S', fun v ↦ ?_⟩
  set Q := Submodule.span A {w | ∃ s ∈ S', ∃ n : ℕ, w = (mulL h hg ^ n) s} with hQ
  let G : AddSubgroup L := (Q.map (toSub A M h).subtype).toAddSubgroup
  have hG : M ≤ G := by
    refine hS' G (fun s hs ↦ ?_) (hA₀.trans (closure_le_mulStab ?_ ?_))
    · exact ⟨⟨s, hS hs⟩, Submodule.subset_span ⟨_, Finset.mem_image_of_mem _
        (Finset.mem_attach S ⟨s, hs⟩), 0, rfl⟩, rfl⟩
    · rintro a ha _ ⟨q, hq, rfl⟩
      exact ⟨(⟨a, ha⟩ : A) • q, Q.smul_mem _ hq, rfl⟩
    · rintro _ rfl _ ⟨q, hq, rfl⟩
      refine ⟨mulL h hg q, ?_, rfl⟩
      induction hq using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨s, hs, n, rfl⟩ := hx
        exact Submodule.subset_span ⟨s, hs, n + 1, by rw [pow_succ', mul_apply_eq_comp]⟩
      | zero => rw [map_zero]; exact Q.zero_mem
      | add a b _ _ ha hb => rw [map_add]; exact Q.add_mem ha hb
      | smul c a _ ha => rw [map_smul]; exact Q.smul_mem c ha
  obtain ⟨q, hq, hqv⟩ := hG v.2
  rwa [← Subtype.ext hqv]

-- The two-chart step for subgroups of a field.
theorem FGo.inf [IsNoetherianRing A] (hg : g ≠ 0) (h₀ : M₀ ≤ M₂) (h₁ : M₁ ≤ M₂)
    (hA₀ : A ≤ mulStab M₀) (hA₁ : A ≤ mulStab M₁) (hA₂ : A ≤ mulStab M₂)
    (hg₀ : g ∈ mulStab M₀) (hg₁ : g⁻¹ ∈ mulStab M₁) (hg₂ : g ∈ mulStab M₂)
    (hg₂' : g⁻¹ ∈ mulStab M₂) {A₀ A₁ : Subring L} (hA₀' : A₀ ≤ Subring.closure (A ∪ {g}))
    (hA₁' : A₁ ≤ Subring.closure (A ∪ {g⁻¹})) (fg₀ : FGo A₀ M₀) (fg₁ : FGo A₁ M₁)
    (l₀ : ∀ s ∈ M₂, ∃ k : ℕ, g ^ k * s ∈ M₀) (l₁ : ∀ s ∈ M₂, ∃ k : ℕ, g⁻¹ ^ k * s ∈ M₁) :
    FGo A (M₀ ⊓ M₁) := by
  classical
  let y : toSub A M₂ hA₂ ≃ₗ[A] toSub A M₂ hA₂ :=
    LinearEquiv.ofLinearMap (mulL hA₂ hg₂) (mulL hA₂ hg₂')
      (LinearMap.ext fun s ↦ Subtype.ext (mul_inv_cancel_left₀ hg _))
      (LinearMap.ext fun s ↦ Subtype.ext (inv_mul_cancel_left₀ hg _))
  have hy (n : ℕ) (s) : ((y ^ n) s : L) = g ^ n * s := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc, ← ih]; rfl
  have hy' (n : ℕ) (s) : ((y⁻¹ ^ n) s : L) = g⁻¹ ^ n * s := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc, ← ih]; rfl
  let i₀ : toSub A M₀ hA₀ →ₗ[A] toSub A M₂ hA₂ := Submodule.inclusion h₀
  let i₁ : toSub A M₁ hA₁ →ₗ[A] toSub A M₂ hA₂ := Submodule.inclusion h₁
  have hK : Module.Finite A (LinearMap.ker (i₀.coprod (-i₁))) := by
    refine ker_fg (P := A) (y := y) (i₀ := i₀) (t₀ := mulL hA₀ hg₀) (fun v ↦ rfl) (i₁ := i₁)
      (t₁ := mulL hA₁ hg₁) (fun v ↦ rfl) (fg₀.fgBy hA₀ hg₀ hA₀') (fg₁.fgBy hA₁ hg₁ hA₁')
      (fun w ↦ ?_) (fun w ↦ ?_) (fun v hv ↦ ⟨0, ?_⟩) (fun v hv ↦ ⟨0, ?_⟩)
    · obtain ⟨k, hk⟩ := l₀ w w.2
      exact ⟨k, ⟨_, hk⟩, Subtype.ext (hy k w).symm⟩
    · obtain ⟨k, hk⟩ := l₁ w w.2
      exact ⟨k, ⟨_, hk⟩, Subtype.ext (hy' k w).symm⟩
    · exact Submodule.inclusion_injective h₀ (hv.trans (map_zero _).symm)
    · exact Submodule.inclusion_injective h₁ (hv.trans (map_zero _).symm)
  obtain ⟨S, hS⟩ := hK
  have hker (z : LinearMap.ker (i₀.coprod (-i₁))) : (z.1.1 : L) = z.1.2 := by
    have h := congrArg Subtype.val (LinearMap.mem_ker.1 z.2)
    have h' : (z.1.1 : L) + -(z.1.2 : L) = 0 := h
    rwa [← sub_eq_add_neg, sub_eq_zero] at h'
  refine ⟨S.image fun z ↦ (z.1.1 : L), fun s hs ↦ ?_, fun G hG hAG s hs ↦ ?_⟩
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
    exact ⟨z.1.1.2, (hker z).symm ▸ z.1.2.2⟩
  · let z : LinearMap.ker (i₀.coprod (-i₁)) := ⟨(⟨s, hs.1⟩, ⟨s, hs.2⟩), by
      rw [LinearMap.mem_ker]
      exact Subtype.ext (add_neg_cancel s)⟩
    have hz : z ∈ Submodule.span A (S : Set (LinearMap.ker (i₀.coprod (-i₁)))) :=
      hS ▸ Submodule.mem_top
    have key (z : LinearMap.ker (i₀.coprod (-i₁))) (hz : z ∈ Submodule.span A
        (S : Set (LinearMap.ker (i₀.coprod (-i₁))))) : (z.1.1 : L) ∈ G := by
      induction hz using Submodule.span_induction with
      | mem x hx => exact hG (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
      | zero => exact G.zero_mem
      | add a b _ _ ha hb => exact G.add_mem ha hb
      | smul c a _ ha => exact hAG c.2 _ ha
    exact key z hz

-- For large `c`, the subgroups `M₀` and `g ^ c M₁` generate `M₂`.
theorem FGo.exists_bound (hg : g ≠ 0) (hA₀ : A ≤ mulStab M₀) (hA₁ : A ≤ mulStab M₁)
    (hg₀ : g ∈ mulStab M₀) (hg₁ : g⁻¹ ∈ mulStab M₁) {A₂ : Subring L}
    (hA₂ : A₂ ≤ Subring.closure (A ∪ {g, g⁻¹})) (fg₂ : FGo A₂ M₂)
    (l₀ : ∀ s ∈ M₂, ∃ k : ℕ, g ^ k * s ∈ M₀) (l₁ : ∀ s ∈ M₂, ∃ k : ℕ, g⁻¹ ^ k * s ∈ M₁) :
    ∃ c₀ : ℕ, ∀ c ≥ c₀, ∀ s ∈ M₂, ∃ a ∈ M₀, ∃ b ∈ M₁, s = a + g ^ c * b := by
  classical
  obtain ⟨S, hS, hS'⟩ := fg₂
  choose! n hn using l₀
  choose! m hm using l₁
  let k := max (S.sup n) (S.sup m)
  have hkn (s) (hs : s ∈ S) (l : ℕ) (hl : k ≤ l) : g ^ l * s ∈ M₀ := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (((Finset.le_sup (f := n) hs).trans
      (le_max_left _ _)).trans hl)
    rw [pow_add, mul_assoc]
    exact pow_mem hg₀ r _ (hn s (hS hs))
  have hkm (s) (hs : s ∈ S) (l : ℕ) (hl : k ≤ l) : g⁻¹ ^ l * s ∈ M₁ := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (((Finset.le_sup (f := m) hs).trans
      (le_max_right _ _)).trans hl)
    rw [pow_add, mul_assoc]
    exact pow_mem hg₁ r _ (hm s (hS hs))
  refine ⟨2 * k, fun c hc ↦ ?_⟩
  let G₁ : AddSubgroup L := M₀ ⊔ M₁.map (AddMonoidHom.mulLeft (g ^ c))
  have hG₁ : A ≤ mulStab G₁ := by
    intro a ha s hs
    obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hs
    rw [mul_add]
    refine add_mem (AddSubgroup.mem_sup_left (hA₀ ha u hu)) (AddSubgroup.mem_sup_right ?_)
    exact ⟨a * v, hA₁ ha v hv, mul_left_comm _ _ _⟩
  let G : AddSubgroup L :=
    { carrier := {t | ∀ r : ℤ, g ^ r * t ∈ G₁}
      add_mem' := fun ha hb r ↦ by rw [mul_add]; exact add_mem (ha r) (hb r)
      zero_mem' := fun r ↦ by rw [mul_zero]; exact zero_mem _
      neg_mem' := fun ha r ↦ by rw [mul_neg]; exact neg_mem (ha r) }
  have hle : M₂ ≤ G := by
    refine hS' G (fun s hs r ↦ ?_) (hA₂.trans (closure_le_mulStab ?_ ?_))
    · rcases le_or_gt (k : ℤ) r with hr | hr
      · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg k).trans hr)
        refine AddSubgroup.mem_sup_left ?_
        rw [zpow_natCast]
        exact hkn s hs l (by exact_mod_cast hr)
      · refine AddSubgroup.mem_sup_right ⟨g⁻¹ ^ ((c : ℤ) - r).toNat * s, hkm s hs _ (by omega), ?_⟩
        change g ^ c * (g⁻¹ ^ ((c : ℤ) - r).toNat * s) = g ^ r * s
        rw [← mul_assoc]
        congr 1
        rw [inv_pow, ← zpow_natCast g ((c : ℤ) - r).toNat, Int.toNat_of_nonneg (by omega),
          ← zpow_natCast g c, ← zpow_neg, ← zpow_add₀ hg]
        congr 1
        ring
    · intro a ha t ht r
      rw [mul_left_comm]
      exact hG₁ ha _ (ht r)
    · rintro _ (rfl | rfl) t ht r
      · have := ht (r + 1)
        rwa [zpow_add₀ hg, zpow_one, mul_assoc] at this
      · have := ht (r - 1)
        rwa [zpow_sub₀ hg, zpow_one, div_eq_mul_inv, mul_assoc] at this
  intro s hs
  have h := hle hs 0
  rw [zpow_zero, one_mul] at h
  obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, h⟩ := AddSubgroup.mem_sup.1 h
  exact ⟨u, hu, v, hv, h.symm⟩

end MathlibExt.AlgebraicGeometry.TwoChart
