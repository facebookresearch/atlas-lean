/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.LieActions

/-!
# The stability step in degree two

Let `σ` be an automorphism of a finite group `D` of odd order and class at most `c₀`, with `σ⁴ = 1`
and at most `m` fixed points, such that `σ²` inverts `D / [D, D]`. Let a finite group `B` act on `D`
compatibly with `σ` and an automorphism `τ` of `B` with `τ² = 1` and at most `m` fixed points
(`Compatible`).

If the brackets of the elements of degree one and weights `1` and `-1` in the Lie ring of `D`,
extended by `i`, are not stable for the index `g` (`Stable`), then a subgroup `Q` of `D`, stable
under `σ` and under a subgroup `B'` of `B`, has commutator subgroup missing a fixed point of `σ` on
`γ₂(D) / γ₃(D)` (`exists_of_not_stable`). The index of `B'` is bounded in terms of `m` and `c₀`, and
that of `Q` in terms of `m`, `c₀` and `g`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.StabilityTwo

open Subgroup AssociatedLieRing GradedLieRing GaussianExtension LieBridge LieActions StabilityCore
open OrbitClassTwo
open scoped commutatorElement

variable {D : Type*} [Group D] [Finite D]

/-- The subgroup of the elements of the Gaussian extension with both components of degree two. -/
private def cxDeg2 : AddSubgroup (Cx (GrLie D)) where
  carrier := {u | re u ∈ degS D 2 ∧ im u ∈ degS D 2}
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  neg_mem' ha := ⟨neg_mem ha.1, neg_mem ha.2⟩

omit [Finite D] in
/-- The bracket of two elements of degree one has degree two. -/
private theorem lie_mem_cxDeg2 {u v : Cx (GrLie D)} (hu : u ∈ (cxDeg1 : AddSubgroup (Cx (GrLie D))))
    (hv : v ∈ (cxDeg1 : AddSubgroup (Cx (GrLie D)))) :
    ⁅u, v⁆ ∈ (cxDeg2 : AddSubgroup (Cx (GrLie D))) :=
  br_mem_degS hu [v] (by simpa using hv)

private theorem ext'_mem_cxDeg2 (α : MulAut D) {u : Cx (GrLie D)}
    (hu : u ∈ (cxDeg2 : AddSubgroup (Cx (GrLie D)))) :
    ext' (grAut α) u ∈ (cxDeg2 : AddSubgroup (Cx (GrLie D))) := by
  have h : ∀ a ∈ degS D 2, grAut α a ∈ degS D 2 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [grAut_sym]
    exact ⟨_, _, rfl⟩
  exact ⟨h _ hu.1, h _ hu.2⟩

/-- For a finite group `D`, if `σ²` inverts `D / [D, D]`, the square of `grAut σ` fixes the elements
of degree two. -/
private theorem grAut_sq_deg2 (σ : MulAut D) (hσ2 : ∀ y, σ (σ y) * y ∈ wt D 2) {a : GrLie D}
    (ha : a ∈ degS D 2) :
    grAut σ (grAut σ a) = a := by
  obtain ⟨w, hw, rfl⟩ := ha
  let S : Subgroup D :=
    { carrier := {w | ∃ hw : w ∈ wt D 2, grAut σ (grAut σ (sym 2 w hw)) = sym 2 w hw}
      mul_mem' := by
        rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
        exact ⟨mul_mem hx hy, by rw [sym_mul hx hy, map_add, map_add, ex, ey]⟩
      one_mem' := ⟨one_mem _, by rw [sym_eq_zero _ (one_mem _), map_zero, map_zero]⟩
      inv_mem' := by
        rintro x ⟨hx, ex⟩
        have e : sym 2 x⁻¹ (inv_mem hx) = -sym 2 x hx := by
          refine eq_neg_of_add_eq_zero_left ?_
          rw [← sym_mul]
          exact sym_eq_zero _ (by rw [inv_mul_cancel]; exact one_mem _)
        exact ⟨inv_mem hx, by rw [e, map_neg, map_neg, ex]⟩ }
  have hle : wt D 2 ≤ S := by
    have h2 : wt D 2 = ⁅(⊤ : Subgroup D), ⊤⁆ := by
      unfold wt
      rw [show 2 - 1 = 0 + 1 by rfl, lowerCentralSeries_succ, lowerCentralSeries_zero]
    rw [h2, commutator_le]
    intro x _ y _
    refine ⟨commutator_mem_wt (j := 1) (mem_wt_one x) (mem_wt_one y), ?_⟩
    have e : ⁅sym1 x, sym1 y⁆ = sym 2 ⁅x, y⁆ (commutator_mem_wt (j := 1) (mem_wt_one x)
        (mem_wt_one y)) := lie_sym (i := 1) (j := 1) (mem_wt_one x) (mem_wt_one y)
    rw [← e, grAut_lie, grAut_lie]
    change ⁅grAut σ (grAut σ (sym1 x)), grAut σ (grAut σ (sym1 y))⁆ = ⁅sym1 x, sym1 y⁆
    rw [grAut_sq_sym1 σ hσ2, grAut_sq_sym1 σ hσ2, neg_lie, lie_neg, neg_neg]
  obtain ⟨hw', e⟩ := hle hw
  exact e

variable (D) in
/-- The elements of degree two of the Gaussian extension, as a type. -/
private abbrev CxD2 := ↥(cxDeg2 : AddSubgroup (Cx (GrLie D)))

/-- For a finite group `D`, the action of an automorphism of `D` on the elements of degree two of
the Gaussian extension. -/
private noncomputable def autD2 (α : MulAut D) : CxD2 D →+ CxD2 D where
  toFun u := ⟨ext' (grAut α) u, ext'_mem_cxDeg2 α u.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private theorem autD2_coe (α : MulAut D) (u : CxD2 D) : ((autD2 α u : CxD2 D) : Cx (GrLie D)) =
    ext' (grAut α) u := rfl

private theorem autD2_mul (α β : MulAut D) (u : CxD2 D) : autD2 (α * β) u = autD2 α (autD2 β u) :=
  Subtype.ext (ext'_grAut_mul α β u)

private theorem autD2_one (u : CxD2 D) : autD2 (1 : MulAut D) u = u :=
  Subtype.ext (ext'_grAut_one (u : Cx (GrLie D)))

/-- For a finite group `D`, the action of a group `B` on the elements of degree two given by a
homomorphism `ρ` from `B` to the automorphisms of `D`. -/
@[instance_reducible]
private noncomputable def actD2 {B : Type*} [Group B] (ρ : B →* MulAut D) :
    DistribMulAction B (CxD2 D) where
  smul b u := autD2 (ρ b) u
  one_smul u := by
    change autD2 (ρ 1) u = u
    rw [map_one, autD2_one]
  mul_smul a b u := by
    change autD2 (ρ (a * b)) u = autD2 (ρ a) (autD2 (ρ b) u)
    rw [map_mul, autD2_mul]
  smul_zero b := map_zero (autD2 (ρ b))
  smul_add b u v := map_add (autD2 (ρ b)) u v

/-- The bracket of two elements of degree one, as a biadditive map into the elements of degree two.
-/
private def brk : CxD1 D →+ CxD1 D →+ CxD2 D :=
  AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (fun v => ⟨⁅(u : Cx (GrLie D)), (v : Cx (GrLie D))⁆,
    lie_mem_cxDeg2 u.2 v.2⟩) fun v v' => Subtype.ext (lie_add _ _ _))
    fun u u' => by ext v; exact add_lie _ _ _

omit [Finite D] in
private theorem brk_coe (u v : CxD1 D) : ((brk u v : CxD2 D) : Cx (GrLie D)) =
    ⁅(u : Cx (GrLie D)), (v : Cx (GrLie D))⁆ := rfl

private theorem autD2_brk (α : MulAut D) (u v : CxD1 D) :
    autD2 α (brk u v) = brk (autD1 α u) (autD1 α v) :=
  Subtype.ext (ext'_lie _ (grAut_lie α) _ _)

/-- A finite abelian group killed by an odd number has odd order. -/
private theorem odd_card_of_nsmul {E : Type*} [AddCommGroup E] [Finite E] {n : ℕ} (hn : Odd n)
    (h : ∀ e : E, n • e = 0) : Odd (Nat.card E) := by
  by_contra h2
  rw [Nat.not_odd_iff_even] at h2
  obtain ⟨e, he⟩ := exists_prime_addOrderOf_dvd_card' (G := E) 2 (even_iff_two_dvd.mp h2)
  have h3 := addOrderOf_dvd_of_nsmul_eq_zero (h e)
  rw [he] at h3
  exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h3)

/-- The bound for the index of the subgroup of `D` in `exists_of_not_stable`. -/
noncomputable def lieBound (m g : ℕ) : ℕ := coreBound m ((g * g) ^ 8) ^ 8

/-- **Degree two.** Let `D` and `B` be finite groups, `D` of class at most `c₀`, let
`Compatible σ ρ τ` hold, and let `σ` and `τ` have at most `m` fixed points each. If
`Stable (V₁ σ) (V₃ σ) g` fails, then `Missed σ ρ τ 1` holds with the two index bounds below. -/
theorem exists_of_not_stable {B : Type*} [Group B] [Finite B] {σ : MulAut D} {ρ : B →* MulAut D}
    {τ : MulAut B} (h : Compatible σ ρ τ) {c₀ : ℕ}
    (hc : (⊤ : Subgroup D).lowerCentralSeries c₀ = ⊥) {m : ℕ}
    (hm : Nat.card {x : D // σ x = x} ≤ m) (hτm : Nat.card {b : B // τ b = b} ≤ m) {g : ℕ}
    (hns : ¬ Stable (V₁ σ) (V₃ σ) g) :
    Missed σ ρ τ 1 (m ^ (2 * (c₀ + 2)) * tripleBound (m ^ (2 * (c₀ + 2))))
      (lieBound (m ^ (2 * (c₀ + 2))) g) := by
  obtain ⟨hodd, hσ4, hσ2, hτ, hρσ⟩ := h
  classical
  have : Finite (GrLie D) := finite_grLie hc
  have : Finite (Cx (GrLie D)) := inferInstanceAs (Finite (GrLie D × GrLie D))
  let _ := actD1 (D := D) ρ
  let _ := actD2 (D := D) ρ
  set M' := m ^ (2 * (c₀ + 2)) with hM'
  have hmM : m ≤ M' := Nat.le_self_pow (by omega) m
  -- the data of `exists_invariant_avoiding`
  have hsmul1 : ∀ (b : B) (u : CxD1 D), b • u = autD1 (ρ b) u := fun b u => rfl
  have hsmul2 : ∀ (b : B) (u : CxD2 D), b • u = autD2 (ρ b) u := fun b u => rfl
  have hf : ∀ (b : B) (x y : CxD1 D), brk (b • x) (b • y) = b • brk x y := fun b x y => by
    rw [hsmul1, hsmul1, hsmul2, autD2_brk]
  have hanti : ∀ x y : CxD1 D, brk x y = -brk y x := fun x y =>
    Subtype.ext (by rw [brk_coe, AddSubgroup.coe_neg, brk_coe, lie_skew])
  have hs : ∀ z : CxD2 D, autD2 σ (autD2 σ z) = z := fun z => Subtype.ext (ext
    (by simp only [autD2_coe, re_ext']; exact grAut_sq_deg2 σ hσ2 z.2.1)
    (by simp only [autD2_coe, im_ext']; exact grAut_sq_deg2 σ hσ2 z.2.2))
  have hcomm : ∀ b : B, σ * ρ b = ρ (τ b) * σ := fun b => MulEquiv.ext fun x => hρσ b x
  have hc2 : ∀ (b : B) (z : CxD2 D), autD2 σ (b • z) = τ b • autD2 σ z := fun b z => by
    rw [hsmul2, hsmul2, ← autD2_mul, ← autD2_mul, hcomm]
  have hc1 : ∀ (b : B) (x : CxD1 D), autD1 σ (b • x) = τ b • autD1 σ x := fun b x => by
    rw [hsmul1, hsmul1, ← autD1_mul, ← autD1_mul, hcomm]
  have hfσ : ∀ x y : CxD1 D, autD2 σ (brk x y) = brk (autD1 σ x) (autD1 σ y) := autD2_brk σ
  have hσ4' : ∀ x : CxD1 D, autD1 σ (autD1 σ (autD1 σ (autD1 σ x))) = x := fun x => by
    have h1 : σ * σ * σ * σ = 1 := MulEquiv.ext fun y => hσ4 y
    rw [← autD1_mul, ← autD1_mul, ← autD1_mul, h1, autD1_one]
  have hsm : Nat.card {z : CxD2 D // autD2 σ z = z} ≤ M' := by
    let C := {a : GrLie D // grAut σ a = a}
    refine (Nat.card_le_card_of_injective (fun z : {z : CxD2 D // autD2 σ z = z} =>
      ((⟨re (z.1 : Cx (GrLie D)), congrArg (fun u : CxD2 D => re (u : Cx (GrLie D))) z.2⟩ : C),
        (⟨im (z.1 : Cx (GrLie D)), congrArg (fun u : CxD2 D => im (u : Cx (GrLie D))) z.2⟩ : C)))
      fun z z' h => Subtype.ext (Subtype.ext (ext (congrArg (fun p : C × C => p.1.1) h)
        (congrArg (fun p : C × C => p.2.1) h)))).trans ?_
    rw [Nat.card_prod, hM', pow_mul', sq]
    exact Nat.mul_le_mul ((card_fixed_grLie_le σ hc).trans (Nat.pow_le_pow_left hm _))
      ((card_fixed_grLie_le σ hc).trans (Nat.pow_le_pow_left hm _))
  have hFodd : Odd (Nat.card (CxD2 D)) := odd_card_of_nsmul hodd fun z => Subtype.ext
    (by rw [AddSubgroup.coe_nsmul, card_nsmul_cx, AddSubgroup.coe_zero])
  -- the failure of stability
  simp only [Stable, not_forall] at hns
  obtain ⟨X₁, X₃, hX₁, hX₃, a, ha, b, hb, hab⟩ := hns
  let X₁' := X₁.map (V₁ σ).subtype
  let X₃' := X₃.map (V₃ σ).subtype
  -- a stable subgroup `T'` of bounded index
  obtain ⟨T', hT'T, hT'i, hT'σ, -, -⟩ := exists_core σ hσ4 ρ τ hτ hρσ (B' := ⊥)
    (fun b hb => by rw [mem_bot.mp hb, map_one]; exact one_mem _)
    (M₀ := (X₁' ⊔ X₃').addSubgroupOf cxDeg1) (fun b hb x hx => by
      rw [mem_bot.mp hb, map_one, autD1_one]
      exact hx)
  replace hT'i : T'.index ≤ (g * g) ^ 8 :=
    hT'i.trans (Nat.pow_le_pow_left (index_sup_le hodd σ hσ2 X₁ X₃ hX₁ hX₃) 8)
  have hsplit : ∀ u ∈ T', ∃ x ∈ X₁, ∃ y ∈ X₃,
      ((x : V₁ σ) : Cx (GrLie D)) + ((y : V₃ σ) : Cx (GrLie D)) = (u : Cx (GrLie D)) := by
    intro u hu
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, he⟩ := AddSubgroup.mem_sup.mp (hT'T hu)
    exact ⟨x, hx, y, hy, he⟩
  -- the fixed point `c`
  let c : CxD2 D := ⟨⁅a, b⁆, lie_mem_cxDeg2 ha.2 hb.2⟩
  have hc0 : ⁅a, b⁆ ∈ Wt σ 0 := by
    have h1 := lie_mem_W (grAut_lie σ) ha.1 hb.1
    rwa [show (1 : ℤ) + -1 = 0 by norm_num] at h1
  have hcs : autD2 σ c = c := Subtype.ext (by
    rw [autD2_coe]
    have h1 := mem_W.mp hc0
    rw [Jpow_zero] at h1
    exact h1)
  -- the projection on weight zero
  let P₀ : Cx (GrLie D) →+ Cx (GrLie D) := (half D).comp
    (AddMonoidHom.id _ + ext' (grAut σ))
  have hP₀ : ∀ y, P₀ y = half D (y + ext' (grAut σ) y) := fun y => rfl
  have hP0 : ∀ y ∈ Wt σ 0, P₀ y = y := fun y hy => by
    have h1 : ext' (grAut σ) y = y := by
      have h2 := mem_W.mp hy
      rw [Jpow_zero] at h2
      exact h2
    rw [hP₀, h1, map_add, half_add_half hodd]
  have hP2 : ∀ y ∈ Wt σ 2, P₀ y = 0 := fun y hy => by
    have h1 := mem_W.mp hy
    rw [hP₀, h1, Jpow_two, add_neg_cancel, map_zero]
  have hWm2 : Wt σ (-2) = Wt σ 2 := by
    have h1 := W_four (grAut σ) (-2)
    rw [show (-2 : ℤ) + 4 = 2 by norm_num] at h1
    exact h1.symm
  have hcT' : c ∉ spanF brk T' := by
    intro hcT
    have key : ∀ z ∈ spanF brk T', P₀ (z : Cx (GrLie D)) ∈
        AddSubgroup.closure {t | ∃ x ∈ X₁, ∃ y ∈ X₃,
          t = ⁅((x : V₁ σ) : Cx (GrLie D)), ((y : V₃ σ) : Cx (GrLie D))⁆} := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨u, hu, v, hv, rfl⟩ := hz
        obtain ⟨u₁, hu₁, u₃, hu₃, eu⟩ := hsplit u hu
        obtain ⟨v₁, hv₁, v₃, hv₃, ev⟩ := hsplit v hv
        rw [brk_coe, ← eu, ← ev, add_lie, lie_add, lie_add, map_add, map_add, map_add,
          hP2 _ (lie_mem_W (grAut_lie σ) u₁.2.1 v₁.2.1),
          hP0 _ (by simpa using lie_mem_W (grAut_lie σ) u₁.2.1 v₃.2.1),
          hP0 _ (by simpa using lie_mem_W (grAut_lie σ) u₃.2.1 v₁.2.1),
          hP2 _ (by rw [← hWm2]; simpa using lie_mem_W (grAut_lie σ) u₃.2.1 v₃.2.1),
          zero_add, add_zero]
        refine add_mem (AddSubgroup.subset_closure ⟨u₁, hu₁, v₃, hv₃, rfl⟩) ?_
        rw [← lie_skew]
        exact neg_mem (AddSubgroup.subset_closure ⟨v₁, hv₁, u₃, hu₃, rfl⟩)
      | zero => rw [AddSubgroup.coe_zero, map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [AddSubgroup.coe_add, map_add]; exact add_mem hx hy
      | neg x _ hx => rw [AddSubgroup.coe_neg, map_neg]; exact neg_mem hx
    have h1 := key c hcT
    rw [show ((c : CxD2 D) : Cx (GrLie D)) = ⁅a, b⁆ from rfl, hP0 _ hc0] at h1
    exact hab h1
  -- the core of the stability step
  obtain ⟨B', hB'i, hB'τ, M₀, hM₀B, -, hM₀i, hcM₀⟩ := exists_invariant_avoiding hFodd brk hf
    hanti (autD2 σ) hs τ hτ hc2 (autD1 σ) hfσ hc1 hσ4' hsm (hτm.trans hmM) hcs T' hT'σ hT'i hcT'
  obtain ⟨M, hMM₀, hMi, hMσ, hMJ, hMB⟩ := exists_core σ hσ4 ρ τ hτ hρσ hB'τ (M₀ := M₀) hM₀B
  -- the span of the brackets, in both forms
  have hTc : ∀ z ∈ spanBr (vals M) (vals M) 1, ∃ z' ∈ spanF brk M₀, (z' : Cx (GrLie D)) = z := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨_, ⟨u, hu, rfl⟩, l, hl, hlen, rfl⟩ := hz
      obtain ⟨z₁, rfl⟩ := List.length_eq_one_iff.mp hlen
      obtain ⟨v, hv, rfl⟩ := hl z₁ (by simp)
      exact ⟨brk u v, AddSubgroup.subset_closure ⟨u, hMM₀ hu, v, hMM₀ hv, rfl⟩, rfl⟩
    | zero => exact ⟨0, zero_mem _, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact ⟨x' + y', add_mem hx' hy', rfl⟩
    | neg x _ hx =>
      obtain ⟨x', hx', rfl⟩ := hx
      exact ⟨-x', neg_mem hx', rfl⟩
  have hcT : ⁅a, b⁆ ∉ spanBr (vals M) (vals M) 1 := fun h => by
    obtain ⟨z, hz, he⟩ := hTc _ h
    have h1 : z = c := Subtype.ext he
    exact hcM₀ (h1 ▸ hz)
  exact missed_of_not_mem_spanBr hB'i hB'τ (hMi.trans (Nat.pow_le_pow_left hM₀i 8)) hMσ hMJ hMB
    hc0 (br_mem_degS ha.2 [b] (by simpa using hb.2)) hcT

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.StabilityTwo
