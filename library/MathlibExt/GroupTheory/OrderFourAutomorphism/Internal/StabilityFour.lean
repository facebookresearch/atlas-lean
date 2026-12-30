/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.LieActions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The stability step in degree four

Let `σ` be an automorphism of a finite group `D` of odd order and class at most `c₀`, with `σ⁴ = 1`
and at most `m` fixed points, such that `σ²` inverts `D / [D, D]`, and let a group `B` act on `D`
compatibly with `σ` and an automorphism `τ` of `B` with `τ² = 1` (`Compatible`). Suppose that, in
the Lie ring of `D` extended by `i`, the brackets of the elements of degree one and weight `1` with
those of weight `-1` are killed by any `r` letters of degree one.

If the fourfold brackets inside these two weights, modulo the elements killed by any `r` letters of
degree one, are not stable for the index `g` (`StableFour`), then a subgroup `Q` of `D`, stable
under `σ` and under a `τ`-stable subgroup `B'` of `B`, has fourth term of the lower central series
missing a fixed point of `σ` on `γ₄(D) / γ₅(D)` (`exists_of_not_stableFour`). The index of `Q` in
`D` is bounded in terms of `g`. The index of `B'` in `B`, as a natural number that is zero for
infinite index, is bounded in terms of `m` and `c₀`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.StabilityFour

open Subgroup AssociatedLieRing GradedLieRing GaussianExtension LieBridge LieActions
open InvariantMultilinear StabilityCore
open scoped commutatorElement

/-- **A kernel of bounded index.** Let a group `B` act on a finite abelian group `F`, preserving the
subgroups `N` and `S`, with `|S : N ∩ S| ≤ I`. The elements of `B` acting trivially on `S` modulo
`N` form a subgroup whose index is at most `I ^ I`, as a natural number that is zero for infinite
index. -/
private theorem exists_kernel {B F : Type*} [Group B] [AddCommGroup F] [DistribMulAction B F]
    [Finite F]
    (N S : AddSubgroup F) (hN : ∀ b : B, ∀ z ∈ N, b • z ∈ N) (hS : ∀ b : B, ∀ z ∈ S, b • z ∈ S)
    {I : ℕ} (hI : N.relIndex S ≤ I) :
    ∃ K : Subgroup B, K.index ≤ I ^ I ∧ ∀ b, b ∈ K ↔ ∀ z ∈ S, b • z - z ∈ N := by
  classical
  let K : Subgroup B :=
    { carrier := {b | ∀ z ∈ S, b • z - z ∈ N}
      mul_mem' := fun {a b} ha hb z hz => by
        have h1 := add_mem (hN a _ (hb z hz)) (ha z hz)
        rw [smul_sub] at h1
        convert h1 using 1
        rw [mul_smul]
        abel
      one_mem' := fun z _ => by
        rw [one_smul, sub_self]
        exact zero_mem _
      inv_mem' := fun {b} hb z hz => by
        have h1 := neg_mem (hN b⁻¹ _ (hb z hz))
        rw [smul_sub, inv_smul_smul] at h1
        convert h1 using 1
        abel }
  refine ⟨K, ?_, fun b => Iff.rfl⟩
  let X := S ⧸ N.addSubgroupOf S
  have hX : Nat.card X ≤ I := hI
  let f : B → X → X := fun b c =>
    QuotientAddGroup.mk ⟨b • ((Quotient.out c : S) : F), hS b _ (Quotient.out c).2⟩
  have hf : ∀ a b : B, f a = f b → a⁻¹ * b ∈ K := by
    intro a b h z hz
    let c : X := QuotientAddGroup.mk ⟨z, hz⟩
    have h1 : -(a • ((Quotient.out c : S) : F)) + b • ((Quotient.out c : S) : F) ∈ N :=
      AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.eq.mp (congrFun h c))
    have h2 : -((Quotient.out c : S) : F) + z ∈ N :=
      AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' c))
    have h3 := hN a⁻¹ _ (add_mem h1 (sub_mem (hN b _ h2) (hN a _ h2)))
    convert h3 using 1
    simp only [smul_add, smul_sub, smul_neg, inv_smul_smul, mul_smul]
    abel
  have hinj : Function.Injective fun c : B ⧸ K => f (Quotient.out c) := fun c c' h => by
    have h1 := QuotientGroup.eq.mpr (hf _ _ h)
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h1
  calc K.index = Nat.card (B ⧸ K) := index_eq_card _
    _ ≤ Nat.card (X → X) := Nat.card_le_card_of_injective _ hinj
    _ = Nat.card X ^ Nat.card X := Nat.card_fun
    _ ≤ I ^ I := (Nat.pow_le_pow_left hX _).trans
        (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.card_pos hX) hX)

variable {D : Type*} [Group D] [Finite D]

/-- The subgroup of the elements of the Gaussian extension killed by any `r` letters of degree one.
-/
def deepSub (D : Type*) [Group D] (r : ℕ) : AddSubgroup (Cx (GrLie D)) :=
  killedSub ((cxDeg1 : AddSubgroup (Cx (GrLie D))) : Set (Cx (GrLie D))) r

private theorem ext'_mem_deepSub (α : MulAut D) {r : ℕ} {u : Cx (GrLie D)} (hu : u ∈ deepSub D r) :
    ext' (grAut α) u ∈ deepSub D r := by
  intro l hl hr
  have h1 : l = (l.map (ext' (grAut α⁻¹))).map (ext' (grAut α)) := by
    rw [List.map_map]
    refine (List.map_id'' (fun z => ?_) l).symm
    change ext' (grAut α) (ext' (grAut α⁻¹) z) = z
    rw [← ext'_grAut_mul, mul_inv_cancel, ext'_grAut_one]
  rw [h1, ← ext'_br _ (grAut_lie α)]
  have h2 : br u (l.map (ext' (grAut α⁻¹))) = 0 := hu _ (fun z hz => by
    obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
    exact ext'_mem_cxDeg1 α⁻¹ (hl z' hz')) (by rw [List.length_map]; exact hr)
  rw [h2, map_zero]

omit [Finite D] in
private theorem lie_mem_deepSub {r : ℕ} {u z : Cx (GrLie D)} (hu : u ∈ deepSub D r)
    (hz : z ∈ (cxDeg1 : AddSubgroup (Cx (GrLie D)))) : ⁅u, z⁆ ∈ deepSub D r := killedSub_lie hu hz

omit [Finite D] in
/-- The fourfold bracket of elements of degree one, as a multilinear map. -/
private def quad : MultilinearMap (RingHom.id ℤ) (fun _ : Fin 4 => CxD1 D) (Cx (GrLie D)) where
  toFun v := ⁅⁅⁅(v 0 : Cx (GrLie D)), (v 1 : Cx (GrLie D))⁆, (v 2 : Cx (GrLie D))⁆,
    (v 3 : Cx (GrLie D))⁆
  map_update_add' v i x y := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    fin_cases i <;> simp
  map_update_smul' v i c x := by
    rename_i inst
    obtain rfl : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    fin_cases i <;> simp

/-- For a finite group `D`, the action of a group `B` on the Gaussian extension given by a
homomorphism `ρ` from `B` to the automorphisms of `D`. -/
@[instance_reducible]
private noncomputable def actCx {B : Type*} [Group B] (ρ : B →* MulAut D) :
    DistribMulAction B (Cx (GrLie D)) where
  smul b u := ext' (grAut (ρ b)) u
  one_smul u := by
    change ext' (grAut (ρ 1)) u = u
    rw [map_one, ext'_grAut_one]
  mul_smul a b u := by
    change ext' (grAut (ρ (a * b))) u = ext' (grAut (ρ a)) (ext' (grAut (ρ b)) u)
    rw [map_mul, ext'_grAut_mul]
  smul_zero b := map_zero (ext' (grAut (ρ b)))
  smul_add b u v := map_add (ext' (grAut (ρ b))) u v

/-- The bound for the index of the subgroup of `D` in `exists_of_not_stableFour`. -/
noncomputable def fourBound (g : ℕ) : ℕ := (bound (g * g) 4) ^ 8

/-- **Degree four.** Let `D` be a finite group of class at most `c₀`, let `Compatible σ ρ τ` hold,
and let `σ` have at most `m` fixed points. If all brackets of `V₁ σ` with `V₃ σ` lie in
`deepSub D r` and `StableFour (V₁ σ) (V₃ σ) (deepSub D r) g` fails, then `Missed σ ρ τ 3` holds with
the two index bounds below. The group `B` may be infinite, and the first bound is for the index as a
natural number, zero if it is infinite. -/
theorem exists_of_not_stableFour {B : Type*} [Group B] {σ : MulAut D} {ρ : B →* MulAut D}
    {τ : MulAut B} (h : Compatible σ ρ τ) {c₀ : ℕ}
    (hc : (⊤ : Subgroup D).lowerCentralSeries c₀ = ⊥) {m : ℕ}
    (hm : Nat.card {x : D // σ x = x} ≤ m) {r g : ℕ}
    (h13 : ∀ a ∈ V₁ σ, ∀ b ∈ V₃ σ, ⁅a, b⁆ ∈ deepSub D r)
    (hns : ¬ StableFour (V₁ σ) (V₃ σ) (deepSub D r) g) :
    Missed σ ρ τ 3 ((m ^ (2 * (c₀ + 2))) ^ (m ^ (2 * (c₀ + 2)))) (fourBound g) := by
  obtain ⟨hodd, hσ4, hσ2, hτ, hρσ⟩ := h
  classical
  have : Finite (GrLie D) := finite_grLie hc
  have : Finite (Cx (GrLie D)) := inferInstanceAs (Finite (GrLie D × GrLie D))
  let _ := actD1 (D := D) ρ
  let _ := actCx (D := D) ρ
  set I := m ^ (2 * (c₀ + 2))
  have hset := setting σ hc
  have hgen : (cxDeg1 : AddSubgroup (Cx (GrLie D))) = V₁ σ ⊔ V₃ σ :=
    le_antisymm (fun u hu => mem_V₁_sup_V₃ hodd σ hσ2 hu) (sup_le inf_le_right inf_le_right)
  let N := deepSub D r
  let S₄ : AddSubgroup (Cx (GrLie D)) :=
    spanD1 D 3
  have hNlie : ∀ k ∈ N, ∀ z, z ∈ V₁ σ ∨ z ∈ V₃ σ → ⁅k, z⁆ ∈ N := fun k hk z hz =>
    lie_mem_deepSub hk (by
      rcases hz with hz | hz
      exacts [hz.2, hz.2])
  have hwt1 : ∀ x ∈ V₁ σ, ∀ y ∈ V₁ σ, ∀ z ∈ V₁ σ, ∀ t ∈ V₁ σ, ⁅⁅⁅x, y⁆, z⁆, t⁆ ∈ Wt σ 0 := by
    intro x hx y hy z hz t ht
    have h1 := lie_mem_W (grAut_lie σ) (lie_mem_W (grAut_lie σ) (lie_mem_W (grAut_lie σ) hx.1 hy.1)
      hz.1) ht.1
    rwa [show (1 + 1 + 1 + 1 : ℤ) = 0 + 4 by norm_num, W_four] at h1
  have hwt3 : ∀ x ∈ V₃ σ, ∀ y ∈ V₃ σ, ∀ z ∈ V₃ σ, ∀ t ∈ V₃ σ, ⁅⁅⁅x, y⁆, z⁆, t⁆ ∈ Wt σ 0 := by
    intro x hx y hy z hz t ht
    have h1 := lie_mem_W (grAut_lie σ) (lie_mem_W (grAut_lie σ) (lie_mem_W (grAut_lie σ) hx.1 hy.1)
      hz.1) ht.1
    rwa [show (-1 + -1 + -1 + -1 : ℤ) = -4 by norm_num, ← W_four,
      show (-4 + 4 : ℤ) = 0 by norm_num] at h1
  -- the fourfold brackets have weight zero modulo `N`
  have hS₄ : S₄ ≤ Wt σ 0 ⊔ N := by
    have h2 : ∀ z ∈ (cxDeg1 : AddSubgroup (Cx (GrLie D))),
        z ∈ AddSubgroup.closure ((V₁ σ : Set (Cx (GrLie D))) ∪ (V₃ σ : Set (Cx (GrLie D)))) := by
      rw [hgen, AddSubgroup.closure_union, AddSubgroup.closure_eq, AddSubgroup.closure_eq]
      exact fun _ h => h
    let U : Set (Cx (GrLie D)) := (V₁ σ : Set (Cx (GrLie D))) ∪ V₃ σ
    have h1 : S₄ ≤ spanBr U U 3 := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨y, hy, l, hl, hlen, rfl⟩
      rw [SetLike.mem_coe, ← hlen]
      exact br_mem_spanBr (h2 y hy) l fun z hz => h2 z (hl z hz)
    refine h1.trans ((AddSubgroup.closure_le _).mpr ?_)
    rintro _ ⟨y, hy, l, hl, hlen, rfl⟩
    by_cases c1 : y ∈ V₁ σ ∧ ∀ z ∈ l, z ∈ V₁ σ
    · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hlen
      exact AddSubgroup.mem_sup_left (hwt1 y c1.1 c (c1.2 c (by simp)) b (c1.2 b (by simp)) a
        (c1.2 a (by simp)))
    · by_cases c3 : y ∈ V₃ σ ∧ ∀ z ∈ l, z ∈ V₃ σ
      · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hlen
        exact AddSubgroup.mem_sup_left (hwt3 y c3.1 c (c3.2 c (by simp)) b (c3.2 b (by simp)) a
          (c3.2 a (by simp)))
      · exact AddSubgroup.mem_sup_right (mixed_mem hNlie h13 hy l hl c1 c3)
  have hNS : N.relIndex S₄ ≤ I := by
    calc N.relIndex S₄ ≤ N.relIndex (Wt σ 0 ⊔ N) :=
          AddSubgroup.relIndex_le_of_le_right hS₄ AddSubgroup.index_ne_zero_of_finite
      _ = N.relIndex (Wt σ 0) := AddSubgroup.relIndex_sup_right _ _
      _ ≤ Nat.card (Wt σ 0) := Nat.le_of_dvd Nat.card_pos (AddSubgroup.relIndex_dvd_card _ _)
      _ ≤ _ := hset.card
      _ ≤ I := Nat.pow_le_pow_left hm _
  -- the elements acting trivially on the fourfold brackets
  obtain ⟨B', hB'i, hB'⟩ := exists_kernel (B := B) N S₄
    (fun b z hz => ext'_mem_deepSub (ρ b) hz) (fun b z hz => ext'_mem_spanBr (ρ b) hz) hNS
  have hB'τ : ∀ b ∈ B', τ b ∈ B' := by
    intro b hb
    rw [hB'] at hb ⊢
    intro z hz
    let s := ext' (grAut σ)
    have hz4 : s (s (s (s z))) = z := by
      have h1 : σ * σ * σ * σ = 1 := MulEquiv.ext fun y => hσ4 y
      change ext' (grAut σ) (ext' (grAut σ) (ext' (grAut σ) (ext' (grAut σ) z))) = z
      rw [← ext'_grAut_mul, ← ext'_grAut_mul, ← ext'_grAut_mul, h1, ext'_grAut_one]
    have hz' : s (s (s z)) ∈ S₄ :=
      ext'_mem_spanBr σ (ext'_mem_spanBr σ (ext'_mem_spanBr σ hz))
    have h1 := ext'_mem_deepSub σ (hb _ hz')
    rw [map_sub] at h1
    have h2 : ext' (grAut σ) (b • s (s (s z))) = τ b • z := by
      change ext' (grAut σ) (ext' (grAut (ρ b)) (s (s (s z)))) = ext' (grAut (ρ (τ b))) z
      have h3 : σ * ρ b = ρ (τ b) * σ := MulEquiv.ext fun x => hρσ b x
      rw [← ext'_grAut_mul, h3, ext'_grAut_mul]
      exact congrArg _ hz4
    rw [h2] at h1
    have h4 : ext' (grAut σ) (s (s (s z))) = z := hz4
    rwa [h4] at h1
  -- the failure of stability
  simp only [StableFour, not_forall] at hns
  obtain ⟨X₁, X₃, hX₁, hX₃, a, b, c, d, habcd, hne⟩ := hns
  set F₀ := AddSubgroup.closure
    ({t | ∃ x ∈ X₁, ∃ y ∈ X₁, ∃ z ∈ X₁, ∃ w ∈ X₁, t = ⁅⁅⁅((x : V₁ σ) : Cx (GrLie D)),
        ((y : V₁ σ) : Cx (GrLie D))⁆, ((z : V₁ σ) : Cx (GrLie D))⁆, ((w : V₁ σ) : Cx (GrLie D))⁆} ∪
      {t | ∃ x ∈ X₃, ∃ y ∈ X₃, ∃ z ∈ X₃, ∃ w ∈ X₃, t = ⁅⁅⁅((x : V₃ σ) : Cx (GrLie D)),
        ((y : V₃ σ) : Cx (GrLie D))⁆, ((z : V₃ σ) : Cx (GrLie D))⁆, ((w : V₃ σ) : Cx (GrLie D))⁆})
  let F₁ := F₀ ⊔ N
  have he0 : ⁅⁅⁅a, b⁆, c⁆, d⁆ ∈ Wt σ 0 := by
    rcases habcd with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
    exacts [hwt1 a ha b hb c hc d hd, hwt3 a ha b hb c hc d hd]
  have hF₀S : F₀ ≤ S₄ := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ (⟨x, -, y, -, z, -, w, -, rfl⟩ | ⟨x, -, y, -, z, -, w, -, rfl⟩)
    · refine AddSubgroup.subset_closure ⟨x, x.2.2, [w, z, y], fun u hu => ?_, rfl, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      exacts [w.2.2, z.2.2, y.2.2]
    · refine AddSubgroup.subset_closure ⟨x, x.2.2, [w, z, y], fun u hu => ?_, rfl, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      exacts [w.2.2, z.2.2, y.2.2]
  have hF₁ : ∀ b : B', ∀ z ∈ F₁, b • z ∈ F₁ := by
    intro b z hz
    obtain ⟨f, hf, n, hn, rfl⟩ := AddSubgroup.mem_sup.mp hz
    have h1 : (b : B) • f - f ∈ N := (hB' b).mp b.2 f (hF₀S hf)
    have h2 : (b : B) • n ∈ N := ext'_mem_deepSub (ρ b) hn
    change (b : B) • (f + n) ∈ F₁
    rw [smul_add]
    refine AddSubgroup.mem_sup.mpr ⟨f, hf, _, add_mem h1 h2, ?_⟩
    abel
  -- a subgroup of bounded index with brackets in `F₁`
  let X₁' := X₁.map (V₁ σ).subtype
  let X₃' := X₃.map (V₃ σ).subtype
  have hX₁' : X₁' ≤ V₁ σ := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hX₃' : X₃' ≤ V₃ σ := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  let T₀ : AddSubgroup (CxD1 D) := (X₁' ⊔ X₃').addSubgroupOf cxDeg1
  have hT₀i : T₀.index ≤ g * g := index_sup_le hodd σ hσ2 X₁ X₃ hX₁ hX₃
  have hT₀ : ∀ v : Fin 4 → CxD1 D, (∀ i, v i ∈ T₀) → quad v ∈ F₁ := by
    intro v hv
    have h2 : ∀ i, ((v i : CxD1 D) : Cx (GrLie D)) ∈
        AddSubgroup.closure ((X₁' : Set (Cx (GrLie D))) ∪ (X₃' : Set (Cx (GrLie D)))) := by
      intro i
      rw [AddSubgroup.closure_union, AddSubgroup.closure_eq, AddSubgroup.closure_eq]
      exact hv i
    let U : Set (Cx (GrLie D)) := (X₁' : Set (Cx (GrLie D))) ∪ X₃'
    have h3 : quad v ∈ spanBr U U 3 := by
      refine br_mem_spanBr (h2 0) [(v 3 : Cx (GrLie D)), (v 2 : Cx (GrLie D)),
        (v 1 : Cx (GrLie D))] fun z hz => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      exacts [h2 3, h2 2, h2 1]
    refine (AddSubgroup.closure_le _).mpr ?_ h3
    rintro _ ⟨y, hy, l, hl, hlen, rfl⟩
    obtain ⟨z₃, z₂, z₁, rfl⟩ := List.length_eq_three.mp hlen
    have hin : ∀ z, z ∈ (X₁' : Set (Cx (GrLie D))) ∪ (X₃' : Set (Cx (GrLie D))) →
        z ∈ V₁ σ ∨ z ∈ V₃ σ := by
      rintro z (hz | hz)
      exacts [Or.inl (hX₁' hz), Or.inr (hX₃' hz)]
    by_cases c1 : y ∈ X₁' ∧ ∀ z ∈ [z₃, z₂, z₁], z ∈ X₁'
    · obtain ⟨x₀, hx₀, rfl⟩ := c1.1
      obtain ⟨x₁, hx₁, rfl⟩ := c1.2 z₁ (by simp)
      obtain ⟨x₂, hx₂, rfl⟩ := c1.2 z₂ (by simp)
      obtain ⟨x₃, hx₃, rfl⟩ := c1.2 z₃ (by simp)
      exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Or.inl
        ⟨x₀, hx₀, x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩))
    · by_cases c3 : y ∈ X₃' ∧ ∀ z ∈ [z₃, z₂, z₁], z ∈ X₃'
      · obtain ⟨x₀, hx₀, rfl⟩ := c3.1
        obtain ⟨x₁, hx₁, rfl⟩ := c3.2 z₁ (by simp)
        obtain ⟨x₂, hx₂, rfl⟩ := c3.2 z₂ (by simp)
        obtain ⟨x₃, hx₃, rfl⟩ := c3.2 z₃ (by simp)
        exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Or.inr
          ⟨x₀, hx₀, x₁, hx₁, x₂, hx₂, x₃, hx₃, rfl⟩))
      · exact AddSubgroup.mem_sup_right (mixed_mem (V₁ := X₁') (V₃ := X₃')
          (fun k hk z hz => hNlie k hk z (hin z hz))
          (fun a ha b hb => h13 a (hX₁' ha) b (hX₃' hb)) hy _ hl c1 c3)
  obtain ⟨M₀, hM₀inv, hM₀i, hM₀⟩ := exists_invariant (B := B') (quad (D := D))
    (fun b v => by
      change ⁅⁅⁅ext' (grAut (ρ b)) (v 0 : Cx (GrLie D)), ext' (grAut (ρ b)) (v 1 : Cx (GrLie D))⁆,
        ext' (grAut (ρ b)) (v 2 : Cx (GrLie D))⁆, ext' (grAut (ρ b)) (v 3 : Cx (GrLie D))⁆ =
        ext' (grAut (ρ b)) ⁅⁅⁅(v 0 : Cx (GrLie D)), (v 1 : Cx (GrLie D))⁆, (v 2 : Cx (GrLie D))⁆,
          (v 3 : Cx (GrLie D))⁆
      rw [ext'_lie _ (grAut_lie _), ext'_lie _ (grAut_lie _), ext'_lie _ (grAut_lie _)])
    F₁ hF₁ T₀ hT₀
  obtain ⟨M, hMM₀, hMi, hMσ, hMJ, hMB⟩ := exists_core σ hσ4 ρ τ hτ hρσ hB'τ (M₀ := M₀)
    fun b hb x hx => hM₀inv ⟨b, hb⟩ x hx
  have hTF : spanBr (vals M) (vals M) 3 ≤ F₁ := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨_, ⟨u₀, hu₀, rfl⟩, l, hl, hlen, rfl⟩
    obtain ⟨z₃, z₂, z₁, rfl⟩ := List.length_eq_three.mp hlen
    obtain ⟨u₁, hu₁, rfl⟩ := hl z₁ (by simp)
    obtain ⟨u₂, hu₂, rfl⟩ := hl z₂ (by simp)
    obtain ⟨u₃, hu₃, rfl⟩ := hl z₃ (by simp)
    refine hM₀ ![u₀, u₁, u₂, u₃] fun i => ?_
    fin_cases i
    exacts [hMM₀ hu₀, hMM₀ hu₁, hMM₀ hu₂, hMM₀ hu₃]
  have habcd' : a ∈ (cxDeg1 : AddSubgroup (Cx (GrLie D))) ∧
      ∀ z ∈ [d, c, b], z ∈ (cxDeg1 : AddSubgroup (Cx (GrLie D))) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rcases habcd with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
    exacts [⟨ha.2, hd.2, hc.2, hb.2⟩, ⟨ha.2, hd.2, hc.2, hb.2⟩]
  exact missed_of_not_mem_spanBr hB'i hB'τ (hMi.trans (Nat.pow_le_pow_left
    (hM₀i.trans (bound_mono hT₀i 4)) 8)) hMσ hMJ hMB he0
    (br_mem_degS habcd'.1 [d, c, b] habcd'.2) fun h => hne (hTF h)

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.StabilityFour
