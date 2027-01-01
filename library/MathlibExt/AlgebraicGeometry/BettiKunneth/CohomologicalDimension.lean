/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiKunneth.InjectiveCoefficients
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UnitInterval

/-!
# Cohomological dimension of compact spaces with local coordinates

On a compact Hausdorff space in which every point has a neighbourhood on which `m` continuous real
functions separate the points, no rational sheaf has cohomology above degree `m`
(`noCohAbove_of_local_coordinates`). This applies to compact topological manifolds of dimension `m`.

The proof adds one function at a time. If the restrictions of a sheaf to the level sets of a
function have no cohomology above degree `m`, a class of degree above `m + 1` vanishes near each
level set, hence on the preimages of the small intervals, and a Mayer–Vietoris argument glues these
intervals. A finite closed cover then reduces the statement to neighbourhoods of points.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat Opposite CategoryTheory.Abelian
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

/- The preadditive structure underlying the abelian structure is the one `Ext` uses. -/
attribute [local instance high] CategoryTheory.Abelian.toPreadditive

variable {Z : TopCat.{0}}

/-- The sheaf has no cohomology above degree `m`: its `Ext` groups from the constant sheaf vanish in
all degrees greater than `m`. -/
def NoCohAbove (F : RationalSheaf Z) (m : ℕ) : Prop :=
  ∀ k, m < k → ∀ β : Ext (rationalConstantSheaf Z) F k, β = 0

/-- Vanishing of cohomology above a degree only depends on the sheaf up to isomorphism. -/
private theorem NoCohAbove.of_iso {F F' : RationalSheaf Z} {m : ℕ} (h : NoCohAbove F m)
    (e : F ≅ F') :
    NoCohAbove F' m := by
  intro k hk β
  have h1 := h k hk (β.comp (Ext.mk₀ e.inv) (add_zero k))
  have h2 : (β.comp (Ext.mk₀ e.inv) (add_zero k)).comp (Ext.mk₀ e.hom) (add_zero k) = β := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.comp_mk₀_id]
  rw [← h2, h1, Ext.zero_comp]

/-- Every sheaf supported on `A` has no cohomology above degree `m`. -/
private def CohDimLE (A : Set Z) (m : ℕ) : Prop :=
  ∀ F : RationalSheaf Z, (∀ z ∉ A, IsZero ((st z).obj F)) → NoCohAbove F m

private theorem shortExact_of_st (S : ShortComplex (RationalSheaf Z))
    (h : ∀ z, (S.map (st z)).ShortExact) : S.ShortExact where
  exact := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mpr fun z => (h z).exact
  mono_f := mono_of_st _ fun z => (h z).mono_f
  epi_g := epi_of_st _ fun z => (h z).epi_g

private theorem shortExact_kernel {F G : RationalSheaf Z} (q : F ⟶ G) [Epi q] :
    (ShortComplex.mk (kernel.ι q) q (kernel.condition q)).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel q)

namespace IsRestr

variable {F F' F'' G : RationalSheaf Z} {q : F ⟶ F'} {q' : F' ⟶ F''} {S S' : Set Z}

private theorem trans (h : IsRestr q S) (h' : IsRestr q' S') : IsRestr (q ≫ q') (S ∩ S') where
  iso z hz := by
    have h1 := h.iso z hz.1
    have h2 := h'.iso z hz.2
    rw [Functor.map_comp]
    infer_instance
  zero z hz := by
    by_cases h1 : z ∈ S'
    · have h2 := h'.iso z h1
      exact (h.zero z fun h3 => hz ⟨h3, h1⟩).of_iso (asIso ((st z).map q')).symm
    · exact h'.zero z h1

/-- A class vanishing on `S` has zero image in every sheaf supported on `S`. -/
private theorem comp_eq_zero (h : IsRestr q S) {A : RationalSheaf Z} {n : ℕ} (β : Ext A F n)
    (hβ : β.comp (Ext.mk₀ q) (add_zero n) = 0) (g : F ⟶ G)
    (hG : ∀ z ∉ S, IsZero ((st z).obj G)) : β.comp (Ext.mk₀ g) (add_zero n) = 0 := by
  obtain ⟨g', rfl⟩ := h.exists_desc g hG
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hβ, Ext.zero_comp]

/-- A class vanishing on `S` comes from the kernel of the restriction to `S`. -/
private theorem exists_kernel (h : IsRestr q S) {A : RationalSheaf Z} {n : ℕ} (β : Ext A F n)
    (hβ : β.comp (Ext.mk₀ q) (add_zero n) = 0) :
    ∃ κ : Ext A (kernel q) n, κ.comp (Ext.mk₀ (kernel.ι q)) (add_zero n) = β := by
  have := h.epi
  exact Ext.covariant_sequence_exact₂ A (shortExact_kernel q) β hβ

/-- The kernel of the restriction to `S` has zero stalks on `S`. -/
private theorem isZero_st_kernel (h : IsRestr q S) {z : Z} (hz : z ∈ S) :
    IsZero ((st z).obj (kernel q)) := by
  have := h.iso z hz
  exact (isZero_kernel_of_mono ((st z).map q)).of_iso (PreservesKernel.iso (st z) q)

/-- The kernel of the restriction to `S` agrees with the sheaf outside `S`. -/
private theorem isIso_st_kernel (h : IsRestr q S) {z : Z} (hz : z ∉ S) :
    IsIso ((st z).map (kernel.ι q)) := by
  have h0 : (st z).map q = 0 := (h.zero z hz).eq_of_tgt _ _
  have h1 : kernel.ι ((st z).map q) = (PreservesKernel.iso (st z) q).inv ≫
      (st z).map (kernel.ι q) := by
    rw [Iso.eq_inv_comp, PreservesKernel.iso_hom]
    exact kernelComparison_comp_ι _ _
  have hk {A B : ModuleCat.{0} ℚ} (f : A ⟶ B) (hf : f = 0) : IsIso (kernel.ι f) := by
    subst hf
    infer_instance
  have h2 := hk _ h0
  rw [h1] at h2
  exact IsIso.of_isIso_comp_left (PreservesKernel.iso (st z) q).inv _

end IsRestr

/-- **Mayer–Vietoris.** A class with coefficients in a sheaf supported on `A ∪ B` vanishes as soon
as it vanishes on `A` and on `B` and the sheaf has no cohomology on `A ∩ B` one degree lower. -/
private theorem eq_zero_of_restr_eq_zero {F : RationalSheaf Z} (A B : Closeds Z)
    (hF : ∀ z ∉ (A : Set Z) ∪ B, IsZero ((st z).obj F)) {n : ℕ}
    (β : Ext (rationalConstantSheaf Z) F (n + 1))
    (hA : β.comp (Ext.mk₀ ((toRestr A).app F)) (add_zero _) = 0)
    (hB : β.comp (Ext.mk₀ ((toRestr B).app F)) (add_zero _) = 0)
    (hAB : ∀ ε : Ext (rationalConstantSheaf Z) ((restr A).obj ((restr B).obj F)) n, ε = 0) :
    β = 0 := by
  have rA := isRestr_toRestr A F
  have rB := isRestr_toRestr B F
  have rBA := isRestr_toRestr A ((restr B).obj F)
  obtain ⟨κ, rfl⟩ := rA.exists_kernel β hA
  let j : kernel ((toRestr A).app F) ⟶ (restr B).obj F :=
    kernel.ι ((toRestr A).app F) ≫ (toRestr B).app F
  have hj : j ≫ (toRestr A).app ((restr B).obj F) = 0 := by
    have hn : (toRestr B).app F ≫ (toRestr A).app ((restr B).obj F) =
        (toRestr A).app F ≫ (restr A).map ((toRestr B).app F) := (toRestr A).naturality _
    rw [Category.assoc, hn, ← Category.assoc, kernel.condition, zero_comp]
  have hS : (ShortComplex.mk j ((toRestr A).app ((restr B).obj F)) hj).ShortExact := by
    apply shortExact_of_st
    intro z
    by_cases hz : z ∈ (A : Set Z)
    · have h1 := rA.isZero_st_kernel hz
      have h2 := rBA.iso z hz
      exact (ShortComplex.Splitting.ofIsZeroOfIsIso _ h1 h2).shortExact
    · have h1 := rBA.zero z hz
      have h2 : IsIso ((st z).map j) := by
        have h3 := rA.isIso_st_kernel hz
        by_cases hz' : z ∈ (B : Set Z)
        · have h4 := rB.iso z hz'
          rw [Functor.map_comp]
          infer_instance
        · have h4 := hF z fun h => h.elim hz hz'
          have h5 : IsZero ((st z).obj (kernel ((toRestr A).app F))) :=
            h4.of_iso (asIso ((st z).map (kernel.ι ((toRestr A).app F))))
          exact ⟨0, h5.eq_of_src _ _, (rB.zero z hz').eq_of_src _ _⟩
      exact (ShortComplex.Splitting.ofIsIsoOfIsZero _ h2 h1).shortExact
  have hκ : κ.comp (Ext.mk₀ j) (add_zero _) = 0 := by
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
    exact hB
  obtain ⟨ε, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS κ hκ rfl
  rw [hAB ε, Ext.zero_comp, Ext.zero_comp]

/-- The part of a space where a real function takes values in an interval. -/
private def slab (g : C(Z, ℝ)) (a b : ℝ) : Closeds Z :=
  ⟨g ⁻¹' Set.Icc a b, isClosed_Icc.preimage g.continuous⟩

private theorem mem_slab {g : C(Z, ℝ)} {a b : ℝ} {z : Z} :
    z ∈ (slab g a b : Set Z) ↔ a ≤ g z ∧ g z ≤ b := Iff.rfl

/-- **Slicing.** On a compact Hausdorff space, if a sheaf has no cohomology above degree `m` on the
level sets of a real function, then it has no cohomology above degree `m + 1`. -/
private theorem noCohAbove_of_slices [CompactSpace Z] [T2Space Z] (g : C(Z, ℝ))
    {F : RationalSheaf Z}
    {m : ℕ} (h : ∀ t, NoCohAbove ((restr (slab g t t)).obj F) m) : NoCohAbove F (m + 1) := by
  intro k hk β
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have hloc (t : ℝ) : ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ ∀ a b, Set.Icc a b ⊆ V →
      β.comp (Ext.mk₀ ((toRestr (slab g a b)).app F)) (add_zero _) = 0 := by
    obtain ⟨O, hO, hOS⟩ := exists_open_ext_restr_eq_zero (k + 1) β (slab g t t) (h t _ (by omega) _)
    have hc : IsClosedMap g := g.continuous.isClosedMap
    refine ⟨(g '' (O : Set Z)ᶜ)ᶜ, (hc _ O.isOpen.isClosed_compl).isOpen_compl, ?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact hz (hO ⟨le_rfl, le_rfl⟩)
    · intro a b hab
      refine hOS _ fun z hz => ?_
      by_contra hn
      exact hab hz ⟨z, hn, rfl⟩
  choose V hVo hVt hV using hloc
  have hglue (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
      (h₁ : β.comp (Ext.mk₀ ((toRestr (slab g a b)).app F)) (add_zero _) = 0)
      (h₂ : β.comp (Ext.mk₀ ((toRestr (slab g b c)).app F)) (add_zero _) = 0) :
      β.comp (Ext.mk₀ ((toRestr (slab g a c)).app F)) (add_zero _) = 0 := by
    have r := isRestr_toRestr (slab g a c) F
    have r₁ := isRestr_toRestr (slab g a b) F
    have r₂ := isRestr_toRestr (slab g b c) F
    refine eq_zero_of_restr_eq_zero (slab g a b) (slab g b c) (fun z hz => r.zero z fun h => hz ?_)
      _ ?_ ?_ fun ε => ?_
    · rcases le_total (g z) b with h3 | h3
      · exact Or.inl ⟨h.1, h3⟩
      · exact Or.inr ⟨h3, h.2⟩
    · rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
      exact r₁.comp_eq_zero β h₁ _ (isRestr_toRestr (slab g a b) _).zero
    · rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
      exact r₂.comp_eq_zero β h₂ _ (isRestr_toRestr (slab g b c) _).zero
    · have h3 := (r.trans (isRestr_toRestr (slab g b c) _)).trans (isRestr_toRestr (slab g a b) _)
      have h4 : ((slab g a c : Set Z) ∩ slab g b c) ∩ slab g a b = slab g b b := by
        ext z
        simp only [Set.mem_inter_iff, mem_slab]
        constructor
        · rintro ⟨⟨-, h5, -⟩, -, h6⟩
          exact ⟨h5, h6⟩
        · rintro ⟨h5, h6⟩
          exact ⟨⟨⟨hab.trans h5, h6.trans hbc⟩, h5, h6.trans hbc⟩, hab.trans h5, h6⟩
      rw [h4] at h3
      obtain ⟨e, -⟩ := (isRestr_toRestr (slab g b b) F).exists_iso h3
      exact (h b).of_iso e k (by omega) ε
  obtain ⟨M, hM⟩ := (isCompact_range g.continuous).isBounded.subset_closedBall 0
  have hM' (z : Z) : g z ∈ Set.Icc (-|M|) |M| := by
    have h1 := hM ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
    exact abs_le.mp (h1.trans (le_abs_self M))
  have hle : -|M| ≤ |M| := neg_le_self (abs_nonneg M)
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_Icc hle
    (c := fun s : ℝ => (Subtype.val ⁻¹' V s : Set (Set.Icc (-|M|) |M|)))
    (fun s => (hVo s).preimage continuous_subtype_val)
    (fun s _ => Set.mem_iUnion.mpr ⟨s.1, hVt s.1⟩)
  have hind (n : ℕ) :
      β.comp (Ext.mk₀ ((toRestr (slab g (-|M|) (t n))).app F)) (add_zero _) = 0 := by
    induction n with
    | zero =>
      refine hV (-|M|) _ _ ?_
      rw [ht0, Set.Icc_self, Set.singleton_subset_iff]
      exact hVt _
    | succ n ih =>
      refine hglue _ (t n) _ (t n).2.1 (htm (Nat.le_succ n)) ih ?_
      obtain ⟨s, hs⟩ := htc n
      refine hV s _ _ fun x hx => ?_
      exact hs (a := ⟨x, (t n).2.1.trans hx.1, hx.2.trans (t (n + 1)).2.2⟩) ⟨hx.1, hx.2⟩
  have h1 := hind N
  rw [hN N le_rfl] at h1
  have h2 := (isRestr_toRestr (slab g (-|M|) |M|) F).comp_eq_zero β h1 (𝟙 F)
    fun z hz => (hz (hM' z)).elim
  exact (Ext.comp_mk₀_id β).symm.trans h2

/-- A sheaf supported on a set with at most one point is split by closed covers. -/
private theorem splitByCovers_of_subsingleton {A : Set Z} (hA : A.Subsingleton)
    {F : RationalSheaf Z}
    (hF : ∀ z ∉ A, IsZero ((st z).obj F)) : SplitByCovers F := by
  classical
  intro ι _ N hN
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, (isZero_of_st fun z => hF z (Set.notMem_empty z)).eq_of_src _ _⟩
  · obtain ⟨i, hi⟩ := hN a
    have : IsIso ((toRestr (N i)).app F) := (isRestr_toRestr (N i) F).isIso_of_supported
      fun z hz => hF z fun h => hz (hA h ha ▸ hi)
    refine ⟨Pi.single i (inv ((toRestr (N i)).app F)), ?_⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Pi.single_eq_same]
      exact IsIso.hom_inv_id _
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, comp_zero]

/-- If `m` real functions separate the points of `A`, then the sheaves supported on `A` have no
cohomology above degree `m`. -/
private theorem cohDimLE_of_injOn [CompactSpace Z] [T2Space Z] (m : ℕ) :
    ∀ (g : Fin m → C(Z, ℝ)) (A : Set Z), A.InjOn (fun z i => g i z) → CohDimLE A m := by
  induction m with
  | zero =>
    intro g A hA F hF k hk β
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    exact (splitByCovers_of_subsingleton
      (fun z hz z' hz' => hA hz hz' (Subsingleton.elim _ _)) hF).ext_eq_zero β
  | succ m ih =>
    intro g A hA F hF
    refine noCohAbove_of_slices (g 0) fun t => ?_
    refine ih (fun i => g i.succ) (A ∩ slab (g 0) t t) ?_ _ fun z hz => ?_
    · intro z hz z' hz' h
      refine hA hz.1 hz'.1 (funext fun i => ?_)
      refine Fin.cases ?_ (fun j => congrFun h j) i
      exact (le_antisymm hz.2.2 hz.2.1).trans (le_antisymm hz'.2.2 hz'.2.1).symm
    · by_cases h : z ∈ (slab (g 0) t t : Set Z)
      · exact isZero_st_restr _ (hF z fun h' => hz ⟨h', h⟩)
      · exact (isRestr_toRestr _ F).zero z h

private theorem CohDimLE.union {A : Closeds Z} {B : Set Z} {m : ℕ} (hA : CohDimLE (A : Set Z) m)
    (hB : CohDimLE B m) : CohDimLE ((A : Set Z) ∪ B) m := by
  intro F hF k hk β
  have r := isRestr_toRestr A F
  obtain ⟨κ, rfl⟩ := r.exists_kernel β (hA _ r.zero k hk _)
  rw [hB _ (fun z hz => ?_) k hk κ, Ext.zero_comp]
  by_cases h : z ∈ (A : Set Z)
  · exact r.isZero_st_kernel h
  · have := r.isIso_st_kernel h
    exact (hF z fun h' => h'.elim h hz).of_iso (asIso ((st z).map (kernel.ι ((toRestr A).app F))))

private theorem CohDimLE.of_cover {ι : Type*} [Finite ι] {N : ι → Closeds Z} {m : ℕ}
    (hN : ∀ i, CohDimLE (N i : Set Z) m) (hc : ∀ z, ∃ i, z ∈ (N i : Set Z)) (F : RationalSheaf Z) :
    NoCohAbove F m := by
  classical
  have := Fintype.ofFinite ι
  have h (s : Finset ι) : CohDimLE {z | ∃ i ∈ s, z ∈ (N i : Set Z)} m := by
    induction s using Finset.induction_on with
    | empty =>
      intro F hF k hk β
      have h0 : IsZero F := isZero_of_st fun z => hF z (by simp)
      have h1 : 𝟙 F = 0 := h0.eq_of_src _ _
      rw [← Ext.comp_mk₀_id β, h1, Ext.mk₀_zero, Ext.comp_zero]
    | insert i s _ ih =>
      have h1 : {z | ∃ j ∈ insert i s, z ∈ (N j : Set Z)} =
          (N i : Set Z) ∪ {z | ∃ j ∈ s, z ∈ (N j : Set Z)} := by
        ext z
        simp
      rw [h1]
      exact (hN i).union ih
  refine h Finset.univ F fun z hz => ?_
  obtain ⟨i, hi⟩ := hc z
  exact (hz ⟨i, Finset.mem_univ i, hi⟩).elim

/-- **Cohomological dimension.** On a compact Hausdorff space in which every point has a
neighbourhood on which `m` continuous real functions separate the points, no sheaf has cohomology
above degree `m`. -/
theorem noCohAbove_of_local_coordinates [CompactSpace Z] [T2Space Z] {m : ℕ}
    (h : ∀ z : Z, ∃ O : Opens Z, z ∈ O ∧ ∃ φ : C(O, Fin m → ℝ), Function.Injective φ)
    (F : RationalSheaf Z) : NoCohAbove F m := by
  have hloc (z : Z) : ∃ O : Opens Z, z ∈ O ∧ ∀ S : Closeds Z, (S : Set Z) ⊆ O →
      CohDimLE (S : Set Z) m := by
    obtain ⟨O, hO, φ, hφ⟩ := h z
    refine ⟨O, hO, fun S hS => ?_⟩
    let e : C(S, O) := ⟨Set.inclusion hS, continuous_inclusion hS⟩
    have hg (i : Fin m) := ContinuousMap.exists_restrict_eq S.isClosed
      ((⟨fun x => x i, continuous_apply i⟩ : C(Fin m → ℝ, ℝ)).comp (φ.comp e))
    choose g hg using hg
    refine cohDimLE_of_injOn m g S fun x hx y hy hxy => ?_
    have h1 (i : Fin m) (x : S) : g i x = φ (e x) i := congrArg (fun f => f x) (hg i)
    have h2 : φ (e ⟨x, hx⟩) = φ (e ⟨y, hy⟩) := by
      funext i
      rw [← h1 i ⟨x, hx⟩, ← h1 i ⟨y, hy⟩]
      exact congrFun hxy i
    exact congrArg (fun p : O => (p : Z)) (hφ h2)
  obtain ⟨ι, _, N, hN, hc⟩ := exists_closed_cover (fun S : Closeds Z => CohDimLE (S : Set Z) m) hloc
  exact CohDimLE.of_cover hN hc F

end MathlibExt.AlgebraicGeometry.BettiKunneth
