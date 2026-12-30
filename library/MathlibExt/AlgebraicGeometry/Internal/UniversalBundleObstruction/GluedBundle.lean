/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.RegularRationalFunctions

@[expose] public noncomputable section

/-!
# Vector bundles glued from two charts

On an integral scheme covered by two open sets `U` and `V`, an invertible matrix `g` of rational
functions, regular with regular inverse on `U ⊓ V`, glues the trivial bundles over `U` and `V`. The
glued bundle is the subsheaf of `K^r` of the tuples `s` that are regular on `V` and for which
`g⁻¹ s` is regular on `U`.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.RationalFunctionModules

universe u

variable {Y : Scheme.{u}} [IsIntegral Y]

attribute [local instance] Abelian.hasFiniteBiproducts

variable (Y) in
-- The sheaf `K^r` of tuples of rational functions.
abbrev rationalPow (r : ℕ) : Y.Modules := ⨁ (fun _ : Fin r ↦ rationalFunctions Y)

variable {r : ℕ}

-- The tuple of rational functions of a section of `K^r` over a nonempty open set.
def ratTuple (O : Y.Opens) (hO : Nonempty O) (s : Γ(rationalPow Y r, O)) (i : Fin r) :
    Y.functionField :=
  @rationalFunctionsEquiv _ _ O hO
    ((biproduct.π (fun _ : Fin r ↦ rationalFunctions Y) i).app O s)

-- Taking rational tuples preserves addition.
theorem ratTuple_add (O : Y.Opens) (hO : Nonempty O) (s s' : Γ(rationalPow Y r, O)) :
    ratTuple O hO (s + s') = ratTuple O hO s + ratTuple O hO s' := by
  funext i
  simp only [ratTuple, map_add, Pi.add_apply]

-- The tuple of the zero section is zero.
theorem ratTuple_zero (O : Y.Opens) (hO : Nonempty O) :
    ratTuple O hO (0 : Γ(rationalPow Y r, O)) = 0 := by
  funext i
  simp only [ratTuple, map_zero, Pi.zero_apply]

-- The tuple of a scalar multiple is multiplied by the corresponding rational function.
theorem ratTuple_smul (O : Y.Opens) (hO : Nonempty O) (a : Γ(Y, O)) (s : Γ(rationalPow Y r, O)) :
    ratTuple O hO (a • s) = @Scheme.germToFunctionField _ _ O hO a • ratTuple O hO s := by
  funext i
  simp only [ratTuple, Pi.smul_apply, smul_eq_mul]
  rw [Scheme.Modules.Hom.app_smul, map_smul, Algebra.smul_def]
  rfl

-- Taking rational tuples preserves finite sums.
theorem ratTuple_sum (O : Y.Opens) (hO : Nonempty O) {ι : Type*} (S : Finset ι)
    (t : ι → Γ(rationalPow Y r, O)) :
    ratTuple O hO (∑ j ∈ S, t j) = ∑ j ∈ S, ratTuple O hO (t j) := by
  funext i
  simp only [ratTuple, map_sum, Finset.sum_apply]

-- Restriction preserves the rational tuple on nonempty opens.
theorem ratTuple_map {O O' : Y.Opens} (hO : Nonempty O) (hO' : Nonempty O') (i : O' ≤ O)
    (s : Γ(rationalPow Y r, O)) :
    ratTuple O' hO' ((rationalPow Y r).presheaf.map (homOfLE i).op s) = ratTuple O hO s := by
  funext j
  simp only [ratTuple]
  have h := ConcreteCategory.congr_hom
    ((biproduct.π (fun _ : Fin r ↦ rationalFunctions Y) j).mapPresheaf.naturality (homOfLE i).op) s
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h
  erw [h]
  exact @rationalFunctionsEquiv_map _ _ _ _ hO' hO (homOfLE i) _

-- A section of `K^r` is determined by its tuple.
theorem ratTuple_injective {O : Y.Opens} (hO : Nonempty O) :
    Function.Injective (ratTuple (r := r) O hO) := by
  intro s s' h
  have hdecomp : ∀ t : Γ(rationalPow Y r, O), t = ∑ i, (biproduct.ι
      (fun _ : Fin r ↦ rationalFunctions Y) i).app O ((biproduct.π
        (fun _ : Fin r ↦ rationalFunctions Y) i).app O t) := by
    intro t
    have e := congrArg (fun χ : rationalPow Y r ⟶ rationalPow Y r ↦ χ.app O t)
      (biproduct.total (f := fun _ : Fin r ↦ rationalFunctions Y))
    simp only at e
    rw [sum_app] at e
    exact e.symm
  rw [hdecomp s, hdecomp s']
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  exact (@rationalFunctionsEquiv _ _ O hO).injective (congrFun h i)

-- The section of `K^r` with a prescribed tuple.
def ofRatTuple (O : Y.Opens) (hO : Nonempty O) (z : Fin r → Y.functionField) :
    Γ(rationalPow Y r, O) :=
  ∑ i, (biproduct.ι (fun _ : Fin r ↦ rationalFunctions Y) i).app O
    ((@rationalFunctionsEquiv _ _ O hO).symm (z i))

-- The section defined by a rational tuple recovers that tuple on a nonempty open.
theorem ratTuple_ofRatTuple (O : Y.Opens) (hO : Nonempty O) (z : Fin r → Y.functionField) :
    ratTuple O hO (ofRatTuple O hO z) = z := by
  classical
  funext l
  simp only [ratTuple, ofRatTuple, map_sum]
  rw [Finset.sum_eq_single l]
  · rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, biproduct.ι_π_self]
    exact (@rationalFunctionsEquiv _ _ O hO).apply_symm_apply _
  · intro i _ hi
    rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, biproduct.ι_π_ne _ hi]
    exact map_zero _
  · simp

-- A tuple of rational functions is regular on `W` when all its entries are.
def IsRegularTuple (W : Y.Opens) (z : Fin r → Y.functionField) : Prop :=
  ∀ i, IsRegularOn W (z i)

-- A matrix of regular functions takes regular tuples to regular tuples.
theorem IsRegularTuple.mulVec {W : Y.Opens} {p : ℕ} {m : Matrix (Fin r) (Fin p) Y.functionField}
    (hm : ∀ i j, IsRegularOn W (m i j)) {z : Fin p → Y.functionField} (hz : IsRegularTuple W z) :
    IsRegularTuple W (m.mulVec z) := fun i ↦ by
  rw [Matrix.mulVec, dotProduct]
  exact IsRegularOn.sum _ fun j _ ↦ (hm i j).mul (hz j)

variable (U V : Y.Opens) (h : Matrix (Fin r) (Fin r) Y.functionField)

-- The condition defining the sections of the glued sheaf: the tuple is regular on `O ⊓ V`, and
-- its image under `h` (the inverse of the gluing matrix) is regular on `O ⊓ U`.
def gluedPred (O : Y.Opens) (s : Γ(rationalPow Y r, O)) : Prop :=
  ∀ hO : Nonempty O, IsRegularTuple (O ⊓ V) (ratTuple O hO s) ∧
    IsRegularTuple (O ⊓ U) (h.mulVec (ratTuple O hO s))

-- The gluing condition holds for the zero section.
private theorem gluedPred_zero (O : Y.Opens) : gluedPred U V h O 0 := by
  intro hO
  rw [ratTuple_zero, Matrix.mulVec_zero]
  exact ⟨fun _ ↦ IsRegularOn.zero _, fun _ ↦ IsRegularOn.zero _⟩

-- The gluing condition is closed under addition.
private theorem gluedPred_add (O : Y.Opens) {s s' : Γ(rationalPow Y r, O)}
    (hs : gluedPred U V h O s)
    (hs' : gluedPred U V h O s') : gluedPred U V h O (s + s') := by
  intro hO
  rw [ratTuple_add, Matrix.mulVec_add]
  exact ⟨fun i ↦ ((hs hO).1 i).add ((hs' hO).1 i), fun i ↦ ((hs hO).2 i).add ((hs' hO).2 i)⟩

-- The gluing condition is preserved by scalar multiplication.
private theorem gluedPred_smul (O : Y.Opens) (a : Γ(Y, O)) {s : Γ(rationalPow Y r, O)}
    (hs : gluedPred U V h O s) : gluedPred U V h O (a • s) := by
  intro hO
  rw [ratTuple_smul, Matrix.mulVec_smul]
  exact ⟨fun i ↦ (isRegularOn_germ hO inf_le_left a).mul ((hs hO).1 i),
    fun i ↦ (isRegularOn_germ hO inf_le_left a).mul ((hs hO).2 i)⟩

-- The gluing condition is preserved by restriction.
private theorem gluedPred_map {O O' : Y.Opens} (hle : O' ≤ O) {s : Γ(rationalPow Y r, O)}
    (hs : gluedPred U V h O s) :
    gluedPred U V h O' ((rationalPow Y r).presheaf.map (homOfLE hle).op s) := by
  intro hO'
  have hO : Nonempty O := ⟨⟨(Classical.arbitrary O').1, hle (Classical.arbitrary O').2⟩⟩
  rw [ratTuple_map hO hO' hle]
  exact ⟨fun i ↦ ((hs hO).1 i).mono (inf_le_inf_right V hle),
    fun i ↦ ((hs hO).2 i).mono (inf_le_inf_right U hle)⟩

-- The gluing condition holds if it holds on an open cover.
private theorem gluedPred_of_locally {O : Y.Opens} {s : Γ(rationalPow Y r, O)}
    (H : ∀ y ∈ O, ∃ (W : Y.Opens) (hle : W ≤ O), y ∈ W ∧
      gluedPred U V h W ((rationalPow Y r).presheaf.map (homOfLE hle).op s)) :
    gluedPred U V h O s := by
  intro hO
  choose W hle hyW hW using H
  have hne : ∀ y (hy : y ∈ O), Nonempty (W y hy) := fun y hy ↦ ⟨⟨y, hyW y hy⟩⟩
  have hcomp : ∀ y (hy : y ∈ O), ratTuple (W y hy) (hne y hy)
      ((rationalPow Y r).presheaf.map (homOfLE (hle y hy)).op s) = ratTuple O hO s :=
    fun y hy ↦ ratTuple_map hO (hne y hy) (hle y hy) s
  refine ⟨fun i ↦ IsRegularOn.of_locally fun y hy ↦ ⟨W y hy.1 ⊓ V,
      inf_le_inf_right V (hle y hy.1), ⟨hyW y hy.1, hy.2⟩, ?_⟩,
    fun i ↦ IsRegularOn.of_locally fun y hy ↦ ⟨W y hy.1 ⊓ U,
      inf_le_inf_right U (hle y hy.1), ⟨hyW y hy.1, hy.2⟩, ?_⟩⟩
  · have := (hW y hy.1 (hne y hy.1)).1 i
    rwa [hcomp] at this
  · have := (hW y hy.1 (hne y hy.1)).2 i
    rwa [hcomp] at this

-- The glued sheaf as a subsheaf of `K^r`.
def gluedSubmodule : (rationalPow Y r).Submodule where
  obj O :=
    { carrier := {s | gluedPred U V h O.unop s}
      add_mem' := fun hs hs' ↦ by exact gluedPred_add U V h _ hs hs'
      zero_mem' := by exact gluedPred_zero U V h _
      smul_mem' := fun a _ hs ↦ by exact gluedPred_smul U V h _ a hs }
  map {O O'} f s hs := by exact gluedPred_map U V h (leOfHom f.unop) hs
  isSheaf O s hs := by
    apply gluedPred_of_locally U V h
    intro y hy
    obtain ⟨W, i, hW, hyW⟩ := hs y hy
    exact ⟨W, leOfHom i, hyW, hW⟩

-- The subsheaf of `K^r` of the tuples `s` that are regular on `V` and for which `h s` is regular
-- on `U`. When `h` is invertible and regular with regular inverse on `U ⊓ V`, this is the gluing of
-- the trivial bundles over `U` and `V` by `h⁻¹`.
abbrev gluedSheaf : Y.Modules := (gluedSubmodule U V h).toSheafOfModules

-- The sections of the glued sheaf over `O`, as sections of `K^r`.
abbrev gluedIncl (O : Y.Opens) : Γ(gluedSheaf U V h, O) →ₗ[Γ(Y, O)] Γ(rationalPow Y r, O) :=
  ((gluedSubmodule U V h).obj (op O)).subtype

-- **Frames of the glued sheaf.** If the columns of an invertible matrix `m` (with inverse `m'`)
-- lie in the glued sheaf over `O`, and every section over a nonempty open `W ≤ O` has a tuple `z`
-- such that `m' z` is regular on `W`, then the restricted columns form a basis over `W`.
private theorem gluedFrame_basis {O : Y.Opens}
    (hO : Nonempty O) (m m' : Matrix (Fin r) (Fin r) Y.functionField)
    (hmm' : m * m' = 1) (hm'm : m' * m = 1)
    (H : ∀ l, gluedPred U V h O (ofRatTuple O hO fun i ↦ m i l))
    {W : Y.Opens} (hW : W ≤ O) (hWne : Nonempty W)
    (hreg : ∀ s : Γ(gluedSheaf U V h, W),
      IsRegularTuple W (m'.mulVec (ratTuple W hWne (gluedIncl U V h W s)))) :
    ∃ B : Module.Basis (Fin r) Γ(Y, W) Γ(gluedSheaf U V h, W),
      ∀ l, B l = (gluedSheaf U V h).presheaf.map (homOfLE hW).op
        (⟨ofRatTuple O hO fun i ↦ m i l, H l⟩ : Γ(gluedSheaf U V h, O)) := by
  classical
  let v : Fin r → Γ(gluedSheaf U V h, W) := fun l ↦ (gluedSheaf U V h).presheaf.map (homOfLE hW).op
    (⟨ofRatTuple O hO fun i ↦ m i l, H l⟩ : Γ(gluedSheaf U V h, O))
  let G : Γ(Y, W) →+* Y.functionField := (@Scheme.germToFunctionField _ _ W hWne).hom
  have hv : ∀ l, ratTuple W hWne (gluedIncl U V h W (v l)) = fun i ↦ m i l := by
    intro l
    change ratTuple W hWne ((rationalPow Y r).presheaf.map (homOfLE hW).op
      (ofRatTuple O hO fun i ↦ m i l)) = _
    rw [ratTuple_map hO hWne hW, ratTuple_ofRatTuple]
  have hcomb : ∀ c : Fin r → Γ(Y, W),
      ratTuple W hWne (gluedIncl U V h W (∑ l, c l • v l)) = m.mulVec (fun l ↦ G (c l)) := by
    intro c
    rw [map_sum]
    simp only [map_smul]
    rw [ratTuple_sum]
    simp only [ratTuple_smul, hv]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  refine ⟨Module.Basis.mk (v := v) ?_ ?_, fun l ↦ Module.Basis.mk_apply _ _ _⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc l
    have h1 := hcomb c
    rw [hc, map_zero, ratTuple_zero] at h1
    have h2 : (fun l ↦ G (c l)) = 0 := by
      have := congrArg m'.mulVec h1
      rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hm'm, Matrix.one_mulVec, eq_comm] at this
    exact Y.germToFunctionField_injective _ ((congrFun h2 l).trans (map_zero _).symm)
  · rintro s0 -
    choose c hc using fun l ↦ hreg s0 l hWne
    have hs0 : s0 = ∑ l, c l • v l := by
      apply Subtype.ext
      change gluedIncl U V h W s0 = gluedIncl U V h W (∑ l, c l • v l)
      apply ratTuple_injective hWne
      rw [hcomb]
      have : (fun l ↦ G (c l)) = m'.mulVec (ratTuple W hWne (gluedIncl U V h W s0)) :=
        funext fun l ↦ hc l
      rw [this, Matrix.mulVec_mulVec, hmm', Matrix.one_mulVec]
    rw [hs0]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

-- All entries of the identity matrix are regular.
theorem isRegularOn_one_matrix (W : Y.Opens) (i j : Fin r) :
    IsRegularOn W ((1 : Matrix (Fin r) (Fin r) Y.functionField) i j) := by
  rw [Matrix.one_apply]
  exact isRegularOn_ite W _

variable (g : Matrix (Fin r) (Fin r) Y.functionField) (hgh : g * h = 1) (hhg : h * g = 1)
  (hgUV : ∀ i j, IsRegularOn (U ⊓ V) (g i j)) (hhUV : ∀ i j, IsRegularOn (U ⊓ V) (h i j))
include hgh hhg hgUV hhUV

omit hgh hhg hgUV in
private theorem gluedPred_col_one (hV : Nonempty V) (l : Fin r) :
    gluedPred U V h V (ofRatTuple V hV fun i ↦
      (1 : Matrix (Fin r) (Fin r) Y.functionField) i l) := by
  intro hV'
  rw [show hV' = hV from Subsingleton.elim _ _, ratTuple_ofRatTuple]
  refine ⟨fun i ↦ isRegularOn_one_matrix _ i l, ?_⟩
  have : h.mulVec (fun i ↦ (1 : Matrix (Fin r) (Fin r) Y.functionField) i l) = fun i ↦ h i l := by
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [this]
  exact fun i ↦ (hhUV i l).mono (by rw [inf_comm])

omit hgh hgUV hhUV in
-- The columns of the inverse matrix meet the gluing conditions.
private theorem gluedPred_col_g (hgU : ∀ i j, IsRegularOn (U ⊓ V) (g i j))
    (hU : Nonempty U) (l : Fin r) :
    gluedPred U V h U (ofRatTuple U hU fun i ↦ g i l) := by
  intro hU'
  rw [show hU' = hU from Subsingleton.elim _ _, ratTuple_ofRatTuple]
  refine ⟨fun i ↦ hgU i l, ?_⟩
  have : h.mulVec (fun i ↦ g i l) = fun i ↦ (1 : Matrix (Fin r) (Fin r) Y.functionField) i l := by
    funext i
    have := congrFun (congrFun hhg i) l
    rw [Matrix.mul_apply] at this
    simpa [Matrix.mulVec, dotProduct] using this
  rw [this]
  exact fun i ↦ isRegularOn_one_matrix _ i l

omit hgh hhg hgUV in
-- The standard frame of the glued sheaf over `V`.
private def frameOne (hV : Nonempty V) (l : Fin r) : Γ(gluedSheaf U V h, V) :=
  ⟨ofRatTuple V hV fun i ↦ (1 : Matrix (Fin r) (Fin r) Y.functionField) i l,
    gluedPred_col_one U V h hhUV hV l⟩

omit hgh hgUV hhUV in
-- The frame of the glued sheaf over `U` given by the columns of `g`.
def frameG (hgU : ∀ i j, IsRegularOn (U ⊓ V) (g i j)) (hU : Nonempty U) (l : Fin r) :
    Γ(gluedSheaf U V h, U) :=
  ⟨ofRatTuple U hU fun i ↦ g i l, by exact gluedPred_col_g U V h g hhg hgU hU l⟩

omit hgh hhg hgUV in
private theorem frameOne_basis (hV : Nonempty V) {W : Y.Opens} (hW : W ≤ V) (hWne : Nonempty W) :
    ∃ B : Module.Basis (Fin r) Γ(Y, W) Γ(gluedSheaf U V h, W),
      ∀ l, B l = (gluedSheaf U V h).presheaf.map (homOfLE hW).op
        (frameOne U V h hhUV hV l) :=
  gluedFrame_basis U V h hV 1 1 (mul_one 1) (mul_one 1) (gluedPred_col_one U V h hhUV hV) hW
    hWne fun s0 ↦ by
      rw [Matrix.one_mulVec]
      exact fun i ↦ ((s0.2 hWne).1 i).mono (le_inf le_rfl hW)

omit hgUV hhUV in
-- The columns of the inverse transition give a basis on the first chart.
theorem frameG_basis (hgU : ∀ i j, IsRegularOn (U ⊓ V) (g i j)) (hU : Nonempty U) {W : Y.Opens}
    (hW : W ≤ U) (hWne : Nonempty W) :
    ∃ B : Module.Basis (Fin r) Γ(Y, W) Γ(gluedSheaf U V h, W),
      ∀ l, B l = (gluedSheaf U V h).presheaf.map (homOfLE hW).op
        (frameG U V h g hhg hgU hU l) :=
  gluedFrame_basis U V h hU g h hgh hhg (gluedPred_col_g U V h g hhg hgU hU) hW hWne fun s0 ↦
    fun i ↦ ((s0.2 hWne).2 i).mono (le_inf le_rfl hW)

omit hgh hhg hgUV in
-- Over `V` the glued sheaf is trivial, with the standard frame.
private theorem nonempty_pullback_V_iso_glued (hV : Nonempty V) :
    Nonempty ((Scheme.Modules.pullback V.ι).obj (gluedSheaf U V h) ≅ trivialBundle V r) :=
  nonempty_pullback_iso_trivialBundle_of_frame _ V (frameOne U V h hhUV hV)
    (frame_of_nonempty _ fun _ hW hWne ↦ frameOne_basis U V h hhUV hV hW hWne)

omit hgUV hhUV in
-- Over `U` the glued sheaf is trivial, with the frame given by the columns of `g`.
private theorem nonempty_pullback_U_iso_glued (hgU : ∀ i j, IsRegularOn (U ⊓ V) (g i j))
    (hU : Nonempty U) :
    Nonempty ((Scheme.Modules.pullback U.ι).obj (gluedSheaf U V h) ≅ trivialBundle U r) :=
  nonempty_pullback_iso_trivialBundle_of_frame _ U (frameG U V h g hhg hgU hU)
    (frame_of_nonempty _ fun _ hW hWne ↦ frameG_basis U V h g hgh hhg hgU hU hW hWne)

omit hgUV in
-- **Glued bundles are vector bundles.** Let `U` and `V` cover an integral scheme and let `h` be an
-- invertible `r × r` matrix of rational functions such that `h` and its inverse are regular on
-- `U ⊓ V`. Then the glued sheaf with inverse gluing matrix `h` is a vector bundle of rank `r`.
theorem isVectorBundle_gluedSheaf (hUV : U ⊔ V = ⊤) (hgU : ∀ i j, IsRegularOn (U ⊓ V) (g i j)) :
    IsVectorBundle (gluedSheaf U V h) r := by
  intro y
  have hy : y ∈ U ⊔ V := by rw [hUV]; trivial
  rcases hy with hyU | hyV
  · exact ⟨U, hyU, nonempty_pullback_U_iso_glued U V h g hgh hhg hgU ⟨⟨y, hyU⟩⟩⟩
  · exact ⟨V, hyV, nonempty_pullback_V_iso_glued U V h hhUV ⟨⟨y, hyV⟩⟩⟩

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
