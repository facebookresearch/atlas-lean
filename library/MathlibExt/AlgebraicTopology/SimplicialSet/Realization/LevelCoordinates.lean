/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Levelled
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Simplexwise
public import MathlibExt.Topology.Convenient.StdSimplexMinimalFace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Coordinates and open stars in the realization of a levelled simplicial set

Let `B` be a simplicial set with a levelling: every vertex of a simplex has a level, and simplices
are degenerate along vertices of the same level. The levels give continuous coordinates on the
realization of `B`, and every simplex whose vertices have distinct levels has an open star.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite Convexity

namespace SSet

open BasePullback Realization

/-- A levelling of a simplicial set: a map to the simplicial set of monotone sequences of natural
numbers, that is, a level for every vertex of every simplex, such that every simplex is degenerate
along vertices of the same level. -/
structure Levelling (B : SSet.{u}) where
  /-- The map to the simplicial set of levels. -/
  map : B ⟶ levels
  /-- Every simplex is degenerate along vertices of the same level. -/
  const : ∀ {k : ℕ} (σ : B _⦋k⦌) (a b : Fin (k + 1)),
    lev (map.app _ σ) a = lev (map.app _ σ) b → ConstOn σ a b

/-- Every point of the realization of a simplicial set has positive barycentric coordinates in some
simplex. -/
lemma exists_pos_point {K : SSet.{u}} (z : toTop.obj K) :
    ∃ (k : ℕ) (τ : K _⦋k⦌) (b : StdSimplex ℝ (Fin (k + 1))),
      (∀ i, 0 < b.weights i) ∧ point τ b = z := by
  obtain ⟨⟨n⟩, τ, b, rfl⟩ := exists_point z
  obtain ⟨k, φ, -, c, hc, rfl⟩ := StdSimplex.exists_support_face_mono b
  exact ⟨k, K.map φ.op τ, c, hc, point_map φ τ c⟩

namespace Levelling

variable {B : SSet.{u}} (L : Levelling B)

/-- The level of a vertex of a simplex. -/
def lv {k : ℕ} (σ : B _⦋k⦌) (j : Fin (k + 1)) : ℕ := lev (L.map.app _ σ) j

/-- The levels of the vertices of a simplex form a monotone sequence. -/
lemma lv_mono {k : ℕ} (σ : B _⦋k⦌) : Monotone (L.lv σ) := lev_mono _

/-- The level of the vertex `j` of the image of a simplex `σ` under a simplicial operator `θ` is the
level of the vertex `θ j` of `σ`. This is a corollary of
`CategoryTheory.NatTrans.naturality_apply`. -/
lemma lv_map {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (σ : B _⦋k⦌) (j : Fin (l + 1)) :
    L.lv (B.map θ.op σ) j = L.lv σ (θ j) := by
  unfold lv
  rw [NatTrans.naturality_apply]
  rfl

/-- The levels of a nondegenerate simplex are distinct. -/
private lemma strictMono_of_nonDegenerate {k : ℕ} {σ : B _⦋k⦌} (hσ : σ ∈ B.nonDegenerate k) :
    StrictMono (L.lv σ) := by
  refine (L.lv_mono σ).strictMono_of_injective ?_
  by_contra hinj
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, L.lv σ a = L.lv σ b ∧ a < b := by
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    rcases lt_or_gt_of_ne hne with h | h
    exacts [⟨a, b, hab, h⟩, ⟨b, a, hab.symm, h⟩]
  obtain _ | k := k
  · exact absurd hne (by omega)
  obtain ⟨i, rfl⟩ : ∃ i : Fin (k + 1), i.castSucc = a :=
    ⟨a.castPred (Fin.ne_last_of_lt hne), Fin.castSucc_castPred _ _⟩
  have h1 : i.succ ≤ b := Fin.castSucc_lt_iff_succ_le.mp hne
  have h2 : L.lv σ i.castSucc = L.lv σ i.succ :=
    le_antisymm (L.lv_mono σ (Fin.castSucc_le_succ i)) ((L.lv_mono σ h1).trans_eq hab.symm)
  have h3 := L.const σ _ _ h2 (Fin.castSucc_le_succ i)
  have h4 : collapse i.castSucc i.succ (Fin.castSucc_le_succ i) =
      SimplexCategory.σ i ≫ SimplexCategory.δ i.succ := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    change collapse i.castSucc i.succ (Fin.castSucc_le_succ i) j = i.succ.succAbove (i.predAbove j)
    rw [collapse_apply]
    split_ifs with hj
    · rcases hj.1.eq_or_lt with rfl | hj'
      · rw [Fin.predAbove_castSucc_self, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ)]
      · obtain rfl : j = i.succ := le_antisymm hj.2 (Fin.castSucc_lt_iff_succ_le.mp hj')
        rw [Fin.predAbove_succ_self, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ)]
    · rcases lt_or_ge j i.castSucc with h | h
      · rw [Fin.predAbove_of_le_castSucc _ _ h.le, Fin.succAbove_of_castSucc_lt _ _ (by
          rw [Fin.castSucc_castPred]; exact h.trans (Fin.castSucc_lt_succ)), Fin.castSucc_castPred]
      · have h5 : i.succ < j := lt_of_not_ge fun h' => hj ⟨h, h'⟩
        have h6 : i.castSucc < j := (Fin.castSucc_lt_succ).trans h5
        rw [Fin.predAbove_of_castSucc_lt _ _ h6, Fin.succAbove_of_lt_succ _ _ (by
          rw [Fin.succ_pred]; exact h5), Fin.succ_pred]
  rw [h4, op_comp, Functor.map_comp_apply] at h3
  exact hσ (h3 ▸ B.σ_mem_degenerate i _)

/-- Every simplex is a degeneracy of a simplex with distinct levels. -/
private lemma exists_strict {k : ℕ} (τ : B _⦋k⦌) : ∃ (n : ℕ) (φ : ⦋k⦌ ⟶ ⦋n⦌) (_ : Epi φ)
    (σ : B _⦋n⦌),
    StrictMono (L.lv σ) ∧ τ = B.map φ.op σ := by
  obtain ⟨n, φ, hφ, σ, h⟩ := B.exists_nonDegenerate τ
  exact ⟨n, φ, hφ, σ.1, L.strictMono_of_nonDegenerate σ.2, h⟩

/-- Let `τ` be a simplex of a levelled simplicial set. Two simplicial operators which send every
vertex to vertices of `τ` of the same level have the same value on `τ`. -/
lemma map_eq_of_lv {k l : ℕ} (τ : B _⦋k⦌) (θ θ' : ⦋l⦌ ⟶ ⦋k⦌)
    (h : ∀ j, L.lv τ (θ j) = L.lv τ (θ' j)) : B.map θ.op τ = B.map θ'.op τ := by
  obtain ⟨n, φ, -, σ, hσ, rfl⟩ := L.exists_strict τ
  have e : θ ≫ φ = θ' ≫ φ := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    have := h j
    rw [L.lv_map, L.lv_map] at this
    exact hσ.injective this
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, e]

/-- For a point of a standard simplex whose vertices have levels, the bounded function sending a
level to the total weight of the vertices of this level. -/
def vec {k : ℕ} (l : Fin (k + 1) → ℕ) (b : StdSimplex ℝ (Fin (k + 1))) :
    BoundedContinuousFunction ℕ ℝ :=
  ∑ i, b.weights i • BoundedContinuousFunction.indicator {l i} (isClopen_discrete _)

/-- The value of `vec l b` at `n` is the sum of the weights of the vertices of level `n`. -/
lemma vec_apply {k : ℕ} (l : Fin (k + 1) → ℕ) (b : StdSimplex ℝ (Fin (k + 1))) (n : ℕ) :
    vec l b n = ∑ i, if l i = n then b.weights i else 0 := by
  rw [vec, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : l i = n
  · simp [h]
  · simp [h, Ne.symm h]

/-- The function `vec l b` depends continuously on the point `b`. -/
lemma continuous_vec {k : ℕ} (l : Fin (k + 1) → ℕ) : Continuous (vec l) :=
  continuous_finsetSum _ fun i _ =>
    (StdSimplex.continuous_weights_apply (R := ℝ) i).smul continuous_const

/-- Let `φ` be a map between the vertex sets of two standard simplices, and let `l` be levels on its
target. The function `vec` of a point, for the levels `l ∘ φ`, is that of its image under `φ`, for
the levels `l`. -/
lemma vec_map {k m : ℕ} (φ : Fin (m + 1) → Fin (k + 1)) (l : Fin (k + 1) → ℕ)
    (b : StdSimplex ℝ (Fin (m + 1))) : vec (l ∘ φ) b = vec l (b.map φ) := by
  classical
  unfold vec
  simp only [StdSimplex.weights_map_apply, Finset.sum_filter, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp

private lemma vec_lv_map {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (σ : B _⦋k⦌) (b : StdSimplex ℝ (Fin (l + 1))) :
    vec (L.lv (B.map θ.op σ)) b = vec (L.lv σ) (b.map θ) := by
  rw [← vec_map]
  congr 1
  funext j
  exact L.lv_map θ σ j

private lemma exists_coord :
    ∃ g : toTop.obj B ⟶ TopCat.of (ULift.{u} (BoundedContinuousFunction ℕ ℝ)),
      ∀ {d : SimplexCategory} (σ : B.obj (op d)) (b),
        g (point σ b) = ⟨vec (L.lv (k := d.len) σ) b⟩ :=
  exists_desc (Z := TopCat.of (ULift.{u} (BoundedContinuousFunction ℕ ℝ)))
    (fun {d} σ => ⟨fun b => ⟨vec (L.lv (k := d.len) σ) b⟩,
      continuous_uliftUp.comp (continuous_vec _)⟩)
    fun {d e} θ σ b => congrArg ULift.up (L.vec_lv_map (k := d.len) (l := e.len) θ σ b)

/-- The level coordinates of a point of the realization of a levelled simplicial set: the bounded
function sending a level to the total weight of the vertices of this level. -/
@[no_expose] def coord : C(toTop.obj B, BoundedContinuousFunction ℕ ℝ) :=
  ⟨fun z => (L.exists_coord.choose z).down,
    continuous_uliftDown.comp L.exists_coord.choose.hom.continuous⟩

/-- The level coordinates of a point of a simplex `σ` are the total weights of the vertices of each
level. -/
lemma coord_point {k : ℕ} (σ : B _⦋k⦌) (b : StdSimplex ℝ (Fin (k + 1))) :
    L.coord (point σ b) = vec (L.lv σ) b :=
  congrArg ULift.down (L.exists_coord.choose_spec σ b)

section Vec

variable {k : ℕ} (l : Fin (k + 1) → ℕ) (b : StdSimplex ℝ (Fin (k + 1)))

private lemma vec_nonneg (n : ℕ) : 0 ≤ vec l b n := by
  rw [vec_apply]
  exact Finset.sum_nonneg fun i _ => by split_ifs; exacts [b.weights_nonneg i, le_rfl]

/-- If the vertices of level `n` have positive total weight, then one of them has positive weight.
-/
lemma exists_of_vec_pos {n : ℕ} (h : 0 < vec l b n) : ∃ i, l i = n ∧ 0 < b.weights i := by
  by_contra! h'
  rw [vec_apply] at h
  refine h.ne' (Finset.sum_eq_zero fun i _ => ?_)
  split_ifs with hi
  · exact le_antisymm (h' i hi) (b.weights_nonneg i)
  · rfl

/-- The weight of a vertex is at most the total weight of the vertices of its level. -/
lemma weights_le_vec (i : Fin (k + 1)) : b.weights i ≤ vec l b (l i) := by
  rw [vec_apply]
  refine (le_of_eq ?_).trans (Finset.single_le_sum (f := fun j => if l j = l i then
    b.weights j else 0) (fun j _ => ?_) (Finset.mem_univ i))
  · simp
  · change 0 ≤ if l j = l i then b.weights j else 0
    split_ifs; exacts [b.weights_nonneg j, le_rfl]

private lemma vec_of_injective (hl : Function.Injective l) (i : Fin (k + 1)) :
    vec l b (l i) = b.weights i := by
  rw [vec_apply]
  simp [hl.eq_iff]

/-- The norm of the function `vec l b` is positive. -/
lemma vec_norm_pos : 0 < ‖vec l b‖ := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < b.weights i := by
    by_contra! h
    have := b.total_of_fintype
    rw [Finset.sum_eq_zero fun i _ => le_antisymm (h i) (b.weights_nonneg i)] at this
    exact zero_ne_one this
  exact hi.trans_le ((weights_le_vec l b i).trans
    ((le_abs_self _).trans ((vec l b).norm_coe_le_norm (l i))))

/-- Some vertex has positive weight and a level whose total weight exceeds half of the norm of
`vec l b`. -/
lemma exists_vec_gt : ∃ i, 0 < b.weights i ∧ ‖vec l b‖ / 2 < vec l b (l i) := by
  have hpos := vec_norm_pos l b
  obtain ⟨n, hn⟩ : ∃ n, ‖vec l b‖ / 2 < vec l b n := by
    by_contra! h
    have : ‖vec l b‖ ≤ ‖vec l b‖ / 2 :=
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (vec_nonneg l b n)]; exact h n
    linarith
  obtain ⟨i, rfl, hi⟩ := exists_of_vec_pos l b ((by positivity : 0 < ‖vec l b‖ / 2).trans hn)
  exact ⟨i, hi, hn⟩

end Vec

/-- Let `σ` be a simplex whose vertices have distinct levels. The level coordinate of a point of `σ`
at the level of a vertex is the barycentric coordinate at this vertex. -/
lemma coord_point_lv {k : ℕ} {σ : B _⦋k⦌} (hσ : StrictMono (L.lv σ))
    (b : StdSimplex ℝ (Fin (k + 1))) (i : Fin (k + 1)) :
    L.coord (point σ b) (L.lv σ i) = b.weights i := by
  rw [coord_point, vec_of_injective _ _ hσ.injective]

/-- The points of a simplex whose vertices have distinct levels are determined by their images in
the realization. -/
lemma point_injective {k : ℕ} {σ : B _⦋k⦌} (hσ : StrictMono (L.lv σ)) :
    Function.Injective (point σ) := fun b b' h => StdSimplex.ext (Finsupp.ext fun i => by
  rw [← L.coord_point_lv hσ, ← L.coord_point_lv hσ, h])

/-- Every point of the realization of a levelled simplicial set has positive barycentric coordinates
in some simplex whose vertices have distinct levels. -/
lemma exists_strict_point (z : toTop.obj B) :
    ∃ (k : ℕ) (σ : B _⦋k⦌) (a : StdSimplex ℝ (Fin (k + 1))),
      StrictMono (L.lv σ) ∧ (∀ i, 0 < a.weights i) ∧ point σ a = z := by
  classical
  obtain ⟨k, τ, b, hb, rfl⟩ := exists_pos_point z
  obtain ⟨n, φ, hφ, σ, hσ, rfl⟩ := L.exists_strict τ
  exact ⟨n, σ, b.map φ, hσ,
    StdSimplex.map_surjective_pos (SimplexCategory.epi_iff_surjective.mp hφ) hb,
    (point_map _ _ _).symm⟩

/-- Let `σ` be a simplex whose vertices have distinct levels. Some open subset of the realization
contains a point of a simplex `τ` exactly if some simplicial operator sends `τ` to `σ` and the level
coordinates of the point at the levels of the vertices of `σ` are positive. -/
lemma exists_star {n : ℕ} (σ : B _⦋n⦌) (hσ : StrictMono (L.lv σ)) :
    ∃ U : Set (toTop.obj B), IsOpen U ∧ ∀ (k : ℕ) (τ : B _⦋k⦌) (b : StdSimplex ℝ (Fin (k + 1))),
      point τ b ∈ U ↔ (∃ θ : ⦋n⦌ ⟶ ⦋k⦌, B.map θ.op τ = σ) ∧
        ∀ j, 0 < vec (L.lv τ) b (L.lv σ j) := by
  let P {d : SimplexCategory} (τ : B.obj (op d)) (b : StdSimplex ℝ (Fin (d.len + 1))) : Prop :=
    (∃ θ : ⦋n⦌ ⟶ d, B.map θ.op τ = σ) ∧ ∀ j, 0 < vec (L.lv (k := d.len) τ) b (L.lv σ j)
  have hP {d : SimplexCategory} (τ : B.obj (op d)) : IsOpen {b | P τ b} := by
    refine isOpen_const.and ?_
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
      ((continuous_eval_const (L.lv σ j)).comp (continuous_vec (L.lv τ)))
  have hP' {d e : SimplexCategory} (φ : e ⟶ d) (τ : B.obj (op d))
      (b : StdSimplex ℝ (Fin (e.len + 1))) : P (B.map φ.op τ) b ↔ P τ (b.map φ) := by
    have hv := L.vec_lv_map (k := d.len) (l := e.len) φ τ b
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨θ, h⟩, hpos⟩
      refine ⟨⟨θ ≫ φ, by rw [op_comp, Functor.map_comp_apply]; exact h⟩, fun j => ?_⟩
      rw [← hv]; exact hpos j
    · rintro ⟨⟨θ', h⟩, hpos⟩
      have hpos' : ∀ j, 0 < vec (L.lv (k := e.len) (B.map φ.op τ)) b (L.lv σ j) := fun j => by
        rw [hv]; exact hpos j
      choose i hi _ using fun j => exists_of_vec_pos _ _ (hpos' j)
      have hmono : Monotone i := fun j j' hjj' => by
        by_contra! hlt
        have h1 := L.lv_mono (B.map φ.op τ) hlt.le
        rw [hi, hi] at h1
        have h2 := hσ.le_iff_le.mp h1
        obtain rfl := le_antisymm hjj' h2
        exact lt_irrefl _ hlt
      let θ : ⦋n⦌ ⟶ e := SimplexCategory.mkHom ⟨i, hmono⟩
      refine ⟨⟨θ, ?_⟩, hpos'⟩
      rw [← h, ← Functor.map_comp_apply, ← op_comp]
      refine L.map_eq_of_lv τ _ _ fun j => ?_
      have h1 : L.lv τ (φ (i j)) = L.lv σ j := by rw [← L.lv_map]; exact hi j
      have h2 : L.lv τ (θ' j) = L.lv σ j := by rw [← L.lv_map, h]
      exact h1.trans h2.symm
  obtain ⟨g, hg⟩ := exists_desc (X := B) (Z := TopCat.of (ULift.{u} Prop))
    (fun τ => ⟨fun b => ⟨P τ b⟩, continuous_uliftUp.comp (continuous_Prop.mpr (hP τ))⟩)
    fun φ τ b => congrArg ULift.up (propext (hP' φ τ b))
  exact ⟨{z | (g z).down}, continuous_Prop.mp (continuous_uliftDown.comp g.hom.continuous),
    fun k τ b => iff_of_eq (congrArg ULift.down (hg τ b))⟩

/-- The open star of a simplex `σ` whose vertices have distinct levels: the open subset of the
points whose level coordinates at the levels of the vertices of `σ` are positive and which lie in
simplices having `σ` as a face. -/
def star {n : ℕ} (σ : B _⦋n⦌) (hσ : StrictMono (L.lv σ)) : Set (toTop.obj B) :=
  (L.exists_star σ hσ).choose

/-- The open star of a simplex whose vertices have distinct levels is open. -/
lemma isOpen_star {n : ℕ} (σ : B _⦋n⦌) (hσ : StrictMono (L.lv σ)) : IsOpen (L.star σ hσ) :=
  (L.exists_star σ hσ).choose_spec.1

/-- Let `σ` be a simplex whose vertices have distinct levels. A point of a simplex `τ` lies in the
open star of `σ` if and only if some simplicial operator sends `τ` to `σ` and the level coordinates
of the point at the levels of the vertices of `σ` are positive. -/
lemma point_mem_star {n k : ℕ} {σ : B _⦋n⦌} (hσ : StrictMono (L.lv σ)) {τ : B _⦋k⦌}
    {b : StdSimplex ℝ (Fin (k + 1))} : point τ b ∈ L.star σ hσ ↔
      (∃ θ : ⦋n⦌ ⟶ ⦋k⦌, B.map θ.op τ = σ) ∧ ∀ j, 0 < vec (L.lv τ) b (L.lv σ j) :=
  (L.exists_star σ hσ).choose_spec.2 k τ b

/-- A point with positive barycentric coordinates in a simplex whose vertices have distinct levels
lies in the open star of this simplex. -/
lemma mem_star_self {n : ℕ} {σ : B _⦋n⦌} (hσ : StrictMono (L.lv σ))
    {a : StdSimplex ℝ (Fin (n + 1))} (ha : ∀ i, 0 < a.weights i) : point σ a ∈ L.star σ hσ := by
  refine (L.point_mem_star hσ).mpr ⟨⟨𝟙 _, by rw [op_id, Functor.map_id_apply]⟩, fun j => ?_⟩
  rw [vec_of_injective _ _ hσ.injective]; exact ha j

/-- Let `σ` be a simplex whose vertices have distinct levels. If a point with positive barycentric
coordinates in `σ` also lies in a simplex `τ`, then some simplicial operator sends `τ` to `σ`. -/
lemma exists_face {n k : ℕ} {σ : B _⦋n⦌} (hσ : StrictMono (L.lv σ))
    {a : StdSimplex ℝ (Fin (n + 1))} (ha : ∀ i, 0 < a.weights i) {τ : B _⦋k⦌}
    {b : StdSimplex ℝ (Fin (k + 1))} (h : point σ a = point τ b) :
    ∃ θ : ⦋n⦌ ⟶ ⦋k⦌, B.map θ.op τ = σ :=
  ((L.point_mem_star hσ).mp (h ▸ L.mem_star_self hσ ha)).1

/-- A simplex with distinct levels is embedded. -/
private lemma mono_simplex {n : ℕ} {σ : B _⦋n⦌} (hσ : StrictMono (L.lv σ)) : Mono
    (yonedaEquiv.symm σ) := by
  have : ∀ m, Mono ((yonedaEquiv.symm σ).app m) := by
    rintro ⟨⟨k⟩⟩
    rw [mono_iff_injective]
    intro α α' h
    rw [yonedaEquiv_symm_app, yonedaEquiv_symm_app] at h
    refine stdSimplex.ext _ _ fun j => hσ.injective ?_
    have := congrArg (fun z => L.lv z j) h
    simp only [L.lv_map] at this
    exact this
  exact NatTrans.mono_of_mono_app _

variable {F : SSet.{u}} (q : F ⟶ B)

/-- Let `F ⟶ B` be a map to a levelled simplicial set and `σ` a simplex of `B` whose vertices have
distinct levels. The realization of the part of `F` over `σ` is embedded in the realization of
`F`. -/
lemma isEmbedding_fst {n : ℕ} {σ : B _⦋n⦌} (hσ : StrictMono (L.lv σ)) :
    Topology.IsEmbedding (toTop.map (pullback.fst q (yonedaEquiv.symm σ))) := by
  have := L.mono_simplex hσ
  exact (ContinuousMap.IsHurewiczCofibration.iff_range.mp
    (isHurewiczCofibration_of_mono (pullback.fst q (yonedaEquiv.symm σ)))).1

omit L in
/-- The image in the realization of `B` of a point of the part of `F` over a simplex `σ` is the
point of `σ` whose barycentric coordinates are given by the projection of this part to the standard
simplex. -/
lemma map_fst_eq {n : ℕ} (σ : B _⦋n⦌) (x : toTop.obj (pullback q (yonedaEquiv.symm σ))) :
    toTop.map q (toTop.map (pullback.fst q (yonedaEquiv.symm σ)) x) =
      point σ (⦋n⦌.toTopHomeo (toTop.map (pullback.snd q (yonedaEquiv.symm σ)) x)) := by
  rw [← toTop.map_comp_apply, pullback.condition, toTop.map_comp_apply, point_eq_map,
    Homeomorph.symm_apply_apply]

include L in
/-- Let `F ⟶ B` be a map to a levelled simplicial set. A point of the realization of `F` over a
point of a simplex `σ` of `B` comes from the realization of the part of `F` over `σ`. -/
lemma exists_fst_eq {n : ℕ} {σ : B _⦋n⦌} {x : toTop.obj F} {b : StdSimplex ℝ (Fin (n + 1))}
    (h : toTop.map q x = point σ b) :
    ∃ x', toTop.map (pullback.fst q (yonedaEquiv.symm σ)) x' = x := by
  classical
  obtain ⟨k, ξ, c, hc, rfl⟩ := exists_pos_point x
  rw [map_point] at h
  obtain ⟨m, φ, hφ, ρ, hρ, e⟩ := L.exists_strict (q.app _ ξ)
  have hpos := StdSimplex.map_surjective_pos (SimplexCategory.epi_iff_surjective.mp hφ) hc
  rw [e, point_map] at h
  obtain ⟨θ, hθ⟩ := L.exists_face hρ hpos h
  have e' : q.app _ ξ = (yonedaEquiv.symm σ).app _ (stdSimplex.objEquiv.symm (φ ≫ θ)) := by
    rw [yonedaEquiv_symm_app, Equiv.apply_symm_apply, op_comp, Functor.map_comp_apply, hθ, e]
  exact ⟨point (pt q _ ξ _ e') c, by rw [map_point, fst_pt]⟩

end Levelling

end SSet
