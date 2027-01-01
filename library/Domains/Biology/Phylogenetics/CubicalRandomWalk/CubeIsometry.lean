/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CubicalRandomWalk.Model

/-!
# Isometries of the unit cube

Every isometry of the Euclidean unit cube onto itself permutes the coordinates and reflects some of
them (`exists_perm_reflection`). It maps side faces onto side faces (`image_sideFace_of_perm`), and
every side face is the image of one (`exists_image_sideFace_eq`). A point of the cube is determined
by its distances to the points of one side face (`eq_of_forall_dist_sideFace_eq`).
-/

@[expose] public section

namespace WantedExt.Biology.CubicalRandomWalkWanted

variable {n : ℕ}

/-- The point of the cube with the given coordinates. -/
private def cubeOf (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : Cube n :=
  ⟨WithLp.toLp 2 x, hx⟩

private lemma dist_sq_eq (u v : Cube n) : dist u v ^ 2 = ∑ i, (u.1 i - v.1 i) ^ 2 := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by
    positivity)]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.dist_eq, sq_abs]

/-- For two points of the cube that agree outside the coordinate `i`, the difference of the squared
distances to a third point is that of the squared differences in the coordinate `i`. -/
private lemma dist_sq_sub_dist_sq (u p p' : Cube n) (i : Fin n) (h : ∀ j ≠ i, p.1 j = p'.1 j) :
    dist u p ^ 2 - dist u p' ^ 2 = (u.1 i - p.1 i) ^ 2 - (u.1 i - p'.1 i) ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_single i (fun j _ hj => by rw [h j hj]; ring) (by simp)

/-- Side faces of the unit cube given by different pairs of a coordinate and an end value are
different. -/
theorem sideFace_injective (n : ℕ) : Function.Injective (sideFace n) := by
  rintro ⟨k, b⟩ ⟨k', b'⟩ h
  let x : Fin n → ℝ := fun i => if i = k then (if b then 1 else 0) else 1 / 2
  have hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    simp only [x]; split_ifs <;> constructor <;> norm_num
  have hmem : cubeOf x hx ∈ sideFace n (k, b) := by
    change x k = _; simp [x]
  rw [h] at hmem
  change x k' = if b' then 1 else 0 at hmem
  by_cases hk : k' = k
  · subst hk
    have : b = b' := by
      simp only [x, ite_true] at hmem
      cases b <;> cases b' <;> simp_all
    rw [this]
  · simp only [x, hk, ite_false] at hmem
    cases b' <;> norm_num at hmem

/-- Two points of the unit cube that have the same distance to every point of one side face are
equal. -/
theorem eq_of_forall_dist_sideFace_eq (s : Fin n × Bool) {x y : Cube n}
    (h : ∀ p ∈ sideFace n s, dist x p = dist y p) : x = y := by
  obtain ⟨k, b⟩ := s
  set e : ℝ := if b then 1 else 0 with he
  have he01 : e ∈ Set.Icc (0 : ℝ) 1 := by
    rw [he]; split_ifs <;> constructor <;> norm_num
  let p0 : Cube n := cubeOf (fun i => if i = k then e else 0) fun i => by
    split_ifs
    · exact he01
    · constructor <;> norm_num
  have hp0 : p0 ∈ sideFace n (k, b) := by
    change (if k = k then e else 0) = _; simp [he]
  have hi : ∀ i ≠ k, x.1 i = y.1 i := fun i hik => by
    let p1 : Cube n := cubeOf (fun j => if j = k then e else if j = i then 1 else 0) fun j => by
      split_ifs
      · exact he01
      · constructor <;> norm_num
      · constructor <;> norm_num
    have hp1 : p1 ∈ sideFace n (k, b) := by
      change (if k = k then e else _) = _; simp [he]
    have hne : ∀ j ≠ i, p0.1 j = p1.1 j := fun j hj => by
      change (if j = k then e else 0) = (if j = k then e else if j = i then 1 else 0)
      simp [hj]
    have h1 := dist_sq_sub_dist_sq x p0 p1 i hne
    have h2 := dist_sq_sub_dist_sq y p0 p1 i hne
    rw [h p0 hp0, h p1 hp1, h2] at h1
    have e0 : p0.1 i = 0 := by change (if i = k then e else 0) = 0; simp [hik]
    have e1 : p1.1 i = 1 := by
      change (if i = k then e else if i = i then 1 else 0) = 1; simp [hik]
    rw [e0, e1] at h1
    nlinarith
  have hk : x.1 k = y.1 k := by
    have h1 := congrArg (· ^ 2) (h p0 hp0)
    simp only [dist_sq_eq] at h1
    have h3 : ∑ i ∈ Finset.univ.erase k, (x.1 i - p0.1 i) ^ 2 =
        ∑ i ∈ Finset.univ.erase k, (y.1 i - p0.1 i) ^ 2 :=
      Finset.sum_congr rfl fun i hi' => by rw [hi i (Finset.ne_of_mem_erase hi')]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), h3,
      ← Finset.add_sum_erase _ (fun i => (y.1 i - p0.1 i) ^ 2) (Finset.mem_univ k)] at h1
    have h2 : (x.1 k - p0.1 k) ^ 2 = (y.1 k - p0.1 k) ^ 2 := add_right_cancel h1
    have e0 : p0.1 k = e := by change (if k = k then e else 0) = e; simp
    rw [e0] at h2
    have hxk := x.2 k
    have hyk := y.2 k
    rw [he] at h2
    cases b
    · simp only [Bool.false_eq_true, ite_false, sub_zero] at h2
      nlinarith [hxk.1, hyk.1, sq_nonneg (x.1 k - y.1 k), sq_nonneg (x.1 k + y.1 k)]
    · simp only [ite_true] at h2
      nlinarith [hxk.2, hyk.2, sq_nonneg (x.1 k - y.1 k), sq_nonneg (x.1 k + y.1 k - 2)]
  ext i
  by_cases hik : i = k
  · rw [hik, hk]
  · exact hi i hik

private lemma isVertex_map (F : Cube n ≃ᵢ Cube n) (u : Cube n) (hu : ∀ i, u.1 i = 0 ∨ u.1 i = 1) :
    ∀ i, (F u).1 i = 0 ∨ (F u).1 i = 1 := by
  let v : Cube n := cubeOf (fun i => 1 - u.1 i) fun i => by
    have := u.2 i; constructor <;> linarith [this.1, this.2]
  have hsum : ∑ i, ((F u).1 i - (F v).1 i) ^ 2 = ∑ _i : Fin n, (1 : ℝ) := by
    rw [← dist_sq_eq, F.dist_eq, dist_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (u.1 i - (1 - u.1 i)) ^ 2 = 1
    rcases hu i with h | h <;> rw [h] <;> norm_num
  have hle : ∀ i ∈ Finset.univ, ((F u).1 i - (F v).1 i) ^ 2 ≤ 1 := fun i _ => by
    have h1 := (F u).2 i
    have h2 := (F v).2 i
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  intro i
  have hi := (Finset.sum_eq_sum_iff_of_le hle).1 hsum i (Finset.mem_univ i)
  have h1 := (F u).2 i
  have h2 := (F v).2 i
  have h3 : ((F u).1 i - (F v).1 i - 1) * ((F u).1 i - (F v).1 i + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · right; linarith [h1.2, h2.1]
  · left; linarith [h1.1, h2.2]

private lemma exists_coordinate (F : Cube n ≃ᵢ Cube n) (i : Fin n) :
    ∃ (k : Fin n) (b : Bool), ∀ u : Cube n, (F u).1 k = if b then 1 - u.1 i else u.1 i := by
  let O : Cube n := cubeOf (fun _ => 0) fun _ => by constructor <;> norm_num
  let e : Cube n := cubeOf (fun j => if j = i then 1 else 0) fun j => by
    split_ifs <;> constructor <;> norm_num
  have hO := isVertex_map F O fun _ => Or.inl rfl
  have he := isVertex_map F e fun j => by
    change (if j = i then (1 : ℝ) else 0) = 0 ∨ (if j = i then (1 : ℝ) else 0) = 1
    split_ifs <;> simp
  have hsum : ∑ j, ((F O).1 j - (F e).1 j) ^ 2 = 1 := by
    rw [← dist_sq_eq, F.dist_eq, dist_sq_eq, Finset.sum_eq_single i]
    · change ((0 : ℝ) - if i = i then 1 else 0) ^ 2 = 1; simp
    · intro j _ hj
      change ((0 : ℝ) - if j = i then 1 else 0) ^ 2 = 0; simp [hj]
    · simp
  obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, ((F O).1 k - (F e).1 k) ^ 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero hcon] at hsum
    norm_num at hsum
  have hk1 : ((F O).1 k - (F e).1 k) ^ 2 = 1 := by
    rcases hO k with h | h <;> rcases he k with h' | h' <;> rw [h, h'] at hk ⊢ <;> revert hk <;>
      norm_num
  have hrest : ∀ j ≠ k, (F O).1 j = (F e).1 j := fun j hj => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk1] at hsum
    have h0 : ∑ j ∈ Finset.univ.erase k, ((F O).1 j - (F e).1 j) ^ 2 = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h0 j
      (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  have key : ∀ u : Cube n, ((F u).1 k - (F O).1 k) ^ 2 - ((F u).1 k - (F e).1 k) ^ 2 =
      2 * u.1 i - 1 := fun u => by
    rw [← dist_sq_sub_dist_sq (F u) (F O) (F e) k hrest, F.dist_eq, F.dist_eq,
      dist_sq_sub_dist_sq u O e i]
    · change (u.1 i - 0) ^ 2 - (u.1 i - if i = i then 1 else 0) ^ 2 = _
      simp; ring
    · intro j hj
      change (0 : ℝ) = if j = i then 1 else 0; simp [hj]
  rcases hO k with h | h <;> rcases he k with h' | h' <;> rw [h, h'] at hk1 key
  · norm_num at hk1
  · exact ⟨k, false, fun u => by have := key u; simp only [Bool.false_eq_true, ite_false]; linarith⟩
  · exact ⟨k, true, fun u => by have := key u; simp only [ite_true]; linarith⟩
  · norm_num at hk1

/-- Every isometry `F` of the unit cube onto itself permutes the coordinates and reflects some of
them: there are a permutation `σ` and a map `β` to the Booleans such that, for every point `u` and
every `k`, the coordinate `σ k` of `F u` is `1 - u k` if `β k` is true and `u k` otherwise. -/
theorem exists_perm_reflection (F : Cube n ≃ᵢ Cube n) :
    ∃ (σ : Equiv.Perm (Fin n)) (β : Fin n → Bool), ∀ (u : Cube n) (k : Fin n),
      (F u).1 (σ k) = if β k then 1 - u.1 k else u.1 k := by
  choose τ β h using exists_coordinate F
  have hinj : Function.Injective τ := fun i j hij => by
    by_contra hne
    let O : Cube n := cubeOf (fun _ => 0) fun _ => by constructor <;> norm_num
    let e : Cube n := cubeOf (fun j => if j = i then 1 else 0) fun j => by
      split_ifs <;> constructor <;> norm_num
    have hOi : O.1 i = 0 := rfl
    have hOj : O.1 j = 0 := rfl
    have hei : e.1 i = 1 := by change (if i = i then (1 : ℝ) else 0) = 1; simp
    have hej : e.1 j = 0 := by change (if j = i then (1 : ℝ) else 0) = 0; simp [Ne.symm hne]
    have h1 := h i O
    have h2 := h j O
    have h3 := h i e
    have h4 := h j e
    rw [hij, h2, hOi, hOj] at h1
    rw [hij, h4, hei, hej] at h3
    cases hi : β i <;> cases hj : β j <;> rw [hi, hj] at h1 h3 <;> revert h1 h3 <;>
      norm_num
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj), β, fun u k => ?_⟩
  exact h k u

/-- Let the isometry `F` of the unit cube send `u` to the point whose coordinate `σ k` is `1 - u k`
if `β k` is true and `u k` otherwise. Then `F` maps the side face `(k, b)` onto the side face
`(σ k, b')`, where `b'` is the opposite end of `b` if `β k` is true and `b` otherwise. -/
theorem image_sideFace_of_perm {F : Cube n ≃ᵢ Cube n} {σ : Equiv.Perm (Fin n)}
    {β : Fin n → Bool}
    (h : ∀ (u : Cube n) (k : Fin n), (F u).1 (σ k) = if β k then 1 - u.1 k else u.1 k)
    (k : Fin n) (b : Bool) : F '' sideFace n (k, b) = sideFace n (σ k, xor (β k) b) := by
  refine Set.Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨u, hu, rfl⟩
    change u.1 k = if b then 1 else 0 at hu
    change (F u).1 (σ k) = if xor (β k) b then 1 else 0
    rw [h, hu]
    cases β k <;> cases b <;> norm_num
  · refine ⟨F.symm v, ?_, F.apply_symm_apply v⟩
    change v.1 (σ k) = if xor (β k) b then 1 else 0 at hv
    change (F.symm v).1 k = if b then 1 else 0
    have := h (F.symm v) k
    rw [F.apply_symm_apply, hv] at this
    revert this
    cases β k <;> cases b <;> norm_num <;> intro h <;> linarith

/-- For every isometry `F` of the unit cube onto itself, every side face is the image under `F` of a
side face. -/
theorem exists_image_sideFace_eq (F : Cube n ≃ᵢ Cube n) (s : Fin n × Bool) :
    ∃ s' : Fin n × Bool, F '' sideFace n s' = sideFace n s := by
  obtain ⟨σ, β, h⟩ := exists_perm_reflection F
  refine ⟨(σ.symm s.1, xor (β (σ.symm s.1)) s.2), ?_⟩
  rw [image_sideFace_of_perm h, Equiv.apply_symm_apply, ← Bool.xor_assoc, Bool.xor_self,
    Bool.false_xor]

/-- The open cell of the unit cube is an open subset of the cube. -/
theorem isOpen_cubeInterior (k : ℕ) : IsOpen (cubeInterior k) := by
  have : cubeInterior k = ⋂ i, {u : Cube k | 0 < u.1 i ∧ u.1 i < 1} := by
    ext u; simp [cubeInterior]
  rw [this]
  refine isOpen_iInter_of_finite fun i => ?_
  have hc : Continuous fun u : Cube k => u.1 i := by fun_prop
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- The open cell of the unit cube is dense in the cube. -/
theorem dense_cubeInterior (k : ℕ) : Dense (cubeInterior k) := by
  intro u
  let v : ℕ → Cube k := fun m => cubeOf
    (fun i => (1 - 1 / ((m : ℝ) + 1)) * u.1 i + 1 / ((m : ℝ) + 1) * (1 / 2)) fun i => by
      have h0 : 0 < 1 / ((m : ℝ) + 1) := by positivity
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
      have := u.2 i
      constructor <;> nlinarith [this.1, this.2]
  have hv : Filter.Tendsto v Filter.atTop (nhds u) := by
    rw [tendsto_subtype_rng]
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hT : Filter.Tendsto (fun (m : ℕ) (i : Fin k) =>
        (1 - 1 / ((m : ℝ) + 1)) * u.1 i + 1 / ((m : ℝ) + 1) * (1 / 2)) Filter.atTop
        (nhds fun i => u.1 i) := tendsto_pi_nhds.2 fun i => by
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul_const (u.1 i) |>.add
        (h1.mul_const (1 / 2))
      simpa using h2
    exact ((PiLp.continuous_toLp 2 fun _ : Fin k => ℝ).tendsto _).comp hT
  refine mem_closure_of_tendsto hv (Filter.Eventually.of_forall fun m i => ?_)
  change 0 < (1 - 1 / ((m : ℝ) + 1)) * u.1 i + 1 / ((m : ℝ) + 1) * (1 / 2) ∧ _ < 1
  have h0 : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have := u.2 i
  constructor
  · nlinarith [this.1, this.2]
  · change (1 - 1 / ((m : ℝ) + 1)) * u.1 i + 1 / ((m : ℝ) + 1) * (1 / 2) < 1
    nlinarith [this.1, this.2]

end WantedExt.Biology.CubicalRandomWalkWanted
