/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.CrystallographicShared
public import MathlibExt.Geometry.SpaceGroups.LatticeAction
import MathlibExt.Geometry.Euclidean.Crystallographic.Finiteness
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Basic

/-!
# Frames of crystallographic groups

`exists_frame`: after a linear change of coordinates of positive determinant, the translations of a
crystallographic group of `ℝ³` are those by integer vectors, and the linear parts of its elements
map each vector of one of the five lists of `frames` to a vector of this list or the opposite of
one.
-/

@[expose] public section

open MathlibExt.Geometry.CrystallographicShared AffineIsometryEquiv Module
open scoped RealInnerProductSpace

namespace MathlibExt.Geometry.SpaceGroups

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Unit vectors in full-scale lattices -/

/-- Let $u, v \in \mathbb{R}^3$ with $\lVert u \rVert = 1$, and let $a$ be a real number. Then
$\lVert v + (a - z) u \rVert^2 \le \lVert v \rVert^2 + \frac{1}{4}$ for some integer $z$. -/
private theorem exists_norm_add_smul_sq_le (u v : ℝ³) (hu : ‖u‖ = 1) (a : ℝ) :
    ∃ z : ℤ, ‖v + (a - z) • u‖ ^ 2 ≤ ‖v‖ ^ 2 + 1 / 4 := by
  let r := a + ⟪v, u⟫
  refine ⟨round r, ?_⟩
  have hr := sq_le_sq' (abs_le.mp (abs_sub_round r)).1 (abs_le.mp (abs_sub_round r)).2
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  unfold r at *
  linarith [sq_nonneg ⟪v, u⟫]

/-- Let $u_0, u_1, u_2$ be unit vectors of $\mathbb{R}^3$, $a_0, a_1, a_2$ real numbers and $s
\subseteq \{0, 1, 2\}$. Some integral combination $y$ of the $u_i$ satisfies $\lVert \sum_{i \in s}
a_i u_i - y \rVert^2 \le \frac{1}{4} \lvert s \rvert$. -/
private theorem exists_mem_span_norm_sub_sq_le (u : Fin 3 → ℝ³) (hu : ∀ i, ‖u i‖ = 1)
    (a : Fin 3 → ℝ) (s : Finset (Fin 3)) : ∃ y ∈ Submodule.span ℤ (Set.range u),
      ‖(∑ i ∈ s, a i • u i) - y‖ ^ 2 ≤ (s.card : ℝ) / 4 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y, hy, hb⟩ := ih
    obtain ⟨z, hz⟩ := exists_norm_add_smul_sq_le (u i) ((∑ j ∈ s, a j • u j) - y) (hu i) (a i)
    refine ⟨y + z • u i, Submodule.add_mem _ hy (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))), ?_⟩
    have h : (∑ j ∈ insert i s, a j • u j) - (y + z • u i) =
        (∑ j ∈ s, a j • u j) - y + (a i - z) • u i := by
      rw [Finset.sum_insert hi, ← Int.cast_smul_eq_zsmul ℝ, sub_smul]
      abel
    rw [h, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith

/-- Let $L$ be a $\mathbb{Z}$-submodule of $\mathbb{R}^3$ whose nonzero vectors have norm at least
$1$, and let $u_0, u_1, u_2$ be unit vectors in $L$. Every vector of $L$ that is a real combination
of the $u_i$ is an integral combination of them. -/
private theorem mem_span_int_of_mem_span {L : Submodule ℤ ℝ³} (hL : L.IsFullScale)
    {u : Fin 3 → ℝ³} (hu : ∀ i, u i ∈ L ∧ ‖u i‖ = 1) {x : ℝ³} (hx : x ∈ L)
    (hs : x ∈ Submodule.span ℝ (Set.range u)) : x ∈ Submodule.span ℤ (Set.range u) := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hs
  obtain ⟨y, hy, h⟩ := exists_mem_span_norm_sub_sq_le u (fun i ↦ (hu i).2) a Finset.univ
  rw [ha] at h
  norm_num at h
  have hle : Submodule.span ℤ (Set.range u) ≤ L :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (hu i).1)
  by_cases e : x - y = 0
  · rwa [sub_eq_zero.mp e]
  · have := hL _ (L.sub_mem hx (hle hy)) e
    nlinarith

/-- A set $S$ of integer vectors that contains the standard basis and the opposite of each of its
members but not the zero vector, and such that $\lvert \det(x, y, z) \rvert \le 1$ for all $x, y, z
\in S$. -/
private structure IsUnitSystem (S : Set IntVec) : Prop where
  basis_mem : ∀ v ∈ [((1, 0, 0) : IntVec), (0, 1, 0), (0, 0, 1)], v ∈ S
  zero_notMem : (0, 0, 0) ∉ S
  neg_mem : ∀ v ∈ S, (-v.1, -v.2.1, -v.2.2) ∈ S
  natAbs_detVec_le : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, (detVec x y z).natAbs ≤ 1

/-- Let $G$ be a crystallographic group of isometries of $\mathbb{R}^3$. There are a linear
automorphism $C$ of $\mathbb{R}^3$ and a set $S$ of integer vectors with `IsUnitSystem S` such that
the translation by $v$ lies in $G$ if and only if $C v \in \mathbb{Z}^3$, and such that $C A C^{-1}$
maps $S$ into itself for the linear part $A$ of each element of $G$. -/
private theorem exists_isUnitSystem {G : Subgroup (EuclideanIsom 3)}
    (hG : IsCrystallographicGroup G) : ∃ (C : ℝ³ ≃ₗ[ℝ] ℝ³) (S : Set IntVec), IsUnitSystem S ∧
      (∀ v, constVAdd ℝ ℝ³ v ∈ G ↔ C v ∈ intLattice) ∧
      ∀ g ∈ G, ∀ x ∈ S, ∃ y ∈ S, C (g.linearIsometryEquiv (C.symm (toVec x))) = toVec y := by
  have hc := (isCrystallographicGroup_iff G).mp hG
  have := hc.discreteTopology
  obtain ⟨T, comm, hnorm, u, hu⟩ := Submodule.exists_linearEquiv_normalized_of_discreteTopology
    (L := translationLattice G) (AffineIsometryEquiv.pointGroup G : Set (ℝ³ ≃ₗᵢ[ℝ] ℝ³))
    (fun _ ha _ hv ↦ apply_mem_translationLattice ha hv) hc.span_translationLattice
  let L := (translationLattice G).map (T.toLinearMap.restrictScalars ℤ)
  have hL : L.IsFullScale := by
    rintro _ ⟨v, hv, rfl⟩ hne
    exact hnorm v hv fun e ↦ hne (by rw [e, map_zero])
  let b : Basis (Fin 3) ℝ ℝ³ := u.reindex (finCongr (by simp))
  have hb (i : Fin 3) : b i ∈ L ∧ ‖b i‖ = 1 := by
    unfold b
    rw [Basis.reindex_apply]
    exact hu _
  let R : ℝ³ ≃ₗ[ℝ] ℝ³ := b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
  have hR (v : ℝ³) (i : Fin 3) : R v i = b.repr v i := rfl
  have hRL (v : ℝ³) : v ∈ L ↔ R v ∈ intLattice := by
    have hle : Submodule.span ℤ (Set.range b) ≤ L :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (hb i).1)
    have hiff : v ∈ L ↔ v ∈ Submodule.span ℤ (Set.range b) :=
      ⟨fun hv ↦ mem_span_int_of_mem_span hL hb hv (by rw [b.span_eq]; trivial), fun hv ↦ hle hv⟩
    rw [hiff, b.mem_span_iff_repr_mem ℤ]
    exact forall_congr' fun i ↦ exists_congr fun n ↦ by rw [hR]; exact eq_comm
  have hmem (x : IntVec) : R.symm (toVec x) ∈ L := by
    rw [hRL, LinearEquiv.apply_symm_apply]
    exact toVec_mem_intLattice x
  let S : Set IntVec := {x | ‖R.symm (toVec x)‖ = 1}
  refine ⟨T.trans R, S, ⟨?_, ?_, ?_, ?_⟩, fun v ↦ ?_, ?_⟩
  · have hbasis (i : Fin 3) (x : IntVec) (hx : ∀ j, toVec x j = if i = j then 1 else 0) :
        x ∈ S := by
      have : R (b i) = toVec x := by
        ext j
        rw [hR, Basis.repr_self, Finsupp.single_apply, hx]
      change ‖R.symm (toVec x)‖ = 1
      rw [← this, LinearEquiv.symm_apply_apply]
      exact (hb i).2
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨hbasis 0 _ ?_, hbasis 1 _ ?_, hbasis 2 _ ?_⟩ <;>
    · intro j
      fin_cases j <;> simp [toVec]
  · change ‖R.symm (toVec (0, 0, 0))‖ ≠ 1
    have : toVec (0, 0, 0) = 0 := by
      ext i
      fin_cases i <;> simp [toVec]
    simp [this]
  · intro v hv
    change ‖R.symm (toVec (-v.1, -v.2.1, -v.2.2))‖ = 1
    have : toVec (-v.1, -v.2.1, -v.2.2) = -toVec v := by
      ext i
      fin_cases i <;> simp [toVec]
    rwa [this, map_neg, norm_neg]
  · intro x hx y hy z hz
    let m : IntMat := (x, y, z)
    change (detMat m).natAbs ≤ 1
    by_cases h0 : detMat m = 0
    · simp [h0]
    let w : Fin 3 → ℝ³ := ![R.symm (toVec x), R.symm (toVec y), R.symm (toVec z)]
    have hw (i : Fin 3) : w i ∈ L ∧ ‖w i‖ = 1 := by
      fin_cases i
      · exact ⟨hmem x, hx⟩
      · exact ⟨hmem y, hy⟩
      · exact ⟨hmem z, hz⟩
    have hcomb (c : IntVec) : toVec (mulVec m c) =
        (c.1 : ℝ) • toVec x + (c.2.1 : ℝ) • toVec y + (c.2.2 : ℝ) • toVec z := by
      ext i
      fin_cases i <;> simp [toVec, mulVec, m, mul_comm]
    have hint (c : IntVec) : ∃ n, mulVec m n = c := by
      have h1 : R.symm (toVec c) ∈ Submodule.span ℝ (Set.range w) := by
        let a := mulVec (adjMat m) c
        have h2 : (detMat m : ℝ) • R.symm (toVec c) =
            (a.1 : ℝ) • w 0 + (a.2.1 : ℝ) • w 1 + (a.2.2 : ℝ) • w 2 := by
          change _ = (a.1 : ℝ) • R.symm (toVec x) + (a.2.1 : ℝ) • R.symm (toVec y) +
            (a.2.2 : ℝ) • R.symm (toVec z)
          rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
          have h3 := hcomb a
          rw [mulVec_adjMat] at h3
          have h4 : toVec (detMat m • c) = (detMat m : ℝ) • toVec c := by
            ext i
            fin_cases i <;> simp [toVec]
          rw [← h4, h3]
        have h0' : (detMat m : ℝ) ≠ 0 := by exact_mod_cast h0
        rw [← inv_smul_smul₀ h0' (R.symm (toVec c)), h2]
        have hs (i : Fin 3) : w i ∈ Submodule.span ℝ (Set.range w) :=
          Submodule.subset_span (Set.mem_range_self i)
        exact Submodule.smul_mem _ _ (add_mem (add_mem (Submodule.smul_mem _ _ (hs 0))
          (Submodule.smul_mem _ _ (hs 1))) (Submodule.smul_mem _ _ (hs 2)))
      obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
        (mem_span_int_of_mem_span hL hw (hmem c) h1)
      refine ⟨(n 0, n 1, n 2), toVec_injective ?_⟩
      rw [Fin.sum_univ_three] at hn
      apply R.symm.injective
      rw [hcomb, ← hn, map_add, map_add, map_smul, map_smul, map_smul]
      simp only [Int.cast_smul_eq_zsmul]
      rfl
    obtain ⟨n₁, h₁⟩ := hint (1, 0, 0)
    obtain ⟨n₂, h₂⟩ := hint (0, 1, 0)
    obtain ⟨n₃, h₃⟩ := hint (0, 0, 1)
    have h := detMat_mulMat m (n₁, n₂, n₃)
    rw [mulMat, h₁, h₂, h₃] at h
    have h : detMat m * detMat (n₁, n₂, n₃) = 1 := h.symm
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h | h <;> simp [h]
  · rw [← mem_translationLattice, LinearEquiv.trans_apply, ← hRL]
    exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, he⟩ ↦ T.injective he ▸ hw⟩
  · intro g hg x hx
    obtain ⟨v, hv, he⟩ := hmem x
    have he : T v = R.symm (toVec x) := he
    have hA := linearIsometryEquiv_mem_pointGroup hg
    have h1 : T (g.linearIsometryEquiv v) = g.linearIsometryEquiv (R.symm (toVec x)) := by
      rw [comm _ hA, he]
    have h2 : g.linearIsometryEquiv (R.symm (toVec x)) ∈ L :=
      ⟨_, apply_mem_translationLattice hA hv, h1⟩
    obtain ⟨y, hy⟩ := exists_toVec_eq ((hRL _).mp h2)
    refine ⟨y, ?_, ?_⟩
    · change ‖R.symm (toVec y)‖ = 1
      rw [hy, LinearEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map]
      exact hx
    · have h3 : (T.trans R).symm (toVec x) = v := by
        change T.symm (R.symm (toVec x)) = v
        rw [← he, T.symm_apply_apply]
      rw [h3, hy, ← h1]
      rfl

/-! ### The five frames -/

/-- The ten integer vectors with coordinates in $\{0, 1, -1\}$, at least two of them nonzero and the
first nonzero one equal to $1$. -/
private def extraVecs : List IntVec :=
  [(0, 1, -1), (0, 1, 1), (1, -1, 0), (1, 1, 0), (1, 0, -1), (1, 0, 1), (1, -1, -1), (1, -1, 1),
    (1, 1, -1), (1, 1, 1)]

/-- The standard basis. -/
private def basisVecs : List IntVec := [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

/-- The determinants $\det(x, y, z)$ are $0$, $1$ or $-1$ for all `y` and `z` in the list `s`. -/
private def isCompatible (x : IntVec) (s : List IntVec) : Bool :=
  s.all fun y ↦ s.all fun z ↦ (detVec x y z).natAbs ≤ 1

/-- The lists that arise from the standard basis by adding vectors `x` of a given list, from the
last to the first, each of them either being left out or, if `isCompatible x s` holds for the list
`s` obtained so far, standard basis included, being put in front. -/
private def systems : List IntVec → List (List IntVec)
  | [] => [basisVecs]
  | x :: xs => (systems xs).flatMap fun s ↦ if isCompatible x s then [s, x :: s] else [s]

/-- For each of the 51 lists of `systems extraVecs`, in the same order, the place of a list `r` in
`frames` and the code (for `balancedMat 3`) of an integer matrix of determinant $1$ that maps the
vectors of the list and their opposites onto those of `r` and their opposites. This is checked by
`systems_ok`. -/
private def systemTable : List (ℕ × ℕ) :=
  [(0, 6643), (1, 2223), (1, 1548), (1, 6643), (3, 6643), (3, 1548), (1, 6618), (3, 828), (3, 900),
    (1, 975), (3, 2223), (3, 4419), (3, 975), (4, 927), (3, 6618), (4, 5166), (1, 1947), (3, 4437),
    (3, 2259), (3, 13152), (4, 3681), (3, 1947), (4, 1602), (2, 6643), (3, 3681), (3, 1143),
    (4, 2259), (3, 15381), (4, 900), (4, 6643), (2, 2223), (3, 1602), (3, 1314), (4, 2223),
    (3, 15345), (4, 828), (4, 4618), (2, 4437), (3, 927), (3, 1881), (4, 4437), (3, 10998),
    (4, 1638), (4, 2674), (2, 1548), (3, 5166), (3, 2034), (4, 4419), (3, 10980), (4, 1548),
    (4, 13285)]

/-- The check that `m` has determinant $1$, that it maps the vectors of `s` and their opposites to
vectors of `r` and their opposites, and that its adjugate maps the vectors of `r` and their
opposites to vectors of `s` and their opposites. -/
private def systemOK (s : List IntVec) (r : List IntVec) (m : IntMat) : Bool :=
  detMat m == 1 && (signedVecs s).all (fun x ↦ (signedVecs r).contains (mulVec m x)) &&
    (signedVecs r).all fun x ↦ (signedVecs s).contains (mulVec (adjMat m) x)

/-- `systemTable` has one member for each list of `systems extraVecs`, and each of them passes the
check `systemOK` with the list of `frames` and the matrix that its member of `systemTable` gives. -/
private theorem systems_ok : (systems extraVecs).length = systemTable.length ∧
    ((systems extraVecs).zip systemTable).all (fun p ↦ decide (p.2.1 < 5) &&
      systemOK p.1 (frames[p.2.1]?.getD []) (balancedMat 3 p.2.2)) = true := by
  decide +kernel

/-- Every nonzero integer vector with coordinates in $\{0, 1, -1\}$ is one of the vectors of
`extraVecs` and of the standard basis or the opposite of one. -/
private theorem mem_of_natAbs_le : ([0, 1, -1] : List ℤ).all (fun x ↦ ([0, 1, -1] : List ℤ).all
    fun y ↦ ([0, 1, -1] : List ℤ).all fun z ↦ (x, y, z) == (0, 0, 0) ||
      (signedVecs (extraVecs ++ basisVecs)).contains (x, y, z)) = true := by
  decide +kernel

/-- The members of a set with `IsUnitSystem` are vectors of `extraVecs` or of the standard basis or
opposites of such vectors. -/
private theorem IsUnitSystem.mem_signedVecs {S : Set IntVec} (hS : IsUnitSystem S) {x : IntVec}
    (hx : x ∈ S) : x ∈ signedVecs (extraVecs ++ basisVecs) := by
  have hb := hS.basis_mem
  have h1 := hS.natAbs_detVec_le x hx _ (hb (0, 1, 0) (by simp)) _ (hb (0, 0, 1) (by simp))
  have h2 := hS.natAbs_detVec_le x hx _ (hb (1, 0, 0) (by simp)) _ (hb (0, 0, 1) (by simp))
  have h3 := hS.natAbs_detVec_le x hx _ (hb (1, 0, 0) (by simp)) _ (hb (0, 1, 0) (by simp))
  obtain ⟨a, b, c⟩ := x
  simp only [detVec] at h1 h2 h3
  have aux (n : ℤ) (hn : n.natAbs ≤ 1) : n ∈ ([0, 1, -1] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp mem_of_natAbs_le a
    (aux a (by omega))) b (aux b (by omega))) c (aux c (by omega))
  rw [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  exact h.resolve_left fun h ↦ hS.zero_notMem (h ▸ hx)

/-- Let `IsUnitSystem S`, and let `xs` be a list of integer vectors. Some list of `systems xs` has
as members exactly those vectors of `xs` and of the standard basis that lie in `S`. -/
private theorem IsUnitSystem.exists_system {S : Set IntVec} (hS : IsUnitSystem S)
    (xs : List IntVec) : ∃ s ∈ systems xs, ∀ x, x ∈ s ↔ x ∈ xs ++ basisVecs ∧ x ∈ S := by
  induction xs with
  | nil =>
    refine ⟨basisVecs, by simp [systems], fun x ↦ ?_⟩
    rw [List.nil_append, iff_self_and]
    exact hS.basis_mem x
  | cons x xs ih =>
    obtain ⟨s, hs, he⟩ := ih
    rw [systems]
    by_cases hx : x ∈ S
    · have hc : isCompatible x s = true := by
        simp only [isCompatible, List.all_eq_true, decide_eq_true_eq]
        exact fun y hy z hz ↦
          hS.natAbs_detVec_le x hx y ((he y).mp hy).2 z ((he z).mp hz).2
      refine ⟨x :: s, List.mem_flatMap.mpr ⟨s, hs, by simp [hc]⟩, fun z ↦ ?_⟩
      simp only [List.cons_append, List.mem_cons, he]
      by_cases e : z = x <;> simp [e, hx]
    · refine ⟨s, List.mem_flatMap.mpr ⟨s, hs, by split <;> simp⟩, fun z ↦ ?_⟩
      simp only [List.cons_append, List.mem_cons, he]
      by_cases e : z = x <;> simp [e, hx]

/-- Let `IsUnitSystem S`. For some list $r$ of `frames` and some integer matrix $m$ of determinant
$1$, $m$ maps $S$ to the vectors of $r$ and their opposites, and its adjugate maps these to $S$. -/
private theorem IsUnitSystem.exists_frame {S : Set IntVec} (hS : IsUnitSystem S) :
    ∃ r ∈ frames, ∃ m, detMat m = 1 ∧ (∀ x ∈ S, mulVec m x ∈ signedVecs r) ∧
      ∀ x ∈ signedVecs r, mulVec (adjMat m) x ∈ S := by
  obtain ⟨s, hs, he⟩ := hS.exists_system extraVecs
  have hS' (x : IntVec) : x ∈ S ↔ x ∈ signedVecs s := by
    constructor
    · intro hx
      rcases List.mem_append.mp (hS.mem_signedVecs hx) with h | h
      · exact List.mem_append_left _ ((he x).mpr ⟨h, hx⟩)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        have := hS.neg_mem _ hx
        simp only [neg_neg] at this
        exact List.mem_append_right _ (List.mem_map.mpr ⟨y, (he y).mpr ⟨hy, this⟩, rfl⟩)
    · intro hx
      rcases List.mem_append.mp hx with h | h
      · exact ((he x).mp h).2
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        exact hS.neg_mem _ ((he y).mp hy).2
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
  have hlt := systems_ok.1 ▸ (List.getElem?_eq_some_iff.mp hi).1
  have h := List.all_eq_true.mp systems_ok.2 (s, systemTable[i]) (List.mem_iff_getElem?.mpr
    ⟨i, List.getElem?_zip_eq_some.mpr ⟨hi, List.getElem?_eq_getElem hlt⟩⟩)
  dsimp only at h
  generalize systemTable[i].1 = l, balancedMat 3 systemTable[i].2 = m at h
  simp only [systemOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hl, ⟨hm, h1⟩, h2⟩ := h
  have hr : frames[l]? = some (frames[l]'hl) := List.getElem?_eq_getElem hl
  rw [hr, Option.getD_some] at h1 h2
  refine ⟨_, List.getElem_mem hl, m, hm, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact List.contains_iff_mem.mp (List.all_eq_true.mp h1 x ((hS' x).mp hx))
  · exact (hS' _).mpr (List.contains_iff_mem.mp (List.all_eq_true.mp h2 x hx))

/-- **Every crystallographic group preserves a frame.** Let $G$ be a crystallographic group of
isometries of $\mathbb{R}^3$: it is discrete and contains translations by three linearly independent
vectors. Then there are a list $r$ of `frames` and a linear automorphism $C$ of $\mathbb{R}^3$ of
positive determinant such that the translation by $v$ lies in $G$ if and only if $C v \in
\mathbb{Z}^3$, and such that for the linear part $A$ of each element of $G$, the map $C A C^{-1}$
sends each vector of $r$ and each opposite of one to a vector of $r$ or the opposite of one. -/
theorem exists_frame {G : Subgroup (EuclideanIsom 3)} (hG : IsCrystallographicGroup G) :
    ∃ r ∈ frames, ∃ C : ℝ³ ≃ₗ[ℝ] ℝ³, 0 < LinearMap.det (C : ℝ³ →ₗ[ℝ] ℝ³) ∧
      (∀ v, constVAdd ℝ ℝ³ v ∈ G ↔ C v ∈ intLattice) ∧ ∀ g ∈ G, ∀ x ∈ signedVecs r,
        ∃ y ∈ signedVecs r, C (g.linearIsometryEquiv (C.symm (toVec x))) = toVec y := by
  obtain ⟨C, S, hS, hC, hgS⟩ := exists_isUnitSystem hG
  obtain ⟨r, hr, m, hm, h1, h2⟩ := hS.exists_frame
  let M : ℝ³ ≃ₗ[ℝ] ℝ³ := toLinEquiv m (Or.inl hm)
  have hM (v : ℝ³) : M v = toLin m v := rfl
  have hMs (v : ℝ³) : M.symm v = toLin (adjMat m) v := by
    rw [LinearEquiv.symm_apply_eq, hM, ← toLin_mulMat, mulMat_adjMat hm, toLin_oneMat]
  have key : (∀ v, constVAdd ℝ ℝ³ v ∈ G ↔ (C.trans M) v ∈ intLattice) ∧ ∀ g ∈ G,
      ∀ x ∈ signedVecs r, ∃ y ∈ signedVecs r,
        (C.trans M) (g.linearIsometryEquiv ((C.trans M).symm (toVec x))) = toVec y := by
    refine ⟨fun v ↦ ?_, fun g hg x hx ↦ ?_⟩
    · rw [hC, LinearEquiv.trans_apply, hM]
      refine ⟨toLin_mem_intLattice m, fun h ↦ ?_⟩
      have := toLin_mem_intLattice (adjMat m) h
      rwa [← toLin_mulMat, adjMat_mulMat hm, toLin_oneMat] at this
    · obtain ⟨y, hy, he⟩ := hgS g hg _ (h2 x hx)
      refine ⟨mulVec m y, h1 y hy, ?_⟩
      rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.trans_apply, hMs,
        toLin_toVec, he, hM, toLin_toVec]
  generalize C.trans M = C' at key
  obtain ⟨hv, hg⟩ := key
  rcases lt_or_gt_of_ne (LinearEquiv.isUnit_det' C').ne_zero with hneg | hpos
  · let N : ℝ³ ≃ₗ[ℝ] ℝ³ := C'.trans (LinearEquiv.neg ℝ)
    have hN (v : ℝ³) : N v = -C' v := rfl
    refine ⟨r, hr, N, ?_, fun v ↦ by rw [hv, hN, neg_mem_iff], fun g hgG x hx ↦ ?_⟩
    · have : (N : ℝ³ →ₗ[ℝ] ℝ³) = (-1 : ℝ) • (C' : ℝ³ →ₗ[ℝ] ℝ³) := by
        ext
        simp [hN]
      rw [this, LinearMap.det_smul, finrank_euclideanSpace_fin]
      linarith
    · obtain ⟨y, hy, he⟩ := hg g hgG x hx
      refine ⟨y, hy, ?_⟩
      have hNs : N.symm (toVec x) = -C'.symm (toVec x) := by
        rw [LinearEquiv.symm_apply_eq, hN, map_neg, LinearEquiv.apply_symm_apply, neg_neg]
      rw [hNs, map_neg, hN, map_neg, neg_neg, he]
  · exact ⟨r, hr, C', hpos, hv, hg⟩

end MathlibExt.Geometry.SpaceGroups
