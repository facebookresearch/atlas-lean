/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.PointGroupsReduction

/-!
# Finite subgroups of `GL₂(ℤ)`

This file proves that every finite subgroup of `GL₂(ℤ)` is conjugate to the representative
`PointGroupClass.subgroup c` of one of the 13 classes of
`MathlibExt.Geometry.Wallpaper.PointGroupClass` (`exists_map_conj_eq_subgroup`).

The proof runs in three steps.

1. A finite subgroup `P` preserves the positive definite integer matrix `Q = ∑ A ∈ P, Aᵀ A`
   (`exists_posDef_transpose_mul_mul_eq`).
2. By Lagrange–Gauss reduction, some `M ∈ GL₂(ℤ)` makes `F = Mᵀ Q M` reduced, and then
   `M⁻¹ P M` lies in the hexagonal holohedry `PointGroupClass.d6.elements` or in the square
   holohedry `PointGroupClass.d4.elements`
   (`MathlibExt.Geometry.Wallpaper.mem_elements_of_isReducedForm`).
3. The subgroups of these two holohedries are enumerated by a kernel computation over the indicator
   lists of their subsets, with a multiplication table and, for each subgroup, an explicit
   conjugating matrix onto a class representative (`exists_map_conj_of_forall_mem_d4` and
   `exists_map_conj_of_forall_mem_d6`).
-/

@[expose] public section

open Matrix

namespace MathlibExt.Geometry.Wallpaper

/-! ### Subgroups of an explicit finite group of matrices -/

/-- All lists of booleans of length `n`. -/
private def boolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolLists n).flatMap fun l => [false :: l, true :: l]

/-- Every list of booleans of length `n` is in `boolLists n`. -/
private theorem mem_boolLists {n : ℕ} {l : List Bool} (hl : l.length = n) : l ∈ boolLists n := by
  induction n generalizing l with
  | zero => simp_all [boolLists]
  | succ n ih =>
    obtain _ | ⟨x, l⟩ := l
    · simp at hl
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [boolLists, List.mem_flatMap]
      exact ⟨l, ih hl, by cases x <;> simp⟩

/-- The entry `(i, j)` of a multiplication table given by its rows. -/
private def tableLookup (t : List (List ℕ)) (i j : ℕ) : ℕ :=
  (t.getD i []).getD j 0

/-- The subset of `{0, …, n - 1}` with indicator list `l` is closed under the products of the
table `t`. -/
private def ClosedUnderTable (n : ℕ) (t : List (List ℕ)) (l : List Bool) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    !(l.getD i false && l.getD j false) || l.getD (tableLookup t i j) false

/-- Conjugation `X ↦ N X N'` by the mutually inverse matrices `N` and `N'` maps the elements of
`H` selected by the indicator list `mask` onto the list `c`. -/
private def ConjMapsOnto (H : List (Matrix (Fin 2) (Fin 2) ℤ)) (mask : List Bool)
    (N N' : Matrix (Fin 2) (Fin 2) ℤ) (c : List (Matrix (Fin 2) (Fin 2) ℤ)) : Prop :=
  N * N' = 1 ∧ N' * N = 1 ∧
    (∀ i < H.length, mask.getD i false = true → N * H.getD i 0 * N' ∈ c) ∧
    (∀ X ∈ c, ∃ i < H.length, mask.getD i false = true ∧ N * H.getD i 0 * N' = X)

private instance (H : List (Matrix (Fin 2) (Fin 2) ℤ)) (mask : List Bool)
    (N N' : Matrix (Fin 2) (Fin 2) ℤ) (c : List (Matrix (Fin 2) (Fin 2) ℤ)) :
    Decidable (ConjMapsOnto H mask N N' c) := by
  unfold ConjMapsOnto
  infer_instance

/-- Let `H` be a list of matrices starting with `1`, with multiplication table `t`, and let
`cands` list, for indicator lists of subsets of `H`, a conjugating matrix and a class. If every
subset of `H` containing `1` and closed under `t` has its indicator list in `cands`, then every
subgroup of `GL₂(ℤ)` whose matrices lie in `H` is conjugate to a class representative. -/
private theorem exists_map_conj_of_forall_mem (H : List (Matrix (Fin 2) (Fin 2) ℤ))
    (t : List (List ℕ))
    (cands : List (List Bool × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ ×
      PointGroupClass))
    (hH : H.getD 0 0 = 1)
    (ht : ∀ i < H.length, ∀ j < H.length,
      tableLookup t i j < H.length ∧ H.getD i 0 * H.getD j 0 = H.getD (tableLookup t i j) 0)
    (hall : (boolLists H.length).all (fun l => !(l.getD 0 false) ||
      !ClosedUnderTable H.length t l || cands.any (·.1 == l)) = true)
    (hc : ∀ x ∈ cands, ConjMapsOnto H x.1 x.2.1 x.2.2.1 x.2.2.2.elements)
    (P : Subgroup (GL (Fin 2) ℤ)) (hP : ∀ A ∈ P, (A : Matrix (Fin 2) (Fin 2) ℤ) ∈ H) :
    ∃ (N : GL (Fin 2) ℤ) (c : PointGroupClass), ∀ X : GL (Fin 2) ℤ,
      X ∈ P.map (MulAut.conj N).toMonoidHom ↔ (X : Matrix (Fin 2) (Fin 2) ℤ) ∈ c.elements := by
  classical
  set n := H.length
  let mem : ℕ → Prop := fun i => ∃ A ∈ P, (A : Matrix (Fin 2) (Fin 2) ℤ) = H.getD i 0
  set l : List Bool := (List.range n).map fun i => decide (mem i) with hl
  have hlget : ∀ i < n, l.getD i false = decide (mem i) := fun i hi => by
    simp [hl, List.getD_eq_getElem?_getD, hi]
  have hn : 0 < n := List.length_pos_of_mem (hP 1 P.one_mem)
  have h0 : l.getD 0 false = true := by
    rw [hlget 0 hn]
    exact decide_eq_true ⟨1, P.one_mem, by rw [hH]; rfl⟩
  have hcl : ClosedUnderTable n t l = true := by
    simp only [ClosedUnderTable, List.all_eq_true, List.mem_range]
    intro i hi j hj
    rw [hlget i hi, hlget j hj, hlget _ (ht i hi j hj).1]
    by_cases hmi : mem i
    · by_cases hmj : mem j
      · obtain ⟨A, hA, hAi⟩ := hmi
        obtain ⟨B, hB, hBj⟩ := hmj
        have : mem (tableLookup t i j) :=
          ⟨A * B, P.mul_mem hA hB, by rw [Units.val_mul, hAi, hBj, (ht i hi j hj).2]⟩
        simp [this]
      · simp [hmj]
    · simp [hmi]
  have hmem := List.all_eq_true.mp hall l (mem_boolLists (by simp [hl, n]))
  rw [h0, hcl] at hmem
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hmem
  obtain ⟨⟨mask, N, N', c⟩, hx, rfl⟩ := hmem
  obtain ⟨hNN', hN'N, hsub, hsup⟩ := hc _ hx
  refine ⟨⟨N, N', hNN', hN'N⟩, c, fun X => ?_⟩
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨i, hi, hAi⟩ := List.getElem_of_mem (hP A hA)
    have hmi : mem i := ⟨A, hA, by rw [List.getD_eq_getElem _ _ hi, hAi]⟩
    have := hsub i hi (by rw [hlget i hi]; exact decide_eq_true hmi)
    convert this using 1
    rw [List.getD_eq_getElem _ _ hi, hAi]
    rfl
  · intro hX
    obtain ⟨i, hi, hmi, hXi⟩ := hsup _ hX
    rw [hlget i hi] at hmi
    obtain ⟨A, hA, hAi⟩ := of_decide_eq_true hmi
    refine ⟨A, hA, Units.ext ?_⟩
    simp only [Units.val_mul, ← hXi, hAi]
    rfl

/-! ### The subgroups of the square and hexagonal holohedries -/

/-- The multiplication table of `PointGroupClass.d4.elements`. -/
private def d4Table : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7],
    [1, 2, 3, 0, 6, 7, 5, 4],
    [2, 3, 0, 1, 5, 4, 7, 6],
    [3, 0, 1, 2, 7, 6, 4, 5],
    [4, 7, 5, 6, 0, 2, 3, 1],
    [5, 6, 4, 7, 2, 0, 1, 3],
    [6, 4, 7, 5, 1, 3, 0, 2],
    [7, 5, 6, 4, 3, 1, 2, 0]]

/-- The ten subgroups of `PointGroupClass.d4.elements`, each with a conjugating matrix, its
inverse and the class of its image. -/
private def d4Subgroups : List (List Bool × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ ×
    PointGroupClass) :=
  [([true, false, false, false, false, false, false, false],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .c1),
    ([true, false, true, false, false, false, false, false],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .c2),
    ([true, true, true, true, false, false, false, false],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .c4),
    ([true, false, false, false, true, false, false, false],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .d1p),
    ([true, false, false, false, false, true, false, false],
      !![0, 1; 1, 0], !![0, 1; 1, 0], .d1p),
    ([true, false, true, false, true, true, false, false],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .d2p),
    ([true, false, false, false, false, false, true, false],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .d1c),
    ([true, false, false, false, false, false, false, true],
      !![0, 1; -1, 0], !![0, -1; 1, 0], .d1c),
    ([true, false, true, false, false, false, true, true],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .d2c),
    ([true, true, true, true, true, true, true, true],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .d4)]

/-- The multiplication table of `PointGroupClass.d6.elements`. -/
private def d6Table : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    [1, 2, 3, 4, 5, 0, 8, 6, 10, 11, 9, 7],
    [2, 3, 4, 5, 0, 1, 10, 8, 9, 7, 11, 6],
    [3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8],
    [4, 5, 0, 1, 2, 3, 11, 9, 7, 8, 6, 10],
    [5, 0, 1, 2, 3, 4, 7, 11, 6, 10, 8, 9],
    [6, 7, 11, 9, 10, 8, 0, 1, 5, 3, 4, 2],
    [7, 11, 9, 10, 8, 6, 5, 0, 4, 2, 3, 1],
    [8, 6, 7, 11, 9, 10, 1, 2, 0, 4, 5, 3],
    [9, 10, 8, 6, 7, 11, 3, 4, 2, 0, 1, 5],
    [10, 8, 6, 7, 11, 9, 2, 3, 1, 5, 0, 4],
    [11, 9, 10, 8, 6, 7, 4, 5, 3, 1, 2, 0]]

/-- The sixteen subgroups of `PointGroupClass.d6.elements`, each with a conjugating matrix, its
inverse and the class of its image. -/
private def d6Subgroups : List (List Bool × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ ×
    PointGroupClass) :=
  [([true, false, false, false, false, false, false, false, false, false, false, false],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .c1),
    ([true, false, false, true, false, false, false, false, false, false, false, false],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .c2),
    ([true, false, true, false, true, false, false, false, false, false, false, false],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .c3),
    ([true, true, true, true, true, true, false, false, false, false, false, false],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .c6),
    ([true, false, false, false, false, false, true, false, false, false, false, false],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .d1c),
    ([true, false, false, false, false, false, false, true, false, false, false, false],
      !![0, 1; 1, -1], !![1, 1; 1, 0], .d1c),
    ([true, false, false, false, false, false, false, false, true, false, false, false],
      !![1, 0; -1, 1], !![1, 0; 1, 1], .d1c),
    ([true, false, false, false, false, false, false, false, false, true, false, false],
      !![0, 1; -1, 0], !![0, -1; 1, 0], .d1c),
    ([true, false, false, true, false, false, true, false, false, true, false, false],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .d2c),
    ([true, false, true, false, true, false, false, true, true, true, false, false],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .d3b),
    ([true, false, false, false, false, false, false, false, false, false, true, false],
      !![0, 1; -1, 1], !![1, -1; 1, 0], .d1c),
    ([true, false, false, true, false, false, false, true, false, false, true, false],
      !![0, 1; 1, -1], !![1, 1; 1, 0], .d2c),
    ([true, false, false, false, false, false, false, false, false, false, false, true],
      !![1, 0; 1, -1], !![1, 0; 1, -1], .d1c),
    ([true, false, false, true, false, false, false, false, true, false, false, true],
      !![1, 0; 1, -1], !![1, 0; 1, -1], .d2c),
    ([true, false, true, false, true, false, true, false, false, false, true, true],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .d3a),
    ([true, true, true, true, true, true, true, true, true, true, true, true],
      !![1, 0; 0, 1], !![1, 0; 0, 1], .d6)]

/-- A subgroup of `GL₂(ℤ)` contained in the square holohedry is conjugate to a class
representative. -/
private theorem exists_map_conj_of_forall_mem_d4 (P : Subgroup (GL (Fin 2) ℤ))
    (hP : ∀ A ∈ P, (A : Matrix (Fin 2) (Fin 2) ℤ) ∈ PointGroupClass.d4.elements) :
    ∃ (N : GL (Fin 2) ℤ) (c : PointGroupClass), ∀ X : GL (Fin 2) ℤ,
      X ∈ P.map (MulAut.conj N).toMonoidHom ↔ (X : Matrix (Fin 2) (Fin 2) ℤ) ∈ c.elements :=
  exists_map_conj_of_forall_mem _ d4Table d4Subgroups (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) P hP

/-- A subgroup of `GL₂(ℤ)` contained in the hexagonal holohedry is conjugate to a class
representative. -/
private theorem exists_map_conj_of_forall_mem_d6 (P : Subgroup (GL (Fin 2) ℤ))
    (hP : ∀ A ∈ P, (A : Matrix (Fin 2) (Fin 2) ℤ) ∈ PointGroupClass.d6.elements) :
    ∃ (N : GL (Fin 2) ℤ) (c : PointGroupClass), ∀ X : GL (Fin 2) ℤ,
      X ∈ P.map (MulAut.conj N).toMonoidHom ↔ (X : Matrix (Fin 2) (Fin 2) ℤ) ∈ c.elements :=
  exists_map_conj_of_forall_mem _ d6Table d6Subgroups (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) P hP

/-! ### Finite subgroups of `GL₂(ℤ)` -/

/-- A finite subgroup of `GL₂(ℤ)` preserves a positive definite integer matrix, namely
`∑ A ∈ P, Aᵀ A`. -/
private theorem exists_posDef_transpose_mul_mul_eq (P : Subgroup (GL (Fin 2) ℤ))
    (hP : (P : Set (GL (Fin 2) ℤ)).Finite) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℤ, Q.PosDef ∧
      ∀ A ∈ P, (A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * Q * A = Q := by
  have : Finite P := hP.to_subtype
  have := Fintype.ofFinite P
  refine ⟨∑ A : P, ((A : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * (A : GL (Fin 2) ℤ),
    ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
    simp only [OneMemClass.coe_one, Units.val_one, transpose_one, Matrix.mul_one]
    refine Matrix.PosDef.one.add_posSemidef (posSemidef_sum _ fun A _ => ?_)
    simpa [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self ((A : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
  · intro B hB
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight ⟨B, hB⟩) _ _ fun A => ?_
    simp [Matrix.mul_assoc, transpose_mul]

/-- **Finite subgroups of $\mathrm{GL}_2(\mathbb{Z})$ up to conjugacy.** Let
$R_3 = \begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$,
$R_4 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$,
$R_6 = \begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix}$,
$D = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ and
$S = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, and write $\langle X, Y \rangle$ for the
subgroup generated by $X$ and $Y$. Every finite subgroup $P$ of $\mathrm{GL}_2(\mathbb{Z})$ is
conjugate in $\mathrm{GL}_2(\mathbb{Z})$ to one of the following thirteen groups: there are
$M \in \mathrm{GL}_2(\mathbb{Z})$ and a group $Q$ in the list with $\{M A M^{-1} : A \in P\} = Q$.
The list is $\{1\}$, $\{\pm 1\}$, $\langle R_3 \rangle$, $\langle R_4 \rangle$,
$\langle R_6 \rangle$, $\{1, D\}$, $\{1, S\}$, $\{\pm 1, \pm D\}$, $\{\pm 1, \pm S\}$,
$\langle R_3, S \rangle$, $\langle R_3, -S \rangle$, $\langle R_4, D \rangle$ and
$\langle R_6, S \rangle$. -/
theorem exists_map_conj_eq_subgroup (P : Subgroup (GL (Fin 2) ℤ))
    (hP : (P : Set (GL (Fin 2) ℤ)).Finite) :
    ∃ (M : GL (Fin 2) ℤ) (c : PointGroupClass),
      P.map (MulAut.conj M).toMonoidHom = c.subgroup := by
  obtain ⟨Q, hQ, hQP⟩ := exists_posDef_transpose_mul_mul_eq P hP
  obtain ⟨M, hM⟩ := exists_isReducedForm Q hQ
  have hpres : ∀ X ∈ P.map (MulAut.conj M⁻¹).toMonoidHom,
      (X : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * ((M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * Q * M) * X =
        (M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * Q * M := by
    rintro _ ⟨A, hA, rfl⟩
    have h1 : ((M⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *
        (M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ = 1 := by
      rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]
    have h2 : (M : Matrix (Fin 2) (Fin 2) ℤ) *
        ((M⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, Units.val_mul, transpose_mul]
    calc _ = (M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * ((A : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *
          (((M⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ *
            (M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * Q * ((M : Matrix (Fin 2) (Fin 2) ℤ) *
              ((M⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ))) * A) * M := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one, hQP A hA]
  obtain ⟨N, c, hNc⟩ : ∃ (N : GL (Fin 2) ℤ) (c : PointGroupClass), ∀ X : GL (Fin 2) ℤ,
      X ∈ (P.map (MulAut.conj M⁻¹).toMonoidHom).map (MulAut.conj N).toMonoidHom ↔
        (X : Matrix (Fin 2) (Fin 2) ℤ) ∈ c.elements := by
    by_cases h : 2 * ((M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * Q * M) 0 1 =
        -((M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * Q * M) 0 0
    · exact exists_map_conj_of_forall_mem_d6 _ fun X hX =>
        (mem_elements_of_isReducedForm hM X (hpres X hX)).1 h
    · exact exists_map_conj_of_forall_mem_d4 _ fun X hX =>
        (mem_elements_of_isReducedForm hM X (hpres X hX)).2 h
  refine ⟨N * M⁻¹, c, ?_⟩
  have hcomp : (MulAut.conj (N * M⁻¹)).toMonoidHom =
      (MulAut.conj N).toMonoidHom.comp (MulAut.conj M⁻¹).toMonoidHom :=
    MonoidHom.ext fun X => by simp [mul_assoc]
  ext X
  rw [PointGroupClass.mem_subgroup, ← hNc, Subgroup.map_map, hcomp]

end MathlibExt.Geometry.Wallpaper
