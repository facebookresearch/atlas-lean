/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity.Profile

/-!
# Razborov's bound for weighted complete graphs

For every probability vector `x`, the weighted complete graph with vertex weights `x` (that is,
the complete multipartite graphon with part sizes `x`) satisfies `t ≥ h(e)`, where `e` and `t`
are its edge and triangle densities and `h` is Razborov's function. Equivalently,
`h(1 - ∑ x i ^ 2) ≤ 1 - 3 ∑ x i ^ 2 + 2 ∑ x i ^ 3`.

Following Nikiforov (Trans. Amer. Math. Soc. 363 (2011), 1599-1618, arXiv:0710.2305, Claim 2.12
and the end of the proof of Theorem 1.2), first drop the vertices of weight zero. Among the
nonnegative triples with a given sum and a given sum of pairwise products, a triple of three
positive weights has the least product only if its two largest weights are equal. Hence, up to a
permutation, a minimizing vector of positive weights has the form `(u, …, u, v)` with
`0 < v ≤ u`, whose triangle density is `h(e)` (`triangleDensity_profile_eq`).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity

open Finset MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleFunction

variable {n : ℕ}

/-! ### Three weights with fixed sum and fixed sum of squares -/

/-- Nikiforov's Claim 2.12 in the form used here: if `0 < a ≤ b < c`, some nonnegative triple
with the same sum and the same sum of squares has a strictly smaller sum of cubes. Either the
triple `(w, z, z)` with `z` the larger critical point of `(t - a) (t - b) (t - c)` is
nonnegative, or the circle of such triples meets a coordinate plane. -/
private lemma exists_triple_cube_lt {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b < c) :
    ∃ a' b' c' : ℝ, 0 ≤ a' ∧ 0 ≤ b' ∧ 0 ≤ c' ∧ a' + b' + c' = a + b + c ∧
      a' ^ 2 + b' ^ 2 + c' ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧
      a' ^ 3 + b' ^ 3 + c' ^ 3 < a ^ 3 + b ^ 3 + c ^ 3 := by
  have hD : 0 ≤ (a + b + c) ^ 2 - 3 * (a * b + b * c + c * a) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a)) :=
    ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (a + b + c) ^ 2 - 3 * (a * b + b * c + c * a) := hr ▸ Real.sq_sqrt hD
  obtain ⟨z, hz⟩ : ∃ z, z = (a + b + c + r) / 3 := ⟨_, rfl⟩
  have hzq : 3 * z ^ 2 - 2 * (a + b + c) * z + (a * b + b * c + c * a) = 0 := by
    rw [hz]; linear_combination (1 / 3 : ℝ) * hr2
  have hK : 0 < 2 * c - a - b := by linarith
  have hzc : z < c := by
    have h1 : r < 2 * c - a - b := by
      nlinarith [mul_pos (by linarith : (0 : ℝ) < c - a) (by linarith : (0 : ℝ) < c - b)]
    rw [hz]; linarith
  have hzb : b < z := by
    have h1 : 2 * b - a - c < r := by
      rcases lt_or_ge (2 * b - a - c) 0 with h | h
      · linarith
      · nlinarith [mul_pos (by linarith : (0 : ℝ) < b - a) (by linarith : (0 : ℝ) < c - b)]
    rw [hz]; linarith
  by_cases hw : 0 ≤ a + b + c - 2 * z
  · refine ⟨a + b + c - 2 * z, z, z, hw, by linarith, by linarith, by ring,
      by linear_combination 2 * hzq, ?_⟩
    have key : 0 < (z - a) * (z - b) * (c - z) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hid : a ^ 3 + b ^ 3 + c ^ 3 - ((a + b + c - 2 * z) ^ 3 + z ^ 3 + z ^ 3) =
        3 * ((z - a) * (z - b) * (c - z)) := by
      linear_combination (3 * z - 3 * (a + b + c)) * hzq
    linarith
  · rw [not_le] at hw
    have hs : 0 < a + b + c := by linarith
    have hb : 0 < b := by linarith
    have hc : 0 < c := by linarith
    have he : 0 < a * b + b * c + c * a := by positivity
    have hsr : a + b + c < 2 * r := by rw [hz] at hw; linarith
    have hE : 0 ≤ (a + b + c) ^ 2 - 4 * (a * b + b * c + c * a) := by nlinarith
    obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt ((a + b + c) ^ 2 - 4 * (a * b + b * c + c * a)) :=
      ⟨_, rfl⟩
    have ht0 : 0 ≤ t := ht ▸ Real.sqrt_nonneg _
    have ht2 : t ^ 2 = (a + b + c) ^ 2 - 4 * (a * b + b * c + c * a) := ht ▸ Real.sq_sqrt hE
    have hts : t ≤ a + b + c := by nlinarith
    refine ⟨0, (a + b + c - t) / 2, (a + b + c + t) / 2, le_rfl, by linarith, by linarith,
      by ring, by linear_combination (1 / 2 : ℝ) * ht2, ?_⟩
    have hid : a ^ 3 + b ^ 3 + c ^ 3 -
        ((0 : ℝ) ^ 3 + ((a + b + c - t) / 2) ^ 3 + ((a + b + c + t) / 2) ^ 3) =
        3 * (a * b * c) := by
      linear_combination (-3 * (a + b + c) / 4) * ht2
    have : 0 < a * b * c := by positivity
    linarith

/-- Changing three distinct coordinates of a vector changes a separable sum by the three
differences. -/
private lemma sum_replace_three {n : ℕ} (y : Fin n → ℝ) {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (a b c : ℝ) (g : ℝ → ℝ) :
    ∑ t, g (if t = i then a else if t = j then b else if t = k then c else y t) =
      ∑ t, g (y t) + (g a - g (y i)) + (g b - g (y j)) + (g c - g (y k)) := by
  have h : ∀ t, g (if t = i then a else if t = j then b else if t = k then c else y t) =
      g (y t) + (if t = i then g a - g (y i) else 0) + (if t = j then g b - g (y j) else 0) +
        (if t = k then g c - g (y k) else 0) := by
    intro t
    by_cases hi : t = i
    · subst hi; simp [hij, hik]
    · by_cases hj : t = j
      · subst hj; simp [hi, hjk]
      · by_cases hk : t = k
        · subst hk; simp [hi, hj]
        · simp [hi, hj, hk]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The power-sum form of the bound: `h(1 - p₂) ≤ 1 - 3 p₂ + 2 p₃`. -/
private lemma razborov_powerSum :
    ∀ (n : ℕ) (x : Fin n → ℝ), IsProbVec x →
      razborovTriangleDensity (1 - ∑ i, x i ^ 2) ≤ 1 - 3 * ∑ i, x i ^ 2 + 2 * ∑ i, x i ^ 3 := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have := hx.sum_eq_one
    simp at this
  | succ m ih =>
    intro x hx
    obtain ⟨q, hq⟩ : ∃ q, q = ∑ i, x i ^ 2 := ⟨_, rfl⟩
    rw [← hq]
    let S : Set (Fin (m + 1) → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∑ i, y i ^ 2 = q}
    have hxS : x ∈ S := ⟨hx.nonneg, hx.sum_eq_one, hq.symm⟩
    have hSc : IsCompact S := by
      refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
        ?_ ?_
      · have hS : S = (⋂ i, {y : Fin (m + 1) → ℝ | 0 ≤ y i}) ∩
            ({y | ∑ i, y i = 1} ∩ {y | ∑ i, y i ^ 2 = q}) := by
          ext y; simp [S]
        rw [hS]
        exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          ((isClosed_eq (by fun_prop) continuous_const).inter
            (isClosed_eq (by fun_prop) continuous_const))
      · intro y hy
        rw [Set.mem_univ_pi]
        intro i
        exact ⟨hy.1 i, hy.2.1 ▸ Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)⟩
    obtain ⟨y, hyS, hmin⟩ :=
      hSc.exists_isMinOn ⟨x, hxS⟩ (f := fun y => ∑ i, y i ^ 3) (by fun_prop)
    have hmin' : ∀ y' ∈ S, ∑ i, y i ^ 3 ≤ ∑ i, y' i ^ 3 := fun y' hy' =>
      isMinOn_iff.mp hmin y' hy'
    have hle : ∑ i, y i ^ 3 ≤ ∑ i, x i ^ 3 := hmin' x hxS
    obtain ⟨hy0, hy1, hy2⟩ := hyS
    suffices hy : razborovTriangleDensity (1 - q) ≤ 1 - 3 * q + 2 * ∑ i, y i ^ 3 by linarith
    by_cases hzero : ∃ i, y i = 0
    · obtain ⟨i, hi⟩ := hzero
      have hP : IsProbVec (fun a => y (i.succAbove a)) := by
        refine ⟨fun a => hy0 _, ?_⟩
        rw [Fin.sum_univ_succAbove _ i, hi, zero_add] at hy1
        exact hy1
      have h2 : ∑ a, y (i.succAbove a) ^ 2 = q := by
        rw [← hy2, Fin.sum_univ_succAbove (fun j => y j ^ 2) i, hi]; simp
      have h3 : ∑ a, y (i.succAbove a) ^ 3 = ∑ j, y j ^ 3 := by
        rw [Fin.sum_univ_succAbove (fun j => y j ^ 3) i, hi]; simp
      have := ih _ hP
      rwa [h2, h3] at this
    simp only [not_exists] at hzero
    have hpos : ∀ i, 0 < y i := fun i => lt_of_le_of_ne (hy0 i) (Ne.symm (hzero i))
    -- Nikiforov's Claim 2.12: of any three of these positive weights, the two largest are equal.
    have hclaim : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → y i ≤ y j → y j < y k → False := by
      intro i j k hij hik hjk h1 h2
      obtain ⟨a', b', c', ha', hb', hc', hs1, hs2, hs3⟩ := exists_triple_cube_lt (hpos i) h1 h2
      have e1 := sum_replace_three y hij hik hjk a' b' c' id
      have e2 := sum_replace_three y hij hik hjk a' b' c' (· ^ 2)
      have e3 := sum_replace_three y hij hik hjk a' b' c' (· ^ 3)
      simp only [id] at e1 e2 e3
      have hmem : (fun t => if t = i then a' else if t = j then b' else if t = k then c'
          else y t) ∈ S := by
        refine ⟨fun t => ?_, ?_, ?_⟩
        · dsimp only
          split_ifs
          · exact ha'
          · exact hb'
          · exact hc'
          · exact hy0 t
        · rw [e1]; linarith
        · rw [e2]; linarith
      have := hmin' _ hmem
      rw [e3] at this
      linarith
    obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
    obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
    have hM : ∀ i, i ≠ j0 → y i = y k0 := by
      intro i hi
      by_contra hne
      have hlt : y i < y k0 := lt_of_le_of_ne (hk0 i (Finset.mem_univ _)) hne
      have hj0i := hj0 i (Finset.mem_univ _)
      refine hclaim j0 i k0 (Ne.symm hi) ?_ ?_ hj0i hlt
      · intro h; rw [h] at hj0i; linarith
      · intro h; rw [h] at hlt; exact lt_irrefl _ hlt
    have hprof : (fun t => y (Equiv.swap j0 (Fin.last m) t)) = profile m (y k0) (y j0) := by
      funext t
      simp only [profile]
      by_cases ht : t = Fin.last m
      · subst ht; simp only [↓reduceIte, Equiv.swap_apply_right]
      · simp only [ht, ↓reduceIte]
        by_cases htj : t = j0
        · subst htj
          rw [Equiv.swap_apply_left]
          exact hM _ (Ne.symm ht)
        · rw [Equiv.swap_apply_of_ne_of_ne htj ht]
          exact hM t htj
    have hsum : ∀ g : ℝ → ℝ, ∑ t, g (profile m (y k0) (y j0) t) = ∑ t, g (y t) := by
      intro g
      rw [← hprof]
      exact Equiv.sum_comp (Equiv.swap j0 (Fin.last m)) (fun t => g (y t))
    have hp1 : ∑ t, profile m (y k0) (y j0) t = 1 := by rw [← hy1]; exact hsum id
    have hsu : (m : ℝ) * y k0 + y j0 = 1 := by rw [← sum_profile_id, hp1]
    have hpe := triangleDensity_profile_eq (hpos j0) (hj0 k0 (Finset.mem_univ _)) hsu
    have hp2 : ∑ t, profile m (y k0) (y j0) t ^ 2 = ∑ t, y t ^ 2 := hsum (· ^ 2)
    have hp3 : ∑ t, profile m (y k0) (y j0) t ^ 3 = ∑ t, y t ^ 3 := hsum (· ^ 3)
    rw [edgeDensity_adjMatrix_top hp1, triangleDensity_adjMatrix_top hp1, hp2, hp3, hy2] at hpe
    linarith

/-- **Razborov's bound for weighted complete graphs.** For every probability vector `x` on
`Fin n`, the complete graph with vertex weights `x` (the complete multipartite graphon with part
sizes `x`) has triangle density at least `h(e)`, where `e` is its edge density and `h` is
`razborovTriangleDensity` (Nikiforov, Trans. Amer. Math. Soc. 363 (2011), 1599-1618,
arXiv:0710.2305, Claim 2.12 and the end of the proof of Theorem 1.2). -/
theorem razborovTriangleDensity_le_triangleDensity_adjMatrix_top {x : Fin n → ℝ}
    (hx : IsProbVec x) :
    razborovTriangleDensity (edgeDensity ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) x) ≤
      triangleDensity ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) x := by
  rw [edgeDensity_adjMatrix_top hx.sum_eq_one, triangleDensity_adjMatrix_top hx.sum_eq_one]
  exact razborov_powerSum n x hx

end MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity
