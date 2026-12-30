/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.TriangleRamseyMinimal.Packing
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeUpper
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The matching lower bound for minimum degree

For sufficiently large `r`, delete a vertex of a minimal graph and fix
a symmetric coloring with no monochromatic triangle
on the remaining vertices. For each new color, take a set of neighbors
independent in that color. For a remaining set of size at least
`r / 4`, the classical Ramsey bound lets us choose the set so the square
root of the remaining count drops by at least `√(log r) / 16`. A sufficiently
small neighborhood can thus be colored without creating a monochromatic
triangle through the deleted vertex.
-/

namespace MathlibExt.Combinatorics.TriangleRamseyMinimalThetaWanted

variable {n r : ℕ}

private theorem group_size : ∀ᶠ r : ℕ in Filter.atTop, ∀ m : ℕ, (r : ℝ) / 4 ≤ m →
    ∃ t, SimpleGraph.graphRamsey 3 t ≤ m ∧ Real.sqrt (m * Real.log r) / 8 ≤ t := by
  obtain ⟨u, hu⟩ := Filter.eventually_atTop.1
    (RamseyThreeTWanted.graphRamsey_three_upper 1 zero_lt_one)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 1, Filter.eventually_ge_atTop (256 * (u + 256) ^ 2)]
    with r hl hr
  change 1 ≤ Real.log r at hl
  have hr' : 256 * ((u : ℝ) + 256) ^ 2 ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hr'
  intro m hm
  let x := Real.sqrt (m * Real.log r)
  have hx : x ^ 2 = m * Real.log r := Real.sq_sqrt (by positivity)
  have hxl : (r : ℝ) ≤ 4 * x ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hlarge : (u : ℝ) + 256 ≤ x / 8 := by
    apply le_of_sq_le_sq _ (by unfold x; positivity)
    linarith
  let t := ⌈x / 8⌉₊
  have hlow : x / 8 ≤ t := Nat.le_ceil _
  have hhigh : (t : ℝ) ≤ x / 4 :=
    (Nat.ceil_lt_add_one (by unfold x; positivity : 0 ≤ x / 8)).le.trans
      (by linarith [Nat.cast_nonneg (α := ℝ) u])
  have htu : u ≤ t := by exact_mod_cast (show (u : ℝ) ≤ t by linarith)
  have hbig : 256 ≤ (t : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) u]
  have hcube : (r : ℝ) ≤ (t : ℝ) ^ 3 := by
    have hs := pow_le_pow_left₀ (by unfold x; positivity) hlow 2
    linarith [mul_le_mul_of_nonneg_right hbig (sq_nonneg (t : ℝ))]
  have hlog := Real.log_le_log hr0 hcube
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hpos : 0 < Real.log t := by linarith
  refine ⟨t, Nat.cast_le (α := ℝ) |>.mp ((hu t htu).trans ?_), hlow⟩
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hhigh 2,
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)]

private theorem decrease {m k z : ℝ} (hm : 0 < m) (hk : 0 ≤ k)
    (h : k + Real.sqrt (m * z) / 8 ≤ m) :
    Real.sqrt k + Real.sqrt z / 16 ≤ Real.sqrt m := by
  rw [Real.sqrt_mul hm.le] at h
  have hle := Real.sqrt_le_sqrt (show k ≤ m by
    nlinarith [Real.sqrt_nonneg m, Real.sqrt_nonneg z])
  have hp := Real.sqrt_pos.mpr hm
  by_contra! he
  have hmul := mul_lt_mul_of_pos_right he (show 0 < Real.sqrt m + Real.sqrt k by positivity)
  nlinarith [Real.sq_sqrt hk, Real.sq_sqrt hm.le,
    mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg z)]

variable {G : SimpleGraph (Fin n)} {c : Fin n → Fin n → Fin r} {x : Fin n}

-- Work inside the neighborhood, where the coloring after deletion
-- already rules out monochromatic triangles.
private theorem independent_group (hs : ∀ i j, c i j = c j i)
    (ha : ∀ i j k, G.Adj x i → G.Adj x j → G.Adj x k →
      G.Adj i j → G.Adj j k → G.Adj k i → c i j = c j k → c j k = c k i → False)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, G.Adj x i) (a : Fin r) {t : ℕ}
    (ht : SimpleGraph.graphRamsey 3 t ≤ S.card) :
    ∃ T ⊆ S, T.card = t ∧ ∀ i ∈ T, ∀ j ∈ T, G.Adj i j → c i j ≠ a := by
  let e := S.equivFin.symm
  let f : Fin S.card ↪ Fin n := e.toEmbedding.trans (.subtype (· ∈ S))
  have hf (i) : f i ∈ S := (e i).property
  let H : SimpleGraph (Fin S.card) := {
    Adj := fun i j ↦ G.Adj (f i) (f j) ∧ c (f i) (f j) = a
    symm := by
      constructor
      intro i j h
      exact ⟨h.1.symm, (hs _ _).trans h.2⟩
    loopless := by
      constructor
      exact fun i h ↦ h.1.ne rfl }
  have hR : SimpleGraph.classicalRamsey 3 t S.card :=
    RamseyErdosLowerBound.classicalRamsey_mono ht
      (Nat.sInf_mem (s := {N | SimpleGraph.classicalRamsey 3 t N})
        (RamseyErdosLowerBound.exists_classicalRamsey 3 t))
  rcases hR H with hg | hg <;> obtain ⟨g⟩ := hg
  · have h (i j : Fin 3) (hij : i ≠ j) : H.Adj (g.toHom i) (g.toHom j) :=
      g.toHom.map_adj hij
    have h₁ := h 0 1 (by decide)
    have h₂ := h 1 2 (by decide)
    have h₃ := h 2 0 (by decide)
    exact (ha _ _ _ (hS _ (hf _)) (hS _ (hf _)) (hS _ (hf _)) h₁.1 h₂.1 h₃.1
      (h₁.2.trans h₂.2.symm) (h₂.2.trans h₃.2.symm)).elim
  · refine ⟨Finset.univ.map (g.toEmbedding.trans f), ?_, by simp, ?_⟩
    · intro i hi
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hi
      exact hf _
    · intro i hi j hj hadj he
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hj
      have hij : i ≠ j := fun h ↦ hadj.ne (congrArg (g.toEmbedding.trans f) h)
      exact ((SimpleGraph.compl_adj H _ _).mp (g.toHom.map_adj hij)).2 ⟨hadj, he⟩

-- With b available colors, reserve the last r/4 for single vertices.
private theorem color_neighbors (hr : 0 < r)
    (hg : ∀ m : ℕ, (r : ℝ) / 4 ≤ m → ∃ t, SimpleGraph.graphRamsey 3 t ≤ m ∧
      Real.sqrt (m * Real.log r) / 8 ≤ t)
    (hs : ∀ i j, c i j = c j i)
    (ha : ∀ i j k, G.Adj x i → G.Adj x j → G.Adj x k →
      G.Adj i j → G.Adj j k → G.Adj k i → c i j = c j k → c j k = c k i → False)
    (b : ℕ) (hb : b ≤ r) (S : Finset (Fin n)) (hS : ∀ i ∈ S, G.Adj x i)
    (h : Real.sqrt S.card ≤ ((b : ℝ) - r / 4) * Real.sqrt (Real.log r) / 16) :
    ∃ f : Fin n → Fin r, (∀ i ∈ S, (f i).val < b) ∧
      ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → f i = f j → c i j ≠ f i := by
  induction b generalizing S with
  | zero =>
    have he : S = ∅ := by
      by_contra hne
      have hp : (0 : ℝ) < S.card := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      simp only [Nat.cast_zero, zero_sub, neg_mul, neg_div] at h
      linarith [Real.sqrt_pos.mpr hp,
        show (0 : ℝ) ≤ r / 4 * Real.sqrt (Real.log r) / 16 by positivity]
    exact ⟨fun _ ↦ ⟨0, hr⟩, by simp [he]⟩
  | succ b ih =>
    by_cases hsmall : S.card ≤ b + 1
    · let p (i : S) := Fin.castLE (hsmall.trans hb) (S.equivFin i)
      have hp : Function.Injective p :=
        (Fin.castLE_injective _).comp S.equivFin.injective
      refine ⟨fun i ↦ if hi : i ∈ S then p ⟨i, hi⟩ else ⟨0, hr⟩, ?_, ?_⟩
      · intro i hi
        simp only [hi, ↓reduceDIte]
        exact (S.equivFin ⟨i, hi⟩).isLt.trans_le hsmall
      · intro i hi j hj hadj
        simp only [hi, hj, ↓reduceDIte]
        exact fun he ↦ (hadj.ne (congrArg Subtype.val (hp he))).elim
    have hpos : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
    have hsize : (r : ℝ) / 4 ≤ S.card := by
      have hb' : (r : ℝ) / 4 ≤ ↑(b + 1 : ℕ) := by
        by_contra! he
        linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he.le)
          (Real.sqrt_nonneg (Real.log r)), Real.sqrt_pos.mpr hpos]
      exact hb'.trans (Nat.cast_le.mpr (le_of_not_ge hsmall))
    let a : Fin r := ⟨b, hb⟩
    obtain ⟨t, ht, hlow⟩ := hg S.card hsize
    obtain ⟨T, hT, hcard, hind⟩ := independent_group hs ha S hS a ht
    have hdrop : Real.sqrt (S \ T).card + Real.sqrt (Real.log r) / 16 ≤ Real.sqrt S.card := by
      apply decrease hpos (Nat.cast_nonneg _)
      refine (add_le_add_right hlow _).trans ?_
      rw [← hcard, ← Nat.cast_add, Finset.card_sdiff_add_card_eq_card hT]
    push_cast at h
    obtain ⟨f, hf, hc⟩ := ih (by omega) (S \ T)
      (fun i hi ↦ hS i (Finset.mem_sdiff.mp hi).1) (by linarith)
    refine ⟨fun i ↦ if i ∈ T then a else f i, ?_, ?_⟩
    · intro i hi
      dsimp only
      split
      · exact Nat.lt_succ_self b
      · exact Nat.lt_succ_of_lt (hf i (Finset.mem_sdiff.mpr ⟨hi, by assumption⟩))
    · intro i hi j hj hadj
      dsimp only
      split_ifs with h₁ h₂
      · exact fun _ ↦ hind i h₁ j h₂ hadj
      · exact fun he ↦ ((hf j (Finset.mem_sdiff.mpr ⟨hj, h₂⟩)).ne
          (congrArg Fin.val he.symm)).elim
      · exact fun he ↦ ((hf i (Finset.mem_sdiff.mpr ⟨hi, h₁⟩)).ne
          (congrArg Fin.val he)).elim
      · exact hc i (Finset.mem_sdiff.mpr ⟨hi, h₁⟩) j (Finset.mem_sdiff.mpr ⟨hj, by assumption⟩) hadj

private theorem extend_coloring (hG : IsTriangleRamsey n G r) (hs : ∀ i j, c i j = c j i)
    (f : Fin n → Fin r)
    (hf : ∀ i j, G.Adj x i → G.Adj x j → G.Adj i j → f i = f j → c i j ≠ f i) :
    ∃ i j k, i ≠ x ∧ j ≠ x ∧ k ≠ x ∧ i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
      G.Adj i j ∧ G.Adj j k ∧ G.Adj k i ∧ c i j = c j k ∧ c j k = c k i := by
  let d (i j : Fin n) := if i = x then f j else if j = x then f i else c i j
  have hd : ∀ i j, d i j = d j i := by
    intro i j
    by_cases hi : i = x <;> by_cases hj : j = x <;> simp [d, hi, hj, hs i j]
  obtain ⟨i, j, k, hij, hjk, hki, h₁, h₂, h₃, a, b⟩ := hG d hd
  by_cases hi : i = x
  · subst i
    simp only [d, ite_true, ite_eq_right hij.symm, ite_eq_right hki] at a b
    exact (hf j k h₁ h₃.symm h₂ (a.trans b) a.symm).elim
  by_cases hj : j = x
  · subst j
    simp only [d, ite_true, ite_eq_right hi, ite_eq_right hjk.symm] at a b
    exact (hf k i h₂ h₁.symm h₃ a.symm b.symm).elim
  by_cases hk : k = x
  · subst k
    simp only [d, ite_true, ite_eq_right hi, ite_eq_right hj] at a b
    exact (hf i j h₃ h₂.symm h₁ b.symm (a.trans b)).elim
  simp only [d, ite_eq_right hi, ite_eq_right hj, ite_eq_right hk] at a b
  exact ⟨i, j, k, hi, hj, hk, hij, hjk, hki, h₁, h₂, h₃, a, b⟩

/-- For all sufficiently large numbers of colors `r`, the least minimum degree of
a triangle-Ramsey-minimal graph is at least `r ^ 2 * log r / 4096`. -/
public theorem eventual_lower : ∀ᶠ r : ℕ in Filter.atTop,
    (r : ℝ) ^ 2 * Real.log r ≤ 4096 * (sRamsey r : ℝ) := by
  classical
  filter_upwards [group_size, Filter.eventually_gt_atTop 0] with r hg hr
  obtain ⟨n, G, hG, _, x, hx⟩ := sRamsey_spec hr
  by_contra! he
  let S := {i | G.Adj x i}.toFinset
  have hS (i) : i ∈ S ↔ G.Adj x i := Set.mem_toFinset
  rw [Set.ncard_eq_toFinset_card'] at hx
  have hl : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr)
  have hsmall : Real.sqrt S.card ≤ ((r : ℝ) - r / 4) * Real.sqrt (Real.log r) / 16 := by
    rw [Real.sqrt_le_iff]
    constructor
    · exact div_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
        (Real.sqrt_nonneg _)) (by norm_num)
    · change (({i | G.Adj x i}.toFinset.card : ℕ) : ℝ) ≤ _
      rw [hx, div_pow, mul_pow, Real.sq_sqrt hl]
      linarith [Nat.cast_nonneg (α := ℝ) (sRamsey r)]
  apply hG.2.2 x
  intro c hs
  by_contra hbad
  have ha (i j k) (hi : G.Adj x i) (hj : G.Adj x j) (hk : G.Adj x k)
      (a : G.Adj i j) (b : G.Adj j k) (d : G.Adj k i) (e : c i j = c j k) (g : c j k = c k i) :
      False :=
    hbad ⟨i, j, k, hi.ne.symm, hj.ne.symm, hk.ne.symm, a.ne, b.ne, d.ne, a, b, d, e, g⟩
  obtain ⟨f, -, hf⟩ := color_neighbors hr hg hs ha r le_rfl S (fun i ↦ (hS i).mp) hsmall
  exact hbad (extend_coloring hG.1 hs f
    (fun i j hi hj ↦ hf i ((hS i).mpr hi) j ((hS j).mpr hj)))

/-- **Minimum degree of minimal Ramsey graphs for the triangle (Guo–Warnke).** Let $s_r(K_3)$ be
the least minimum degree of a graph that is $r$-Ramsey-minimal for the triangle, with
$s_r(K_3) = 0$ if there is no such graph, as defined for the conjecture. Then
$s_r(K_3) = \Theta(r^2 \log r)$ as the natural number $r$ tends to infinity, where $\log$ is the
natural logarithm: there are constants $c, C > 0$ such that
$c \, r^2 \log r \le s_r(K_3) \le C \, r^2 \log r$ for all sufficiently large $r$.

Resolved true: Guo and Warnke (Packing nearly optimal Ramsey R(3,t) graphs, arXiv:1711.05877)
prove this, confirming the conjecture of Fox, Grinshpun, Liebenau, Person and Szabó.

Source: H. Guo and L. Warnke, Packing nearly optimal
Ramsey R(3,t) graphs, arXiv:1711.05877, https://arxiv.org/abs/1711.05877. Moved from
`OpenConjectures/Combinatorics/TriangleRamseyMinimalTheta`.
-/
public theorem conjecture_holds : conjecture := by
  constructor
  · apply Asymptotics.IsBigO.of_bound (4 * 10 ^ 18)
    filter_upwards [eventual_upper, Filter.eventually_gt_atTop 0] with r hu hr
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ r by exact_mod_cast hr)
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hl), mul_assoc] using hu
  · apply Asymptotics.IsBigO.of_bound 4096
    filter_upwards [eventual_lower, Filter.eventually_gt_atTop 0] with r hu hr
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ r by exact_mod_cast hr)
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hl)] using hu

end MathlibExt.Combinatorics.TriangleRamseyMinimalThetaWanted
