/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace MathlibExt.Combinatorics.EquiangularLinesFixedAngleWanted.EquiangularLinesFixedAngle

open scoped RealInnerProductSpace

/-- **Equiangular systems of unit vectors.** For a real number $\alpha$ and a natural number $d$,
an equiangular system with inner product $\pm\alpha$ in $\mathbb{R}^d$ is a set of unit vectors in
$d$-dimensional Euclidean space such that any two distinct vectors $x$ and $y$ in it satisfy
$|\langle x, y \rangle| = \alpha$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, `Equiangular lines with a fixed angle`,
Annals of Math, 194 (3) 2021, third paragraph of the introduction. -/
structure EquiangularLines (α : ℝ) (d : ℕ) where
  /-- The set of unit vectors in `d`-dimensional Euclidean space. -/
  carrier : Set (EuclideanSpace ℝ (Fin d))
  norm : ∀ x ∈ carrier, ‖x‖ = 1
  angle : carrier.Pairwise fun x y ↦ |⟪x, y⟫| = α

private abbrev Upper (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

private theorem card_upper (d : ℕ) : Fintype.card (Upper d) = d * (d + 1) / 2 := by
  let U : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 ≤ p.2
  let S : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 < p.2
  let L : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.2 < p.1
  let D : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 = p.2
  have hSD : U = S ∪ D := by
    ext p
    simp [U, S, D, le_iff_lt_or_eq]
  have hdisj_SD : Disjoint S D := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S, D, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact hp1.ne hp2
  have hU_eq : U.card = S.card + D.card := by
    rw [hSD, Finset.card_union_of_disjoint hdisj_SD]
  have hSL : S.card = L.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simpa [S, L] using hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      exact ⟨p.swap, by simpa [S, L] using hp, Prod.swap_swap p⟩
  have hUL : U ∪ L = Finset.univ := by
    ext p
    simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt p.1 p.2
  have hdisj_UL : Disjoint U L := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact not_lt_of_ge hp1 hp2
  have hsum : U.card + L.card = d * d := by
    rw [← Finset.card_union_of_disjoint hdisj_UL, hUL, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hD : D.card = d := by
    have : D.card = (Finset.univ : Finset (Fin d)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
      · intro i _
        exact ⟨(i, i), by simp [D], rfl⟩
    simpa [Fintype.card_fin] using this
  have hcard_eq : Fintype.card (Upper d) = U.card := by
    rw [Fintype.card_subtype]
  have h2U : 2 * U.card = d * (d + 1) := by
    calc 2 * U.card = U.card + (S.card + D.card) := by omega
      _ = U.card + L.card + D.card := by rw [hSL]; omega
      _ = d * d + d := by rw [hsum, hD]
      _ = d * (d + 1) := by ring
  omega

private def symSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {A | A.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' h1 h2 := h1.add h2
  smul_mem' c _ h := h.smul c

private def symEquivUpper (d : ℕ) : symSubmodule d ≃ₗ[ℝ] (Upper d → ℝ) where
  toFun A p := A.val p.val.1 p.val.2
  invFun f := ⟨fun r c =>
    if h : r ≤ c then f ⟨(r, c), h⟩ else f ⟨(c, r), le_of_not_ge h⟩, by
    ext r c
    change (if h : c ≤ r then f ⟨(c, r), h⟩ else f ⟨(r, c), le_of_not_ge h⟩) =
      (if h : r ≤ c then f ⟨(r, c), h⟩ else f ⟨(c, r), le_of_not_ge h⟩)
    by_cases h1 : r ≤ c <;> by_cases h2 : c ≤ r
    · have heq : r = c := le_antisymm h1 h2
      subst heq
      simp
    · simp [h1, h2]
    · simp [h1, h2]
    · exact (h1 (le_of_not_ge h2)).elim⟩
  left_inv A := by
    ext r c
    by_cases h : r ≤ c
    · simp [h]
    · simp only [dite_eq_right h]
      exact congrFun (congrFun A.property r) c
  right_inv f := by
    ext p
    simp [p.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finrank_symSubmodule (d : ℕ) :
    Module.finrank ℝ (symSubmodule d) = d * (d + 1) / 2 := by
  rw [(symEquivUpper d).finrank_eq, Module.finrank_pi, card_upper]

private def frob {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ r : Fin d, ∑ c : Fin d, A r c * B r c

private theorem frob_add_left {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℝ) :
    frob (A + B) C = frob A C + frob B C := by
  simp only [frob, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private theorem frob_add_right {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℝ) :
    frob A (B + C) = frob A B + frob A C := by
  simp only [frob, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private theorem frob_smul_left {d : ℕ} (t : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frob (t • A) B = t * frob A B := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  ring

private theorem frob_smul_right {d : ℕ} (t : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frob A (t • B) = t * frob A B := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  ring

private theorem frob_sum_left {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    frob (∑ i ∈ s, f i) B = ∑ i ∈ s, frob (f i) B := by
  classical
  induction s using Finset.induction with
  | empty => simp [frob]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, frob_add_left, ih, Finset.sum_insert hi]

private theorem frob_sum_right {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin d) (Fin d) ℝ) (f : ι → Matrix (Fin d) (Fin d) ℝ) :
    frob A (∑ i ∈ s, f i) = ∑ i ∈ s, frob A (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [frob]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, frob_add_right, ih, Finset.sum_insert hi]

private def rankOneSym {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : symSubmodule d :=
  ⟨fun r c => x r * x c, by ext r c; change x c * x r = x r * x c; ring⟩

private theorem frob_rankOneSym {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    frob (rankOneSym x).val (rankOneSym y).val = ⟪x, y⟫ ^ 2 := by
  have hinner : ⟪x, y⟫ = ∑ r : Fin d, x r * y r := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [hinner, sq, Finset.sum_mul_sum]
  simp only [frob, rankOneSym]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  ring

private theorem frob_rankOneSym_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    frob (rankOneSym x).val (1 : Matrix (Fin d) (Fin d) ℝ) = ‖x‖ ^ 2 := by
  have hnorm : ‖x‖ ^ 2 = ⟪x, x⟫ := (real_inner_self_eq_norm_sq x).symm
  rw [hnorm, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [frob, rankOneSym, Matrix.one_apply, dotProduct, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, star_trivial]

private theorem frob_one_one (d : ℕ) :
    frob (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) = (d : ℝ) := by
  simp [frob, Matrix.one_apply]

/-- **The cosine at equality in Gerzon's bound.** For $d \ge 2$, choose a unit vector on each
of $d(d+1)/2$ distinct lines through the origin in $\mathbb{R}^d$. Suppose that the absolute
inner product of any two different representatives has the same value $\alpha \in [0,1)$.
Then every such pair $v,w$ satisfies $|\langle v,w\rangle| = 1/\sqrt{d+2}$.

Source: The Lemmens–Seidel equality condition as reported in [I. Balla,
*Equiangular lines via matrix projection* (§1, p. 1, and §1.2, pp. 3–4, first paragraph
on p. 4)][balla2025equiangular]. -/
public theorem EquiangularLines.common_angle_at_gerzon_bound :
    ∀ d : ℕ, 2 ≤ d → ∀ α : ℝ, α ∈ Set.Ico 0 1 → ∀ E : EquiangularLines α d,
      E.carrier.ncard = d * (d + 1) / 2 →
        E.carrier.Pairwise fun v w => |⟪v, w⟫| = 1 / Real.sqrt ((d : ℝ) + 2) := by
  intro d hd α hα E hcard
  have hα0 : 0 ≤ α := hα.1
  have hα1 : α < 1 := hα.2
  have hα_sq_lt : α ^ 2 < 1 := by nlinarith
  have hgap_pos : 0 < 1 - α ^ 2 := by linarith
  have hn_pos : 0 < d * (d + 1) / 2 := by
    have : 2 * 3 ≤ d * (d + 1) := Nat.mul_le_mul hd (by omega)
    omega
  set n := d * (d + 1) / 2
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hfin : E.carrier.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let _ : Fintype E.carrier := hfin.fintype
  have hft : Fintype.card E.carrier = n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
  let e : Fin n ≃ E.carrier := (Fintype.equivFinOfCardEq hft).symm
  let v : Fin n → EuclideanSpace ℝ (Fin d) := fun i => (e i).val
  let M : Fin n → symSubmodule d := fun i => rankOneSym (v i)
  have hfrob_eq : ∀ i j : Fin n,
      frob (M i).val (M j).val = if i = j then 1 else α ^ 2 := by
    intro i j
    rw [show (M i).val = (rankOneSym (v i)).val from rfl,
      show (M j).val = (rankOneSym (v j)).val from rfl, frob_rankOneSym]
    split_ifs with hij
    · subst hij
      rw [real_inner_self_eq_norm_sq, E.norm (v i) (e i).property, one_pow]
      norm_num
    · have hvne : v i ≠ v j := fun h => hij (e.injective (Subtype.ext h))
      have habs : |⟪v i, v j⟫| = α := E.angle (e i).property (e j).property hvne
      rw [← sq_abs, habs]
  have hfrob_one : ∀ i : Fin n, frob (M i).val (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    intro i
    rw [show (M i).val = (rankOneSym (v i)).val from rfl, frob_rankOneSym_one,
      E.norm (v i) (e i).property, one_pow]
  have hli : LinearIndependent ℝ M := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hzero : frob (∑ i : Fin n, c i • M i).val (∑ j : Fin n, c j • M j).val = 0 := by
      rw [hc]
      simp [frob]
    have hval_sum : (∑ i : Fin n, c i • M i).val = ∑ i : Fin n, c i • (M i).val := by
      simp
    rw [hval_sum, frob_sum_left] at hzero
    have hquad : ∑ i : Fin n, frob (c i • (M i).val) (∑ j : Fin n, c j • (M j).val) =
        (1 - α ^ 2) * ∑ i : Fin n, c i ^ 2 + α ^ 2 * (∑ i : Fin n, c i) ^ 2 := by
      calc ∑ i : Fin n, frob (c i • (M i).val) (∑ j : Fin n, c j • (M j).val)
          = ∑ i : Fin n, ∑ j : Fin n, c i * c j * frob (M i).val (M j).val := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [frob_smul_left, frob_sum_right, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [frob_smul_right]
            ring
        _ = ∑ i : Fin n, ∑ j : Fin n,
              ((1 - α ^ 2) * (if i = j then c i ^ 2 else 0) + α ^ 2 * (c i * c j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hfrob_eq]
            split_ifs with hij
            · subst hij; ring
            · ring
        _ = (1 - α ^ 2) * ∑ i : Fin n, c i ^ 2 + α ^ 2 * (∑ i : Fin n, c i) ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte, sq, Finset.sum_mul_sum]
    rw [hquad] at hzero
    have hsq_nonneg : 0 ≤ ∑ i : Fin n, c i ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg (c i)
    have hsum_sq_zero : ∑ i : Fin n, c i ^ 2 = 0 := by nlinarith [sq_nonneg (∑ i : Fin n, c i)]
    intro i
    have hi : c i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).mp hsum_sq_zero
        i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hspan : Submodule.span ℝ (Set.range M) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, finrank_symSubmodule])
  let I : symSubmodule d := ⟨1, Matrix.isSymm_one⟩
  have hI_mem : I ∈ Submodule.span ℝ (Set.range M) := by rw [hspan]; trivial
  have hI_repr := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hI_mem
  obtain ⟨c, hc⟩ := hI_repr
  have hc_val : ∑ i : Fin n, c i • (M i).val = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have := congrArg Subtype.val hc
    simpa [I, Submodule.coe_sum, Submodule.coe_smul] using this
  set S := ∑ i : Fin n, c i
  have hS_eq_d : S = (d : ℝ) := by
    have h := congrArg (fun A => frob A (1 : Matrix (Fin d) (Fin d) ℝ)) hc_val
    rw [frob_sum_left, frob_one_one] at h
    simpa [frob_smul_left, hfrob_one, S] using h
  have hrow : ∀ j : Fin n, (1 - α ^ 2) * c j + α ^ 2 * S = 1 := by
    intro j
    have h := congrArg (fun A => frob A (M j).val) hc_val
    rw [frob_sum_left] at h
    have hrhs : frob (1 : Matrix (Fin d) (Fin d) ℝ) (M j).val = 1 := by
      rw [show frob (1 : Matrix (Fin d) (Fin d) ℝ) (M j).val =
          frob (M j).val (1 : Matrix (Fin d) (Fin d) ℝ) by
        simp only [frob]; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ =>
          mul_comm _ _]
      exact hfrob_one j
    rw [hrhs] at h
    have hlhs : ∑ i : Fin n, frob (c i • (M i).val) (M j).val =
        (1 - α ^ 2) * c j + α ^ 2 * S := by
      calc ∑ i : Fin n, frob (c i • (M i).val) (M j).val
          = ∑ i : Fin n, ((1 - α ^ 2) * (if i = j then c i else 0) + α ^ 2 * c i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [frob_smul_left, hfrob_eq]
            split_ifs with hij <;> ring
        _ = (1 - α ^ 2) * c j + α ^ 2 * S := by
            simp [Finset.sum_add_distrib, ← Finset.mul_sum, S]
    linarith
  have hsum_rows : (1 - α ^ 2) * S + (n : ℝ) * (α ^ 2 * S) = (n : ℝ) := by
    have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun j _ => hrow j
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, S] using h
  have h2n : 2 * (n : ℝ) = (d : ℝ) * ((d : ℝ) + 1) := by
    have hnat : 2 * n = d * (d + 1) := by
      have hev : Even (d * (d + 1)) := Nat.even_mul_succ_self d
      rcases hev with ⟨k, hk⟩
      omega
    exact_mod_cast hnat
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hα_sq : α ^ 2 = 1 / ((d : ℝ) + 2) := by
    rw [hS_eq_d] at hsum_rows
    have hfact : (d : ℝ) * ((d : ℝ) - 1) * (((d : ℝ) + 2) * α ^ 2 - 1) = 0 := by
      linear_combination 2 * hsum_rows - (α ^ 2 * (d : ℝ) - 1) * h2n
    have hmul : ((d : ℝ) + 2) * α ^ 2 - 1 = 0 :=
      (mul_eq_zero.mp hfact).resolve_left (by nlinarith)
    have hpos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
    field_simp
    linarith
  have hα_val : α = 1 / Real.sqrt ((d : ℝ) + 2) := by
    have hpos : (0 : ℝ) ≤ (d : ℝ) + 2 := by linarith
    rw [← Real.sqrt_sq hα0, hα_sq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  intro x hx y hy hxy
  rw [E.angle hx hy hxy, hα_val]

end MathlibExt.Combinatorics.EquiangularLinesFixedAngleWanted.EquiangularLinesFixedAngle
