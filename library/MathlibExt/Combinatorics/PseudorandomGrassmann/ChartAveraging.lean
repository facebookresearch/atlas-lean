/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PseudorandomGrassmann.Chart
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import MathlibExt.Combinatorics.PseudorandomGrassmann.ShortcodeFourier
public import MathlibExt.Combinatorics.SimpleGraph.EdgeExpansion
import MathlibExt.Combinatorics.PseudorandomGrassmann.EdgeSymmetry
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Uniform vertices and ordered edges in random charts

Postcomposition with an ambient automorphism permutes the splittings. For a fixed vertex or
ordered edge in the linear-map chart this permutation identifies any two fibers of evaluation.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap Finset
open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local notation "Vec " n:arg => (Fin n → 𝔽₂)
local notation "SplitV" => fun (k p q : ℕ) ↦ ((Vec p × Vec q) ≃ₗ[𝔽₂] Vec k)

/-- **Pullback of a vertex indicator to graph coordinates.** For a vertex set $S$ in
$\mathrm{Gr}(k,p)$ and a splitting $e:\mathbb F_2^p\times\mathbb F_2^q\to\mathbb F_2^k$,
the pullback at a map $T$ is one when the image of its graph belongs to $S$ and zero otherwise.

Source: [B. Barak, P. K. Kothari and D. Steurer, *Small-Set Expansion in Shortcode Graph and
the 2-to-2 Conjecture* (§3.1, Lemma 3.6)][barak2018shortcode]. -/
noncomputable def chartIndicator {k p q : ℕ} (S : Finset (GrVertex k p)) (e : SplitV k p q)
    (T : Vec p →ₗ[𝔽₂] Vec q) : ℝ := by
  classical
  exact if chartVertex e T ∈ S then 1 else 0

private lemma expect_of_equipotent_fibers {I B : Type*} [Fintype I] [Nonempty I] [Fintype B]
    (f : I → B) (g : B → ℝ) (hf : ∀ b c, ∃ e : I ≃ I, ∀ x, f x = b ↔ f (e x) = c) :
    (𝔼 x, g (f x)) = 𝔼 b, g b := by
  classical
  let i := Classical.choice ‹Nonempty I›
  let n := Fintype.card {x // f x = f i}
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨⟨i, rfl⟩⟩
  have hcard (b : B) : Fintype.card {x // f x = b} = n := by
    obtain ⟨e, he⟩ := hf b (f i)
    exact Fintype.card_congr (e.subtypeEquiv he)
  have hc := (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm
  simp only [Fintype.card_sigma, hcard, sum_const, card_univ, smul_eq_mul] at hc
  have hsum (b : B) : (∑ x : {x // f x = b}, g (f x.val)) = (n : ℝ) * g b := by
    calc
      _ = ∑ _x : {x // f x = b}, g b := sum_congr rfl fun x _ ↦ congrArg g x.property
      _ = _ := by simp [hcard]
  simp only [Fintype.expect_eq_sum_div_card]
  rw [← Fintype.sum_fiberwise f (fun x ↦ g (f x)), hc, Nat.cast_mul]
  simp_rw [hsum, ← Finset.mul_sum]
  have hpos : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private def rechart {k p q : ℕ} (g : Vec k ≃ₗ[𝔽₂] Vec k) : SplitV k p q ≃ SplitV k p q where
  toFun e := e.trans g
  invFun e := e.trans g.symm
  left_inv e := by ext; simp
  right_inv e := by ext; simp

private lemma rechart_eq_iff {k p q : ℕ} {e : SplitV k p q} {T : Vec p →ₗ[𝔽₂] Vec q}
    {L M : GrVertex k p} {g : Vec k ≃ₗ[𝔽₂] Vec k} (hg : L.val.map g.toLinearMap = M.val) :
    chartVertex e T = L ↔ chartVertex (e.trans g) T = M := by
  rw [Subtype.ext_iff, Subtype.ext_iff]
  change T.graph.map e.toLinearMap = L.val ↔
    T.graph.map (g.toLinearMap.comp e.toLinearMap) = M.val
  rw [Submodule.map_comp, ← hg, (Submodule.map_injective_of_injective g.injective).eq_iff]

private abbrev Dart (k p : ℕ) :=
  {z : GrVertex k p × GrVertex k p // (Gr k p).Adj z.1 z.2}

private def imageDart {k p q : ℕ} (e : SplitV k p q) (T H : Vec p →ₗ[𝔽₂] Vec q)
    (h : finrank 𝔽₂ (range H) = 1) : Dart k p :=
  ⟨(chartVertex e T, chartVertex e (T + H)),
    ((chartVertex_adj_iff e (T := T + H) (U := T)).mpr (by rwa [add_sub_cancel_left])).symm⟩

private lemma expect_chart_vertex {k p q : ℕ} [Fintype (SplitV k p q)] [Nonempty (SplitV k p q)]
    (T : Vec p →ₗ[𝔽₂] Vec q) (f : GrVertex k p → ℝ) :
    (𝔼 e, f (chartVertex e T)) = 𝔼 L, f L := by
  apply expect_of_equipotent_fibers
  intro L M
  obtain ⟨g, hg⟩ := exists_linearEquiv_map_vertex L M
  exact ⟨rechart g, fun e ↦ rechart_eq_iff (e := e) (T := T) hg⟩

open Classical in
private lemma expect_chart_edge {k r q : ℕ} [Fintype (SplitV k (r + 1) q)]
    [Nonempty (SplitV k (r + 1) q)] (T H : Vec (r + 1) →ₗ[𝔽₂] Vec q)
    (h : finrank 𝔽₂ (range H) = 1) (f : Dart k (r + 1) → ℝ) :
    (𝔼 e, f (imageDart e T H h)) = 𝔼 d, f d := by
  apply expect_of_equipotent_fibers
  intro d d'
  obtain ⟨g, hg₁, hg₂⟩ := exists_linearEquiv_map_edge d.property d'.property
  refine ⟨rechart g, fun e ↦ ?_⟩
  rw [Subtype.ext_iff, Subtype.ext_iff, Prod.ext_iff, Prod.ext_iff]
  exact and_congr (rechart_eq_iff (e := e) (T := T) hg₁)
    (rechart_eq_iff (e := e) (T := T + H) hg₂)

open Classical in
private lemma dart_sum {k p : ℕ} (S R : Finset (GrVertex k p)) :
    (∑ d : Dart k p, if d.val.1 ∈ S ∧ d.val.2 ∈ R then (1 : ℝ) else 0) =
      ((Gr k p).interedges S R).card := by
  classical
  let G := Gr k p
  let e : {d : Dart k p // d.val.1 ∈ S ∧ d.val.2 ∈ R} ≃ ↥(G.interedges S R) := {
    toFun d := ⟨d.val.val, G.mem_interedges_iff.mpr ⟨d.property.1, d.property.2, d.val.property⟩⟩
    invFun z := by
      obtain ⟨hs, hr, ha⟩ := G.mem_interedges_iff.mp z.property
      exact ⟨⟨z.val, ha⟩, hs, hr⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [sum_boole, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_coe]

open Classical in
private lemma count_starts {k p : ℕ} (S : Finset (GrVertex k p)) (L : GrVertex k p) :
    ((Gr k p).interedges S univ).card = S.card * (Gr k p).degree L := by
  classical
  let G := Gr k p
  rw [SimpleGraph.interedges, Rel.interedges_eq_biUnion, card_biUnion]
  · apply (sum_congr rfl (g := fun _ ↦ G.degree L) ?_).trans
    · simp [G]
    intro u _
    rw [card_map, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
    exact gr_degree_eq u L
  · intro u _ v _ huv
    rw [Function.onFun, disjoint_left]
    rintro z hz hz'
    obtain ⟨y, _, hy⟩ := mem_map.mp hz
    obtain ⟨y', _, hy'⟩ := mem_map.mp hz'
    exact huv (congrArg Prod.fst (hy.trans hy'.symm))

open Classical in
private lemma edge_mean {k p : ℕ} (S : Finset (GrVertex k p)) (hS : S.Nonempty)
    [Nonempty (Dart k p)] :
    (𝔼 d : Dart k p, if d.val.1 ∈ S ∧ d.val.2 ∈ S then (1 : ℝ) else 0) =
      (1 - (Φ (Gr k p) S hS : ℝ)) * (S.card / (Fintype.card (GrVertex k p) : ℝ)) := by
  classical
  let G := Gr k p
  let v := hS.choose
  have ht := dart_sum (univ : Finset (GrVertex k p)) univ
  simp only [mem_univ, and_self, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul, mul_one] at ht
  have hall := count_starts (univ : Finset (GrVertex k p)) v
  rw [card_univ] at hall
  have hD : (0 : ℝ) < G.degree v := by
    obtain ⟨d⟩ := ‹Nonempty (Dart k p)›
    exact_mod_cast (gr_degree_eq d.val.1 v ▸ d.property.degree_pos_left : 0 < G.degree v)
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hv : (0 : ℝ) < Fintype.card (GrVertex k p) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  have hu : G.interedges S S ∪ G.interedges S Sᶜ = G.interedges S univ := by
    ext z
    simp only [mem_union, G.mem_interedges_iff, mem_compl, mem_univ, true_and]
    tauto
  have hc := G.interedges_disjoint_right S (disjoint_compl_right (a := S))
  have hp := card_union_of_disjoint hc
  rw [hu, count_starts S v] at hp
  rw [Fintype.expect_eq_sum_div_card, dart_sum, ht, hall, Nat.cast_mul, Φ, Rat.cast_div,
    Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast]
  change _ / (_ * (G.degree v : ℝ)) = (1 - _ / ((G.degree v : ℝ) * _)) * _
  have hr : (S.card : ℝ) * G.degree v = (G.interedges S S).card + (G.interedges S Sᶜ).card := by
    exact_mod_cast hp
  field_simp
  have hin : ((G.interedges S S).card : ℝ) =
      (G.degree v : ℝ) * S.card - (G.interedges S Sᶜ).card := by linarith only [hr]
  convert! hin using 4
  ext z
  simp [SimpleGraph.mem_interedges_iff, G]

local notation "HomV" => fun (p q : ℕ) ↦ (Vec p →ₗ[𝔽₂] Vec q)
private abbrev Move (p q : ℕ) := {H : HomV p q // finrank 𝔽₂ (range H) = 1}

private lemma exists_move (r m : ℕ) : Nonempty (Move (r + 1) (m + 1)) := by
  let a : Vec (r + 1) →ₗ[𝔽₂] 𝔽₂ := LinearMap.proj 0
  let b : Vec (m + 1) := fun _ ↦ 1
  have ha : a ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (fun _ ↦ 1)
    exact one_ne_zero (show (1 : 𝔽₂) = 0 from he)
  have hb : b ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0 : (1 : 𝔽₂) = 0)
  exact ⟨rankOneFactorsEquiv (r + 1) (m + 1) (⟨a, ha⟩, ⟨b, hb⟩)⟩

private lemma coeff_zero_eq_mean {p q : ℕ} [Fintype (HomV p q)] (f : HomV p q → ℝ) :
    shortcodeCoeff f 0 = 𝔼 T, f T := by
  have hc : Fintype.card (HomV p q) = 2 ^ (p * q) := by
    rw [Fintype.card_congr ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := Vec q) 𝔽₂).symm.toEquiv]
    simp [← pow_mul, Nat.mul_comm]
  simp [shortcodeCoeff, traceSign, finsum_eq_sum_of_fintype, Fintype.expect_eq_sum_div_card, hc]

private lemma walk_eq_mean {p q : ℕ} [Fintype (Move p q)] (f : HomV p q → ℝ) (T : HomV p q) :
    shortcodeWalk f T = 𝔼 H : Move p q, f (T + H.val) := by
  simp only [shortcodeWalk, finsum_eq_sum_of_fintype, Fintype.expect_eq_sum_div_card,
    Nat.card_eq_fintype_card]

private lemma chart_density_mean {k p q : ℕ} [Fintype (SplitV k p q)]
    [Nonempty (SplitV k p q)] (S : Finset (GrVertex k p)) :
    (𝔼 e : SplitV k p q, shortcodeCoeff (chartIndicator S e) 0) =
      S.card / (Fintype.card (GrVertex k p) : ℝ) := by
  classical
  let instMaps := Fintype.ofEquiv (Fin p → Vec q)
    ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := Vec q) 𝔽₂).toEquiv
  let f (L : GrVertex k p) := if L ∈ S then (1 : ℝ) else 0
  simp_rw [coeff_zero_eq_mean]
  change (𝔼 e : SplitV k p q, 𝔼 T : HomV p q, f (chartVertex e T)) = _
  rw [Finset.expect_comm]
  simp_rw [expect_chart_vertex, Fintype.expect_const, Fintype.expect_eq_sum_div_card]
  simp [f]

open Classical in
private lemma chart_energy_mean {k r q : ℕ} [Fintype (SplitV k (r + 1) q)]
    [Nonempty (SplitV k (r + 1) q)] [Fintype (HomV (r + 1) q)]
    [Nonempty (Move (r + 1) q)] (S : Finset (GrVertex k (r + 1))) :
    (𝔼 e : SplitV k (r + 1) q, 𝔼 T, chartIndicator S e T * shortcodeWalk (chartIndicator S e) T) =
      𝔼 d : Dart k (r + 1), if d.val.1 ∈ S ∧ d.val.2 ∈ S then (1 : ℝ) else 0 := by
  classical
  let f (d : Dart k (r + 1)) : ℝ := if d.val.1 ∈ S ∧ d.val.2 ∈ S then 1 else 0
  have hprod (e : SplitV k (r + 1) q) (T : HomV (r + 1) q) (H : Move (r + 1) q) :
      chartIndicator S e T * chartIndicator S e (T + H.val) =
        f (imageDart e T H.val H.property) := by
    simp only [chartIndicator, f, imageDart]
    split_ifs <;> simp_all
  simp_rw [walk_eq_mean, Finset.mul_expect, hprod]
  rw [Finset.expect_comm]
  apply (Finset.expect_congr rfl (g := fun _ ↦ 𝔼 d, f d) ?_).trans (Fintype.expect_const _)
  intro T _
  rw [Finset.expect_comm]
  simp_rw [expect_chart_edge, Fintype.expect_const]

private lemma select_weighted {I : Type*} [Fintype I] [Nonempty I] (w b : I → ℝ) (η : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, b i ≤ w i) (hp : 0 < 𝔼 i, w i)
    (hm : η * (𝔼 i, w i) ≤ 𝔼 i, b i) : ∃ i, 0 < w i ∧ η * w i ≤ b i := by
  by_contra! hn
  obtain ⟨j, hj, hj'⟩ := exists_lt_of_lt_expect univ_nonempty hp
  have hle (i : I) (_hi : i ∈ univ) : b i ≤ η * w i := by
    rcases (hw i).eq_or_lt with hi | hi
    · simpa [← hi] using hz i
    · exact (hn i hi).le
  have hlt := expect_lt_expect hle ⟨j, hj, hn j hj'⟩
  exact (not_lt_of_ge hm) (hlt.trans_eq (mul_expect univ w η).symm)

open Classical in
/-- **A chart retains at least the Grassmann internal-edge probability.** Let $k=p+q$ with
$p,q>0$, let $S$ be a nonempty subset of $\mathrm{Gr}(k,p)$, and let $\alpha$ bound the ratio
of the number of oriented edges from $S$ to its complement to the product of the common degree
and $|S|$. Some linear chart has pullback indicator $f$ of positive mean $\mu$ and satisfies
$\mathbb E_T[f(T)Kf(T)]\ge(1-\alpha)\mu$, where $K$ takes a uniform nonzero rank-one step.
No upper bound on the size of $S$ is needed.

Source: [B. Barak, P. K. Kothari and D. Steurer, *Small-Set Expansion in Shortcode Graph and
the 2-to-2 Conjecture* (§3.1, Lemma 3.6; exact averaging derived here)][barak2018shortcode]. -/
theorem exists_chart_retention {k p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hk : p + q = k)
    (S : Finset (GrVertex k p)) (hS : S.Nonempty) (α : ℝ)
    (hα : (Φ (Gr k p) S hS : ℝ) ≤ α) :
    ∃ e : SplitV k p q, 0 < shortcodeCoeff (chartIndicator S e) 0 ∧
        (1 - α) * shortcodeCoeff (chartIndicator S e) 0 ≤
          (∑ᶠ T, chartIndicator S e T * shortcodeWalk (chartIndicator S e) T) / 2 ^ (p * q) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  let p := r + 1
  let q := m + 1
  let E := SplitV k p q
  let instCharts : Fintype E := Fintype.ofInjective (fun e : E ↦ (e : Vec p × Vec q → Vec k))
    DFunLike.coe_injective
  let instChartsInhabited : Nonempty E := ⟨LinearEquiv.ofFinrankEq (R := 𝔽₂) _ _
    (by simpa only [finrank_prod, finrank_fin_fun] using hk)⟩
  let instMaps := Fintype.ofEquiv (Fin p → Vec q)
    ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := Vec q) 𝔽₂).toEquiv
  let instMoves : Nonempty (Move p q) := exists_move r m
  let H := Classical.choice instMoves
  let instDarts : Nonempty (Dart k p) := ⟨imageDart (Classical.choice instChartsInhabited) 0 H H.2⟩
  let f (e : E) := chartIndicator S e
  let w (e : E) := shortcodeCoeff (f e) 0
  let b (e : E) := 𝔼 T, f e T * shortcodeWalk (f e) T
  have hw (e : E) : 0 ≤ w e := by
    rw [show w e = _ from coeff_zero_eq_mean (f e)]
    exact expect_nonneg fun T _ ↦ by unfold f chartIndicator; split <;> norm_num
  have hb (e : E) : b e ≤ w e := by
    rw [show w e = _ from coeff_zero_eq_mean (f e)]
    apply expect_le_expect
    intro T _
    have hle : shortcodeWalk (f e) T ≤ 1 := by
      rw [walk_eq_mean]
      exact expect_le univ_nonempty fun _ _ ↦ by unfold f chartIndicator; split <;> norm_num
    rcases (show f e T = 0 ∨ f e T = 1 by unfold f chartIndicator; split <;> simp) with h | h
    · simp [h]
    · simpa [h] using hle
  have hwmean : (𝔼 e : E, w e) = S.card / (Fintype.card (GrVertex k p) : ℝ) := chart_density_mean S
  have hv : 0 < (S.card / (Fintype.card (GrVertex k p) : ℝ)) := by
    apply div_pos
    · exact_mod_cast hS.card_pos
    · exact_mod_cast Fintype.card_pos_iff.mpr ⟨hS.choose⟩
  have hm : (1 - α) * (𝔼 e : E, w e) ≤ 𝔼 e : E, b e := by
    rw [hwmean, show (𝔼 e : E, b e) = _ from chart_energy_mean (q := q) S, edge_mean S hS]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hα 1) hv.le
  obtain ⟨e, he, he'⟩ := select_weighted w b (1 - α) hw hb (hwmean.symm ▸ hv) hm
  refine ⟨e, he, ?_⟩
  have hc : Fintype.card (HomV p q) = 2 ^ (p * q) := by
    rw [Fintype.card_congr ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := Vec q) 𝔽₂).symm.toEquiv]
    simp [← pow_mul, Nat.mul_comm]
  change (1 - α) * w e ≤ (𝔼 T : HomV p q, f e T * shortcodeWalk (f e) T) at he'
  rw [Fintype.expect_eq_sum_div_card, hc, Nat.cast_pow, Nat.cast_ofNat] at he'
  simpa only [finsum_eq_sum_of_fintype] using he'

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
