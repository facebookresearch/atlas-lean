/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Combinatorics.SimpleGraph.ErdosStoneEdges
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-dimensional diameter pairs (Erdős Problem 223)

This module defines the ordered unit-pair count and the high-dimensional asymptotic proposition,
and proves both its upper bound and its existence lower bound for every dimension at least four.
The upper bound excludes complete multipartite unit-distance configurations using orthogonal
directions and applies Erdős–Stone. The lower bound distributes points on circles in orthogonal
coordinate planes, with a linear error in the ordered pair count.

Source: T. F. Bloom, Erdős Problems, Problem #223, https://www.erdosproblems.com/223.
K. J. Swanepoel, Unit distances and diameters in Euclidean spaces, Discrete Comput. Geom. 41
(2009), 1–27, §1.2, https://doi.org/10.1007/s00454-008-9082-x.
P. Erdős, On sets of distances of n points in Euclidean space, Magyar Tud. Akad. Mat. Kutató
Int. Közl. 5 (1960), 165–169.
-/

@[expose] public section

namespace MathlibExt.Geometry.DiameterPairsCountErdosProblem223Wanted

open Filter

open Classical in
/-- The number of ordered pairs of distinct points of `A` at distance `1` (twice the number of
unordered pairs). -/
noncomputable def unitPairCount {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  (A.offDiag.filter (fun p => dist p.1 p.2 = 1)).card

/-- Erdős Problem 223, `d ≥ 4` (Erdős): with `p = ⌊d / 2⌋`, the maximum number of pairs at distance
`1` among `n` points of `ℝ^d` of diameter `1` is `((p - 1) / (2p) + o(1)) n²`. -/
def highDimDiameterPairsAsymptotic : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (∀ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = n →
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) = 1 →
      (unitPairCount A : ℝ) ≤ 2 * (((d / 2 : ℕ) - 1 : ℝ) / (2 * (d / 2 : ℕ)) + ε) * n ^ 2) ∧
    ∃ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = n ∧
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) = 1 ∧
      2 * (((d / 2 : ℕ) - 1 : ℝ) / (2 * (d / 2 : ℕ)) - ε) * n ^ 2 ≤ unitPairCount A

open scoped RealInnerProductSpace
private lemma cross_inner {d : ℕ} (a b c e : EuclideanSpace ℝ (Fin d))
    (hac : dist a c = 1) (hae : dist a e = 1)
    (hbc : dist b c = 1) (hbe : dist b e = 1) :
    ⟪a - b, c - e⟫ = 0 := by
  simpa only [vsub_eq_sub] using
    EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq
      (c₁ := b) (c₂ := a) (p₁ := e) (p₂ := c)
      (by rw [dist_comm e b, dist_comm c b, hbe, hbc])
      (by rw [dist_comm e a, dist_comm c a, hae, hac])
private lemma triple_independent {d : ℕ} (f : Fin 3 → EuclideanSpace ℝ (Fin d))
    (hf : Function.Injective f) (b : EuclideanSpace ℝ (Fin d))
    (hb : ∀ j, dist (f j) b = 1) :
    AffineIndependent ℝ f := by
  have hs : EuclideanGeometry.Cospherical (Set.range f) :=
    ⟨b, 1, by rintro _ ⟨j, rfl⟩; exact hb j⟩
  exact hs.affineIndependent (Set.Subset.refl _) hf

private lemma triple_directions {d : ℕ} (f : Fin 3 → EuclideanSpace ℝ (Fin d))
    (hf : Function.Injective f) (b : EuclideanSpace ℝ (Fin d))
    (hb : ∀ j, dist (f j) b = 1) :
    LinearIndependent ℝ ![f 1 - f 0, f 2 - f 0] := by
  have h := (affineIndependent_iff_linearIndependent_vsub ℝ f 0).mp
    (triple_independent f hf b hb)
  let g : Fin 2 → {i : Fin 3 // i ≠ 0} := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
  have hg : Function.Injective g := fun _ _ he => Fin.succ_injective _ (congrArg Subtype.val he)
  convert h.comp g hg using 1
  ext i
  fin_cases i <;> rfl
private lemma gram_pair {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (h : LinearIndependent ℝ ![u, v]) :
    u ≠ 0 ∧ v - (⟪u, v⟫ / ⟪u, u⟫) • u ≠ 0 ∧
      ⟪u, v - (⟪u, v⟫ / ⟪u, u⟫) • u⟫ = 0 := by
  have hu : u ≠ 0 := by simpa using h.ne_zero 0
  have huu : ⟪u, u⟫ ≠ 0 := by
    simpa only [real_inner_self_eq_norm_sq, ne_eq,
      pow_eq_zero_iff (by decide : 2 ≠ 0), norm_eq_zero] using hu
  refine ⟨hu, ?_, ?_⟩
  · intro hz
    have he : (⟪u, v⟫ / ⟪u, u⟫) • u = v := (sub_eq_zero.mp hz).symm
    exact (LinearIndependent.pair_iff' hu).mp h _ he
  · rw [inner_sub_right, inner_smul_right]
    field_simp
    ring

private lemma multipartite_dimension {d k : ℕ} (hk : 2 ≤ k)
    (f : Fin k × Fin 3 → EuclideanSpace ℝ (Fin d))
    (hf : Function.Injective f)
    (hdist : ∀ i j : Fin k, i ≠ j → ∀ a b : Fin 3,
      dist (f (i, a)) (f (j, b)) = 1) : 2 * k ≤ d := by
  classical
  let u : Fin k → EuclideanSpace ℝ (Fin d) := fun i => f (i, 1) - f (i, 0)
  let v : Fin k → EuclideanSpace ℝ (Fin d) := fun i => f (i, 2) - f (i, 0)
  let c : Fin k → ℝ := fun i => ⟪u i, v i⟫ / ⟪u i, u i⟫
  let w : Fin k → EuclideanSpace ℝ (Fin d) := fun i => v i - c i • u i
  have hp : ∀ i, u i ≠ 0 ∧ w i ≠ 0 ∧ ⟪u i, w i⟫ = 0 := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i := by
      let z : Fin k := ⟨0, by omega⟩
      let o : Fin k := ⟨1, by omega⟩
      by_cases hz : z = i
      · refine ⟨o, ?_⟩
        intro h
        have := congrArg Fin.val (h.trans hz.symm)
        dsimp [o, z] at this
        omega
      · exact ⟨z, hz⟩
    have hfi : Function.Injective (fun a : Fin 3 => f (i, a)) := by
      intro a b hab
      exact (Prod.mk.inj (hf hab)).2
    exact gram_pair (u i) (v i)
      (triple_directions (fun a => f (i, a)) hfi (f (j, 0))
        (fun a => hdist i j hj.symm a 0))
  have hcross : ∀ i j, i ≠ j → ∀ a b : Fin 3,
      ⟪f (i, a) - f (i, 0), f (j, b) - f (j, 0)⟫ = 0 := by
    intro i j hij a b
    exact cross_inner _ _ _ _ (hdist i j hij a b) (hdist i j hij a 0)
      (hdist i j hij 0 b) (hdist i j hij 0 0)
  let q : Fin k × Fin 2 → EuclideanSpace ℝ (Fin d) := fun x =>
    if x.2 = 0 then u x.1 else w x.1
  have hq : LinearIndependent ℝ q := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · rintro ⟨i, a⟩
      fin_cases a
      · exact (hp i).1
      · exact (hp i).2.1
    · rintro ⟨i, a⟩ ⟨j, b⟩ hne
      by_cases hij : i = j
      · subst j
        have hab : a ≠ b := fun h => hne (by cases h; rfl)
        fin_cases a <;> fin_cases b
        · exact False.elim (hab rfl)
        · exact (hp i).2.2
        · change ⟪w i, u i⟫ = 0
          rw [real_inner_comm]
          exact (hp i).2.2
        · exact False.elim (hab rfl)
      · have huu : ⟪u i, u j⟫ = 0 := hcross i j hij 1 1
        have huv : ⟪u i, v j⟫ = 0 := hcross i j hij 1 2
        have hvu : ⟪v i, u j⟫ = 0 := hcross i j hij 2 1
        have hvv : ⟪v i, v j⟫ = 0 := hcross i j hij 2 2
        dsimp only [q]
        split_ifs <;> simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left,
          inner_smul_right, huu, huv, hvu, hvv, mul_zero, sub_zero]
  have hcard := hq.fintype_card_le_finrank
  simpa [Fintype.card_prod, finrank_euclideanSpace_fin, Nat.mul_comm] using hcard

open Classical in
private lemma graph_pair_count {d n : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d)))
    (f : Fin n → EuclideanSpace ℝ (Fin d)) (hf : Function.Injective f)
    (hA : ∀ x, x ∈ A ↔ ∃ i, f i = x) (G : SimpleGraph (Fin n))
    (hG : ∀ i j, G.Adj i j ↔ dist (f i) (f j) = 1) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = 1)).card = 2 * G.edgeFinset.card := by
  rw [G.two_mul_card_edgeFinset]
  symm
  apply Finset.card_bij (fun p _ => (f p.1, f p.2))
  · intro p hp
    have hadj : G.Adj p.1 p.2 := by simpa using hp
    have hdist := (hG _ _).mp hadj
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨⟨(hA _).mpr ⟨p.1, rfl⟩, (hA _).mpr ⟨p.2, rfl⟩,
      by intro he; rw [he, dist_self] at hdist; norm_num at hdist⟩, hdist⟩
  · intro p hp q hq he
    exact Prod.ext (hf (congrArg Prod.fst he)) (hf (congrArg Prod.snd he))
  · rintro ⟨a, b⟩ hp
    obtain ⟨hp', hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp'
    obtain ⟨i, rfl⟩ := (hA _).mp ha
    obtain ⟨j, rfl⟩ := (hA _).mp hb
    refine ⟨(i, j), ?_, rfl⟩
    simpa using (hG _ _).mpr hd

open MathlibExt.Combinatorics.SimpleGraph.ErdosStoneEdges in
private theorem upper_bound (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = n →
      ((A.offDiag.filter (fun p => dist p.1 p.2 = 1)).card : ℝ) ≤
        2 * (((d / 2 : ℕ) - 1 : ℝ) / (2 * (d / 2 : ℕ)) + ε) * n ^ 2 := by
  classical
  have hp : 2 ≤ d / 2 := by omega
  have hpR : (0 : ℝ) < (d / 2 : ℕ) := by exact_mod_cast (by omega : 0 < d / 2)
  have hcoef : 2 * (((d / 2 : ℕ) - 1 : ℝ) / (2 * (d / 2 : ℕ)) + ε) =
      1 - 1 / (d / 2 : ℕ) + 2 * ε := by field_simp
  filter_upwards [eventually_completeEquipartiteGraph_isContained_of_card_edgeFinset
      (by omega : 1 ≤ d / 2) 3 (show 0 < 2 * ε from mul_pos (by norm_num) hε)] with n hn
  intro A hcard
  subst n
  let f : Fin A.card → EuclideanSpace ℝ (Fin d) := fun i => A.equivFin.symm i
  have hf : Function.Injective f := Subtype.val_injective.comp A.equivFin.symm.injective
  have hA : ∀ x, x ∈ A ↔ ∃ i, f i = x := by
    intro x
    constructor
    · intro hx
      exact ⟨A.equivFin ⟨x, hx⟩, by simp [f]⟩
    · rintro ⟨i, rfl⟩
      exact (A.equivFin.symm i).property
  let G : SimpleGraph (Fin A.card) :=
    { Adj := fun i j => dist (f i) (f j) = 1
      symm := ⟨fun _ _ h => by rwa [dist_comm]⟩
      loopless := ⟨by intro i h; simp at h⟩ }
  have hcount := graph_pair_count A f hf hA G (fun _ _ => Iff.rfl)
  rw [hcoef]
  by_contra h
  have hbig : (G.edgeFinset.card : ℝ) ≥
      (1 - 1 / (d / 2 : ℕ) + 2 * ε) * A.card ^ 2 / 2 := by
    rw [hcount] at h
    push_cast at h
    linarith
  obtain ⟨g⟩ := hn hbig
  have hg : Function.Injective (fun x => f (g x)) := hf.comp g.injective
  have hdist : ∀ i j : Fin (d / 2 + 1), i ≠ j → ∀ a b : Fin 3,
      dist (f (g (i, a))) (f (g (j, b))) = 1 := by
    intro i j hij a b
    exact g.toHom.map_rel (SimpleGraph.completeEquipartiteGraph_adj.mpr hij)
  have hdim := multipartite_dimension (by omega : 2 ≤ d / 2 + 1)
    (fun x => f (g x)) hg hdist
  omega

private def planeCoord (d p : ℕ) (hd : 2 * p ≤ d) (i : Fin p) (a : Fin 2) : Fin d :=
  ⟨2 * i.val + a.val, by omega⟩
private lemma planeCoord_injective (d p : ℕ) (hd : 2 * p ≤ d) :
    Function.Injective (fun x : Fin p × Fin 2 => planeCoord d p hd x.1 x.2) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hv := congrArg Fin.val h
  change 2 * i.val + a.val = 2 * j.val + b.val at hv
  have hi : i = j := Fin.ext (by omega)
  have hab : a = b := Fin.ext (by omega)
  exact Prod.ext hi hab
private noncomputable def circlePoint (d p : ℕ) (hd : 2 * p ≤ d) (i : Fin p) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single (planeCoord d p hd i 0) (Real.sqrt (1 / 2 - t ^ 2)) +
    EuclideanSpace.single (planeCoord d p hd i 1) t
private lemma circlePoint_inner (d p : ℕ) (hd : 2 * p ≤ d) (i j : Fin p) (t s : ℝ) :
    ⟪circlePoint d p hd i t, circlePoint d p hd j s⟫ =
      if i = j then Real.sqrt (1 / 2 - t ^ 2) * Real.sqrt (1 / 2 - s ^ 2) + t * s
      else 0 := by
  have hcoord (i j : Fin p) (a b : Fin 2) :
      planeCoord d p hd i a = planeCoord d p hd j b ↔ i = j ∧ a = b := by
    constructor
    · intro h
      exact Prod.mk.inj (planeCoord_injective d p hd h)
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases hij : i = j <;> simp [circlePoint, inner_add_left, inner_add_right,
    EuclideanSpace.inner_single_left, hcoord, mul_comm, hij]
private lemma circlePoint_norm (d p : ℕ) (hd : 2 * p ≤ d) (i : Fin p) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : ‖circlePoint d p hd i t‖ ^ 2 = 1 / 2 := by
  have ht : 0 ≤ 1 / 2 - t ^ 2 := by nlinarith
  rw [← real_inner_self_eq_norm_sq, circlePoint_inner]
  simp only [ite_true]
  nlinarith [Real.sq_sqrt ht]
private lemma circlePoint_dist (d p : ℕ) (hd : 2 * p ≤ d) (i j : Fin p) (t s : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    dist (circlePoint d p hd i t) (circlePoint d p hd j s) ≤ 1 ∧
      (i ≠ j → dist (circlePoint d p hd i t) (circlePoint d p hd j s) = 1) := by
  have hn1 := circlePoint_norm d p hd i t ht0 ht1
  have hn2 := circlePoint_norm d p hd j s hs0 hs1
  have hinner := circlePoint_inner d p hd i j t s
  have hsq : dist (circlePoint d p hd i t) (circlePoint d p hd j s) ^ 2 =
      1 - 2 * ⟪circlePoint d p hd i t, circlePoint d p hd j s⟫ := by
    rw [dist_eq_norm, norm_sub_sq_real, hn1, hn2]
    ring
  have hinner0 : 0 ≤ ⟪circlePoint d p hd i t, circlePoint d p hd j s⟫ := by
    rw [hinner]
    split_ifs
    · exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg ht0 hs0)
    · exact le_rfl
  refine ⟨by nlinarith [(dist_nonneg :
    0 ≤ dist (circlePoint d p hd i t) (circlePoint d p hd j s))], ?_⟩
  intro hij
  simp only [hij, ite_false] at hinner
  nlinarith [(dist_nonneg : 0 ≤ dist (circlePoint d p hd i t) (circlePoint d p hd j s))]

private lemma circlePoint_second (d p : ℕ) (hd : 2 * p ≤ d) (i : Fin p) (t : ℝ) :
    circlePoint d p hd i t (planeCoord d p hd i 1) = t := by
  have hne : planeCoord d p hd i 1 ≠ planeCoord d p hd i 0 := by
    intro h
    have := (Prod.mk.inj (planeCoord_injective d p hd h)).2
    norm_num at this
  simp [circlePoint, hne]
private lemma circlePoint_inj (d p : ℕ) (hd : 2 * p ≤ d) (i j : Fin p) (t s : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (he : circlePoint d p hd i t = circlePoint d p hd j s) : i = j ∧ t = s := by
  have hij : i = j := by
    by_contra hij
    have hdist := (circlePoint_dist d p hd i j t s ht0 ht1 hs0 hs1).2 hij
    rw [he, dist_self] at hdist
    norm_num at hdist
  subst j
  refine ⟨rfl, ?_⟩
  have h := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x (planeCoord d p hd i 1)) he
  simpa only [circlePoint_second] using h
private lemma residue_fiber_card (n p a : ℕ) (hp : 0 < p) :
    ((Finset.univ : Finset (Fin n)).filter (fun j => j.val % p = a % p)).card ≤ n / p + 1 := by
  classical
  change ((Finset.univ : Finset (Fin n)).filter (fun j => j.val ≡ a [MOD p])).card ≤ n / p + 1
  rw [Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun j => if j ≡ a [MOD p] then 1 else 0) n,
    ← Finset.card_filter, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card n hp a]
  split <;> omega

private lemma residue_degree_bound (n p : ℕ) (hp : 0 < p) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : ∀ i j, i.val % p ≠ j.val % p → G.Adj i j) (i : Fin n) :
    n ≤ G.degree i + (n / p + 1) := by
  classical
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun j => j.val % p = i.val % p)
  have hsame := residue_fiber_card n p i.val hp
  have hdiff : ((Finset.univ : Finset (Fin n)).filter
      (fun j => ¬j.val % p = i.val % p)).card ≤ G.degree i := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    apply Finset.card_le_card
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG i j (fun he => h he.symm)⟩
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega
private theorem lower_bound (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = n ∧
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) = 1 ∧
      2 * (((d / 2 : ℕ) - 1 : ℝ) / (2 * (d / 2 : ℕ)) - ε) * n ^ 2 ≤
        ((A.offDiag.filter (fun p => dist p.1 p.2 = 1)).card : ℝ) := by
  classical
  let p := d / 2
  have hp : 2 ≤ p := by dsimp [p]; omega
  have hp0 : 0 < p := by omega
  have hpd : 2 * p ≤ d := by dsimp [p]; omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ⌈1 / (2 * ε)⌉₊] with n hn hnε
  have hden : (0 : ℝ) < 2 * (n + 1 : ℕ) := by positivity
  let part : Fin n → Fin p := fun j => ⟨j.val % p, Nat.mod_lt _ hp0⟩
  let t : Fin n → ℝ := fun j => (j.val : ℝ) / (2 * (n + 1 : ℕ))
  have ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1 / 2 := by
    intro j
    have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
    refine ⟨div_nonneg (Nat.cast_nonneg _) hden.le, ?_⟩
    apply (div_le_iff₀ hden).mpr
    push_cast
    linarith
  let f : Fin n → EuclideanSpace ℝ (Fin d) := fun j => circlePoint d p hpd (part j) (t j)
  have hf : Function.Injective f := by
    intro i j he
    have hij := (circlePoint_inj d p hpd (part i) (part j) (t i) (t j)
      (ht i).1 (ht i).2 (ht j).1 (ht j).2 he).2
    have hval : (i.val : ℝ) = j.val := by
      apply (div_left_inj₀ hden.ne').mp
      exact hij
    exact Fin.ext (by exact_mod_cast hval)
  let A := Finset.univ.image f
  have hA : ∀ x, x ∈ A ↔ ∃ i, f i = x := by
    intro x
    simp [A]
  have hcountA : A.card = n := by rw [Finset.card_image_of_injective _ hf]; simp
  have hdist : ∀ i j, dist (f i) (f j) ≤ 1 ∧
      (i.val % p ≠ j.val % p → dist (f i) (f j) = 1) := by
    intro i j
    have h := circlePoint_dist d p hpd (part i) (part j) (t i) (t j)
      (ht i).1 (ht i).2 (ht j).1 (ht j).2
    refine ⟨h.1, fun hij => h.2 ?_⟩
    exact fun he => hij (congrArg Fin.val he)
  have hdiam_le : Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) ≤ 1 := by
    apply Metric.diam_le_of_forall_dist_le (by norm_num)
    intro x hx y hy
    obtain ⟨i, rfl⟩ := (hA x).mp hx
    obtain ⟨j, rfl⟩ := (hA y).mp hy
    exact (hdist i j).1
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  have hzo : dist (f z) (f o) = 1 := (hdist z o).2 (by
    dsimp [z, o]
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)]
    omega)
  have hdiam : Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
    apply le_antisymm hdiam_le
    rw [← hzo]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      ((hA _).mpr ⟨z, rfl⟩) ((hA _).mpr ⟨o, rfl⟩)
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => dist (f i) (f j) = 1
      symm := ⟨fun _ _ h => by rwa [dist_comm]⟩
      loopless := ⟨by intro i h; simp at h⟩ }
  have hcount := graph_pair_count A f hf hA G (fun _ _ => Iff.rfl)
  have hdegrees : n * n ≤ 2 * G.edgeFinset.card + n * (n / p + 1) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun _ => n) (g := fun i => G.degree i + (n / p + 1))
      (fun i _ => residue_degree_bound n p hp0 G (fun i j hij => (hdist i j).2 hij) i)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id, Nat.mul_add, Nat.mul_one,
      G.sum_degrees_eq_twice_card_edges] using h
  have hreal : (n : ℝ) ^ 2 ≤
      ((A.offDiag.filter (fun p => dist p.1 p.2 = 1)).card : ℝ) + n * ((n / p : ℕ) + 1) := by
    rw [hcount, sq]
    exact_mod_cast hdegrees
  have hdiv : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p := Nat.cast_div_le
  have hεn : 1 ≤ 2 * ε * n := by
    have h := Nat.ceil_le.mp hnε
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      (div_le_iff₀ (mul_pos (by norm_num) hε)).mp h
  have hcoef : 2 * (((d / 2 : ℕ) - 1 : ℝ) / (2 * (d / 2 : ℕ)) - ε) =
      1 - 1 / p - 2 * ε := by
    change 2 * (((p : ℝ) - 1) / (2 * p) - ε) = 1 - 1 / p - 2 * ε
    field_simp [hpR.ne']
  refine ⟨A, hcountA, hdiam, ?_⟩
  rw [hcoef]
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hbound : n * ((n / p : ℕ) + 1 : ℝ) ≤ n * ((n : ℝ) / p + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [hdiv]) hnn
  have hstep : (n : ℝ) ^ 2 ≤
      ((A.offDiag.filter (fun p => dist p.1 p.2 = 1)).card : ℝ) + n * ((n : ℝ) / p + 1) :=
    by linarith [hreal, hbound]
  have hεn2 : (n : ℝ) ≤ 2 * ε * n ^ 2 := by nlinarith
  have hid : n * ((n : ℝ) / p) = (1 / (p : ℝ)) * n ^ 2 := by ring
  nlinarith

/-- **Erdős problem 223 in dimension $d \ge 4$.** This result proves the proposition stated as
[Erdős problem 223 in dimension $d \ge 4$: asymptotic count](high-dim-diameter-pairs-asymptotic.md).
Precisely, for every $d \ge 4$, with $p = \lfloor d/2 \rfloor$, and every $\varepsilon > 0$, there
is $N$ such that for every $n \ge N$:

- every set $A \subset \mathbb{R}^d$ of exactly $n$ points with diameter $1$ has at most
  $\left(\frac{p - 1}{2p} + \varepsilon\right) n^2$ unordered pairs of points at distance $1$; and
- some set $A \subset \mathbb{R}^d$ of exactly $n$ points with diameter $1$ has at least
  $\left(\frac{p - 1}{2p} - \varepsilon\right) n^2$ such pairs.

That is, the largest number of pairs at distance $1$ among $n$ points of diameter $1$ in
$\mathbb{R}^d$ is $\left(\frac{p-1}{2p} + o(1)\right) n^2$ as $n \to \infty$.

Sources:
- T. F. Bloom, Erdős Problems, Problem #223. https://www.erdosproblems.com/223
- K. J. Swanepoel, Unit distances and diameters in Euclidean spaces, Discrete Comput. Geom. 41 (2009), 1–27, §1.2. https://doi.org/10.1007/s00454-008-9082-x
- P. Erdős, On sets of distances of $n$ points in Euclidean space, Magyar Tud. Akad. Mat. Kutató
  Int. Közl. 5 (1960), 165–169. -/
public theorem highDimDiameterPairsAsymptotic_holds : highDimDiameterPairsAsymptotic := by
  intro d hd ε hε
  filter_upwards [upper_bound d hd ε hε, lower_bound d hd ε hε] with n hu hl
  exact ⟨fun A hcard _ => hu A hcard, hl⟩


end MathlibExt.Geometry.DiameterPairsCountErdosProblem223Wanted
