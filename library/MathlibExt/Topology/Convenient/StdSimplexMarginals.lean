/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.StdSimplex
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Chains in a product of two simplices

A monotone map `Fin (q + 1) →o Fin (n + 1) × Fin (m + 1)` sends each point of the real standard
simplex on `Fin (q + 1)` to a point of the simplex on `Fin (n + 1) × Fin (m + 1)`. A point obtained
in this way is determined by its two marginals (`Convexity.StdSimplex.map_prod_eq_of_marginals`).
A family of functions on simplices, indexed by such monotone maps and compatible with monotone
reindexing, takes equal values at two points with the same image
(`Convexity.StdSimplex.eq_of_map_eq`).
-/

set_option autoImplicit false

public section

namespace Convexity.StdSimplex

section cumulative

variable {X Y : Type*} [Fintype X] [Fintype Y] [PartialOrder Y] [DecidableLE Y]

private lemma sum_map_le (f : X → Y) (v : StdSimplex ℝ X) (y : Y) :
    ∑ z ∈ Finset.univ.filter (fun z => z ≤ y), (v.map f).weights z =
      ∑ t ∈ Finset.univ.filter (fun t => f t ≤ y), v.weights t := by
  classical
  simp only [weights_map_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun t => f t ≤ y))
    (t := Finset.univ.filter (fun z => z ≤ y)) (g := f) (fun t ht => by simpa using ht)]
  refine Finset.sum_congr rfl fun z hz => Finset.sum_congr ?_ fun _ _ => rfl
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact ⟨fun h => ⟨h ▸ hz, h⟩, fun h => h.2⟩

private lemma ext_of_sum_le {f g : StdSimplex ℝ Y}
    (h : ∀ y, ∑ z ∈ Finset.univ.filter (fun z => z ≤ y), f.weights z =
      ∑ z ∈ Finset.univ.filter (fun z => z ≤ y), g.weights z) : f = g := by
  classical
  apply weights_inj.mp
  ext y
  induction y using (inferInstance : WellFoundedLT Y).induction with
  | ind y ih =>
    have hs : Finset.univ.filter (fun z => z ≤ y) =
        insert y (Finset.univ.filter (fun z => z < y)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    have hy := h y
    rw [hs, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_congr rfl fun z hz => ih z (by simpa using hz)] at hy
    exact add_right_cancel hy

end cumulative

variable {q q' n m : ℕ}

private lemma sum_le_prod (a : Fin (q + 1) → Fin (n + 1)) (b : Fin (q + 1) → Fin (m + 1))
    (ha : Monotone a) (hb : Monotone b) (v : StdSimplex ℝ (Fin (q + 1))) (i : Fin (n + 1))
    (j : Fin (m + 1)) :
    ∑ t ∈ Finset.univ.filter (fun t => (a t, b t) ≤ (i, j)), v.weights t =
      min (∑ t ∈ Finset.univ.filter (fun t => a t ≤ i), v.weights t)
        (∑ t ∈ Finset.univ.filter (fun t => b t ≤ j), v.weights t) := by
  by_cases h : ∀ t, a t ≤ i → b t ≤ j
  · have hs : Finset.univ.filter (fun t => (a t, b t) ≤ (i, j)) =
        Finset.univ.filter (fun t => a t ≤ i) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk_le_mk]
      exact ⟨fun h => h.1, fun h' => ⟨h', h t h'⟩⟩
    rw [hs, min_eq_left]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => v.weights_nonneg _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact h t ht
  · push Not at h
    obtain ⟨t, h₁, h₂⟩ := h
    have h' : ∀ s, b s ≤ j → a s ≤ i := fun s hs => by
      refine (ha (le_of_not_ge fun hts => ?_)).trans h₁
      exact absurd ((hb hts).trans hs) (not_le.mpr h₂)
    have hs : Finset.univ.filter (fun t => (a t, b t) ≤ (i, j)) =
        Finset.univ.filter (fun t => b t ≤ j) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk_le_mk]
      exact ⟨fun h => h.2, fun hj => ⟨h' t hj, hj⟩⟩
    rw [hs, min_eq_right]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => v.weights_nonneg _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact h' t ht

/- A point of the simplex on `Fin (n + 1) × Fin (m + 1)` which is the image of a point of a
simplex under a pair of monotone maps is determined by its two marginals. -/
theorem map_prod_eq_of_marginals {a : Fin (q + 1) → Fin (n + 1)} {b : Fin (q + 1) → Fin (m + 1)}
    (ha : Monotone a) (hb : Monotone b) {v : StdSimplex ℝ (Fin (q + 1))}
    {a' : Fin (q' + 1) → Fin (n + 1)} {b' : Fin (q' + 1) → Fin (m + 1)}
    (ha' : Monotone a') (hb' : Monotone b') {v' : StdSimplex ℝ (Fin (q' + 1))}
    (h₁ : v.map a = v'.map a') (h₂ : v.map b = v'.map b') :
    v.map (fun t => (a t, b t)) = v'.map (fun t => (a' t, b' t)) := by
  refine ext_of_sum_le fun ⟨i, j⟩ => ?_
  refine (sum_map_le (fun t => (a t, b t)) v (i, j)).trans (Eq.trans ?_
    (sum_map_le (fun t => (a' t, b' t)) v' (i, j)).symm)
  refine (sum_le_prod a b ha hb v i j).trans (Eq.trans ?_ (sum_le_prod a' b' ha' hb' v' i j).symm)
  rw [← sum_map_le a, ← sum_map_le b, ← sum_map_le a', ← sum_map_le b', h₁, h₂]

private lemma exists_support_enum (v : StdSimplex ℝ (Fin (q + 1))) :
    ∃ (r : ℕ) (j : Fin (r + 1) →o Fin (q + 1)) (w : StdSimplex ℝ (Fin (r + 1))),
      w.map j = v ∧ ∀ t, 0 < v.weights (j t) := by
  classical
  let J := v.weights.support
  have hJ : J.Nonempty := v.support_weights_nonempty
  obtain ⟨r, hr⟩ : ∃ r, J.card = r + 1 := ⟨J.card - 1, by have := hJ.card_pos; omega⟩
  let j := J.orderEmbOfFin hr
  have hj : Set.range j = J := J.range_orderEmbOfFin hr
  obtain ⟨w, hw⟩ := (mem_range_map_iff j v).mpr fun t ht => by
    rw [hj] at ht
    simpa [J] using ht
  refine ⟨r, j.toOrderHom, w, hw, fun t => ?_⟩
  have : j t ∈ (J : Set (Fin (q + 1))) := hj ▸ ⟨t, rfl⟩
  exact lt_of_le_of_ne (v.weights_nonneg _) (Ne.symm (Finsupp.mem_support_iff.mp this))

/- Let `φ q x` be functions on the simplices on `Fin (q + 1)`, indexed by the monotone maps `x`
from `Fin (q + 1)` to `Fin (n + 1) × Fin (m + 1)`, such that `φ q (x ∘ θ) v = φ q' x (v.map θ)` for
every monotone `θ`. Then `φ q x v` only depends on the point `v.map x`. -/
theorem eq_of_map_eq {T : Type*}
    (φ : ∀ q : ℕ, (Fin (q + 1) →o Fin (n + 1) × Fin (m + 1)) → StdSimplex ℝ (Fin (q + 1)) → T)
    (hφ : ∀ {q q' : ℕ} (θ : Fin (q + 1) →o Fin (q' + 1))
      (x : Fin (q' + 1) →o Fin (n + 1) × Fin (m + 1)) (v : StdSimplex ℝ (Fin (q + 1))),
        φ q (x.comp θ) v = φ q' x (v.map θ))
    (x : Fin (q + 1) →o Fin (n + 1) × Fin (m + 1)) (v : StdSimplex ℝ (Fin (q + 1)))
    (x' : Fin (q' + 1) →o Fin (n + 1) × Fin (m + 1)) (v' : StdSimplex ℝ (Fin (q' + 1)))
    (h : v.map x = v'.map x') : φ q x v = φ q' x' v' := by
  classical
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = v.map x := ⟨_, rfl⟩
  let S : Finset (Fin (n + 1) ×ₗ Fin (m + 1)) := μ.weights.support.map toLex.toEmbedding
  obtain ⟨p, hp⟩ : ∃ p, S.card = p + 1 := ⟨S.card - 1, by
    have : S.Nonempty := (μ.support_weights_nonempty).map
    have := this.card_pos
    omega⟩
  let e := S.orderEmbOfFin hp
  have he : Set.range e = S := S.range_orderEmbOfFin hp
  have hS (z : Fin (n + 1) × Fin (m + 1)) : toLex z ∈ S ↔ μ.weights z ≠ 0 := by simp [S]
  have hinj : Function.Injective (fun t => ofLex (e t)) :=
    fun s t h => e.injective (ofLex.injective h)
  have hpos {q : ℕ} (x : Fin (q + 1) →o Fin (n + 1) × Fin (m + 1))
      (v : StdSimplex ℝ (Fin (q + 1))) (h : μ = v.map x) (t : Fin (q + 1))
      (ht : 0 < v.weights t) : toLex (x t) ∈ S := by
    rw [hS, h, weights_map_apply]
    refine ne_of_gt (lt_of_lt_of_le ht ?_)
    exact Finset.single_le_sum (f := fun t => v.weights t) (fun _ _ => v.weights_nonneg _) (by simp)
  have hmem {q : ℕ} (x : Fin (q + 1) →o Fin (n + 1) × Fin (m + 1))
      (v : StdSimplex ℝ (Fin (q + 1))) (h : μ = v.map x) (t : Fin (p + 1)) :
      ∃ s, x s = ofLex (e t) := by
    have h' : e t ∈ (S : Set _) := he ▸ ⟨t, rfl⟩
    have h'' : μ.weights (ofLex (e t)) ≠ 0 := (hS _).mp h'
    by_contra hne
    push Not at hne
    exact h'' ((mem_range_map_iff x μ).mp ⟨v, h.symm⟩ _ (by rintro ⟨s, hs⟩; exact hne s hs))
  let e' : Fin (p + 1) →o Fin (n + 1) × Fin (m + 1) :=
    { toFun t := ofLex (e t)
      monotone' s t hst := by
        obtain ⟨a, ha⟩ := hmem x v hμ s
        obtain ⟨b, hb⟩ := hmem x v hμ t
        change ofLex (e s) ≤ ofLex (e t)
        rcases le_total a b with hab | hab
        · rw [← ha, ← hb]; exact x.monotone hab
        · have h₁ : ofLex (e t) ≤ ofLex (e s) := by rw [← ha, ← hb]; exact x.monotone hab
          have h₂ : e t ≤ e s := Prod.Lex.toLex_mono h₁
          rw [le_antisymm hst (e.le_iff_le.mp h₂)] }
  have key {q : ℕ} (x : Fin (q + 1) →o Fin (n + 1) × Fin (m + 1))
      (v : StdSimplex ℝ (Fin (q + 1))) (h : μ = v.map x) :
      ∃ u : StdSimplex ℝ (Fin (p + 1)), u.map e' = μ ∧ φ q x v = φ p e' u := by
    obtain ⟨r, j, w, hw, hj⟩ := exists_support_enum v
    have hθ (t : Fin (r + 1)) : ∃ s, e s = toLex (x (j t)) := by
      have : toLex (x (j t)) ∈ (S : Set _) := hpos x v h _ (hj t)
      rw [← he] at this
      exact this
    choose θ hθ using hθ
    let θ' : Fin (r + 1) →o Fin (p + 1) :=
      { toFun := θ
        monotone' s t hst := by
          apply e.le_iff_le.mp
          rw [hθ, hθ]
          exact Prod.Lex.toLex_mono (x.monotone (j.monotone hst)) }
    have hx : x.comp j = e'.comp θ' := by
      ext t : 2
      exact (congrArg ofLex (hθ t)).symm
    refine ⟨w.map θ', ?_, ?_⟩
    · rw [map_map, h, ← hw, map_map]
      congr 1
      funext t
      exact congrArg ofLex (hθ t)
    · rw [← hφ θ' e' w, ← hx, hφ j x w, hw]
  obtain ⟨u, hu, h₁⟩ := key x v hμ
  obtain ⟨u', hu', h₂⟩ := key x' v' (hμ.trans h)
  rw [h₁, h₂, map_injective hinj (hu.trans hu'.symm)]

end Convexity.StdSimplex
