/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bollobás–Erdős extremal Randić connectivity index theorem

Among graphs on $n \ge 2$ vertices without isolated vertices, the Randić connectivity index is
at least $\sqrt{n - 1}$, with equality exactly for the star $K_{1,n-1}$.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

section RandicHelpers

private noncomputable def randicSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u,
    1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ))

private theorem randicConnectivityIndex_eq_randicSum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    randicConnectivityIndex G = randicSum G := by
  let term : Fin n → Fin n → ℝ := fun u v =>
    if G.Adj u v then 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0
  have hdouble : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
      1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) =
      ∑ u : Fin n, ∑ v : Fin n, term u v := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp [G.mem_neighborFinset]
  have hsplit : ∑ u : Fin n, ∑ v : Fin n, term u v =
      2 * randicConnectivityIndex G := by
    have hpt : ∀ u v : Fin n, term u v =
        (if u < v ∧ G.Adj u v then
          1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0) +
        (if v < u ∧ G.Adj v u then
          1 / Real.sqrt ((G.degree v : ℝ) * (G.degree u : ℝ)) else 0) := by
      intro u v
      rcases lt_trichotomy u v with huv | rfl | hvu
      · have hnv : ¬ v < u := not_lt_of_gt huv
        by_cases hadj : G.Adj u v <;> simp [term, huv, hnv, hadj]
      · simp [term]
      · have hnu : ¬ u < v := not_lt_of_gt hvu
        by_cases hadj : G.Adj u v
        · simp [term, hvu, hnu, hadj, hadj.symm, mul_comm]
        · have hadj' : ¬ G.Adj v u := fun h => hadj h.symm
          simp [term, hvu, hnu, hadj, hadj']
    simp_rw [hpt, Finset.sum_add_distrib]
    have hswap : (∑ x : Fin n, ∑ y : Fin n,
        if y < x ∧ G.Adj y x then
          1 / Real.sqrt ((G.degree y : ℝ) * (G.degree x : ℝ)) else 0) =
        randicConnectivityIndex G := by
      rw [Finset.sum_comm]
      rfl
    change randicConnectivityIndex G + _ = 2 * randicConnectivityIndex G
    rw [hswap, two_mul]
  rw [randicSum, hdouble, hsplit]
  ring

private theorem iso_degree_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (u : V) :
    G.degree u = H.degree (e u) := by
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv ⊢
    exact e.map_rel_iff.mpr hv
  · intro v₁ _ v₂ _ h
    exact e.injective h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    refine ⟨e.symm w, (G.mem_neighborFinset u (e.symm w)).mpr ?_, e.apply_symm_apply w⟩
    exact e.map_rel_iff.mp (by simpa using hw)

private theorem randicSum_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    randicSum G = randicSum H := by
  unfold randicSum
  congr 1
  refine Fintype.sum_equiv e.toEquiv _ _ fun u => ?_
  refine Finset.sum_bij (fun v _ => e v) ?_ ?_ ?_ ?_
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv ⊢
    exact e.map_rel_iff.mpr hv
  · intro v₁ _ v₂ _ h
    exact e.injective h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    refine ⟨e.symm w, (G.mem_neighborFinset u (e.symm w)).mpr ?_, e.apply_symm_apply w⟩
    exact e.map_rel_iff.mp (by simpa using hw)
  · intro v _
    change 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) =
      1 / Real.sqrt ((H.degree (e u) : ℝ) * (H.degree (e v) : ℝ))
    rw [iso_degree_eq e u, iso_degree_eq e v]

private theorem randicSum_starGraph {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) (c : V) :
    randicSum (SimpleGraph.starGraph c) = Real.sqrt ((Fintype.card V : ℝ) - 1) := by
  set S := SimpleGraph.starGraph c
  have hc_deg : S.degree c = Fintype.card V - 1 := by
    rw [← S.card_neighborFinset_eq_degree]
    have hnbr : S.neighborFinset c = Finset.univ.erase c := by
      ext k
      simp only [S, SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj,
        Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨hne, _⟩ => hne.symm, fun hne => by simp [hne.symm]⟩
    rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
  have hv_deg : ∀ v : V, v ≠ c → S.degree v = 1 := by
    intro v hv
    rw [← S.card_neighborFinset_eq_degree]
    have hnbr : S.neighborFinset v = {c} := by
      ext k
      simp only [S, SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, hk⟩ => hk.resolve_left hv,
        fun hk => by rw [hk]; exact ⟨hv, Or.inr rfl⟩⟩
    rw [hnbr, Finset.card_singleton]
  have hpos : 0 < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
    linarith
  have hdeg_c_real : (S.degree c : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [hc_deg, Nat.cast_sub (by omega), Nat.cast_one]
  have hc_term : ∑ v ∈ S.neighborFinset c,
      1 / Real.sqrt ((S.degree c : ℝ) * (S.degree v : ℝ)) =
      Real.sqrt ((Fintype.card V : ℝ) - 1) := by
    have hnbr : S.neighborFinset c = Finset.univ.erase c := by
      ext k
      simp only [S, SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj,
        Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun ⟨hne, _⟩ => hne.symm, fun hne => by simp [hne.symm]⟩
    rw [hnbr]
    have hcon : ∑ v ∈ Finset.univ.erase c,
        1 / Real.sqrt ((S.degree c : ℝ) * (S.degree v : ℝ)) =
        ∑ _v ∈ Finset.univ.erase c, 1 / Real.sqrt ((Fintype.card V : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hv_deg v (Finset.mem_erase.mp hv).1, Nat.cast_one, mul_one, hdeg_c_real]
    rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hs := Real.sqrt_ne_zero'.mpr hpos
    field_simp [hs]
    rw [Real.sq_sqrt hpos.le]
  have hother : ∑ v ∈ Finset.univ.erase c, ∑ w ∈ S.neighborFinset v,
      1 / Real.sqrt ((S.degree v : ℝ) * (S.degree w : ℝ)) =
      Real.sqrt ((Fintype.card V : ℝ) - 1) := by
    have hcon : ∑ v ∈ Finset.univ.erase c, ∑ w ∈ S.neighborFinset v,
        1 / Real.sqrt ((S.degree v : ℝ) * (S.degree w : ℝ)) =
        ∑ _v ∈ Finset.univ.erase c, 1 / Real.sqrt ((Fintype.card V : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hne := (Finset.mem_erase.mp hv).1
      have hnbr : S.neighborFinset v = {c} := by
        ext k
        simp only [S, SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj,
          Finset.mem_singleton]
        exact ⟨fun ⟨_, hk⟩ => hk.resolve_left hne,
          fun hk => by rw [hk]; exact ⟨hne, Or.inr rfl⟩⟩
      rw [hnbr, Finset.sum_singleton, hv_deg v hne, Nat.cast_one, one_mul, hdeg_c_real]
    rw [hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hs := Real.sqrt_ne_zero'.mpr hpos
    field_simp [hs]
    rw [Real.sq_sqrt hpos.le]
  rw [randicSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c), hc_term, hother]
  ring

end RandicHelpers

section InducedHelpers

private abbrev delV {V : Type*} (x : V) : Set V := { v : V | v ≠ x }

private abbrev del2V {V : Type*} (x y : V) : Set V := { v : V | v ≠ x ∧ v ≠ y }

private theorem ind_card_ne {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    Fintype.card (delV x) + 1 = Fintype.card V := by
  have hcompl := Fintype.card_congr (Equiv.sumCompl fun v : V => v = x)
  have hne : Fintype.card (delV x) = Fintype.card { v : V // ¬ v = x } := rfl
  rw [Fintype.card_sum, Fintype.card_unique, add_comm] at hcompl
  omega

private theorem ind_degree_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) {w : delV x}
    (hn : ¬ G.Adj x w.1) :
    (G.induce (delV x)).degree w = G.degree w.1 := by
  rw [← (G.induce (delV x)).card_neighborFinset_eq_degree,
    ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
  · intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz ⊢
    exact hz
  · intro z₁ _ z₂ _ h
    exact Subtype.ext h
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    have hux : u ≠ x := fun h => hn (h ▸ hu.symm)
    exact ⟨⟨u, hux⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu, rfl⟩

private theorem ind_degree_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) {w : delV x}
    (ha : G.Adj x w.1) :
    (G.induce (delV x)).degree w + 1 = G.degree w.1 := by
  have hxmem : x ∈ G.neighborFinset w.1 := (G.mem_neighborFinset w.1 x).mpr ha.symm
  rw [← (G.induce (delV x)).card_neighborFinset_eq_degree,
    ← G.card_neighborFinset_eq_degree, ← Finset.card_erase_add_one hxmem]
  congr 1
  refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
  · intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz
    exact Finset.mem_erase.mpr ⟨z.2, (G.mem_neighborFinset w.1 z.1).mpr hz⟩
  · intro z₁ _ z₂ _ h
    exact Subtype.ext h
  · intro u hu
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
    exact ⟨⟨u, hu.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu.2, rfl⟩

private theorem randicSum_induce_diff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    let G' := G.induce (delV x)
    randicSum G - randicSum G' =
      (∑ u ∈ G.neighborFinset x,
        1 / Real.sqrt ((G.degree x : ℝ) * (G.degree u : ℝ))) -
      (1 / 2 : ℝ) * ∑ u : delV x,
        (1 / Real.sqrt (G'.degree u : ℝ) - 1 / Real.sqrt (G.degree u.1 : ℝ)) *
          ∑ v ∈ G'.neighborFinset u,
            (1 / Real.sqrt (G'.degree v : ℝ) + 1 / Real.sqrt (G.degree v.1 : ℝ)) := by
  intro G'
  have hsplit_V : ∀ f : V → ℝ,
      ∑ u : V, f u = f x + ∑ u : delV x, f u.1 := by
    intro f
    have he := Fintype.sum_equiv (Equiv.sumCompl fun v : V => v = x)
      (fun s => match s with | .inl a => f a.1 | .inr b => f b.1) f
      fun s => by cases s <;> rfl
    rw [← he, Fintype.sum_sum_type, Fintype.sum_unique]
    rfl
  have hsum_G : randicSum G =
      (∑ u ∈ G.neighborFinset x,
        1 / Real.sqrt ((G.degree x : ℝ) * (G.degree u : ℝ))) +
      (1 / 2 : ℝ) * ∑ u : delV x, ∑ v ∈ G'.neighborFinset u,
        1 / Real.sqrt ((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ)) := by
    rw [randicSum, hsplit_V]
    have hinner : ∀ u : delV x,
        (∑ v ∈ G.neighborFinset u.1,
          1 / Real.sqrt ((G.degree u.1 : ℝ) * (G.degree v : ℝ))) =
        (if G.Adj u.1 x then 1 / Real.sqrt ((G.degree u.1 : ℝ) * (G.degree x : ℝ)) else 0) +
          ∑ v ∈ G'.neighborFinset u,
            1 / Real.sqrt ((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ)) := by
      intro u
      have hG'_sub : ∑ v ∈ G'.neighborFinset u,
          1 / Real.sqrt ((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ)) =
          ∑ w ∈ (G.neighborFinset u.1).erase x,
            1 / Real.sqrt ((G.degree u.1 : ℝ) * (G.degree w : ℝ)) := by
        refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
        · intro z hz
          rw [SimpleGraph.mem_neighborFinset] at hz
          exact Finset.mem_erase.mpr ⟨z.2, (G.mem_neighborFinset u.1 z.1).mpr hz⟩
        · intro z₁ _ z₂ _ h
          exact Subtype.ext h
        · intro w hw
          rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
          exact ⟨⟨w, hw.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2, rfl⟩
        · intro _ _; rfl
      rw [hG'_sub]
      by_cases hux : G.Adj u.1 x
      · have hxmem : x ∈ G.neighborFinset u.1 := (G.mem_neighborFinset u.1 x).mpr hux
        simp only [hux, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ hxmem]
      · simp only [hux, ↓reduceIte, zero_add]
        rw [Finset.erase_eq_of_notMem (by rwa [G.mem_neighborFinset])]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hx_side : ∑ u : delV x,
        (if G.Adj u.1 x then 1 / Real.sqrt ((G.degree u.1 : ℝ) * (G.degree x : ℝ)) else 0) =
        ∑ u ∈ G.neighborFinset x,
          1 / Real.sqrt ((G.degree x : ℝ) * (G.degree u : ℝ)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu
        rw [G.mem_neighborFinset]
        exact hu.2.symm
      · intro u₁ _ u₂ _ h
        exact Subtype.ext h
      · intro v hv
        rw [G.mem_neighborFinset] at hv
        refine ⟨⟨v, (G.ne_of_adj hv).symm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm⟩, rfl⟩
      · intro u _; rw [mul_comm]
    rw [hx_side]
    ring
  have hdiff_sub :
      (1 / 2 : ℝ) * ∑ u : delV x, ∑ v ∈ G'.neighborFinset u,
        (1 / Real.sqrt ((G'.degree u : ℝ) * (G'.degree v : ℝ)) -
          1 / Real.sqrt ((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ))) =
      (1 / 2 : ℝ) * ∑ u : delV x,
        (1 / Real.sqrt (G'.degree u : ℝ) - 1 / Real.sqrt (G.degree u.1 : ℝ)) *
          ∑ v ∈ G'.neighborFinset u,
            (1 / Real.sqrt (G'.degree v : ℝ) + 1 / Real.sqrt (G.degree v.1 : ℝ)) := by
    have hterm : ∀ u v : delV x,
        1 / Real.sqrt ((G'.degree u : ℝ) * (G'.degree v : ℝ)) -
          1 / Real.sqrt ((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ)) =
        (1 / 2 : ℝ) *
          ((1 / Real.sqrt (G'.degree u : ℝ) - 1 / Real.sqrt (G.degree u.1 : ℝ)) *
            (1 / Real.sqrt (G'.degree v : ℝ) + 1 / Real.sqrt (G.degree v.1 : ℝ)) +
          (1 / Real.sqrt (G'.degree v : ℝ) - 1 / Real.sqrt (G.degree v.1 : ℝ)) *
            (1 / Real.sqrt (G'.degree u : ℝ) + 1 / Real.sqrt (G.degree u.1 : ℝ))) := by
      intro u v
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
      simp only [one_div, mul_inv]
      ring
    let A : delV x → delV x → ℝ := fun u v =>
      (1 / Real.sqrt (G'.degree u : ℝ) - 1 / Real.sqrt (G.degree u.1 : ℝ)) *
        (1 / Real.sqrt (G'.degree v : ℝ) + 1 / Real.sqrt (G.degree v.1 : ℝ))
    have hsym_sum :
        (∑ u : delV x, ∑ v ∈ G'.neighborFinset u, A v u) =
        ∑ u : delV x, ∑ v ∈ G'.neighborFinset u, A u v := by
      have hrw : ∀ F : delV x → delV x → ℝ,
          (∑ u : delV x, ∑ v ∈ G'.neighborFinset u, F u v) =
          ∑ u : delV x, ∑ v : delV x, if G'.Adj u v then F u v else 0 := by
        intro F
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [hrw, hrw, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      simp [G'.adj_comm]
    have hpull :
        (∑ u : delV x, ∑ v ∈ G'.neighborFinset u, A u v) =
        ∑ u : delV x,
          (1 / Real.sqrt (G'.degree u : ℝ) - 1 / Real.sqrt (G.degree u.1 : ℝ)) *
            ∑ v ∈ G'.neighborFinset u,
              (1 / Real.sqrt (G'.degree v : ℝ) + 1 / Real.sqrt (G.degree v.1 : ℝ)) :=
      Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    calc (1 / 2 : ℝ) * ∑ u : delV x, ∑ v ∈ G'.neighborFinset u,
          (1 / Real.sqrt ((G'.degree u : ℝ) * (G'.degree v : ℝ)) -
            1 / Real.sqrt ((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ)))
        = (1 / 2 : ℝ) * ∑ u : delV x, ∑ v ∈ G'.neighborFinset u,
            (1 / 2 : ℝ) * (A u v + A v u) := by
          refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun u _ => ?_)
          exact Finset.sum_congr rfl fun v _ => hterm u v
      _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) *
            ((∑ u : delV x, ∑ v ∈ G'.neighborFinset u, A u v) +
             (∑ u : delV x, ∑ v ∈ G'.neighborFinset u, A v u))) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = (1 / 2 : ℝ) * ∑ u : delV x,
            (1 / Real.sqrt (G'.degree u : ℝ) - 1 / Real.sqrt (G.degree u.1 : ℝ)) *
              ∑ v ∈ G'.neighborFinset u,
                (1 / Real.sqrt (G'.degree v : ℝ) + 1 / Real.sqrt (G.degree v.1 : ℝ)) := by
          rw [hsym_sum, hpull]
          ring
  rw [hsum_G]
  unfold randicSum
  have hsub_eq :
      (1 / 2 : ℝ) * ∑ u : delV x, ∑ v ∈ G'.neighborFinset u,
        1 / Real.sqrt ((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ)) -
      (1 / 2 : ℝ) * ∑ u : delV x, ∑ v ∈ G'.neighborFinset u,
        1 / Real.sqrt ((G'.degree u : ℝ) * (G'.degree v : ℝ)) =
      -((1 / 2 : ℝ) * ∑ u : delV x, ∑ v ∈ G'.neighborFinset u,
        (1 / Real.sqrt ((G'.degree u : ℝ) * (G'.degree v : ℝ)) -
          1 / Real.sqrt ((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ)))) := by
    have hneg :
        (∑ u : delV x, ∑ v ∈ G'.neighborFinset u,
          (1 / Real.sqrt ((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ)) -
            1 / Real.sqrt ((G'.degree u : ℝ) * (G'.degree v : ℝ)))) =
        -∑ u : delV x, ∑ v ∈ G'.neighborFinset u,
          (1 / Real.sqrt ((G'.degree u : ℝ) * (G'.degree v : ℝ)) -
            1 / Real.sqrt ((G.degree u.1 : ℝ) * (G.degree v.1 : ℝ))) := by
      simp only [← Finset.sum_neg_distrib, neg_sub]
    simp only [← mul_sub, ← Finset.sum_sub_distrib, hneg]
    ring
  linarith [hdiff_sub, hsub_eq]

end InducedHelpers

section RealInequalities

private theorem sqrt_add_sqrt_gt {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    Real.sqrt (x + y + 1) < Real.sqrt x + Real.sqrt y := by
  have h1 : 1 ≤ Real.sqrt x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx
  have h2 : 1 ≤ Real.sqrt y := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hy
  have hsq : x + y + 1 < (Real.sqrt x + Real.sqrt y) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    nlinarith
  rw [Real.sqrt_lt' (by positivity)]
  exact hsq

private theorem leaf_term_eq (d : ℕ) (hd : 2 ≤ d) :
    1 / Real.sqrt (d : ℝ) -
      (1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ)) * ((d : ℝ) - 1) =
      Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 1) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set s := Real.sqrt (d : ℝ)
  set t := Real.sqrt ((d : ℝ) - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hd1_pos
  have hs2 : s ^ 2 = d := Real.sq_sqrt hd_pos.le
  have ht2 : t ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt hd1_pos.le
  calc 1 / s - (1 / t - 1 / s) * ((d : ℝ) - 1)
      = (1 + t ^ 2) / s - t := by
        rw [← ht2]
        field_simp [hs_pos.ne', ht_pos.ne']
        ring
    _ = s ^ 2 / s - t := by rw [show (1 : ℝ) + t ^ 2 = s ^ 2 by linarith]
    _ = s - t := by field_simp [hs_pos.ne']

private theorem sqrt_sub_pred_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.sqrt (b : ℝ) - Real.sqrt ((b : ℝ) - 1) ≤
      Real.sqrt (a : ℝ) - Real.sqrt ((a : ℝ) - 1) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have ha1 : (0 : ℝ) ≤ (a : ℝ) - 1 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hb1 : (0 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast (ha.trans hab)
    linarith
  have ha_sum : 0 < Real.sqrt (a : ℝ) + Real.sqrt ((a : ℝ) - 1) := by
    linarith [Real.sqrt_pos.mpr ha_pos, Real.sqrt_nonneg ((a : ℝ) - 1)]
  have hb_sum : 0 < Real.sqrt (b : ℝ) + Real.sqrt ((b : ℝ) - 1) := by
    linarith [Real.sqrt_pos.mpr hb_pos, Real.sqrt_nonneg ((b : ℝ) - 1)]
  have hle_sum : Real.sqrt (a : ℝ) + Real.sqrt ((a : ℝ) - 1) ≤
      Real.sqrt (b : ℝ) + Real.sqrt ((b : ℝ) - 1) := by
    gcongr
  have hprod_a : (Real.sqrt (a : ℝ) - Real.sqrt ((a : ℝ) - 1)) *
      (Real.sqrt (a : ℝ) + Real.sqrt ((a : ℝ) - 1)) = 1 := by
    have hsq1 := Real.sq_sqrt ha_pos.le
    have hsq2 := Real.sq_sqrt ha1
    nlinarith
  have hprod_b : (Real.sqrt (b : ℝ) - Real.sqrt ((b : ℝ) - 1)) *
      (Real.sqrt (b : ℝ) + Real.sqrt ((b : ℝ) - 1)) = 1 := by
    have hsq1 := Real.sq_sqrt hb_pos.le
    have hsq2 := Real.sq_sqrt hb1
    nlinarith
  have hb_nn : 0 ≤ Real.sqrt (b : ℝ) - Real.sqrt ((b : ℝ) - 1) := by
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  nlinarith

private theorem sqrt_sub_pred_lt_of_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    Real.sqrt (b : ℝ) - Real.sqrt ((b : ℝ) - 1) <
      Real.sqrt (a : ℝ) - Real.sqrt ((a : ℝ) - 1) := by
  have hle := sqrt_sub_pred_le_of_le ha hab.le
  refine lt_of_le_of_ne hle fun heq => ?_
  have ha_pos' : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb_pos' : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have ha1 : (0 : ℝ) ≤ (a : ℝ) - 1 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hb1 : (0 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast (ha.trans hab.le)
    linarith
  have hlt_a : Real.sqrt (a : ℝ) < Real.sqrt (b : ℝ) :=
    Real.sqrt_lt_sqrt ha_pos'.le (by exact_mod_cast hab)
  have hle_1 : Real.sqrt ((a : ℝ) - 1) ≤ Real.sqrt ((b : ℝ) - 1) := by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab.le
    exact Real.sqrt_le_sqrt (by linarith)
  have hprod_a : (Real.sqrt (a : ℝ) - Real.sqrt ((a : ℝ) - 1)) *
      (Real.sqrt (a : ℝ) + Real.sqrt ((a : ℝ) - 1)) = 1 := by
    have hsq1 := Real.sq_sqrt ha_pos'.le
    have hsq2 := Real.sq_sqrt ha1
    nlinarith
  have hprod_b : (Real.sqrt (b : ℝ) - Real.sqrt ((b : ℝ) - 1)) *
      (Real.sqrt (b : ℝ) + Real.sqrt ((b : ℝ) - 1)) = 1 := by
    have hsq1 := Real.sq_sqrt hb_pos'.le
    have hsq2 := Real.sq_sqrt hb1
    nlinarith
  have ha_pos : 0 < Real.sqrt (a : ℝ) - Real.sqrt ((a : ℝ) - 1) :=
    sub_pos.mpr (Real.sqrt_lt_sqrt ha1 (by linarith))
  have hsum_eq : Real.sqrt (a : ℝ) + Real.sqrt ((a : ℝ) - 1) =
      Real.sqrt (b : ℝ) + Real.sqrt ((b : ℝ) - 1) :=
    mul_left_cancel₀ ha_pos.ne' (by rw [hprod_a, ← heq, hprod_b])
  linarith

private theorem pred_mul_recip_diff_lt (d : ℕ) (hd : 2 ≤ d) :
    ((d : ℝ) - 1) * (1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ)) <
      1 / (2 * Real.sqrt (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set x := Real.sqrt (d : ℝ)
  set y := Real.sqrt ((d : ℝ) - 1)
  have hx : 0 < x := Real.sqrt_pos.mpr hd_pos
  have hy : 0 < y := Real.sqrt_pos.mpr hd1_pos
  have hyx : y < x := Real.sqrt_lt_sqrt hd1_pos.le (by linarith)
  have hx2 : x ^ 2 = d := Real.sq_sqrt hd_pos.le
  have hy2 : y ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt hd1_pos.le
  have hdiff_sq : 0 < (x - y) ^ 2 := sq_pos_of_pos (sub_pos.mpr hyx)
  rw [show ((d : ℝ) - 1) * (1 / y - 1 / x) = (x * y - y ^ 2) / x by
    field_simp [hx.ne', hy.ne']; rw [hy2]]
  rw [div_lt_div_iff₀ hx (by positivity : 0 < 2 * x)]
  nlinarith

private theorem neighbor_gain_gt (n k d : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (hkd : k ≤ d)
    (hdn : d ≤ n - 1) :
    (1 / (4 * Real.sqrt ((n : ℝ) - 1))) *
      (3 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k : ℝ) - 1)) <
      1 / Real.sqrt ((k : ℝ) * (d : ℝ)) -
        (1 / 2) * (1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ)) *
          (((d : ℝ) - 1) * (1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsum_pos :
      0 < (1 / 2 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ)) := by
    positivity
  have hstep1 : 1 / Real.sqrt ((k : ℝ) * (d : ℝ)) -
      (1 / 2 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ)) *
        (1 / (2 * Real.sqrt (d : ℝ))) <
      1 / Real.sqrt ((k : ℝ) * (d : ℝ)) -
        (1 / 2) * (1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ)) *
          (((d : ℝ) - 1) * (1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ))) :=
    sub_lt_sub_left (mul_lt_mul_of_pos_left (pred_mul_recip_diff_lt d (hk.trans hkd)) hsum_pos) _
  have hrew : 1 / Real.sqrt ((k : ℝ) * (d : ℝ)) -
      (1 / 2 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ)) *
        (1 / (2 * Real.sqrt (d : ℝ))) =
      (1 / (4 * Real.sqrt (d : ℝ))) *
        (3 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k : ℝ) - 1)) := by
    rw [Real.sqrt_mul hk_pos.le]
    have hsk := (Real.sqrt_pos.mpr hk_pos).ne'
    have hsd := (Real.sqrt_pos.mpr hd_pos).ne'
    have hsk1 := (Real.sqrt_pos.mpr hk1_pos).ne'
    field_simp [hsk, hsd, hsk1]
    ring
  have hcoeff_pos : 0 < 3 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k : ℝ) - 1) := by
    rw [sub_pos, div_lt_div_iff₀ (Real.sqrt_pos.mpr hk1_pos) (Real.sqrt_pos.mpr hk_pos)]
    have hsq : (Real.sqrt (k : ℝ)) ^ 2 < (3 * Real.sqrt ((k : ℝ) - 1)) ^ 2 := by
      rw [Real.sq_sqrt hk_pos.le, mul_pow, Real.sq_sqrt hk1_pos.le]
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    nlinarith [Real.sqrt_pos.mpr hk_pos, Real.sqrt_pos.mpr hk1_pos]
  have hsd_le : Real.sqrt (d : ℝ) ≤ Real.sqrt ((n : ℝ) - 1) := by
    apply Real.sqrt_le_sqrt
    have : (d : ℝ) ≤ (n : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]
      exact_mod_cast hdn
    exact this
  have hstep2 : (1 / (4 * Real.sqrt ((n : ℝ) - 1))) *
      (3 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k : ℝ) - 1)) ≤
      (1 / (4 * Real.sqrt (d : ℝ))) *
        (3 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k : ℝ) - 1)) := by
    refine mul_le_mul_of_nonneg_right ?_ hcoeff_pos.le
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact lt_of_le_of_lt hstep2 (hrew ▸ hstep1)

private theorem min_deg_sum_gt (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) :
    Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2) <
      (k : ℝ) * ((1 / (4 * Real.sqrt ((n : ℝ) - 1))) *
        (3 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k : ℝ) - 1))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrew : (k : ℝ) * ((1 / (4 * Real.sqrt ((n : ℝ) - 1))) *
      (3 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k : ℝ) - 1))) =
      (1 / Real.sqrt ((n : ℝ) - 1)) *
        ((1 / 4 : ℝ) * (3 * Real.sqrt (k : ℝ) - (k : ℝ) / Real.sqrt ((k : ℝ) - 1))) := by
    calc (k : ℝ) * ((1 / (4 * Real.sqrt ((n : ℝ) - 1))) *
          (3 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k : ℝ) - 1)))
        = (1 / Real.sqrt ((n : ℝ) - 1)) *
            ((1 / 4 : ℝ) * (3 * ((k : ℝ) / Real.sqrt (k : ℝ)) -
              (k : ℝ) / Real.sqrt ((k : ℝ) - 1))) := by ring
      _ = _ := by
          rw [show (k : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) from by
            rw [div_eq_iff (Real.sqrt_pos.mpr hk_pos).ne', ← sq, Real.sq_sqrt hk_pos.le]]
  have hmid_gt : (111 / 200 : ℝ) <
      (1 / 4 : ℝ) * (3 * Real.sqrt (k : ℝ) - (k : ℝ) / Real.sqrt ((k : ℝ) - 1)) := by
    rcases Nat.eq_or_lt_of_le hk with rfl | hk3
    · have hrt2 : (211 / 150 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      norm_num
      linarith
    · have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      have hdiv_le :
          (k : ℝ) / Real.sqrt ((k : ℝ) - 1) ≤ (5 / 4 : ℝ) * Real.sqrt (k : ℝ) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hk1_pos)]
        have hsq : ((k : ℝ)) ^ 2 ≤ ((5 / 4 : ℝ) * Real.sqrt (k : ℝ) *
            Real.sqrt ((k : ℝ) - 1)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le]
          nlinarith
        have hrhs_nn : 0 ≤ (5 / 4 : ℝ) * Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) - 1) := by
          positivity
        nlinarith [hk_pos.le, hrhs_nn]
      have hrt3 : (3 : ℝ) * (173 / 100) < 3 * Real.sqrt 3 := by
        have : (173 / 100 : ℝ) < Real.sqrt 3 := by
          rw [Real.lt_sqrt (by norm_num)]
          norm_num
        linarith
      have hrtk : Real.sqrt 3 ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith)
      nlinarith
  have hgap_lt : Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2) <
      (111 / 200 : ℝ) / Real.sqrt ((n : ℝ) - 1) := by
    set a := Real.sqrt ((n : ℝ) - 1)
    set b := Real.sqrt ((n : ℝ) - 2)
    have ha : 0 < a := Real.sqrt_pos.mpr hn1_pos
    have hb : 0 < b := Real.sqrt_pos.mpr hn2_pos
    have ha2 : a ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt hn1_pos.le
    have hb2 : b ^ 2 = (n : ℝ) - 2 := Real.sq_sqrt hn2_pos.le
    have hlt_ab : 89 * a < 111 * b := by
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hsq : (89 * a) ^ 2 < (111 * b) ^ 2 := by
        rw [mul_pow, mul_pow, ha2, hb2]
        linarith
      nlinarith
    rw [lt_div_iff₀ ha]
    nlinarith
  rw [hrew]
  have hmul : (111 / 200 : ℝ) / Real.sqrt ((n : ℝ) - 1) <
      (1 / Real.sqrt ((n : ℝ) - 1)) *
        ((1 / 4 : ℝ) * (3 * Real.sqrt (k : ℝ) - (k : ℝ) / Real.sqrt ((k : ℝ) - 1))) := by
    rw [div_eq_mul_inv, one_div, mul_comm ((Real.sqrt ((n : ℝ) - 1))⁻¹)]
    exact mul_lt_mul_of_pos_right hmid_gt (inv_pos.mpr (Real.sqrt_pos.mpr hn1_pos))
  exact hgap_lt.trans hmul

end RealInequalities

section MainProof

private theorem bollobas_erdos_aux (n : ℕ) (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = n) (hn : 2 ≤ n) (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    Real.sqrt ((n : ℝ) - 1) ≤ randicSum G ∧
      (randicSum G = Real.sqrt ((n : ℝ) - 1) ↔
        ∃ c : V, Nonempty (G ≃g SimpleGraph.starGraph c)) := by
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
      classical
      rcases Nat.eq_or_lt_of_le hn with rfl | hn3
      · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨a⟩ := hne
        have hother : ∃ b : V, b ≠ a := by
          by_contra h
          push Not at h
          have hc : Fintype.card V ≤ 1 := by
            rw [Fintype.card_le_one_iff]
            intro x y
            exact (h x).trans (h y).symm
          omega
        obtain ⟨b, hba⟩ := hother
        have e : G ≃g SimpleGraph.starGraph a :=
          { toEquiv := Equiv.refl V
            map_rel_iff' := fun {u v} => by
              simp only [Equiv.refl_apply, SimpleGraph.starGraph_adj]
              have hdeg1 : ∀ w : V, G.degree w = 1 := fun w => by
                have := G.degree_lt_card_verts w
                have := hdeg w
                omega
              have hV2 : ∀ w : V, w = a ∨ w = b := by
                intro w
                by_contra hnot
                push Not at hnot
                have h3 : ({a, b, w} : Finset V).card ≤ Fintype.card V :=
                  Finset.card_le_univ _
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton] at h3
                · omega
                · exact Finset.notMem_singleton.mpr hnot.2.symm
                · simp [hba.symm, hnot.1.symm]
              have hadj_ab : G.Adj a b := by
                obtain ⟨z, hz⟩ := Finset.card_pos.mp
                  (by rw [G.card_neighborFinset_eq_degree]; exact hdeg a)
                have haz := (G.mem_neighborFinset a z).mp hz
                have hza : z ≠ a := (G.ne_of_adj haz).symm
                have hzb : z = b := (hV2 z).resolve_left hza
                exact hzb ▸ haz
              have hall : ∀ u v : V, u ≠ v → (u = a ∨ v = a) → G.Adj u v := by
                intro u v huv hmem
                rcases hV2 u with rfl | rfl <;> rcases hV2 v with rfl | rfl
                · exact absurd rfl huv
                · exact hadj_ab
                · exact hadj_ab.symm
                · rcases hmem with h | h <;> exact absurd h hba
              constructor
              · rintro ⟨huv, hmem⟩
                exact hall u v huv hmem
              · intro huv
                refine ⟨G.ne_of_adj huv, ?_⟩
                by_contra hnot
                push Not at hnot
                have h1 : u = b := (hV2 u).resolve_left hnot.1
                have h2 : v = b := (hV2 v).resolve_left hnot.2
                exact G.ne_of_adj huv (h1.trans h2.symm) }
        have hval : randicSum G = Real.sqrt ((2 : ℝ) - 1) := by
          rw [randicSum_congr e, randicSum_starGraph (by omega)]
          rw [hcard]
          norm_num
        rw [hval]
        exact ⟨le_rfl, ⟨fun _ => ⟨a, ⟨e⟩⟩, fun _ => rfl⟩⟩
      · have hnot_star_if_min2 : (∀ v : V, 2 ≤ G.degree v) →
            ¬ ∃ c : V, Nonempty (G ≃g SimpleGraph.starGraph c) := by
          intro h2 ⟨c, ⟨e⟩⟩
          have hne : ∃ v : V, v ≠ c := by
            by_contra h
            push Not at h
            have hc1 : Fintype.card V ≤ 1 := by
              rw [Fintype.card_le_one_iff]
              intro x y
              exact (h x).trans (h y).symm
            omega
          obtain ⟨v, hvc⟩ := hne
          have hdeg_eq := iso_degree_eq e (e.symm v)
          have hev : e (e.symm v) = v := e.apply_symm_apply v
          rw [hev] at hdeg_eq
          have hstar1 : (SimpleGraph.starGraph c).degree v = 1 := by
            rw [← (SimpleGraph.starGraph c).card_neighborFinset_eq_degree]
            have hnbr : (SimpleGraph.starGraph c).neighborFinset v = {c} := by
              ext k
              simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj,
                Finset.mem_singleton]
              exact ⟨fun ⟨_, hk⟩ => hk.resolve_left hvc,
                fun hk => by rw [hk]; exact ⟨hvc, Or.inr rfl⟩⟩
            rw [hnbr, Finset.card_singleton]
          have := h2 (e.symm v)
          omega
        by_cases hleaf : ∃ x : V, G.degree x = 1
        · obtain ⟨x, hx1⟩ := hleaf
          obtain ⟨y, hy⟩ := Finset.card_pos.mp
            (by rw [G.card_neighborFinset_eq_degree, hx1]; exact Nat.one_pos)
          have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
          have hxne : x ≠ y := G.ne_of_adj hxy
          have hnbr_x : G.neighborFinset x = {y} := by
            have hc : (G.neighborFinset x).card = 1 := by
              rw [G.card_neighborFinset_eq_degree, hx1]
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
            rw [hz, Finset.mem_singleton] at hy
            rw [hz, hy]
          by_cases hy1 : G.degree y = 1
          · have hnbr_y : G.neighborFinset y = {x} := by
              have hc : (G.neighborFinset y).card = 1 := by
                rw [G.card_neighborFinset_eq_degree, hy1]
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
              have hx_in : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hxy.symm
              rw [hz, Finset.mem_singleton] at hx_in
              rw [hz, hx_in]
            have hn4 : 4 ≤ n := by
              by_contra hlt
              have hn3' : n = 3 := by omega
              have hex : ∃ z : V, z ≠ x ∧ z ≠ y := by
                by_contra hnot
                push Not at hnot
                have hc2 : Fintype.card V ≤ ({x, y} : Finset V).card := by
                  refine Finset.card_le_card fun z _ => ?_
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  by_contra hz
                  exact (not_or.mp hz).2 (hnot z (not_or.mp hz).1)
                have hcard2 : ({x, y} : Finset V).card = 2 := Finset.card_pair hxne
                omega
              obtain ⟨z, hzx, hzy⟩ := hex
              obtain ⟨w, hw⟩ := Finset.card_pos.mp
                (by rw [G.card_neighborFinset_eq_degree]; exact hdeg z)
              have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp hw
              have hwx : w ≠ x := fun h => by
                have hzx_in : z ∈ G.neighborFinset x :=
                  (G.mem_neighborFinset x z).mpr (h ▸ hzw.symm)
                rw [hnbr_x, Finset.mem_singleton] at hzx_in
                exact hzy hzx_in
              have hwy : w ≠ y := fun h => by
                have hzy_in : z ∈ G.neighborFinset y :=
                  (G.mem_neighborFinset y z).mpr (h ▸ hzw.symm)
                rw [hnbr_y, Finset.mem_singleton] at hzy_in
                exact hzx hzy_in
              have h4 : ({x, y, z, w} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton] at h4
              · omega
              · simp [G.ne_of_adj hzw]
              · simp [hzy.symm, hwy.symm]
              · simp [hxne, hzx.symm, hwx.symm]
            let G' := G.induce (del2V x y)
            have hcard_V' : Fintype.card (del2V x y) + 2 = n := by
              let y' : delV x := ⟨y, hxne.symm⟩
              let eV : del2V x y ≃ delV y' :=
                { toFun := fun v => ⟨⟨v.1, v.2.1⟩, fun h => v.2.2 (congrArg Subtype.val h)⟩
                  invFun := fun w => ⟨w.1.1, w.1.2, fun h => w.2 (Subtype.ext h)⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              have h1 := ind_card_ne x
              have h2 := ind_card_ne y'
              rw [Fintype.card_congr eV]
              omega
            have heq_deg : ∀ z : del2V x y, G'.degree z = G.degree z.1 := fun z => by
              have hzx : ¬ G.Adj x z.1 := fun ha => z.2.2
                (by rw [← Finset.mem_singleton, ← hnbr_x, G.mem_neighborFinset]; exact ha)
              have hzy : ¬ G.Adj y z.1 := fun ha => z.2.1
                (by rw [← Finset.mem_singleton, ← hnbr_y, G.mem_neighborFinset]; exact ha)
              rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
              refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
              · intro a ha; rw [SimpleGraph.mem_neighborFinset] at ha ⊢; exact ha
              · intro a₁ _ a₂ _ h; exact Subtype.ext h
              · intro a ha
                rw [SimpleGraph.mem_neighborFinset] at ha
                have hax : a ≠ x := fun h => hzx (h ▸ ha.symm)
                have hay : a ≠ y := fun h => hzy (h ▸ ha.symm)
                exact ⟨⟨a, hax, hay⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha, rfl⟩
            have hdeg_V' : ∀ w : del2V x y, 1 ≤ G'.degree w := by
              intro w
              rw [heq_deg w]
              exact hdeg w.1
            have hrandic_split : randicSum G = 1 + randicSum G' := by
              have hxy_term :
                  (∑ v ∈ G.neighborFinset x,
                    1 / Real.sqrt ((G.degree x : ℝ) * (G.degree v : ℝ))) = 1 := by
                rw [hnbr_x, Finset.sum_singleton, hx1, hy1]
                norm_num
              have hyx_term :
                  (∑ v ∈ G.neighborFinset y,
                    1 / Real.sqrt ((G.degree y : ℝ) * (G.degree v : ℝ))) = 1 := by
                rw [hnbr_y, Finset.sum_singleton, hx1, hy1]
                norm_num
              have hrest :
                  (∑ u ∈ (Finset.univ.erase x).erase y, ∑ v ∈ G.neighborFinset u,
                    1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ))) =
                  ∑ u : del2V x y, ∑ v ∈ G'.neighborFinset u,
                    1 / Real.sqrt ((G'.degree u : ℝ) * (G'.degree v : ℝ)) := by
                refine Finset.sum_bij (fun u hu =>
                    ⟨u, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1,
                      (Finset.mem_erase.mp hu).1⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro _ _ _ _ h; exact congrArg Subtype.val h
                · intro w _
                  refine ⟨w.1, Finset.mem_erase.mpr
                    ⟨w.2.2, Finset.mem_erase.mpr ⟨w.2.1, Finset.mem_univ _⟩⟩, rfl⟩
                · intro u hu
                  have hux : u ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
                  have huy : u ≠ y := (Finset.mem_erase.mp hu).1
                  let w : del2V x y := ⟨u, hux, huy⟩
                  have hn_x : ¬ G.Adj x u := fun ha => huy
                    (by rw [← Finset.mem_singleton, ← hnbr_x, G.mem_neighborFinset]; exact ha)
                  have hn_y : ¬ G.Adj y u := fun ha => hux
                    (by rw [← Finset.mem_singleton, ← hnbr_y, G.mem_neighborFinset]; exact ha)
                  refine (Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ ?_).symm
                  · intro v hv; rw [SimpleGraph.mem_neighborFinset] at hv ⊢; exact hv
                  · intro v₁ _ v₂ _ h; exact Subtype.ext h
                  · intro v hv
                    rw [SimpleGraph.mem_neighborFinset] at hv
                    have hvx : v ≠ x := fun h => hn_x (h ▸ hv.symm)
                    have hvy : v ≠ y := fun h => hn_y (h ▸ hv.symm)
                    exact ⟨⟨v, hvx, hvy⟩,
                      (SimpleGraph.mem_neighborFinset _ _ _).mpr hv, rfl⟩
                  · intro v _
                    rw [heq_deg w, heq_deg v]
              have hy_mem : y ∈ Finset.univ.erase x :=
                Finset.mem_erase.mpr ⟨hxne.symm, Finset.mem_univ y⟩
              rw [randicSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
                ← Finset.add_sum_erase (Finset.univ.erase x) _ hy_mem,
                hxy_term, hyx_term, hrest, randicSum]
              ring
            have hih := ih (n - 2) (by omega) (del2V x y) G' (by omega) (by omega) hdeg_V'
            have hle_G' : Real.sqrt ((n : ℝ) - 3) ≤ randicSum G' := by
              have hcast : ((n - 2 : ℕ) : ℝ) - 1 = (n : ℝ) - 3 := by
                rw [Nat.cast_sub (by omega)]; push_cast; ring
              simpa [hcast] using hih.1
            have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) - 3 := by
              have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
              linarith
            have hlt_main : Real.sqrt ((n : ℝ) - 1) < randicSum G := by
              have hsq_lt := sqrt_add_sqrt_gt le_rfl hn3_ge1
              rw [Real.sqrt_one,
                show (1 : ℝ) + ((n : ℝ) - 3) + 1 = (n : ℝ) - 1 by ring] at hsq_lt
              linarith [hrandic_split, hle_G']
            have hnot_star : ¬ ∃ c : V, Nonempty (G ≃g SimpleGraph.starGraph c) := by
              rintro ⟨c, ⟨e⟩⟩
              have hsc : (SimpleGraph.starGraph c).degree c = n - 1 := by
                rw [← (SimpleGraph.starGraph c).card_neighborFinset_eq_degree]
                have hnbr : (SimpleGraph.starGraph c).neighborFinset c = Finset.univ.erase c := by
                  ext k
                  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj,
                    Finset.mem_erase, Finset.mem_univ, and_true]
                  exact ⟨fun ⟨hne, _⟩ => hne.symm, fun hne => by simp [hne.symm]⟩
                rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hcard]
              by_cases hxc : x = e.symm c
              · have hdeg_x := iso_degree_eq e x
                have hexc : e x = c := by rw [hxc, e.apply_symm_apply]
                rw [hexc] at hdeg_x
                omega
              · have hadj_xc : G.Adj x (e.symm c) := by
                  rw [← e.map_rel_iff, e.apply_symm_apply, SimpleGraph.starGraph_adj]
                  exact ⟨fun h => hxc (e.symm_apply_eq.mpr h.symm).symm, Or.inr rfl⟩
                have hec_y : e.symm c = y := Finset.mem_singleton.mp
                  (by rw [← hnbr_x, G.mem_neighborFinset]; exact hadj_xc)
                have hdeg_y := iso_degree_eq e (e.symm c)
                rw [e.apply_symm_apply, hec_y] at hdeg_y
                omega
            exact ⟨hlt_main.le,
              ⟨fun heq => absurd heq hlt_main.ne', fun h => absurd h hnot_star⟩⟩
          · have hy2 : 2 ≤ G.degree y := by
              have := hdeg y
              omega
            let G' := G.induce (delV x)
            have hcard_V' : Fintype.card (delV x) = n - 1 := by
              have := ind_card_ne x
              omega
            let y' : delV x := ⟨y, hxne.symm⟩
            have hdeg_V' : ∀ w : delV x, 1 ≤ G'.degree w := by
              intro w
              by_cases hwy : w = y'
              · rw [hwy]
                have hdy : G'.degree y' + 1 = G.degree y :=
                  ind_degree_of_adj G x (w := y') hxy
                omega
              · have hnx : ¬ G.Adj x w.1 := fun ha =>
                  hwy (Subtype.ext (Finset.mem_singleton.mp
                    (by rw [← hnbr_x, G.mem_neighborFinset]; exact ha)))
                rw [ind_degree_of_not_adj G x hnx]
                exact hdeg w.1
            have hih := ih (n - 1) (by omega) (delV x) G' hcard_V' (by omega) hdeg_V'
            have hle_G' : Real.sqrt ((n : ℝ) - 2) ≤ randicSum G' := by
              have hcast : ((n - 1 : ℕ) : ℝ) - 1 = (n : ℝ) - 2 := by
                rw [Nat.cast_sub (by omega)]; push_cast; ring
              simpa [hcast] using hih.1
            have hdiff := randicSum_induce_diff G x
            dsimp only at hdiff
            have hx_part : (∑ u ∈ G.neighborFinset x,
                1 / Real.sqrt ((G.degree x : ℝ) * (G.degree u : ℝ))) =
                1 / Real.sqrt (G.degree y : ℝ) := by
              rw [hnbr_x, Finset.sum_singleton, hx1, Nat.cast_one, one_mul]
            have hV'_only_y : (∑ u : delV x,
                (1 / Real.sqrt (G'.degree u : ℝ) - 1 / Real.sqrt (G.degree u.1 : ℝ)) *
                  ∑ v ∈ G'.neighborFinset u,
                    (1 / Real.sqrt (G'.degree v : ℝ) + 1 / Real.sqrt (G.degree v.1 : ℝ))) =
                (1 / Real.sqrt (G'.degree y' : ℝ) - 1 / Real.sqrt (G.degree y : ℝ)) *
                  ∑ v ∈ G'.neighborFinset y',
                    (2 / Real.sqrt (G.degree v.1 : ℝ)) := by
              rw [Finset.sum_eq_single y']
              · congr 1
                refine Finset.sum_congr rfl fun v hv => ?_
                have hvy : v ≠ y' := (G'.ne_of_adj ((G'.mem_neighborFinset y' v).mp hv)).symm
                have hnx : ¬ G.Adj x v.1 := fun ha =>
                  hvy (Subtype.ext (Finset.mem_singleton.mp
                    (by rw [← hnbr_x, G.mem_neighborFinset]; exact ha)))
                rw [ind_degree_of_not_adj G x hnx]
                ring
              · intro u _ huy
                have hnx : ¬ G.Adj x u.1 := fun ha =>
                  huy (Subtype.ext (Finset.mem_singleton.mp
                    (by rw [← hnbr_x, G.mem_neighborFinset]; exact ha)))
                rw [ind_degree_of_not_adj G x hnx, sub_self, zero_mul]
              · intro h; exact absurd (Finset.mem_univ y') h
            have hdy_eq : (G'.degree y' : ℝ) = (G.degree y : ℝ) - 1 := by
              have h : G'.degree y' + 1 = G.degree y :=
                ind_degree_of_adj G x (w := y') hxy
              have : G'.degree y' = G.degree y - 1 := by omega
              rw [this, Nat.cast_sub (by omega), Nat.cast_one]
            have hdiff_eq : randicSum G - randicSum G' =
                1 / Real.sqrt (G.degree y : ℝ) -
                  (1 / Real.sqrt ((G.degree y : ℝ) - 1) - 1 / Real.sqrt (G.degree y : ℝ)) *
                    ∑ v ∈ G'.neighborFinset y', (1 / Real.sqrt (G.degree v.1 : ℝ)) := by
              rw [hdiff, hx_part, hV'_only_y, hdy_eq]
              have h2 : ∑ v ∈ G'.neighborFinset y', (2 : ℝ) / Real.sqrt (G.degree v.1 : ℝ) =
                  2 * ∑ v ∈ G'.neighborFinset y', (1 / Real.sqrt (G.degree v.1 : ℝ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => by ring
              rw [h2]
              ring
            have hc_inv : 0 < 1 / Real.sqrt ((G.degree y : ℝ) - 1) -
                1 / Real.sqrt (G.degree y : ℝ) := by
              have hd1 : (0 : ℝ) < (G.degree y : ℝ) - 1 := by
                have : (2 : ℝ) ≤ G.degree y := by exact_mod_cast hy2
                linarith
              exact sub_pos.mpr (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hd1)
                (Real.sqrt_lt_sqrt hd1.le (by linarith)))
            have hsum_le : ∑ v ∈ G'.neighborFinset y', (1 / Real.sqrt (G.degree v.1 : ℝ)) ≤
                (G.degree y : ℝ) - 1 := by
              have hcard_y' : ((G'.neighborFinset y').card : ℝ) = (G.degree y : ℝ) - 1 := by
                rw [G'.card_neighborFinset_eq_degree, hdy_eq]
              calc ∑ v ∈ G'.neighborFinset y', (1 / Real.sqrt (G.degree v.1 : ℝ))
                  ≤ ∑ _v ∈ G'.neighborFinset y', (1 : ℝ) := by
                    refine Finset.sum_le_sum fun v _ => ?_
                    have h1 : (1 : ℝ) ≤ G.degree v.1 := by exact_mod_cast hdeg v.1
                    exact div_le_one_of_le₀
                      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1)
                      (Real.sqrt_nonneg _)
                _ = (G.degree y : ℝ) - 1 := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_y']
            have hdy_le_n : G.degree y ≤ n - 1 := by
              have := G.degree_lt_card_verts y
              omega
            have hgain_d : Real.sqrt (G.degree y : ℝ) - Real.sqrt ((G.degree y : ℝ) - 1) ≤
                randicSum G - randicSum G' := by
              rw [hdiff_eq, ← leaf_term_eq (G.degree y) hy2]
              exact sub_le_sub_left (mul_le_mul_of_nonneg_left hsum_le hc_inv.le) _
            have hgain_n : Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2) ≤
                Real.sqrt (G.degree y : ℝ) - Real.sqrt ((G.degree y : ℝ) - 1) := by
              have hsub := sqrt_sub_pred_le_of_le (by omega : 1 ≤ G.degree y) hdy_le_n
              rwa [Nat.cast_sub (by omega), Nat.cast_one,
                show ((n : ℝ) - 1) - 1 = (n : ℝ) - 2 by ring] at hsub
            have hmain_le : Real.sqrt ((n : ℝ) - 1) ≤ randicSum G := by
              linarith [hle_G', hgain_d, hgain_n]
            refine ⟨hmain_le, ⟨fun heq => ?_, fun ⟨c, ⟨e⟩⟩ => ?_⟩⟩
            · have hdy_eq_n : G.degree y = n - 1 := by
                by_contra hlt
                have hlt' : G.degree y < n - 1 := lt_of_le_of_ne hdy_le_n hlt
                have hstrict := sqrt_sub_pred_lt_of_lt (by omega : 1 ≤ G.degree y) hlt'
                rw [Nat.cast_sub (by omega), Nat.cast_one,
                  show ((n : ℝ) - 1) - 1 = (n : ℝ) - 2 by ring] at hstrict
                linarith [hle_G', hgain_d, hstrict, heq]
              have hsum_eq : ∑ v ∈ G'.neighborFinset y',
                  (1 / Real.sqrt (G.degree v.1 : ℝ)) = (G.degree y : ℝ) - 1 := by
                by_contra hne_sum
                have hlt_sum : ∑ v ∈ G'.neighborFinset y',
                    (1 / Real.sqrt (G.degree v.1 : ℝ)) < (G.degree y : ℝ) - 1 :=
                  lt_of_le_of_ne hsum_le hne_sum
                have hstrict : Real.sqrt (G.degree y : ℝ) - Real.sqrt ((G.degree y : ℝ) - 1) <
                    randicSum G - randicSum G' := by
                  rw [hdiff_eq, ← leaf_term_eq (G.degree y) hy2]
                  exact sub_lt_sub_left (mul_lt_mul_of_pos_left hlt_sum hc_inv) _
                rw [hdy_eq_n, Nat.cast_sub (by omega), Nat.cast_one] at hstrict
                have hn2_eq : ((n : ℝ) - 1) - 1 = (n : ℝ) - 2 := by ring
                rw [hn2_eq] at hstrict
                linarith [hle_G', hstrict, heq]
              have hnbr_all : G.neighborFinset y = Finset.univ.erase y := by
                refine Finset.eq_of_subset_of_card_le ?_ ?_
                · intro z hz
                  exact Finset.mem_erase.mpr
                    ⟨(G.ne_of_adj ((G.mem_neighborFinset y z).mp hz)).symm, Finset.mem_univ z⟩
                · rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard,
                    G.card_neighborFinset_eq_degree, hdy_eq_n]
              have hdeg1_all : ∀ v : V, v ≠ y → G.degree v = 1 := by
                intro v hvy
                by_cases hvx : v = x
                · exact hvx ▸ hx1
                · have hv_adj : G.Adj y v := by
                    rw [← G.mem_neighborFinset, hnbr_all, Finset.mem_erase]
                    exact ⟨hvy, Finset.mem_univ v⟩
                  have hv_mem : ⟨v, hvx⟩ ∈ G'.neighborFinset y' :=
                    (G'.mem_neighborFinset y' ⟨v, hvx⟩).mpr hv_adj
                  have hle1 : ∀ w ∈ G'.neighborFinset y',
                      1 / Real.sqrt (G.degree w.1 : ℝ) ≤ 1 := fun w _ => by
                    have h1 : (1 : ℝ) ≤ G.degree w.1 := by exact_mod_cast hdeg w.1
                    exact div_le_one_of_le₀
                      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1)
                      (Real.sqrt_nonneg _)
                  have hsum_1 : ∑ w ∈ G'.neighborFinset y', (1 : ℝ) =
                      (G.degree y : ℝ) - 1 := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one,
                      G'.card_neighborFinset_eq_degree, hdy_eq]
                  have hsub_0 : ∑ w ∈ G'.neighborFinset y',
                      ((1 : ℝ) - 1 / Real.sqrt (G.degree w.1 : ℝ)) = 0 := by
                    rw [Finset.sum_sub_distrib, hsum_1, hsum_eq, sub_self]
                  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun w hw =>
                    sub_nonneg.mpr (hle1 w hw)).mp hsub_0 ⟨v, hvx⟩ hv_mem
                  have hrt1 : Real.sqrt (G.degree v : ℝ) = 1 := by
                    have hs_pos : 0 < Real.sqrt (G.degree v : ℝ) :=
                      Real.sqrt_pos.mpr (by exact_mod_cast hdeg v)
                    have hdiv : (1 : ℝ) / Real.sqrt (G.degree v : ℝ) = 1 := by linarith
                    field_simp [hs_pos.ne'] at hdiv
                    linarith
                  have hsq1 : (G.degree v : ℝ) = 1 := by
                    have := congrArg (· ^ 2) hrt1
                    rw [Real.sq_sqrt (Nat.cast_nonneg _), one_pow] at this
                    exact this
                  exact_mod_cast hsq1
              refine ⟨y, ⟨{
                toEquiv := Equiv.refl V
                map_rel_iff' := fun {a b} => by
                  simp only [Equiv.refl_apply, SimpleGraph.starGraph_adj]
                  constructor
                  · rintro ⟨hab, ha | hb⟩
                    · rw [ha] at hab; rw [ha]
                      rw [← G.mem_neighborFinset, hnbr_all, Finset.mem_erase]
                      exact ⟨hab.symm, Finset.mem_univ b⟩
                    · rw [hb] at hab; rw [hb]
                      refine ((G.mem_neighborFinset y a).mp ?_).symm
                      rw [hnbr_all, Finset.mem_erase]
                      exact ⟨hab, Finset.mem_univ a⟩
                  · intro hab
                    refine ⟨G.ne_of_adj hab, ?_⟩
                    by_contra hnot
                    push Not at hnot
                    have hda := hdeg1_all a hnot.1
                    have hadj_ya : G.Adj a y := by
                      refine ((G.mem_neighborFinset y a).mp ?_).symm
                      rw [hnbr_all, Finset.mem_erase]
                      exact ⟨hnot.1, Finset.mem_univ a⟩
                    have hna : G.neighborFinset a = {y} := by
                      have hc : (G.neighborFinset a).card = 1 := by
                        rw [G.card_neighborFinset_eq_degree, hda]
                      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
                      have hy_in : y ∈ G.neighborFinset a :=
                        (G.mem_neighborFinset a y).mpr hadj_ya
                      rw [hz, Finset.mem_singleton] at hy_in
                      rw [hz, hy_in]
                    have hb_in : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
                    rw [hna, Finset.mem_singleton] at hb_in
                    exact hnot.2 hb_in }⟩⟩
            · rw [randicSum_congr e, randicSum_starGraph (by omega), hcard]
        · push Not at hleaf
          have h2 : ∀ v : V, 2 ≤ G.degree v := fun v => by
            have := hdeg v
            have := hleaf v
            omega
          have hnot_star := hnot_star_if_min2 h2
          rcases Nat.eq_or_lt_of_le hn3 with rfl | hn4
          · have hdeg2 : ∀ v : V, G.degree v = 2 := fun v => by
              have := G.degree_lt_card_verts v
              have := h2 v
              omega
            have hsum3 : (∑ u : V, ∑ v ∈ G.neighborFinset u,
                1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ))) = 3 := by
              have hinner : ∀ u : V, (∑ v ∈ G.neighborFinset u,
                  1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ))) = 1 := by
                intro u
                have hcon : ∑ v ∈ G.neighborFinset u,
                    1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) =
                    ∑ _v ∈ G.neighborFinset u, (1 / 2 : ℝ) := by
                  refine Finset.sum_congr rfl fun v _ => ?_
                  rw [hdeg2 u, hdeg2 v,
                    show ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
                    Real.sqrt_sq (by norm_num)]
                rw [hcon, Finset.sum_const, G.card_neighborFinset_eq_degree, hdeg2 u,
                  nsmul_eq_mul]
                norm_num
              simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
              norm_num
            have hval : randicSum G = 3 / 2 := by
              rw [randicSum, hsum3]
              norm_num
            have hlt : Real.sqrt ((3 : ℝ) - 1) < randicSum G := by
              rw [hval, show (3 : ℝ) - 1 = 2 by norm_num, Real.sqrt_lt' (by norm_num)]
              norm_num
            exact ⟨hlt.le,
              ⟨fun heq => absurd heq hlt.ne', fun h => absurd h hnot_star⟩⟩
          · have hne_V : (Finset.univ : Finset V).Nonempty :=
              Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
            obtain ⟨x, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset V)
              (fun v => G.degree v) hne_V
            set k := G.degree x
            have hk : 2 ≤ k := h2 x
            let G' := G.induce (delV x)
            have hcard_V' : Fintype.card (delV x) = n - 1 := by
              have := ind_card_ne x
              omega
            have hdeg_V' : ∀ w : delV x, 1 ≤ G'.degree w := by
              intro w
              by_cases hadj : G.Adj x w.1
              · have hdw : G'.degree w + 1 = G.degree w.1 :=
                  ind_degree_of_adj G x (w := w) hadj
                have hw2 := h2 w.1
                omega
              · rw [ind_degree_of_not_adj G x (w := w) hadj]
                exact hdeg w.1
            have hih := ih (n - 1) (by omega) (delV x) G' hcard_V' (by omega) hdeg_V'
            have hle_G' : Real.sqrt ((n : ℝ) - 2) ≤ randicSum G' := by
              have hcast : ((n - 1 : ℕ) : ℝ) - 1 = (n : ℝ) - 2 := by
                rw [Nat.cast_sub (by omega)]; push_cast; ring
              simpa [hcast] using hih.1
            have hdiff := randicSum_induce_diff G x
            dsimp only at hdiff
            have hV'_bound : (∑ u : delV x,
                (1 / Real.sqrt (G'.degree u : ℝ) - 1 / Real.sqrt (G.degree u.1 : ℝ)) *
                  ∑ v ∈ G'.neighborFinset u,
                    (1 / Real.sqrt (G'.degree v : ℝ) + 1 / Real.sqrt (G.degree v.1 : ℝ))) ≤
                ∑ u ∈ G.neighborFinset x,
                  ((1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ)) *
                    (((G.degree u : ℝ) - 1) *
                      (1 / Real.sqrt ((G.degree u : ℝ) - 1) -
                        1 / Real.sqrt (G.degree u : ℝ)))) := by
              have hterm_le : ∀ u : delV x,
                  (1 / Real.sqrt (G'.degree u : ℝ) - 1 / Real.sqrt (G.degree u.1 : ℝ)) *
                    ∑ v ∈ G'.neighborFinset u,
                      (1 / Real.sqrt (G'.degree v : ℝ) + 1 / Real.sqrt (G.degree v.1 : ℝ)) ≤
                  if G.Adj x u.1 then
                    (1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ)) *
                      (((G.degree u.1 : ℝ) - 1) *
                        (1 / Real.sqrt ((G.degree u.1 : ℝ) - 1) -
                          1 / Real.sqrt (G.degree u.1 : ℝ)))
                  else 0 := by
                intro u
                by_cases hxu : G.Adj x u.1
                · simp only [hxu, ↓reduceIte]
                  have hdu : G'.degree u + 1 = G.degree u.1 :=
                    ind_degree_of_adj G x (w := u) hxu
                  have hdu_real : (G'.degree u : ℝ) = (G.degree u.1 : ℝ) - 1 := by
                    have : G'.degree u = G.degree u.1 - 1 := by omega
                    rw [this, Nat.cast_sub (by have := h2 u.1; omega), Nat.cast_one]
                  have hdiff_nn : 0 ≤ 1 / Real.sqrt (G'.degree u : ℝ) -
                      1 / Real.sqrt (G.degree u.1 : ℝ) := by
                    rw [hdu_real]
                    have hdu1 : (0 : ℝ) < (G.degree u.1 : ℝ) - 1 := by
                      have : (2 : ℝ) ≤ G.degree u.1 := by exact_mod_cast h2 u.1
                      linarith
                    exact sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hdu1)
                      (Real.sqrt_le_sqrt (by linarith)))
                  have hsum_v : ∑ v ∈ G'.neighborFinset u,
                      (1 / Real.sqrt (G'.degree v : ℝ) + 1 / Real.sqrt (G.degree v.1 : ℝ)) ≤
                      ((G.degree u.1 : ℝ) - 1) *
                        (1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ)) := by
                    have hle_pt : ∀ v : delV x,
                        1 / Real.sqrt (G'.degree v : ℝ) + 1 / Real.sqrt (G.degree v.1 : ℝ) ≤
                        1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ) := by
                      intro v
                      have hmin_v := hmin v.1 (Finset.mem_univ v.1)
                      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
                        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                        linarith
                      have hkv : (k : ℝ) ≤ G.degree v.1 := by exact_mod_cast hmin_v
                      have hkv' : (k : ℝ) - 1 ≤ G'.degree v := by
                        by_cases hxv : G.Adj x v.1
                        · have hdv : G'.degree v + 1 = G.degree v.1 :=
                            ind_degree_of_adj G x (w := v) hxv
                          have : k - 1 ≤ G'.degree v := by omega
                          rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]
                          exact_mod_cast this
                        · rw [ind_degree_of_not_adj G x (w := v) hxv]
                          linarith
                      exact add_le_add
                        (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk1) (Real.sqrt_le_sqrt hkv'))
                        (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
                          (Real.sqrt_le_sqrt hkv))
                    calc ∑ v ∈ G'.neighborFinset u,
                          (1 / Real.sqrt (G'.degree v : ℝ) + 1 / Real.sqrt (G.degree v.1 : ℝ))
                        ≤ ∑ _v ∈ G'.neighborFinset u,
                            (1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ)) :=
                          Finset.sum_le_sum fun v _ => hle_pt v
                      _ = ((G.degree u.1 : ℝ) - 1) *
                            (1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ)) := by
                          rw [Finset.sum_const, nsmul_eq_mul, G'.card_neighborFinset_eq_degree,
                            hdu_real]
                  calc (1 / Real.sqrt (G'.degree u : ℝ) - 1 / Real.sqrt (G.degree u.1 : ℝ)) *
                        ∑ v ∈ G'.neighborFinset u,
                          (1 / Real.sqrt (G'.degree v : ℝ) + 1 / Real.sqrt (G.degree v.1 : ℝ))
                      ≤ (1 / Real.sqrt (G'.degree u : ℝ) - 1 / Real.sqrt (G.degree u.1 : ℝ)) *
                          (((G.degree u.1 : ℝ) - 1) *
                            (1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ))) :=
                        mul_le_mul_of_nonneg_left hsum_v hdiff_nn
                    _ = _ := by rw [hdu_real]; ring
                · simp only [hxu, ↓reduceIte]
                  rw [ind_degree_of_not_adj G x (w := u) hxu, sub_self, zero_mul]
              refine (Finset.sum_le_sum fun u _ => hterm_le u).trans_eq ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
              · intro u hu
                rw [Finset.mem_filter] at hu
                rw [G.mem_neighborFinset]
                exact hu.2
              · intro u₁ _ u₂ _ h; exact Subtype.ext h
              · intro w hw
                rw [G.mem_neighborFinset] at hw
                exact ⟨⟨w, (G.ne_of_adj hw).symm⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
              · intro _ _; rfl
            have hdiff_gt : Real.sqrt ((n : ℝ) - 1) - Real.sqrt ((n : ℝ) - 2) <
                randicSum G - randicSum G' := by
              have hstep1 : ∑ u ∈ G.neighborFinset x,
                  (1 / Real.sqrt ((k : ℝ) * (G.degree u : ℝ)) -
                    (1 / 2 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ)) *
                      (((G.degree u : ℝ) - 1) *
                        (1 / Real.sqrt ((G.degree u : ℝ) - 1) -
                          1 / Real.sqrt (G.degree u : ℝ)))) ≤
                  randicSum G - randicSum G' := by
                have hm : (1 / 2 : ℝ) * ∑ u ∈ G.neighborFinset x,
                    ((1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ)) *
                      (((G.degree u : ℝ) - 1) *
                        (1 / Real.sqrt ((G.degree u : ℝ) - 1) -
                          1 / Real.sqrt (G.degree u : ℝ)))) =
                    ∑ u ∈ G.neighborFinset x,
                      ((1 / 2 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ)) *
                        (((G.degree u : ℝ) - 1) *
                          (1 / Real.sqrt ((G.degree u : ℝ) - 1) -
                            1 / Real.sqrt (G.degree u : ℝ)))) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun u _ => by ring
                rw [hdiff, Finset.sum_sub_distrib, ← hm]
                have hfst : ∑ u ∈ G.neighborFinset x,
                    1 / Real.sqrt ((k : ℝ) * (G.degree u : ℝ)) =
                    ∑ u ∈ G.neighborFinset x,
                      1 / Real.sqrt ((G.degree x : ℝ) * (G.degree u : ℝ)) := rfl
                rw [hfst]
                exact sub_le_sub_left (mul_le_mul_of_nonneg_left hV'_bound (by norm_num)) _
              have hne_nx : (G.neighborFinset x).Nonempty := by
                rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]
                omega
              have hstep2 : ∑ _u ∈ G.neighborFinset x,
                  (1 / (4 * Real.sqrt ((n : ℝ) - 1))) *
                    (3 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k : ℝ) - 1)) <
                  ∑ u ∈ G.neighborFinset x,
                    (1 / Real.sqrt ((k : ℝ) * (G.degree u : ℝ)) -
                      (1 / 2 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) + 1 / Real.sqrt (k : ℝ)) *
                        (((G.degree u : ℝ) - 1) *
                          (1 / Real.sqrt ((G.degree u : ℝ) - 1) -
                            1 / Real.sqrt (G.degree u : ℝ)))) := by
                refine Finset.sum_lt_sum_of_nonempty hne_nx fun u hu => ?_
                have hku : k ≤ G.degree u := hmin u (Finset.mem_univ u)
                have hun : G.degree u ≤ n - 1 := by
                  have := G.degree_lt_card_verts u
                  omega
                exact neighbor_gain_gt n k (G.degree u) hn4 hk hku hun
              have hstep3 : ∑ _u ∈ G.neighborFinset x,
                  (1 / (4 * Real.sqrt ((n : ℝ) - 1))) *
                    (3 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k : ℝ) - 1)) =
                  (k : ℝ) * ((1 / (4 * Real.sqrt ((n : ℝ) - 1))) *
                    (3 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k : ℝ) - 1))) := by
                rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
              have hstep4 := min_deg_sum_gt n k hn4 hk
              linarith
            have hlt_main : Real.sqrt ((n : ℝ) - 1) < randicSum G := by linarith
            exact ⟨hlt_main.le,
              ⟨fun heq => absurd heq hlt_main.ne', fun h => absurd h hnot_star⟩⟩

end MainProof

/-- **Bollobás–Erdős extremal Randić connectivity index theorem.** Let $G$ be a finite simple
graph on $n \ge 2$ vertices with no isolated vertices, so that every vertex degree $d_v$ is at
least $1$. Then its Randić index $R(G) = \sum_{uv \in E(G)} 1/\sqrt{d_u d_v}$ satisfies
$R(G) \ge \sqrt{n - 1}$, with equality if and only if $G$ is isomorphic to the star
$K_{1,n-1}$, the graph in which one vertex is adjacent to every other vertex and there are no
other edges.

Source: X. Li and Y. Shi, *A survey on the Randić index*, MATCH Communications in Mathematical
and in Computer Chemistry 59 (2008) 127–156 (Theorem 2.13, p. 131), which states that the star
attains the minimum of $R$ over the graphs of order $n$ without isolated vertices, crediting
B. Bollobás and P. Erdős (1998) and, independently, L. Pavlović and I. Gutman (2001); S. O and
Y. Shi, *Sharp bounds for the Randić index of graphs with given minimum and maximum degree*,
Discrete Applied Mathematics 247 (2018) 111–115, https://doi.org/10.1016/j.dam.2018.03.064;
read in arXiv version 1705.05963v1 (Section 1, p. 2), which states that every graph of order $n$
without isolated vertices has $R \ge \sqrt{n - 1}$, with equality if and only if it is a star,
crediting B. Bollobás and P. Erdős (1998). -/
public theorem sqrt_sub_one_le_randicConnectivityIndex (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 2 ≤ n) (hdeg : ∀ v : Fin n, 1 ≤ G.degree v) :
    Real.sqrt ((n : ℝ) - 1) ≤ randicConnectivityIndex G ∧
      (randicConnectivityIndex G = Real.sqrt ((n : ℝ) - 1) ↔
        ∃ c : Fin n, Nonempty (G ≃g SimpleGraph.starGraph c)) := by
  rw [randicConnectivityIndex_eq_randicSum]
  exact bollobas_erdos_aux n (Fin n) G (Fintype.card_fin n) hn hdeg

end WantedExt.Chemistry.ChemicalGraphTheory
