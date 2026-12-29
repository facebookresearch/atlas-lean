/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.CancerGenomics.ConnectedKSetLogRank

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# NP-hardness of connected log-rank selection with a low-degree vertex

The proof of `maxConnectedKSetLogRank_npHard_of_exists_degree_le` reduces exact-size vertex
cover to connected gene selection on a star with an additional isolated vertex. The isolated
vertex satisfies the degree bound for every positive constant. Only one patient has an observed
death. The score reaches the threshold exactly when the selection includes the hub and at least
one endpoint of every edge.

F. Altieri, T. V. Hansen and F. Vandin, *NoMAS: a computational approach to find mutated
subnetworks associated with survival in genome-wide cancer studies*, Frontiers in Genetics 10
(2019) 265 (PMC6468148), Section 2.1, Theorem 2.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.ConnectedKSetLogRankWanted

open Domains.Biology.CancerGenomics.ConnectedKSetLogRank
open Cslib.Complexity Cslib.Complexity.Karp MetaMathlibExt Finset

private abbrev Patient := (ℕ × ℕ) × Bool

private def mutates (n g : ℕ) (p : Patient) : Bool :=
  if p.2 then g == p.1.1 || g == p.1.2 else g == n

private def padding (q : ℕ) := 3 * (q + 1)

private def censorList (q : ℕ) : List Bool :=
  List.replicate (q + padding q) false ++ true :: List.replicate (q + 1) false

private def mutationRow (n : ℕ) (ps : List Patient) (g : ℕ) : List Bool :=
  (ps.map (mutates n g) ++ List.replicate (padding ps.length) (g == n)) ++
    (g == n) :: List.replicate (ps.length + 1) false

private def instanceOf (k n : ℕ) (ps : List Patient) : ConnectedKSetInstance :=
  ((List.range n).map (·, n), censorList ps.length,
    (List.range (n + 2)).map (mutationRow n ps), k + 1,
    (false, 1, 2 * (ps.length + 1 + 1)))

private theorem genes (k n : ℕ) (ps : List Patient) :
    (instanceOf k n ps).2.numGenes = n + 2 := by
  simp [instanceOf, KSetInstance.numGenes]

private theorem patients (k n : ℕ) (ps : List Patient) :
    (instanceOf k n ps).2.numPatients = ps.length + padding ps.length + 1 + (ps.length + 1) := by
  simp [instanceOf, KSetInstance.numPatients, censorList]
  omega

private def hub (k n : ℕ) (ps : List Patient) : Fin (instanceOf k n ps).2.numGenes :=
  ⟨n, by rw [genes]; omega⟩

private def isolated (k n : ℕ) (ps : List Patient) : Fin (instanceOf k n ps).2.numGenes :=
  ⟨n + 1, by rw [genes]; omega⟩

private def vertex (k n : ℕ) (ps : List Patient) : Fin n ↪ Fin (instanceOf k n ps).2.numGenes :=
  ⟨fun g => ⟨g, by rw [genes]; exact g.isLt.trans (by omega)⟩,
    fun _ _ h => Fin.ext (congrArg (fun v : Fin (instanceOf k n ps).2.numGenes => v.val) h)⟩

private theorem star_adj (k n : ℕ) (ps : List Patient) (u v : Fin (instanceOf k n ps).2.numGenes) :
    (instanceOf k n ps).graph.Adj u v ↔
      (u.val < n ∧ v.val = n) ∨ (v.val < n ∧ u.val = n) := by
  have hedge (a b : ℕ) : (a, b) ∈ (instanceOf k n ps).1 ↔ a < n ∧ b = n := by
    change (a, b) ∈ (List.range n).map (·, n) ↔ _
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨j, hj, rfl, rfl⟩
      exact ⟨hj, rfl⟩
    · rintro ⟨ha, rfl⟩
      exact ⟨a, ha, rfl, rfl⟩
  change (u ≠ v ∧ ((u.val, v.val) ∈ _ ∨ (v.val, u.val) ∈ _)) ↔ _
  rw [hedge, hedge]
  exact ⟨And.right, fun h => ⟨fun e => by subst v; omega, h⟩⟩

private theorem isolated_no_adj (k n : ℕ) (ps : List Patient)
    (v : Fin (instanceOf k n ps).2.numGenes) :
    ¬ (instanceOf k n ps).graph.Adj (isolated k n ps) v := by
  rw [star_adj]
  change ¬ ((n + 1 < n ∧ v.val = n) ∨ (v.val < n ∧ n + 1 = n))
  omega

private theorem instance_wellFormed (k n : ℕ) (ps : List Patient) :
    (instanceOf k n ps).WellFormed := by
  refine ⟨⟨?_, by simp [instanceOf]⟩, ?_, ?_⟩
  · intro r hr
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hr
    simp [mutationRow, censorList, instanceOf, Nat.add_assoc]
  · exact List.nodup_range.map (fun _ _ h => congrArg Prod.fst h)
  · intro e he
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
    simp only [List.mem_range] at hg
    refine ⟨by rw [genes]; omega, by rw [genes]; omega, by omega, ?_⟩
    intro hr
    obtain ⟨j, hj, h⟩ := List.mem_map.1 hr
    have := congrArg Prod.snd h
    omega

open Classical in
private theorem instance_degree (γ C : ℝ) (hC : 0 ≤ C) (k n : ℕ) (ps : List Patient) :
    (instanceOf k n ps).HasVertexOfDegreeLe γ C := by
  refine ⟨isolated k n ps, ?_⟩
  have hn : (instanceOf k n ps).graph.neighborFinset (isolated k n ps) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro v hv
    exact isolated_no_adj k n ps v ((SimpleGraph.mem_neighborFinset _ _ _).1 hv)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hn]
  simp only [Finset.card_empty, Nat.cast_zero]
  exact mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private def observed (k n : ℕ) (ps : List Patient) :
    Fin (instanceOf k n ps).2.numPatients :=
  ⟨ps.length + padding ps.length, by rw [patients]; omega⟩

private theorem marker_entry (b : Bool) (tail d : ℕ)
    (h : d < (b :: List.replicate tail false).length) :
    (b :: List.replicate tail false)[d] = (if d = 0 then b else false) := by
  cases d <;> simp

private theorem censoring_eq (k n : ℕ) (ps : List Patient)
    (j : Fin (instanceOf k n ps).2.numPatients) :
    (instanceOf k n ps).2.censoring j = decide (j = observed k n ps) := by
  change (censorList ps.length)[j.val] = _
  simp only [censorList, List.getElem_append, List.length_replicate, List.getElem_replicate,
    marker_entry, Fin.ext_iff, observed]
  by_cases he : j.val = ps.length + padding ps.length
  · simp [he]
  · by_cases h : j.val < ps.length + padding ps.length
    · simp [h, he]
    · have hn : j.val - (ps.length + padding ps.length) ≠ 0 := by omega
      simp [h, he, hn]

private theorem mutation_eq (k n : ℕ) (ps : List Patient)
    (g : Fin (instanceOf k n ps).2.numGenes) (j : Fin (instanceOf k n ps).2.numPatients) :
    (instanceOf k n ps).2.mutation g j =
      if hj : j.val < ps.length then mutates n g.val ps[j.val]
      else if j.val ≤ (observed k n ps).val then g.val == n else false := by
  have hj' : j.val < (mutationRow n ps g.val).length := by
    have h := j.isLt.trans_le (patients k n ps).le
    simp only [mutationRow, List.length_append, List.length_map, List.length_replicate,
      List.length_cons]
    omega
  change (((List.range (n + 2)).map (mutationRow n ps))[g.val]).getD j.val false = _
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hj']
  simp only [mutationRow, List.getElem_append, List.length_append, List.length_map,
    List.length_replicate, List.getElem_map, List.getElem_replicate, marker_entry, observed]
  by_cases hj : j.val < ps.length
  · have h := hj.trans_le (Nat.le_add_right ps.length (padding ps.length))
    simp [hj, h]
  · rcases lt_trichotomy j.val (ps.length + padding ps.length) with h | h | h
    · simp [hj, h, h.le]
    · simp [h]
    · have hd : j.val - (ps.length + padding ps.length) ≠ 0 := by omega
      simp [hj, h.not_gt, h.not_ge, hd]

private theorem coverage_iff {G : Type*} {m : ℕ} (M : G → Fin m → Bool)
    (S : Finset G) (j : Fin m) :
    coverage M S j = true ↔ ∃ g ∈ S, M g j = true := by
  classical
  simp [coverage]

private theorem coverage_middle (k n : ℕ) (ps : List Patient)
    (S : Finset (Fin (instanceOf k n ps).2.numGenes))
    (j : Fin (instanceOf k n ps).2.numPatients) (hl : ps.length ≤ j.val)
    (hr : j.val ≤ (observed k n ps).val) :
    coverage (instanceOf k n ps).2.mutation S j = true ↔ hub k n ps ∈ S := by
  simp only [coverage_iff, mutation_eq, dite_eq_right (Nat.not_lt.2 hl), ite_eq_left hr, beq_iff_eq]
  exact ⟨fun ⟨g, hg, e⟩ => (show g = hub k n ps from Fin.ext e) ▸ hg, fun hg => ⟨_, hg, rfl⟩⟩

private theorem coverage_tail (k n : ℕ) (ps : List Patient)
    (S : Finset (Fin (instanceOf k n ps).2.numGenes))
    (j : Fin (instanceOf k n ps).2.numPatients) (hj : (observed k n ps).val < j.val) :
    coverage (instanceOf k n ps).2.mutation S j = false := by
  have hn : ¬ j.val < ps.length := by
    change ps.length + padding ps.length < j.val at hj
    omega
  rw [← Bool.not_eq_true, coverage_iff]
  simp [mutation_eq, hn, Nat.not_le.2 hj]

private theorem score_criterion (k n : ℕ) (ps : List Patient)
    (S : Finset (Fin (instanceOf k n ps).2.numGenes)) :
    (instanceOf k n ps).2.threshold ≤
        score (instanceOf k n ps).2.mutation (instanceOf k n ps).2.censoring S ↔
      hub k n ps ∈ S ∧ ∀ p ∈ ps, ∃ g ∈ S, mutates n g.val p = true := by
  classical
  let i := (instanceOf k n ps).2
  let q := ps.length
  let t := q + 1
  let o := observed k n ps
  let x := coverage i.mutation S
  let a := mutatedCount x
  have ho : o.val = 4 * t - 1 := by dsimp [o, observed, t, q, padding]; omega
  have hm : i.numPatients = 5 * t := by rw [patients]; dsimp [t, q, padding]; omega
  have ht : (0 : ℝ) < (t : ℝ) := by positivity
  have ht' : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hc : i.threshold = 1 / (2 * ((t : ℝ) + 1)) := by
    simp [i, instanceOf, KSetInstance.threshold, t, q]
  have htail (j : Fin i.numPatients) (hj : o < j) : x j = false :=
    coverage_tail k n ps S j hj
  have hevent : x o = true ↔ hub k n ps ∈ S :=
    coverage_middle k n ps S o (Nat.le_add_right _ _) le_rfl
  -- After the sole observed death all patients are unmutated. At that death the number
  -- still at risk in the mutated group is therefore exactly the event patient's indicator.
  have hdiff : (a : ℝ) - mutatedBefore x o = (x o).toNat := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin i.numPatients))
      (· < o) (fun j => (x j).toNat)
    have hsingle : (∑ j with ¬ j < o, (x j).toNat) = (x o).toNat := by
      apply Finset.sum_eq_single o
      · intro j hj hne
        have hle := le_of_not_gt (Finset.mem_filter.1 hj).2
        simp [htail j (lt_of_le_of_ne hle hne.symm)]
      · simp
    rw [hsingle] at hsplit
    have hn : a = mutatedBefore x o + (x o).toNat := hsplit.symm
    rw [hn, Nat.cast_add]
    ring
  have hlog : logRank x i.censoring = ((x o).toNat : ℝ) * ((t : ℝ) / ((t : ℝ) + 1)) := by
    unfold logRank
    rw [Finset.sum_eq_single o]
    · have hden : (i.numPatients : ℝ) - (o.val : ℝ) = (t : ℝ) + 1 := by
        have hh : i.numPatients = o.val + t + 1 := by omega
        have hr : (i.numPatients : ℝ) = (o.val : ℝ) + t + 1 := by exact_mod_cast hh
        linarith
      have hcens : i.censoring o = true := by simp [i, o, censoring_eq]
      simp only [hcens, Bool.toNat_true, Nat.cast_one, one_mul]
      rw [hdiff, hden]
      field_simp
      ring
    · intro j _ hj
      have hcens : i.censoring j = false := by simpa [i, censoring_eq] using hj
      simp [hcens]
    · simp
  have hsum : (∑ j : Fin i.numPatients, if j ≤ o then 1 else 0) = 4 * t := by
    have hf : (univ.filter fun j => j ≤ o) = Finset.Iic o := by ext j; simp
    rw [← Finset.sum_filter, hf]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_Iic]
    change o.val + 1 = 4 * t
    omega
  have hmax : a ≤ 4 * t := by
    rw [← hsum]
    apply Finset.sum_le_sum
    intro j _
    split_ifs with h
    · exact Bool.toNat_le _
    · simp [htail j (lt_of_not_ge h)]
  have hfull : a = 4 * t ↔ ∀ j : Fin i.numPatients, j ≤ o → x j = true := by
    rw [← hsum]
    constructor
    · intro h j hj
      have he := (Finset.sum_eq_sum_iff_of_le (s := univ)
        (f := fun j : Fin i.numPatients => (x j).toNat)
        (g := fun j => if j ≤ o then 1 else 0)
        (by
          intro l _
          split_ifs with hl
          · exact Bool.toNat_le _
          · simp [htail l (lt_of_not_ge hl)])).1 h j (mem_univ j)
      simpa [hj] using he
    · intro h
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ≤ o
      · simp [hj, h j hj]
      · simp [hj, htail j (lt_of_not_ge hj)]
  have hpairs :
      (∀ j : Fin i.numPatients, j < o → j.val < q → x j = true) ↔
        ∀ p ∈ ps, ∃ g ∈ S, mutates n g.val p = true := by
    constructor
    · intro h p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
      let j' : Fin i.numPatients := ⟨j, by omega⟩
      have hx := h j' (by change j < o.val; omega) hj
      simpa [x, i, coverage_iff, mutation_eq, j', hj] using hx
    · intro h j _ hj
      simpa [x, i, coverage_iff, mutation_eq, q, hj] using
        h ps[j.val] (List.getElem_mem (l := ps) hj)
  change i.threshold ≤ score i.mutation i.censoring S ↔ _
  rw [hc, score]
  change 1 / (2 * ((t : ℝ) + 1)) ≤
    logRank x i.censoring / √((a : ℝ) * ((i.numPatients : ℝ) - a)) ↔ _
  rw [hlog]
  by_cases hh : hub k n ps ∈ S
  · have hz := hevent.2 hh
    simp only [hh, true_and, hz, Bool.toNat_true, Nat.cast_one, one_mul]
    have hmin : 3 * t ≤ a := by
      have hsum : (∑ j : Fin i.numPatients, if q ≤ j.val ∧ j ≤ o then 1 else 0) ≤ a := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with hj
        · have hx : x j = true := (coverage_middle k n ps S j hj.1 hj.2).2 hh
          simp [hx]
        · exact Nat.zero_le _
      have heq : (∑ j : Fin i.numPatients, if q ≤ j.val ∧ j ≤ o then 1 else 0) =
          o.val + 1 - q := by
        classical
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
        have hf : (univ.filter fun j : Fin i.numPatients => q ≤ j.val ∧ j ≤ o) =
            Finset.Icc ⟨q, by omega⟩ o := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
          rfl
        rw [hf, Fin.card_Icc]
      rw [heq] at hsum
      dsimp [t] at *
      omega
    have hmaxR : (a : ℝ) ≤ 4 * (t : ℝ) := by exact_mod_cast hmax
    have hminR : 3 * (t : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmin
    have hprod : (0 : ℝ) < (a : ℝ) * (5 * (t : ℝ) - a) := by
      apply mul_pos <;> linarith
    have den_sq := Real.sq_sqrt hprod.le
    have den_pos := Real.sqrt_pos.2 hprod
    rw [hm, Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ den_pos]
    -- The threshold requires a(5t - a) ≤ 4t². Padding puts a between 3t and 4t,
    -- so (4t - a)(a - t) ≤ 0 forces a = 4t and hence coverage through the observed death.
    have hineq : 1 / (2 * ((t : ℝ) + 1)) * √((a : ℝ) * (5 * (t : ℝ) - a)) ≤
        (t : ℝ) / ((t : ℝ) + 1) ↔ a = 4 * t := by
      have hscale : (0 : ℝ) < 2 * ((t : ℝ) + 1) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hscale]
      have hcancel : (t : ℝ) / ((t : ℝ) + 1) * (2 * ((t : ℝ) + 1)) = 2 * t := by
        field_simp
      rw [one_mul, hcancel]
      constructor
      · intro hs
        have hs2 := mul_self_le_mul_self den_pos.le hs
        have hmul : 0 ≤ (4 * (t : ℝ) - a) * ((a : ℝ) - t) := by
          apply mul_nonneg <;> linarith
        have hhzero : (4 * (t : ℝ) - a) * ((a : ℝ) - t) = 0 := by
          nlinarith only [hs2, den_sq, hmul]
        rcases mul_eq_zero.mp hhzero with hh | hh
        · exact_mod_cast (sub_eq_zero.mp hh).symm
        · linarith
      · intro ha
        have ha' : (a : ℝ) = 4 * (t : ℝ) := by exact_mod_cast ha
        have he : (a : ℝ) * (5 * (t : ℝ) - a) = (2 * (t : ℝ)) ^ 2 := by rw [ha']; ring
        rw [he, Real.sqrt_sq (by positivity)]
    rw [hineq, hfull, ← hpairs]
    exact ⟨fun h j hj _ => h j hj.le, fun h j hj => by
      by_cases hq : j.val < q
      · exact h j (show j.val < o.val by omega) hq
      · exact (coverage_middle k n ps S j (Nat.le_of_not_gt hq) hj).2 hh⟩
  · have hz : x o = false := Bool.eq_false_iff.2 (fun h => hh (hevent.1 h))
    simp only [hz, Bool.toNat_false, Nat.cast_zero, zero_mul, zero_div, hh, false_and,
      iff_false, not_le]
    positivity

private theorem hub_not_mem_map (k n : ℕ) (ps : List Patient) (T : Finset (Fin n)) :
    hub k n ps ∉ T.map (vertex k n ps) := by
  intro h
  obtain ⟨g, _, he⟩ := Finset.mem_map.1 h
  exact g.isLt.ne (congrArg Fin.val he)

open Classical in
private theorem star_connected (k n : ℕ) (ps : List Patient) (T : Finset (Fin n)) :
    ((instanceOf k n ps).graph.induce
      (↑(insert (hub k n ps) (T.map (vertex k n ps))) : Set _)).Connected := by
  let S := insert (hub k n ps) (T.map (vertex k n ps))
  let center : (S : Set (Fin (instanceOf k n ps).2.numGenes)) :=
    ⟨hub k n ps, Finset.mem_insert_self _ _⟩
  have reaches (v : (S : Set (Fin (instanceOf k n ps).2.numGenes))) :
      ((instanceOf k n ps).graph.induce (S : Set _)).Reachable v center := by
    obtain hv | hv := Finset.mem_insert.1 v.2
    · have eq : v = center := Subtype.ext hv
      rw [eq]
    · obtain ⟨g, _, h⟩ := Finset.mem_map.1 hv
      apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.induce_adj, star_adj]
      exact Or.inl ⟨show v.val.val < n from (congrArg Fin.val h) ▸ g.isLt, rfl⟩
  exact { preconnected := fun u v => (reaches u).trans (reaches v).symm, nonempty := ⟨center⟩ }

open Classical in
private theorem erase_hub (k n : ℕ) (ps : List Patient)
    (S : Finset (Fin (instanceOf k n ps).2.numGenes))
    (hc : ((instanceOf k n ps).graph.induce (S : Set _)).Connected)
    (hh : hub k n ps ∈ S) :
    ∃ T : Finset (Fin n), S = insert (hub k n ps) (T.map (vertex k n ps)) := by
  have hno : isolated k n ps ∉ S := by
    intro hi
    let a : (S : Set (Fin (instanceOf k n ps).2.numGenes)) := ⟨isolated k n ps, hi⟩
    let b : (S : Set (Fin (instanceOf k n ps).2.numGenes)) := ⟨hub k n ps, hh⟩
    have hab : a ≠ b := by
      intro eq
      have h := congrArg (fun v : (S : Set (Fin (instanceOf k n ps).2.numGenes)) => v.val.val) eq
      change n + 1 = n at h
      omega
    obtain ⟨w⟩ := hc a b
    exact isolated_no_adj k n ps _ (w.adj_snd (SimpleGraph.Walk.not_nil_of_ne hab))
  refine ⟨univ.filter (fun g => vertex k n ps g ∈ S), ?_⟩
  ext g
  simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hg
    by_cases he : g.val = n
    · exact Or.inl (Fin.ext he)
    · have hlt : g.val < n := by
        have hbound := g.isLt.trans_le (genes k n ps).le
        have hne : g.val ≠ n + 1 := fun e => hno ((show g = isolated k n ps from Fin.ext e) ▸ hg)
        omega
      exact Or.inr ⟨⟨g.val, hlt⟩, hg, Fin.ext rfl⟩
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · exact hh
    · exact hv

private theorem edge_mem_zip {n : ℕ} {bs : List Bool}
    (hlen : bs.length = (pairs n).length) {u v : Fin n} (h : u.val < v.val) :
    ((u.val, v.val), true) ∈ (pairs n).zip bs ↔ (toGraph n bs).Adj u v := by
  change _ ↔ u ≠ v ∧ adjBits n bs u.val v.val = true
  rw [adjBits_eq_getElem hlen h v.isLt]
  have hi := List.idxOf_lt_length_of_mem (mem_pairs.2 ⟨h, v.isLt⟩)
  constructor
  · intro hm
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 hm
    simp only [List.getElem_zip, Prod.mk.injEq] at he
    have hij : (pairs n).idxOf (u.val, v.val) = j := by
      rw [← he.1, (pairs_nodup n).idxOf_getElem]
    exact ⟨fun e => h.ne (congrArg Fin.val e), by simpa [hij] using he.2⟩
  · intro ha
    have hz : (pairs n).idxOf (u.val, v.val) < ((pairs n).zip bs).length := by
      simpa [hlen] using hi
    exact List.mem_iff_getElem.2 ⟨_, hz, by
      rw [List.getElem_zip, List.getElem_idxOf hi, ha.2]⟩

private theorem feasible_iff (k n : ℕ) (bs : List Bool)
    (hlen : bs.length = (pairs n).length) :
    (instanceOf k n ((pairs n).zip bs)).Feasible ↔
      ∃ T : Finset (Fin n), T.card = k ∧ (toGraph n bs).IsVertexCover (T : Set (Fin n)) := by
  classical
  let ps := (pairs n).zip bs
  let e := vertex k n ps
  let center := hub k n ps
  have hsize : (instanceOf k n ps).2.size = k + 1 := rfl
  have hcard (T : Finset (Fin n)) : (insert center (T.map e)).card = T.card + 1 := by
    rw [Finset.card_insert_of_notMem (hub_not_mem_map k n ps T), Finset.card_map]
  have hmem (T : Finset (Fin n)) (u : Fin n) :
      e u ∈ insert center (T.map e) ↔ u ∈ T := by
    have hne : e u ≠ center := fun h => u.isLt.ne (congrArg Fin.val h)
    simp [hne]
  have hcover (T : Finset (Fin n)) :
      (∀ p ∈ ps, ∃ g ∈ insert center (T.map e), mutates n g.val p = true) ↔
        (toGraph n bs).IsVertexCover (T : Set (Fin n)) := by
    have hf (u v : Fin n) :
        (∃ g ∈ insert center (T.map e), mutates n g.val ((u.val, v.val), true) = true) ↔
          u ∈ T ∨ v ∈ T := by
      constructor
      · rintro ⟨g, hg, hm⟩
        simp only [mutates, ite_true, Bool.or_eq_true, beq_iff_eq] at hm
        rcases hm with eq | eq
        · exact Or.inl ((hmem T u).1 ((show g = e u from Fin.ext eq) ▸ hg))
        · exact Or.inr ((hmem T v).1 ((show g = e v from Fin.ext eq) ▸ hg))
      · rintro (hu | hv)
        · exact ⟨e u, (hmem T u).2 hu, by change (u.val == u.val || u.val == v.val) = true; simp⟩
        · exact ⟨e v, (hmem T v).2 hv, by change (v.val == u.val || v.val == v.val) = true; simp⟩
    constructor
    · intro h u v hadj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hadj.ne) with huv | hvu
      · exact (hf u v).1 (h _ ((edge_mem_zip hlen huv).2 hadj))
      · exact ((hf v u).1 (h _ ((edge_mem_zip hlen hvu).2 hadj.symm))).symm
    · intro h p hp
      obtain ⟨⟨u, v⟩, b⟩ := p
      cases b with
      | false => exact ⟨center, Finset.mem_insert_self _ _, by simp [mutates, center, hub]⟩
      | true =>
        have hpair : (u, v) ∈ pairs n := (List.of_mem_zip hp).1
        obtain ⟨huv, hv⟩ := mem_pairs.1 hpair
        let u' : Fin n := ⟨u, huv.trans hv⟩
        let v' : Fin n := ⟨v, hv⟩
        exact (hf u' v').2 (h ((edge_mem_zip hlen huv).1 hp))
  constructor
  · rintro ⟨S, hk, hc, hs⟩
    obtain ⟨hh, hp⟩ := (score_criterion k n ps S).1 hs
    obtain ⟨T, rfl⟩ := erase_hub k n ps S hc hh
    change (insert center (T.map e)).card = _ at hk
    rw [hcard, hsize] at hk
    exact ⟨T, by omega, (hcover T).1 hp⟩
  · rintro ⟨T, hk, hc⟩
    refine ⟨insert center (T.map e), by rw [hcard, hk, hsize], star_connected k n ps T, ?_⟩
    exact (score_criterion k n ps _).2 ⟨Finset.mem_insert_self _ _, (hcover T).2 hc⟩

open ComplexityTheory Cslib.Complexity.PolynomialEncoding
  Cslib.Complexity.PolynomialEncoding.StreamScan
  Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Word := List Bool
private abbrev UnaryGraph := Word × Word × Word

private def unaryPrefix : Word → Word :=
  scan (fun (q : Bool) b => (q && b, if q && b then [true] else [])) (fun _ => []) true

private def suffix : Word → Word :=
  scan (fun (q : Bool) b => (q && b, if q && b then [] else [b])) (fun _ => []) true

private theorem prefix_unary (k : ℕ) (r : Word) :
    unaryPrefix (List.replicate k true ++ false :: r) = List.replicate k true := by
  have hstop (x : Word) :
      scan (fun (q : Bool) b => (q && b, if q && b then [true] else []))
        (fun _ => []) false x = [] := by
    induction x with
    | nil => rfl
    | cons b x ih => exact ih
  induction k with
  | zero => exact hstop r
  | succ k ih => simpa [unaryPrefix, scan, List.replicate_succ] using congrArg (true :: ·) ih

private theorem suffix_unary (k : ℕ) (r : Word) :
    suffix (List.replicate k true ++ r) = suffix r := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [suffix, scan, List.replicate_succ] using ih

private theorem suffix_false (r : Word) : suffix (false :: r) = false :: r := by
  have hcopy (x : Word) :
      scan (fun (q : Bool) b => (q && b, if q && b then [] else [b]))
        (fun _ => []) false x = x := by
    induction x with
    | nil => rfl
    | cons b x ih => exact congrArg (b :: ·) ih
  exact congrArg (false :: ·) (hcopy r)

private theorem suffix_shape (x : Word) :
    (∃ k, x = List.replicate k true ∧ suffix x = []) ∨
      ∃ k r, x = List.replicate k true ++ false :: r ∧ suffix x = false :: r := by
  induction x with
  | nil => exact Or.inl ⟨0, rfl, rfl⟩
  | cons b x ih =>
    cases b with
    | false => exact Or.inr ⟨0, x, rfl, suffix_false x⟩
    | true =>
      obtain ⟨k, rfl, hs⟩ | ⟨k, r, rfl, hs⟩ := ih
      · exact Or.inl ⟨k + 1, rfl, by simpa [suffix, scan, List.replicate_succ] using hs⟩
      · exact Or.inr ⟨k + 1, r, rfl, by
          simpa [suffix, scan, List.replicate_succ] using hs⟩

private def parse (x : Word) : UnaryGraph :=
  let r := (suffix x).tail
  (unaryPrefix x, unaryPrefix r, (suffix r).tail)

private theorem parse_poly : IsPolyTime parse := by
  have hp : IsPolyTime unaryPrefix := polyScan _ _ _
  have hs : IsPolyTime suffix := polyScan _ _ _
  have hr := hs.comp polyTail
  exact (PolyRaw.pair (PolyRaw.of_bits hp) (PolyRaw.pair
    (PolyRaw.of_bits (hr.comp hp)) (PolyRaw.of_bits (hr.comp hr)))).isPolyTime

private def parsed (x : Word) : Bool := !(suffix (suffix x).tail).isEmpty

private theorem parsed_poly : IsPolyTime parsed := by
  have h : IsPolyTime suffix := polyScan _ _ _
  exact polyNotB (((h.comp polyTail).comp h).comp polyIsEmpty)

private theorem parsed_iff (x : Word) :
    parsed x = true ↔ ∃ k n bs, x = encodeKG k n bs := by
  constructor
  · intro h
    obtain ⟨k, _, hs⟩ | ⟨k, r, hx, hs⟩ := suffix_shape x
    · simp only [parsed, hs] at h
      contradiction
    · obtain ⟨n, _, ht⟩ | ⟨n, bs, hr, _⟩ := suffix_shape r
      · simp [parsed, hs, ht] at h
      · exact ⟨k, n, bs, by simp [hx, hr, encodeKG]⟩
  · rintro ⟨k, n, bs, rfl⟩
    simp [parsed, encodeKG, suffix_unary, suffix_false]

private theorem parse_encode (k n : ℕ) (bs : Word) :
    parse (encodeKG k n bs) = (List.replicate k true, List.replicate n true, bs) := by
  simp [parse, encodeKG, prefix_unary, suffix_unary, suffix_false]

private theorem reverse_poly {α : Type} [BitstringEncoding α] :
    PolyRaw (List.reverse : List α → List α) := by
  have hf (l c : List α) : l.foldl (fun d a => a :: d) c = l.reverse ++ c := by
    induction l generalizing c with
    | nil => rfl
    | cons a l ih => simp [ih]
  have hlen (l : List α) : (BitstringEncoding.bitEncode l.reverse).length =
      (BitstringEncoding.bitEncode l).length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp [List.reverse_cons, PolyRaw.encode_append, PolyRaw.encode_cons, ih,
        PolyRaw.encode_nil, Nat.add_comm]
  have h := PolyRaw.foldl (PolyRaw.cons (PolyRaw.snd (α := List α)) PolyRaw.fst)
    (Polynomial.X : Polynomial ℕ) (fun c l => by
      rw [hf, PolyRaw.encode_append, PolyRaw.encode_pair, List.length_append,
        List.length_append, BitstringEncoding.length_delimit, hlen, Polynomial.eval_X]
      omega)
  exact ((PolyRaw.pair (PolyRaw.const ([] : List α)) PolyRaw.id).comp h).congr
    fun l => by simp [hf]

private theorem pairs_poly : PolyRaw (fun u : Word => pairs u.length) := by
  have hrow : PolyRaw (fun p : Word × ℕ =>
      ((List.range p.1.length).reverse.filter (p.2 < ·)).map (p.2, ·)) := by
    have hblock : PolyRaw (fun p : (Word × ℕ) × ℕ =>
        if p.1.2 < p.2 then [(p.1.2, p.2)] else []) := by
      have hi : PolyRaw (fun p : (Word × ℕ) × ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
      have hp := hi.pair PolyRaw.snd
      exact (PolyRaw.ite (hp.comp PolyRaw.natLt) (PolyRaw.singleton hp) PolyRaw.nil).congr
        fun p => by simp
    refine (PolyRaw.listFlatMap (f := fun p a => if p.2 < a then [(p.2, a)] else [])
      ((PolyRaw.fst.comp PolyRaw.rangeLength).comp reverse_poly) hblock).congr fun p => ?_
    generalize (List.range p.1.length).reverse = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : p.2 < a <;> simp [h, ih]
  exact PolyRaw.listFlatMap (f := fun u i => ((List.range u.length).reverse.filter (i < ·)).map
    (i, ·)) PolyRaw.rangeLength hrow

private theorem fill_poly {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {b : α → Bool} (hl : PolyRaw l) (hb : PolyRaw b) :
    PolyRaw (fun x => List.replicate ((l x).length + 1) (b x)) := by
  have h := PolyRaw.listMap (f := fun x _ => b x) hl (PolyRaw.fst.comp hb)
  exact (h.append (PolyRaw.singleton hb)).congr fun x => by simp [List.replicate_succ']

private theorem pad_poly {α : Type} [BitstringEncoding α]
    {l : α → List Patient} {b : α → Bool} (hl : PolyRaw l) (hb : PolyRaw b) :
    PolyRaw (fun x => List.replicate (padding (l x).length) (b x)) := by
  have h := fill_poly hl hb
  exact ((h.append h).append h).congr fun x => by
    simp only [padding, ← List.replicate_add]
    congr 1
    omega

private theorem instance_poly :
    PolyRaw (fun p : Word × Word × List Patient => instanceOf p.1.length p.2.1.length p.2.2) := by
  let T := Word × Word × List Patient
  have hn : PolyRaw (fun p : T => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hps : PolyRaw (fun p : T => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hlen := hn.comp PolyRaw.length
  have hverts := hn.comp PolyRaw.rangeLength
  have hstar : PolyRaw (fun p : T => (List.range p.2.1.length).map (·, p.2.1.length)) :=
    PolyRaw.listMap hverts (PolyRaw.snd.pair (PolyRaw.fst.comp hlen))
  have hmore : PolyRaw (fun p : T => List.range (p.2.1.length + 2)) := by
    exact ((hverts.append (PolyRaw.singleton hlen)).append
      (PolyRaw.singleton (hlen.comp PolyRaw.succ))).congr fun p => by
        rw [List.range_succ, List.range_succ]
  have hfalse : PolyRaw (fun p : T => List.replicate (p.2.2.length + 1) false) :=
    fill_poly hps (PolyRaw.const false)
  have hcensor : PolyRaw (fun p : T => censorList p.2.2.length) := by
    have h := PolyRaw.listMap (f := fun _ _ => false) hps (PolyRaw.const false)
    refine ((h.append (pad_poly hps (PolyRaw.const false))).append
      (PolyRaw.cons (PolyRaw.const true) hfalse)).congr fun p => ?_
    simp only [censorList, List.map_const', List.replicate_append_replicate]
  have hrow : PolyRaw (fun p : T × ℕ => mutationRow p.1.2.1.length p.1.2.2 p.2) := by
    have hg : PolyRaw (fun p : T × ℕ => p.2) := PolyRaw.snd
    have hps' : PolyRaw (fun p : T × ℕ => p.1.2.2) := PolyRaw.fst.comp hps
    have hn' : PolyRaw (fun p : T × ℕ => p.1.2.1.length) := PolyRaw.fst.comp hlen
    have hh : PolyRaw (fun p : T × ℕ => p.2 == p.1.2.1.length) :=
      ((hg.pair hn').comp PolyRaw.natEq).congr fun p => by simp [beq_eq_decide]
    have hentry : PolyRaw (fun p : (T × ℕ) × Patient =>
        mutates p.1.1.2.1.length p.1.2 p.2) := by
      have ha : PolyRaw (fun p : (T × ℕ) × Patient => p.2.1.1) :=
        PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)
      have hb : PolyRaw (fun p : (T × ℕ) × Patient => p.2.1.2) :=
        PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd)
      have hg' : PolyRaw (fun p : (T × ℕ) × Patient => p.1.2) := PolyRaw.fst.comp hg
      exact (PolyRaw.ite (PolyRaw.snd.comp PolyRaw.snd)
        (PolyRaw.boolOp (· || ·) ((hg'.pair ha).comp PolyRaw.natEq)
          ((hg'.pair hb).comp PolyRaw.natEq)) (PolyRaw.fst.comp hh)).congr
        fun p => by cases he : p.2.2 <;> simp [mutates, he, beq_eq_decide]
    have hmut := PolyRaw.listMap (f := fun p => mutates p.1.2.1.length p.2) hps' hentry
    exact (hmut.append (pad_poly hps' hh)).append (PolyRaw.cons hh (PolyRaw.fst.comp hfalse))
  have hk : PolyRaw (fun p : T => p.1.length + 1) :=
    (PolyRaw.fst.comp PolyRaw.length).comp PolyRaw.succ
  have hden : PolyRaw (fun p : T => 2 * (p.2.2.length + 1 + 1)) := by
    let f := fun p : T => (true :: p.2.2.map (fun _ => true)) ++ [true]
    have h : PolyRaw f := (PolyRaw.cons (PolyRaw.const true)
      (PolyRaw.listMap (f := fun _ _ => true) hps (PolyRaw.const true))).append
        (PolyRaw.const [true])
    exact ((h.append h).comp PolyRaw.length).congr fun p => by simp [f]; omega
  exact hstar.pair (hcensor.pair ((PolyRaw.listMap hmore hrow).pair
    (hk.pair ((PolyRaw.const false).pair ((PolyRaw.const 1).pair hden)))))

private def reduceParsed (p : UnaryGraph) : ConnectedKSetInstance :=
  if p.2.2.length = (pairs p.2.1.length).length then
    instanceOf p.1.length p.2.1.length ((pairs p.2.1.length).zip p.2.2)
  else instanceOf 1 0 []

private theorem reduceParsed_poly : PolyRaw reduceParsed := by
  have hp : PolyRaw (fun p : UnaryGraph => pairs p.2.1.length) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp pairs_poly
  have hb : PolyRaw (fun p : UnaryGraph => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hz := (hp.pair hb).comp PolyRaw.zip
  have h := (PolyRaw.fst.pair ((PolyRaw.snd.comp PolyRaw.fst).pair hz)).comp instance_poly
  exact (PolyRaw.ite (((hb.comp PolyRaw.length).pair (hp.comp PolyRaw.length)).comp
    PolyRaw.natEq) h (PolyRaw.const (instanceOf 1 0 []))).congr fun p => by simp [reduceParsed]

private def reduction (x : Word) : Word :=
  if parsed x then BitstringEncoding.bitEncode (reduceParsed (parse x))
  else BitstringEncoding.bitEncode (instanceOf 1 0 [])

private theorem reduction_poly : IsPolyTime reduction := by
  have hm := parse_poly.comp reduceParsed_poly.isPolyTime
  exact polyIte parsed_poly
    (hm.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode)
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _)

private theorem target_no (γ C : ℝ) :
    maxConnectedKSetLogRankVertexDegreeDec γ C (BitstringEncoding.bitEncode (instanceOf 1 0 [])) =
      false := by
  rw [← Bool.not_eq_true, maxConnectedKSetLogRankVertexDegreeDec_bitEncode]
  intro h
  have hfeas := (feasible_iff 1 0 [] rfl).1 h.2.2
  obtain ⟨T, hT, _⟩ := hfeas
  have he : T = ∅ := Finset.eq_empty_of_isEmpty T
  simp [he] at hT

private theorem reduction_correct (γ C : ℝ) (hC : 0 ≤ C) (x : Word) :
    vertexCoverDec x = maxConnectedKSetLogRankVertexDegreeDec γ C (reduction x) := by
  by_cases h : parsed x = true
  · obtain ⟨k, n, bs, rfl⟩ := (parsed_iff x).1 h
    rw [reduction, ite_eq_left h, parse_encode]
    simp only [reduceParsed, List.length_replicate]
    by_cases hb : bs.length = (pairs n).length
    · rw [ite_eq_left hb, Bool.eq_iff_iff, maxConnectedKSetLogRankVertexDegreeDec_bitEncode]
      change kgDec _ _ = true ↔ _
      rw [kgDec_encodeKG_eq_true, feasible_iff k n bs hb]
      simp [hb, instance_wellFormed, instance_degree γ C hC]
    · rw [ite_eq_right hb, target_no, ← Bool.not_eq_true]
      change ¬ kgDec _ _ = true
      rw [kgDec_encodeKG_eq_true]
      simp [hb]
  · rw [reduction, ite_eq_right h, target_no]
    have hd : decodeKG x = none := by
      cases hd' : decodeKG x with
      | none => rfl
      | some p =>
        obtain ⟨k, n, bs⟩ := p
        exact (h ((parsed_iff x).2 ⟨k, n, bs, decodeKG_eq_some_iff.1 hd'⟩)).elim
    exact kgDec_of_decodeKG_eq_none hd

/-- **The max connected $k$-set log-rank problem is NP-hard on graphs with a node of degree
$O(n^{1/c})$** (Altieri, Hansen and Vandin, Theorem 2). Given $m$ patients sorted by survival
time with censoring indicators $c_j \in \{0, 1\}$, an $n \times m$ binary mutation matrix $M$
over genes $G$, an interaction graph $I$ on $G$, a size $k$ and a rational threshold $B$, the max
connected $k$-set log-rank problem asks whether some set $S \subseteq G$ of $k$ genes whose
induced subgraph $I[S]$ is connected has score

$$w(S) = \frac{V(x^S, c)}{\sqrt{m_1 (m - m_1)}} \ge B,$$

with $x^S$, $m_1$ and the log-rank statistic $V$ as for the max $k$-set problem, and $w(S) = 0$
when $m_1 = 0$ or $m_1 = m$. Let $\gamma > 1$ (the source's constant $c$, renamed to keep it
apart from the censoring vector). Then there is a constant $C > 0$ such that the problem
restricted to instances whose interaction graph, on $n$ genes, has at least one vertex of degree
at most $C n^{1/\gamma}$ (`maxConnectedKSetLogRankVertexDegreeDec γ C`, which rejects every
other bitstring) is NP-hard (`Cslib.Complexity.NPHard`).

Source: F. Altieri, T. V. Hansen and F. Vandin, *NoMAS: a computational approach to find mutated
subnetworks associated with survival in genome-wide cancer studies*, Frontiers in Genetics 10
(2019) 265 (PMC6468148), Section 2.1, Theorem 2. -/
public theorem maxConnectedKSetLogRank_npHard_of_exists_degree_le (γ : ℝ) (hγ : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ Cslib.Complexity.NPHard (maxConnectedKSetLogRankVertexDegreeDec γ C)
    := by
  have hpos : 0 < γ := zero_lt_one.trans hγ
  refine ⟨γ, hpos, ?_⟩
  have h : Cslib.Complexity.NPHard vertexCoverDec := vertexCoverDec_npHard
  exact h.of_polyManyOneRed ⟨reduction, reduction_poly, reduction_correct γ γ hpos.le⟩

end WantedExt.Biology.CancerGenomics.ConnectedKSetLogRankWanted
