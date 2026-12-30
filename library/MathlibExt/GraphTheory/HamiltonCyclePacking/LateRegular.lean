/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.LateStage
public import MathlibExt.GraphTheory.HamiltonCyclePacking.LatePivots

import MathlibExt.GraphTheory.HamiltonCyclePacking.Designate
import MathlibExt.GraphTheory.HamiltonCyclePacking.EvenOrient
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseArcs
import Mathlib.Tactic

/-!
# A deterministic stage with an arbitrary regular graph in a sparse host
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {n a : ℕ} {G W Ea E : Finset (Sym2 (Fin n))} {X : Finset (Fin n)}

/-- No two exceptional vertices are adjacent, have a common neighbour or can be reached from the
same vertex in two steps. A vertex alone may lie on many short cycles. -/
structure Apart (G : Finset (Sym2 (Fin n))) (X : Finset (Fin n)) : Prop where
  adj : ∀ x ∈ X, ∀ y ∈ X, s(x, y) ∉ G
  one : ∀ v, #{x ∈ X | s(x, v) ∈ G} ≤ 1
  two : ∀ v, #{x ∈ X | ∃ p, s(v, p) ∈ G ∧ s(p, x) ∈ G} ≤ 1

private theorem Apart.excluded (h : Apart G X) (he : Ea ⊆ G) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ v, s(v, σ v) ∈ G) (v : Fin n) :
    #{p | s(v, p) ∈ Ea ∧ ¬ (p ∉ X ∧ σ p ∉ X ∧ σ⁻¹ p ∉ X)} ≤ 3 := by
  classical
  let Z := {x ∈ X | ∃ p, s(v, p) ∈ G ∧ s(p, x) ∈ G}
  let Y := {x ∈ X | s(x, v) ∈ G}
  have hz : #Z ≤ 1 := h.two v
  have hy : #Y ≤ 1 := h.one v
  have hinv (p) : σ (σ⁻¹ p) = p := σ.apply_symm_apply _
  have h1 : #{p | s(v, p) ∈ Ea ∧ ¬ (p ∉ X ∧ σ p ∉ X ∧ σ⁻¹ p ∉ X)} ≤
      #(Y ∪ Z.image (⇑σ⁻¹) ∪ Z.image σ) := by
    apply card_le_card
    intro p hp
    obtain ⟨-, h2, h3⟩ := mem_filter.mp hp
    have h4 := he h2
    by_cases h5 : p ∈ X
    · rw [Sym2.eq_swap] at h4
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h5, h4⟩))
    by_cases h6 : σ p ∈ X
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨σ p,
        mem_filter.mpr ⟨h6, p, h4, hσ p⟩, σ.symm_apply_apply p⟩))
    have h7 : σ⁻¹ p ∈ X := by by_contra h'; exact h3 ⟨h5, h6, h'⟩
    have h8 := hσ (σ⁻¹ p)
    rw [hinv, Sym2.eq_swap] at h8
    exact mem_union_right _ (mem_image.mpr ⟨_, mem_filter.mpr ⟨h7, p, h4, h8⟩, hinv p⟩)
  have h2 := card_union_le (Y ∪ Z.image (⇑σ⁻¹)) (Z.image σ)
  have h3 := card_union_le Y (Z.image (⇑σ⁻¹))
  have h4 : #(Z.image (⇑σ⁻¹)) ≤ #Z := card_image_le
  have h5 : #(Z.image σ) ≤ #Z := card_image_le
  omega

/-- The designated load at a vertex. -/
private def arcLoad (σ : ℕ → Equiv.Perm (Fin n)) (Ds : ℕ → Finset (Fin n)) (a : ℕ) (v : Fin n) :
    ℕ :=
  ∑ i ∈ range a, ((if v ∈ Ds i then 1 else 0) + if (σ i)⁻¹ v ∈ Ds i then 1 else 0)

private theorem sum_arcLoad (σ : ℕ → Equiv.Perm (Fin n)) (Ds : ℕ → Finset (Fin n)) (a : ℕ) :
    ∑ v, arcLoad σ Ds a v = 2 * ∑ i ∈ range a, #(Ds i) := by
  unfold arcLoad
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_add_distrib, Equiv.sum_comp ((σ i)⁻¹) (fun v => if v ∈ Ds i then (1 : ℕ) else 0)]
  simp [sum_ite_mem, two_mul]

private theorem arcLoad_le {σ : ℕ → Equiv.Perm (Fin n)} {Ds : ℕ → Finset (Fin n)}
    (hσ : ∀ i < a, ∀ x, σ i x ≠ x) (hd : ∀ i < a, OnDistinctCycles (σ i) (Ds i))
    (v : Fin n) : arcLoad σ Ds a v ≤ a := by
  have H : arcLoad σ Ds a v ≤ ∑ _i ∈ range a, 1 := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have hne (h1 : v ∈ Ds i) (h2 : (σ i)⁻¹ v ∈ Ds i) : False := by
      have h3 : σ i ((σ i)⁻¹ v) = v := (σ i).apply_symm_apply v
      have h4 : (σ i).SameCycle ((σ i)⁻¹ v) v := ⟨1, by rw [zpow_one, h3]⟩
      rw [hd i hi' _ h2 _ h1 h4] at h3
      exact hσ i hi' v h3
    split_ifs <;> first | omega | tauto
  simpa using H

/- Permutations of a regular subgraph and one designated arc off `X` on each cycle. -/
private theorem Apart.perms (h : Apart G X) (hw : W ⊆ G) (hnd : ∀ e ∈ W, ¬ e.IsDiag)
    (hwd : ∀ v, #{u | s(v, u) ∈ W} = 2 * a) :
    ∃ (σ : ℕ → Equiv.Perm (Fin n)) (Ds : ℕ → Finset (Fin n)),
      (∀ i < a, ∀ x, s(x, σ i x) ∈ W) ∧ (∀ i < a, ∀ x, σ i x ≠ x) ∧
      (∀ i < a, ∀ x, σ i (σ i x) ≠ x) ∧
      (∀ i < a, ∀ j < a, ∀ x y, s(x, σ i x) = s(y, σ j y) → i = j) ∧
      (∀ i < a, ∀ v, ∃ x ∈ Ds i, (σ i).SameCycle v x) ∧
      (∀ i < a, ∀ x ∈ Ds i, x ∉ X ∧ σ i x ∉ X) ∧ (∀ v, arcLoad σ Ds a v ≤ a) ∧
      ((∑ i ∈ range a, #(Ds i) : ℕ) : ℝ) ≤ 16 * n * √a + a := by
  classical
  obtain ⟨S, s1, s2, s3, s4⟩ := exists_even_orientation W hnd hwd
  obtain ⟨σ, c1, c2, c3, c4, c5⟩ := exists_oriented_permutations (H := W)
    (B := fun x y => y ∈ S x) ⟨fun x y h => s3 x y h, fun x y h => s4 x y h⟩
    hnd (fun _ _ h => h) s1 s2
  have hex : ∀ i < a, ∃ D : Finset (Fin n), (∀ v, ∃ x ∈ D, (σ i).SameCycle v x) ∧
      OnDistinctCycles (σ i) D ∧ ∀ x ∈ D, x ∉ X ∧ σ i x ∉ X := by
    intro i hi
    refine exists_cycle_representatives (σ i) _ ?_
    intro v
    have h1 : ∀ x ∈ X, σ i x ∉ X ∧ σ i (σ i x) ∉ X := by
      intro x hx
      refine ⟨fun h' => h.adj x hx _ h' (hw (c1 i hi x)), fun h' => ?_⟩
      have h2 := hw (c1 i hi (σ i x))
      rw [Sym2.eq_swap] at h2
      exact c3 i hi x (card_le_one.mp (h.one (σ i x)) _ (mem_filter.mpr ⟨h', h2⟩)
        _ (mem_filter.mpr ⟨hx, hw (c1 i hi x)⟩))
    have e1 : (σ i).SameCycle v (σ i v) := ⟨1, by simp⟩
    by_cases hv : v ∈ X
    · exact ⟨_, e1, h1 v hv⟩
    by_cases hv' : σ i v ∈ X
    · exact ⟨_, e1.trans ⟨1, by simp⟩, h1 _ hv'⟩
    exact ⟨v, Equiv.Perm.SameCycle.refl _ _, hv, hv'⟩
  choose! Ds d1 d2 d3 using hex
  exact ⟨σ, Ds, c1, c2, c3, c4, d1, d3, arcLoad_le c2 d2, c5 _ d2⟩

/-- Hypotheses on one stage, not on the regular graph it will be used for. -/
structure LateReserve (G Ea E : Finset (Sym2 (Fin n))) (X : Finset (Fin n))
    (a : ℕ) (R : ℝ) : Prop where
  reserve : ∃ (r d m s : ℕ) (θ ρ lam g c z : ℝ), PivotSize n r d m s R θ ρ lam g c ∧
    LateCuts Ea R θ ρ ∧ HitsTests G Ea E (2 * ρ * R * n) ((θ * n) ^ 2 / 10 ^ 5) z ∧
    (∀ v, #{p | s(v, p) ∈ Ea} ≤ r) ∧ (∀ v ∉ X, 95 / 100 * R ≤ #{p | s(v, p) ∈ Ea}) ∧
    1 ≤ g ∧ (n : ℝ) * g ^ a ≤ Real.exp (lam * (R / 20000)) ∧ 1000 ≤ R ∧
    (a : ℝ) ≤ 55 / 100 * R ∧ 16 * n * √a + a < z ∧
    2 * (16 * n * √a + a) ≤ θ * n / 10000 * (R / 20000)
  sep : Disjoint Ea E
  sub : Ea ∪ E ⊆ G

/-- A late reserve joined to a disjoint `2a`-regular input in the host gives `a` Hamilton cycles
under the stated order, size and separation assumptions. -/
theorem LateReserve.cycles {R : ℝ} (h : LateReserve G Ea E X a R) (hn : 3 ≤ n)
    (hX : (#X : ℝ) ≤ n / 100) (hap : Apart G X) (hw : W ⊆ G) (hnd : ∀ e ∈ W, ¬ e.IsDiag)
    (hwd : ∀ v, #{u | s(v, u) ∈ W} = 2 * a) (hsep : Disjoint W (Ea ∪ E)) :
    HasCycles (W ∪ (Ea ∪ E)) a := by
  classical
  obtain ⟨r, d, m, s, θ, ρ, lam, g, c, z, hs, hcut, hhit, hr, hlo, hg, hpot, hR, ha, hz, hsmall⟩ :=
    h.reserve
  obtain ⟨σ, Ds, c1, c2, c3, c4, d1, d2, d3, d4⟩ := hap.perms hw hnd hwd
  have hG := fun i hi x => hw (c1 i hi x)
  refine hasCycles_of_family c1 (hhit.family (m := m) (s := s) (κ := n) hn
    (subset_union_right.trans h.sub) h.sep (by linarith : 0 ≤ g) hG c2 c3 c4
    (fun i hi x h' => disjoint_left.mp hsep (c1 i hi x) (mem_union_left _ h'))
    (fun i hi x h' => disjoint_left.mp hsep (c1 i hi x) (mem_union_right _ h')) d1 d2
    (d4.trans_lt hz) (lam := lam) ?_)
  intro i hi τ L hst
  let J : Finset (Fin n) := {v | R / 20000 < (arcLoad σ Ds a v : ℝ)}
  have hj : (#J : ℝ) ≤ θ * n / 10000 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < R / 20000)
    calc (#J : ℝ) * (R / 20000) ≤ ∑ v ∈ J, (arcLoad σ Ds a v : ℝ) := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
      _ ≤ ∑ v, (arcLoad σ Ds a v : ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => by positivity)
      _ ≤ _ := by rw [← Nat.cast_sum, sum_arcLoad, Nat.cast_mul, Nat.cast_ofNat]; linarith
  have hused (v) : (#{p | s(v, p) ∈ Ea ∧ s(v, p) ∈ usedPairs τ i} : ℝ) ≤
      R / 20000 + arcLoad σ Ds a v := by
    have h1 : Real.exp (lam * L v) ≤ ∑ v, Real.exp (lam * L v) :=
      single_le_sum (f := fun v => Real.exp (lam * L v)) (fun _ _ => (Real.exp_pos _).le)
        (mem_univ v)
    have h2 : (n : ℝ) * g ^ i ≤ n * g ^ a := by gcongr
    have h3 := le_of_mul_le_mul_left
      (Real.exp_le_exp.mp (h1.trans (hst.pot.trans (h2.trans hpot)))) hs.lam0
    have h4 : #{p | s(v, p) ∈ Ea ∧ s(v, p) ∈ usedPairs τ i} ≤ L v + arcLoad σ Ds a v :=
      (hst.load v).trans (Nat.add_le_add_left (sum_le_sum_of_subset
        (range_subset_range.mpr hi.le)) _)
    exact le_trans (by exact_mod_cast h4 : _ ≤ (L v : ℝ) + arcLoad σ Ds a v) (by linarith)
  refine exists_late_pivots hs hcut hr hX hj (fun v hv => ?_) (fun v _ hv => ?_)
  · have h1 := hap.excluded (subset_union_left.trans h.sub) (σ i) (hG i hi) v
    let P := fun p => p ∉ X ∧ σ i p ∉ X ∧ (σ i)⁻¹ p ∉ X
    let A : Finset (Fin n) := {p | (s(v, p) ∈ Ea ∧ s(v, p) ∉ usedPairs τ i) ∧ P p}
    let B : Finset (Fin n) := {p | s(v, p) ∈ Ea ∧ s(v, p) ∈ usedPairs τ i}
    let C : Finset (Fin n) := {p | s(v, p) ∈ Ea ∧ ¬ P p}
    have hc : #C ≤ 3 := h1
    have h2 : ({p | s(v, p) ∈ Ea} : Finset (Fin n)) ⊆ A ∪ B ∪ C := by
      intro p hp
      simp only [A, B, C, mem_union, mem_filter, mem_univ, true_and] at hp ⊢
      tauto
    have h3 : #{p | s(v, p) ∈ Ea} ≤ #A + #B + 3 := by
      have := card_le_card h2
      have := card_union_le (A ∪ B) C
      have := card_union_le A B
      omega
    have h4 : (#{p | s(v, p) ∈ Ea} : ℝ) ≤ #A + (#B : ℝ) + 3 := by exact_mod_cast h3
    have h5 : (#B : ℝ) ≤ R / 20000 + arcLoad σ Ds a v := hused v
    have h6 : (arcLoad σ Ds a v : ℝ) ≤ a := by exact_mod_cast d3 v
    change d ≤ #A
    exact Nat.cast_le (α := ℝ) |>.mp (by linarith [hs.d1, hlo v hv])
  · have h1 : (arcLoad σ Ds a v : ℝ) ≤ R / 20000 := le_of_not_gt fun h' =>
      hv (mem_filter.mpr ⟨mem_univ _, h'⟩)
    linarith [hused v]

end MathlibExt.GraphTheory.HamiltonCyclePacking
