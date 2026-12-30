/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.DyadicCutRun
public import MathlibExt.Combinatorics.UniversalCycles.CohortDefect
import MathlibExt.Combinatorics.UniversalCycles.HostDependentTree
import MathlibExt.Combinatorics.UniversalCycles.LayerIteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Choosing the tree from the physical host and running its actual protected cuts
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem root_budget {m d : ℕ} (dp : 0 < d) : ((m/(16*d) : ℕ) : ℝ) ≤
    (1/(16*d : ℕ) : ℝ)*m := by
  have pos : (0:ℝ) < (16*d : ℕ) := by exact_mod_cast (show 0 < 16*d by omega)
  rw [one_div_mul_eq_div]; apply (le_div_iff₀ pos).mpr; exact_mod_cast Nat.div_mul_le_self m (16*d)

private theorem local_budget {m d a : ℕ} (dp : 0 < d) (bound : (a : ℝ) ≤
    (2 * (1 / (16 * d : ℕ) : ℝ) + 1 / (16 * d : ℕ)) * m) : a ≤ m / (4 * d) := by
  have pos : (0:ℝ) < d := by exact_mod_cast dp
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have b : (a:ℝ)*(16*d) ≤ 3*m := by
    push_cast at bound; field_simp at bound; nlinarith only [bound]
  exact_mod_cast (show (a:ℝ)*(4*d) ≤ m by nlinarith only [b,(Nat.cast_nonneg m : (0:ℝ) ≤ m)])

/-- **A host-chosen dyadic tree with an actual run on every level.** Fix $r>0$ and
an upper owner-to-vertex ratio $b$. Choose a missing-degree denominator $d$ before
every output row precision $t>0$. On a sufficiently large root block $Y$ with distinct
exterior tags, the original physical holes need only have maximum $r$-degree $|Y|/d$.
For any sufficiently large chosen minimum scale $M$, with $|Y|\ge 4M$, there is an
equitable tree with $4M2^L\le |Y|<8M2^L$. After the tree is chosen, any reserved family
of physical cones of maximum degree $|Y|/d$ missing the positive-depth assigned regions
may also be withheld. The actual remaining host then admits a complete run of all four
grandchild cohorts at every cut down to depth $L$, retaining its disjoint local bulks
and ordinary words with precision $u\ge t$. There is no assumption on the density of
any specified deep cut or on subsequent live hosts. This statement records a link cut
schedule; it does not assert that ordinary rows have already been lifted to cycles.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortices; host-dependent physical cut execution)][glockKuhnLoOsthus2023]. -/
public theorem host_chosen_cut_run (r b : ℕ) (hr : 0 < r) : ∃ d : ℕ, 0 < d ∧ ∀ t > 0,
    ∃ u N : ℕ, t ≤ u ∧ 0 < N ∧ ∀ M ≥ N, ∀ (I W : Type) [DecidableEq I] [DecidableEq W]
      (Y : Finset W) (P : Finset I) (x : I ↪ W) (D : Finset (Finset W)), 4*M ≤ Y.card →
      P.card ≤ b*Y.card → (∀ i ∈ P, x i ∉ Y) → (∀ s : Finset W, s.card = r →
        (D.filter (s ⊆ ·)).card ≤ Y.card/d) → ∃ (L : ℕ) (num : W → ℕ) (key : I → ℕ),
        2^(L+2)*M ≤ Y.card ∧ Y.card < 2^(L+3)*M ∧
        (∀ l ≤ L+2, ∀ h < 2^l, Y.card/(2^l) ≤ (dyadicBlock Y num l h).card ∧
          (dyadicBlock Y num l h).card ≤ (Y.card+2^l-1)/(2^l) ∧ (dyadicBlock P key l h).card ≤
            (P.card+2^l-1)/(2^l)) ∧
        let stage := fun j ↦ if j < L then (Finset.range (2^(j+2))).image (Prod.mk j) else ∅
        let A := fun (i : ℕ × ℕ) ↦ dyadicBlock P key (i.1+2) i.2
        let B := fun (i : ℕ × ℕ) z ↦ dyadicBlock Y num (i.1+z) (i.2 % (2^(i.1+z)))
        ∀ Z : Finset (Finset W), (∀ s : Finset W, s.card = r → (Z.filter (s ⊆ ·)).card ≤ Y.card/d) →
          (∀ j > 0, ∀ i ∈ stage j, Disjoint (cohortCones r x (A i) (B i 0)) Z) →
          CohortCutRun r u L stage (fun i ↦ B i 0) (fun i ↦ B i 1) (fun i ↦ B i 1 \ B i 2) A x
            ((cohortCones r x P Y \ D) \ Z) := by
  classical
  obtain ⟨e,ep,run⟩ := run_equitable_tree r b hr
  let d := 16*e
  let ρ : ℝ := 1/(d:ℝ)
  have dp : 0 < d := Nat.mul_pos (by decide) ep
  have rp : 0 < ρ := one_div_pos.mpr (by exact_mod_cast dp)
  obtain ⟨K,kp,tree⟩ := host_dependent_tagged_tree r b ρ rp
  refine ⟨d,dp,fun t ht ↦ ?_⟩
  obtain ⟨u,N,tu,np,cut⟩ := run t ht
  refine ⟨u,max K N,tu,kp.trans_le (le_max_left ..),?_⟩
  intro M big I W di dw Y P x D room size out holes
  let bad := fun (_ : Bool) i ↦ vertexLink D (x i)
  have raw : TaggedDefect r Y P bad ((Y.card/d : ℕ) : ℝ) :=
    tagged_defect_of_physical_holes hr Y P (fun _ ↦ x) (fun _ ↦ D) (fun _ ↦ out) (fun _ ↦ holes)
  have base : TaggedDefect r Y P bad (ρ*Y.card) := ⟨fun z i hi s hs ↦
    (raw.1 z i hi s hs).trans (root_budget ep),fun z f hf ↦ (raw.2 z f hf).trans (root_budget ep)⟩
  obtain ⟨l,num,key,lo,hi,ok,_⟩ := tree M ((le_max_left ..).trans big) W I Y P bad ρ rp.le
    (by omega) size base
  have two : 2 ≤ l := by
    by_contra no; have alt : l = 0 ∨ l = 1 := by omega
    rcases alt with eq | eq <;> subst l <;> norm_num at hi <;> omega
  let L := l-2
  have height : L+2 = l := Nat.sub_add_cancel two
  have upper : Y.card < 2^(L+3)*M := by simpa only [show L+3 = l+1 by omega] using hi
  have balanced (z) (hz : z ≤ L+2) (h) (bound : h < 2^z) := ok z (height ▸ hz) h bound
  have counts (z) (hz : z ≤ L+2) (h) (bound : h < 2^z) :=
    (show _ ∧ _ ∧ _ from ⟨(balanced z hz h bound).1,(balanced z hz h bound).2.1,
      (balanced z hz h bound).2.2.2.1⟩)
  refine ⟨L,num,key,height.symm ▸ lo,upper,counts,?_⟩
  intro stage A B Z zdeg zsafe
  apply cut I W L Y P num key x _ ((Nat.mul_le_mul_left _ ((le_max_right K N).trans big)).trans
    (height.symm ▸ lo)) size out counts
  intro j i ij s hs
  have info : j < L ∧ i.1 = j ∧ i.2 < 2^(j+2) := by
    change i ∈ stage j at ij; by_cases lt : j < L
    · obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp (show i ∈ (Finset.range (2^(j+2))).image (Prod.mk j)
        by simpa only [stage,ite_eq_left lt] using ij)
      subst i; exact ⟨lt,rfl,Finset.mem_range.mp ha⟩
    · simp [stage,lt] at ij
  let h := i.2 % (2^j)
  have eqB : B i 0 = dyadicBlock Y num j h := by dsimp only [B,h]; rw [info.2.1,Nat.add_zero]
  have labels : A i ⊆ dyadicBlock P key j h := by
    change dyadicBlock P key (i.1+2) i.2 ⊆ _; rw [info.2.1]
    exact dyadic_ancestor P key (by omega) _
  have rawCost := (balanced j (by omega) h (Nat.mod_lt _ (Nat.pow_pos (by decide)))).2.2.2.2
  have cost := physical_holes_from_tagged_defect r hr (dyadicBlock Y num j h)
    (dyadicBlock P key j h) (A i) labels x
    (fun z hz mem ↦ out z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp mem).1) D
    (mul_nonneg (by positivity) (Nat.cast_nonneg _)) rawCost s hs
  rw [← eqB] at cost
  let E := cohortCones r x (A i) (B i 0)
  have original : E ⊆ cohortCones r x P Y := cohort_cones_mono r x (Finset.filter_subset ..)
    (Finset.filter_subset ..)
  have inc : E \ ((cohortCones r x P Y \ D) \ Z) ⊆ (E ∩ D) ∪ (E ∩ Z) := by
    intro f hf; obtain ⟨inside,no⟩ := Finset.mem_sdiff.mp hf
    by_cases hd : f ∈ D
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨inside,hd⟩)
    · have hz : f ∈ Z := by by_contra noZ; exact no (Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨original inside,hd⟩,noZ⟩)
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨inside,hz⟩)
  have extra : ((E ∩ Z).filter (s ⊆ ·)).card ≤ (B i 0).card/(4*e) := by
    by_cases zero : j = 0
    · have blockEq : B i 0 = Y := by
        rw [eqB,zero]; apply Finset.filter_eq_self.mpr
        intro v _; simp [h,zero,Nat.mod_one]
      rw [blockEq]; exact (Finset.card_le_card (Finset.filter_subset_filter _
        Finset.inter_subset_right)).trans
        ((zdeg s hs).trans (Nat.div_le_div_left (by dsimp only [d]; omega) (by omega : 0 < 4*e)))
    · rw [Finset.disjoint_iff_inter_eq_empty.mp (zsafe j (by omega) i ij)]; simp
  have le := Finset.card_le_card (Finset.filter_subset_filter (s ⊆ ·) inc)
  rw [Finset.filter_union] at le; apply (le.trans (Finset.card_union_le ..)).trans
  apply (Nat.add_le_add (local_budget ep cost) extra).trans
  simpa only [show 2*(2*e) = 4*e by omega] using split_face_budget (n := (B i 0).card)
    (by omega : 0 < 2*e) (by omega : 2*(2*e) ≤ 4*e)

end MathlibExt.Combinatorics.UniversalCycles
