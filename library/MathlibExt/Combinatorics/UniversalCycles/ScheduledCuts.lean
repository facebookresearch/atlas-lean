/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.CompactCut
import MathlibExt.Combinatorics.UniversalCycles.GuardedSchedule
import MathlibExt.Combinatorics.UniversalCycles.LayerIteration
import Mathlib.Tactic.Ring

/-!
# Running every compact physical cut of a guarded hierarchy
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem budget {p m u d c : ℕ} (dp : 0 < d) (ratio : p ≤ c * m)
    (large : (2 * d) * c ≤ u) :
    m/(2*d) + p/u ≤ m/d := by
  have bound : p/u ≤ m/(2*d) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    by_cases z : c = 0
    · subst c; simp only [Nat.zero_mul,Nat.le_zero] at ratio; simp [ratio]
    · apply Nat.le_of_mul_le_mul_left (c := c) _ (Nat.pos_of_ne_zero z)
      calc
        _ = ((2*d)*c)*(p/u) := by ring
        _ ≤ u*(p/u) := Nat.mul_le_mul_right _ large
        _ ≤ p := Nat.mul_div_le ..
        _ ≤ c*m := ratio)
  exact (Nat.add_le_add_left bound _).trans (split_face_budget dp le_rfl)

/-- **Complete cuts on a charted hierarchy.** Fix $r,c,a>0$ and natural $b,v$. There is $d>0$
such that each $t>0$ gives $u\ge t$ and $N>0$. In each active chart of size $m_i\ge N$, assume at
most $b m_i$ distinct tags outside the chart, a child $S_i$ and grandchild $Q_i\subseteq S_i$.
The physical pool $Y_i$ lies in the chart image of $S_i\setminus Q_i$. Require $m_i\le a|Y_i|$,
$m_i\le c|S_i|$, and $m_i\le c(m_i-|S_i|)$. Full tagged regions are disjoint at each stage. Every
next region fits in a parent's child with $m_p\le v m_i$, and each two-step region either misses
the earlier region or fits in its grandchild. Assume original missing $r$-degree at most $\lfloor
m_i/(2d)\rfloor$ in each active full region. Starting at the original host, all $L$ stages have
completed passes on their actual live restrictions, with local caps $\lfloor m_i/u\rfloor$; each
next host subtracts exactly the union of their expenditures.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortex descent; physical cut iteration with retained synchronized
words)][glockKuhnLoOsthus2023]. -/
public theorem scheduled_block_cuts (r c b a v : ℕ) (hr : 0 < r) (hc : 0 < c) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ u N : ℕ, t ≤ u ∧ 0 < N ∧ ∀ (I W : Type) [DecidableEq W]
      (L : ℕ) (stage : ℕ → Finset I) (m : I → ℕ) (J : I → Type) [∀ i, Fintype (J i)]
      [∀ i, DecidableEq (J i)] (g : ∀ i, Fin (m i) ↪ W) (x : ∀ i, J i ↪ W)
      (S Q : ∀ i, Finset (Fin (m i))) (Y : I → Finset W) (orig : Finset (Finset W)),
      let full := fun i ↦ sheetCones (g i) (x i) (fun _ ↦ Finset.univ.powersetCard r)
      let child := fun i ↦ sheetCones (g i) (x i) (fun _ ↦ (S i).powersetCard r)
      let deep := fun i ↦ sheetCones (g i) (x i) (fun _ ↦ (Q i).powersetCard r)
      (∀ j, (↑(stage j) : Set I).PairwiseDisjoint full) →
      (∀ j, ∀ i ∈ stage (j + 1), ∃ p ∈ stage j, full i ⊆ child p ∧ m p ≤ v*m i) →
      (∀ j, ∀ i ∈ stage j, ∀ p ∈ stage (j + 2), Disjoint (full i) (full p) ∨ full p ⊆ deep i) →
      (∀ j, ∀ i ∈ stage j, N ≤ m i ∧ Fintype.card (J i) ≤ b*m i ∧
        (∀ z, x i z ∉ Finset.univ.image (g i)) ∧ Y i ⊆ (S i).image (g i) ∧ m i ≤ a*(Y i).card ∧
        m i ≤ c*(S i).card ∧ m i ≤ c*(Finset.univ \ S i).card ∧ Q i ⊆ S i ∧
        Disjoint ((Q i).image (g i)) (Y i)) → (∀ j, ∀ i ∈ stage j, ∀ s : Finset W, s.card = r →
          ((full i \ orig).filter (s ⊆ ·)).card ≤ m i/(2*d)) →
      ∃ (H : ℕ → Finset (Finset W)) (B : ℕ → ∀ i, J i → Finset (Finset (Fin (m i))))
        (R : ℕ → ∀ i, Finset (CutRow r (J i) W)), H 0 = orig ∧ ∀ j < L,
          H (j+1) = H j \ (stage j).biUnion (fun i ↦ cutUsed r (g i) (x i) (B j i) (R j i)) ∧
          ∀ i ∈ stage j, TaggedCutPass r (m i/u) (g i) (x i) (S i) (Y i) (full i ∩ H j)
            (child i) (B j i) (R j i) := by
  classical
  obtain ⟨d,dp,cut⟩ := block_scale_cut_pass r c b a hr hc ha
  refine ⟨d,dp,fun t ht ↦ ?_⟩
  let u := max t ((2*d)*v)
  obtain ⟨N,np,pass⟩ := cut u (ht.trans_le (le_max_left ..))
  refine ⟨u,N,le_max_left ..,np,?_⟩
  intro I W dw L stage m J fi di g x S Q Y orig full child deep separate parent guard
    localData holes
  let Cert (i : I) := (J i → Finset (Finset (Fin (m i)))) × Finset (CutRow r (J i) W)
  let used (i : I) (z : Cert i) := cutUsed r (g i) (x i) z.1 z.2
  let Good (i : I) (F : Finset (Finset W)) (z : Cert i) :=
    TaggedCutPass r (m i/u) (g i) (x i) (S i) (Y i) F (child i) z.1 z.2
  have nest (i : I) : child i ⊆ full i := by
    intro e he; obtain ⟨l,f,hf,eq⟩ := mem_sheetCones.mp he
    exact mem_sheetCones.mpr ⟨l,f,Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp hf).2⟩,eq⟩
  obtain ⟨H,z,first,run,_⟩ := run_guarded_cuts r L stage full child deep orig (fun i ↦ m i/(2*d))
    (fun i ↦ m i/u) (fun i ↦ m i/d) Cert used Good nest separate (fun j i hi ↦ by
      obtain ⟨p,hp,sub,ratio⟩ := parent j i hi
      exact ⟨p,hp,sub,budget dp ratio (le_max_right ..)⟩) guard holes
    (fun i _ ↦ Nat.div_le_div_left (by omega : d ≤ 2*d) dp) (fun j i hi F sub loss ↦ by
      obtain ⟨big,labels,out,ys,pool,side,other,qs,avoid⟩ := localData j i hi
      obtain ⟨B,R,live⟩ := pass (m i) big (J i) W (g i) (x i) (S i) (Y i) F labels out ys pool
        side other sub loss
      have keep := complete_cut_handoff (g i) (x i) (S i) (Q i) qs (Y i) out
        (ys.trans (Finset.image_mono _ (Finset.subset_univ _))) avoid F B R live
      refine ⟨(B,R),live,live.2.2.2.1,keep.2.2.1.symm,fun s hs ↦ ?_⟩
      have narrow : child i ∩ cutUsed r (g i) (x i) B R ⊆ R.biUnion (cutFan r (x i)) := by
        intro e he; obtain ⟨onChild,spent⟩ := Finset.mem_inter.mp he
        exact (Finset.mem_union.mp spent).resolve_left (fun h ↦ Finset.disjoint_left.mp
          (cut_bulk_avoids_child (g i) (x i) (S i) out live) h onChild)
      exact (Finset.card_le_card (Finset.filter_subset_filter _ narrow)).trans
        (live.2.1.2.2.2 s hs).1)
  exact ⟨H,fun j i ↦ (z j i).1,fun j i ↦ (z j i).2,first,fun j hj ↦
    ⟨(run j hj).1,fun i hi ↦ ((run j hj).2 i hi).1⟩⟩

end MathlibExt.Combinatorics.UniversalCycles
