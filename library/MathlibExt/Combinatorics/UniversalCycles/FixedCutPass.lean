/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.PhysicalPeel
import MathlibExt.Combinatorics.UniversalCycles.LayerIteration

/-!
# All positive slices in one fixed-tolerance cut pass
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem descend (r c b a h : ℕ) (hr : 0 < r) (hc : 0 < c) (ha : 0 < a) (height : h ≤ r) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, 0 < N ∧ ∀ n m : ℕ, N ≤ m → ∀ (I : Type) [Fintype I]
      [DecidableEq I] (g : Fin m ↪ Fin n) (x : I ↪ Fin n) (S₀ : Finset (Fin m))
      (Y : Finset (Fin n)) (G : Finset (Finset (Fin n))), let U := Finset.univ.image g
      let S := S₀.image g
      let K := taggedCutLayers U S x r
      Fintype.card I ≤ b * m → (∀ i, x i ∉ U) → Y ⊆ S → n ≤ a * Y.card → m ≤ c * S₀.card →
      m ≤ c * (Finset.univ \ S₀).card → G ⊆ K h →
      (∀ s : Finset (Fin n), s.card = r → ((K h \ G).filter (s ⊆ ·)).card ≤ m / d) →
      ∃ (B : I → Finset (Finset (Fin m))) (R : Finset (CutRow r I (Fin n))),
        TaggedCutPass r (m / t) g x S₀ Y G (K 0) B R := by
  classical
  induction h with
  | zero =>
    refine ⟨1,Nat.zero_lt_one,fun t ht ↦ ⟨1,Nat.zero_lt_one,?_⟩⟩
    intro n m big I fi di g x S₀ Y G U S K labels out ys price side other sub miss
    refine ⟨fun _ ↦ ∅,∅,fun i ↦ ⟨⟨∅,by simp,by simp⟩,by simp⟩,?_,?_,?_,?_⟩
    · simp [ControlledCutRows]
    · simp
    · simp [cutUsed,sheetCones]
    · simpa [cutUsed,sheetCones] using sub
  | succ h ih =>
    obtain ⟨v,vp,next⟩ := ih (by omega)
    obtain ⟨p,pp,peel⟩ := peel_live_layer r c b a hr hc ha
    let d := max (2 * v) p
    have dv : 2*v ≤ d := le_max_left ..
    have dp : p ≤ d := le_max_right ..
    refine ⟨d,pp.trans_le dp,fun t ht ↦ ?_⟩
    let u := max (2*v) (2*t)
    obtain ⟨M,mp,first⟩ := peel u (by dsimp only [u]; omega)
    obtain ⟨N,np,tail⟩ := next (2*t) (by omega)
    refine ⟨max M N,mp.trans_le (le_max_left ..),?_⟩
    intro n m big I fi di g x S₀ Y G U S K labels out ys price side other sub miss
    obtain ⟨B,R,pass,avoid⟩ := first n m ((le_max_left ..).trans big) I g x S₀ h Y G labels out ys
      price side other height sub (fun s hs ↦ (miss s hs).trans (Nat.div_le_div_left dp pp))
    let G' := G \ cutUsed r g x B R
    have mono : K h ⊆ K (h+1) := by
      intro e he; obtain ⟨low,rest⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp low).1,
        (Finset.mem_filter.mp low).2.trans (Nat.le_succ _)⟩,rest⟩
    have loss : K h \ G' ⊆ (K (h+1) \ G) ∪ R.biUnion (cutFan r x) := by
      intro e he; obtain ⟨inner,gone⟩ := Finset.mem_sdiff.mp he
      by_cases live : e ∈ G
      · have used : e ∈ cutUsed r g x B R := by
          by_contra absent; exact gone (Finset.mem_sdiff.mpr ⟨live,absent⟩)
        exact Finset.mem_union_right _ ((Finset.mem_union.mp used).resolve_left
          (fun bulk ↦ Finset.disjoint_left.mp avoid bulk inner))
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mono inner,live⟩)
    have small (s : Finset (Fin n)) (hs : s.card = r) : ((K h \ G').filter (s ⊆ ·)).card ≤ m/v := by
      have le := Finset.card_le_card (Finset.filter_subset_filter (s ⊆ ·) loss)
      rw [Finset.filter_union] at le; apply (le.trans (Finset.card_union_le ..)).trans
      exact (Nat.add_le_add ((miss s hs).trans (Nat.div_le_div_left dv (by omega)))
        (pass.2.1.2.2.2 s hs).1).trans (split_face_budget vp (le_max_left ..))
    obtain ⟨B',R',later⟩ := tail n m ((le_max_right ..).trans big) I g x S₀ Y G' labels out ys
      price side other pass.2.2.2.2 small
    have both : m / u + m / (2 * t) ≤ m / t := by
      rw [Nat.add_comm]; exact split_face_budget ht (le_max_right ..)
    exact ⟨_,_,join_cut_passes hr both pass later⟩

/-- **Complete descending pass at a single cut, with fixed input tolerance.** Fix
$r,c,a>0$ and the sheet ratio $b$. There is an input denominator $d>0$ chosen before
every requested output denominator $t>0$. On large enough inner blocks of size $m$, if
each side is at least $m/c$, the filling pool in the child has at least $n/a$ vertices
of the local alphabet, there are at most $bm$ distinct exterior tags, and the available
tagged host misses at most $\lfloor m/d\rfloor$ extensions per $r$-set, then all live
edges not on the child are covered. The bulk consists of paired partitions outside the
child, and the same recorded ordinary words have forward degree and actual opposite-face
multiplicity bounded by $\lfloor m/t\rfloor$ in total over all $r$ positive slices. Only
pool-meeting ordinary edges are spent wholly on the child after erasing the tag. This
assertion makes no assumptions about intermediate hosts or row schedules.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; exact multi-slice pass with output-independent input
density)][glockKuhnLoOsthus2023]. -/
public theorem fixed_density_cut_pass (r c b a : ℕ) (hr : 0 < r) (hc : 0 < c) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, 0 < N ∧ ∀ n m : ℕ, N ≤ m → ∀ (I : Type) [Fintype I]
      [DecidableEq I] (g : Fin m ↪ Fin n) (x : I ↪ Fin n) (S₀ : Finset (Fin m))
      (Y : Finset (Fin n)) (G : Finset (Finset (Fin n))), let U := Finset.univ.image g
      let S := S₀.image g
      let K := taggedCutLayers U S x r
      Fintype.card I ≤ b * m → (∀ i, x i ∉ U) → Y ⊆ S → n ≤ a * Y.card → m ≤ c * S₀.card →
      m ≤ c * (Finset.univ \ S₀).card → G ⊆ K r →
      (∀ s : Finset (Fin n), s.card = r → ((K r \ G).filter (s ⊆ ·)).card ≤ m / d) →
      ∃ (B : I → Finset (Finset (Fin m))) (R : Finset (CutRow r I (Fin n))),
        TaggedCutPass r (m / t) g x S₀ Y G (K 0) B R :=
  descend r c b a r hr hc ha le_rfl

end MathlibExt.Combinatorics.UniversalCycles
