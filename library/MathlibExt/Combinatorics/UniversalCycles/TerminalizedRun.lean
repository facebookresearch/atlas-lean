/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.CloseLeafLinks
public import MathlibExt.Combinatorics.UniversalCycles.TreeMenuGeometry
import MathlibExt.Combinatorics.UniversalCycles.FixedLeafMenus
import Mathlib.Tactic.Ring

/-!
# A host-dependent cut run with its terminal reserves planted and used
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **A completed run through terminal absorption at fixed input density.** Fix rank
$r\ge2$, a pool-size factor $a>0$, and an upper owner factor $b$. Choose one input
denominator before the requested row precision $t$. Suppose $Y$ occupies at least
$1/a$ of the alphabet, at most $b|Y|$ exterior tags index divisible sheets on $Y$,
and their tagged missing degree is at most $n/d$. For sufficiently large $n$, choose
a tree, plant actual menus in the original sheets, execute all cuts without spending
those menus, and partition every menu together with its actual terminal residual link.
The ordinary rows returned at the leaves have at most a constant number of opposite
occurrences per face across all owners. The constant may depend on $t$ but not on $n$.
The reserve, exact ledger, and terminal words all refer to the same physical run.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: absorbers and vortices; joining terminal placement to physical cut
witnesses)][glockKuhnLoOsthus2023]. -/
public theorem terminalized_cut_run (r a b : ℕ) (hr : 2 ≤ r) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ u C N : ℕ, t ≤ u ∧ ∀ n ≥ N, ∀ (I : Type) [Fintype I]
      [DecidableEq I] (Y : Finset (Fin n)) (x : I ↪ Fin n) (K : I → Finset (Finset (Fin n))),
      n ≤ a * Y.card → Fintype.card I ≤ b * Y.card → (∀ i, x i ∉ Y) →
      (∀ i, K i ⊆ Y.powersetCard r ∧ r + 1 ∣ (K i).card) →
      (∀ s : Finset (Fin n), s.card = r → ((ownedCones x Finset.univ
        (fun i ↦ Y.powersetCard r \ K i)).filter (s ⊆ ·)).card ≤ n/d) →
      ∃ (L : ℕ) (num : Fin n → ℕ) (key : I → ℕ) (A : I → Finset (Finset (Fin n)))
        (c : CutLedger r (fun i ↦ cutBlock Y num i 0) (cutCohort Finset.univ key))
        (words : I → Finset (Fin (r + (r + 1) - 1) ↪ Fin n)),
        2^L ≤ Y.card ∧ (∀ j < L, ∀ k < 2^j,
          (dyadicBlock Y num j k).card ≤ (Y.card+2^j-1)/2^j) ∧ (∀ i, A i ⊆ K i) ∧
        c.Valid u L (cutStage L) (fun i ↦ cutBlock Y num i 1)
          (fun i ↦ cutBlock Y num i 1 \ cutBlock Y num i 2) x
          (ownedCones x Finset.univ K \ ownedCones x Finset.univ A) ∧
        (∀ i, (↑(words i) : Set (Fin (r + (r + 1) - 1) ↪ Fin n)).PairwiseDisjoint
          (pathCopy r (r + 1)) ∧ (words i).biUnion (pathCopy r (r+1)) =
            A i ∪ vertexLink (c.state L) (x i)) ∧ ∀ s : Finset (Fin n), s.card = r →
          (Finset.univ.filter fun j : (i : I) × ↥(words i) ↦ s ∈ pathCopy r (r+1)
            (oppositeWord r j.2.val)).card ≤ C := by
  classical
  obtain ⟨v,vp,tree⟩ := host_chosen_cut_run r b (by omega)
  obtain ⟨p,pp,menus⟩ := fixed_density_leaf_menus r (r+1) (b+1) (4*a) (by omega) (by omega)
    (Nat.succ_pos _) (by omega)
  let d := max (a*v) p
  refine ⟨d,pp.trans_le (le_max_right ..),fun t ht ↦ ?_⟩
  obtain ⟨u,M,tu,mp,select⟩ := tree t ht
  let m := 8*M+1
  let q := 8*b*M+1
  obtain ⟨N,h,c,np,plant⟩ := menus m
  let cost := max h (r*c)
  let C := (q+c)*((m+h).choose r/(r+1))
  refine ⟨u,C,max N (a*max (8*M) (v*cost)),tu,?_⟩
  intro n large I fi di Y x K pool owners out host holes
  let bad := ownedCones x Finset.univ (fun i ↦ Y.powersetCard r \ K i)
  have room := Nat.le_of_mul_le_mul_left (((le_max_right ..).trans large).trans pool) ha
  have many : 8*M ≤ Y.card := (le_max_left _ (v*cost)).trans room
  have cheap : cost ≤ Y.card/v := (Nat.le_div_iff_mul_le vp).mpr
    ((Nat.mul_comm ..) ▸ (le_max_right (8*M) _).trans room)
  have dv : n/d ≤ Y.card/v := (Nat.div_le_div_left (le_max_left ..) (Nat.mul_pos ha vp)).trans (by
    rw [← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right (Nat.div_le_of_le_mul pool))
  obtain ⟨L,num,key,lo,upper,sizes,run⟩ := select M le_rfl I (Fin n) Y Finset.univ x bad
    (by omega) (by simpa using owners) (fun i _ ↦ out i) (fun s hs ↦ (holes s hs).trans dv)
  let D (i : I) := dyadicBlock Y num L (key i % 2^L)
  let S (i : I) := dyadicBlock Y num 1 (key i % 2)
  let U (i : I) := Y \ S i
  obtain ⟨leaves,pop⟩ := menu_tree_bounds Y num key mp many upper owners (fun l hl j hj ↦
    ⟨(sizes l hl j hj).2.1,by simpa using (sizes l hl j hj).2.2⟩)
  have uy (i : I) : D i ∪ U i ⊆ Y :=
    Finset.union_subset (Finset.filter_subset ..) Finset.sdiff_subset
  have personal (i : I) : (D i).card ≤ m ∧ Disjoint (U i) (D i) ∧ n ≤ 4*a*(U i).card := by
    obtain ⟨small,nested,scale⟩ := leaves i
    exact ⟨small,Finset.sdiff_disjoint.mono_right nested,pool.trans ((Nat.mul_le_mul_left a
      scale).trans_eq (by dsimp only [U,S]; ring))⟩
  have nc : Y.card ≤ n := by simpa using Finset.card_le_univ Y
  obtain ⟨T,A,info,reuse⟩ := plant n ((le_max_left ..).trans large) I D U K
    (owners.trans (Nat.mul_le_mul (Nat.le_succ _) nc)) personal (fun i s hs ↦ by
      have sub : (D i ∪ U i).powersetCard r ⊆ Y.powersetCard r := fun _ he ↦
        Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp he).1.trans (uy i),
          (Finset.mem_powersetCard.mp he).2⟩
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.sdiff_subset_sdiff_left _
        sub))).trans ((owned_hole_degree x Y K (by omega) out holes i s hs).trans
          (Nat.div_le_div_left (le_max_right ..) pp)))
  have area (i : I) (f : Finset (Fin n)) (hf : f ∈ A i) := (info i).2.2.2.2.1 f hf
  have hit (i : I) (e : Finset (Fin n)) (he : e ∈ A i) : (e ∩ T i).Nonempty := by
    obtain ⟨v,ve,vd⟩ := Finset.not_subset.mp (area i e he).2
    exact ⟨v,Finset.mem_inter.mpr ⟨ve,(Finset.mem_union.mp ((area i e he).1 ve)).resolve_left vd⟩⟩
  let Z := ownedCones x Finset.univ A
  have allowed (i) (e) (he : e ∈ A i) := Finset.mem_powersetCard.mp ((host i).1 ((info i).2.2.1 he))
  have mask := owned_reserve_degree Y x A T out (fun i ↦ (info i).2.2.2.1) (fun i f hf ↦
    ⟨(allowed i f hf).1,(allowed i f hf).2,hit i f hf⟩) reuse
  have safe := menu_misses_later_cuts r L Y num key x A out (fun i f hf ↦ ⟨(allowed i f hf).1,by
    intro sub; obtain ⟨y,both⟩ := hit i f hf
    exact (Finset.mem_sdiff.mp ((info i).1 (Finset.mem_inter.mp both).2)).2
      (sub (Finset.mem_inter.mp both).1)⟩)
  have record := run Z (fun s hs ↦ (mask s hs).trans cheap) safe
  have root := subtract_owned_holes x Y r K out (fun i ↦ (host i).1)
  change CohortCutRun r u L (cutStage L) (fun i ↦ cutBlock Y num i 0) (fun i ↦ cutBlock Y num i 1)
    (fun i ↦ cutBlock Y num i 1 \ cutBlock Y num i 2) (cutCohort Finset.univ key) x
    ((cohortCones r x Finset.univ Y \ bad) \ Z) at record
  rw [show cohortCones r x Finset.univ Y \ bad = _ from root] at record
  obtain ⟨ledger,legal⟩ := read_cut_ledger record
  obtain ⟨w,covered,bound⟩ := absorb_actual_terminal_links hr Y num key x K A T ledger m q h c
    out host (fun i ↦ ⟨(leaves i).1,(info i).2.1,(info i).2.2.1,fun e he ↦ (area i e he).1,
      (info i).2.2.2.2.2⟩) reuse pop legal
  refine ⟨L,num,key,A,ledger,w,?_,fun j hj k hk ↦ (sizes j (by omega) k hk).2.1,
    fun i ↦ (info i).2.2.1,legal,covered,bound⟩
  exact (Nat.pow_le_pow_right (by decide) (show L ≤ L+2 by omega)).trans
    ((Nat.le_mul_of_pos_right _ mp).trans lo)

end MathlibExt.Combinatorics.UniversalCycles
