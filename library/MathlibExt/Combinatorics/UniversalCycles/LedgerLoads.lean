/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.LedgerPieces
public import MathlibExt.Combinatorics.UniversalCycles.DyadicLoad
import MathlibExt.Combinatorics.UniversalCycles.WordPartition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Global opposite-face counts on the actual ordinary words of a completed run
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Owned ordinary words whose opposite contains a face.** For an $r$-set $s$ keep
the owner and forward word whenever its actual half-swap has a window equal to $s$.
Different owners are counted separately even when they use identical words.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link
paths)][glockJoosKuhnOsthus2020]. -/
@[expose] public def markedWords {I W : Type*} [Fintype I] [DecidableEq W] (r : ℕ)
    (R : I → Finset (Fin (r + (r + 1) - 1) ↪ W)) (s : Finset W) :=
  Finset.univ.sigma fun i ↦ (R i).filter fun w ↦ s ∈ pathCopy r (r+1) (oppositeWord r w)

/-- **Counting words by their owned indices.** For each $s$, counting the finite set
of owned forward words is exactly counting the corresponding indexed opposite hits.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link
paths)][glockJoosKuhnOsthus2020]. -/
public theorem marked_words_card {I W : Type*} [Fintype I] [DecidableEq W] (r : ℕ)
    (R : I → Finset (Fin (r + (r + 1) - 1) ↪ W)) (s : Finset W) : (markedWords r R s).card =
      (Finset.univ.filter fun z : (i : I) × ↥(R i) ↦ s ∈ pathCopy r (r+1)
        (oppositeWord r z.2.val)).card := by
  classical
  let drop (z : (i : I) × ↥(R i)) : (_ : I) × (Fin (r + (r + 1) - 1) ↪ W) := ⟨z.1,z.2.val⟩
  have inj : Function.Injective drop := by
    rintro ⟨i,w⟩ ⟨j,z⟩ eq; have ij := congrArg Sigma.fst eq; change i = j at ij; subst j
    exact congrArg (Sigma.mk i) (Subtype.ext (congrArg (fun a : (_ : I) × _ ↦ a.2) eq))
  rw [← Finset.card_image_of_injective _ inj]; apply congrArg Finset.card; ext ⟨i,w⟩; constructor
  · intro h; obtain ⟨win,hit⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp h).2
    exact Finset.mem_image.mpr ⟨⟨i,⟨w,win⟩⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩,rfl⟩
  · intro h; obtain ⟨⟨j,z⟩,hz,eq⟩ := Finset.mem_image.mp h
    have ji := congrArg Sigma.fst eq; change j = i at ji; subst j
    have same : z.val = w := congrArg (fun a : (_ : I) × _ ↦ a.2) eq
    subst w; exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨z.property,(Finset.mem_filter.mp hz).2⟩⟩

private theorem four {j L h : ℕ} (jl : j < L) :
    ((cutStage L j).filter fun k ↦ k.2 % 2^j = h).card ≤ 4 := by
  classical
  let q := 2^j
  have pos : 0 < q := Nat.pow_pos (by decide)
  have form {k : ℕ × ℕ} (hk : k ∈ (cutStage L j).filter fun k ↦ k.2 % q = h) :
      k.1 = j ∧ k.2 < 4*q ∧ k.2 % q = h := by
    obtain ⟨active,rem⟩ := Finset.mem_filter.mp hk; rw [cutStage,ite_eq_left jl] at active
    obtain ⟨v,small,rfl⟩ := Finset.mem_image.mp active
    exact ⟨rfl,by simpa only [q,pow_add,Nat.mul_comm,show 2^2 = 4 by decide] using
      Finset.mem_range.mp small,rem⟩
  rw [← Finset.card_range 4]; apply Finset.card_le_card_of_injOn (fun k : ℕ × ℕ ↦ k.2 / q)
  · intro k hk; exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr (form hk).2.1)
  · intro k hk l hl eq; have a := form hk; have b := form hl
    apply Prod.ext (a.1.trans b.1.symm); have kd := Nat.mod_add_div k.2 q
    have ld := Nat.mod_add_div l.2 q; change k.2 / q = l.2 / q at eq
    rw [a.2.2,eq] at kd; rw [b.2.2] at ld; exact kd.symm.trans ld

/-- **Owned opposite-word count at an executed depth.** Let a valid cut ledger have an executed
depth $j<L$. Write $b=\lceil |Y|/2^j\rceil$ and assume each parent block at that depth has at
most $b$ letters. For any face of size $r>0$, at most $4\lfloor b/u\rfloor$ owned ordinary words
at depth $j$ have that face as an opposite window; division by zero on natural numbers gives
zero. A letter of the face fixes its parent residue, and there are only four fine cohorts over
that parent. The bound counts words with their owners, not cohorts.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortex schedules; counting the actual words after merging cohorts)][glockKuhnLoOsthus2023].
-/
public theorem ledger_stage_load {I W : Type*} [Fintype I] [DecidableEq I] [DecidableEq W]
    {r u L : ℕ} (hr : 0 < r) (Y : Finset W) (num : W → ℕ) (key : I → ℕ) (x : I ↪ W)
    (c : CutLedger r (fun b ↦ cutBlock Y num b 0) (cutCohort Finset.univ key))
    {G : Finset (Finset W)} (valid : c.Valid u L (cutStage L) (fun b ↦ cutBlock Y num b 1)
      (fun b ↦ cutBlock Y num b 1 \ cutBlock Y num b 2) x G) {j : ℕ} (jl : j < L)
    (sizes : ∀ h < 2 ^ j, (dyadicBlock Y num j h).card ≤ (Y.card + 2 ^ j - 1) / 2 ^ j)
    (s : Finset W) (hs : s.card = r) : (markedWords r (stageWords c j) s).card ≤
      4*(((Y.card+2^j-1)/2^j)/u) := by
  classical
  obtain ⟨v,vs⟩ := Finset.card_pos.mp (hs.symm ▸ hr)
  let h := num v % (2^j)
  let group := (cutStage L j).filter fun k ↦ k.2 % 2^j = h
  let J := (_ : I) × (Fin (r + (r + 1) - 1) ↪ W)
  let tag (k : ℕ × ℕ) (z : CutRow r ↥(cutCohort Finset.univ key k) W) : J := ⟨z.1.val,z.2.1⟩
  let M (k : ℕ × ℕ) := ((c.rows j k).filter fun z ↦ s ∈ pathCopy r (r+1) z.2.2).image (tag k)
  have cover : markedWords r (stageWords c j) s ⊆ group.biUnion M := by
    rintro ⟨i,w⟩ hw; obtain ⟨win,hit⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hw).2
    change w ∈ stageWords c j i at win
    change s ∈ pathCopy r (r+1) (oppositeWord r w) at hit
    let k := ownerBatch key j i
    obtain ⟨active,_,_,_⟩ := owner_batch_facts Finset.univ Y num key jl (Finset.mem_univ i)
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp win
    obtain ⟨inR,owner⟩ := Finset.mem_filter.mp hz
    have row := ((valid.2.2 j jl).2 k active).2.1.1 z inR
    have swap : z.2.2 = oppositeWord r z.2.1 := Function.Embedding.ext fun l ↦
      ((row.2 l).trans (oppositeWord_apply r z.2.1 l).symm)
    change z.2.1 = w at eq; subst w; rw [← swap] at hit
    obtain ⟨l,_,lv⟩ := Finset.mem_image.mp ((path_window_support _ hit).1 vs)
    have chartEq : Finset.univ.image (c.chart k) = cutBlock Y num k 0 := (valid.1 k).1
    have on : v ∈ cutBlock Y num k 0 := by
      rw [← chartEq,← lv,row.2]; exact row.1 _
    have rem := (Finset.mem_filter.mp on).2
    change num v % (2^(j+0)) = k.2 % (2^(j+0)) at rem
    refine Finset.mem_biUnion.mpr ⟨k,Finset.mem_filter.mpr ⟨active,rem.symm⟩,
      Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨inR,hit⟩,?_⟩⟩
    exact Sigma.ext (congrArg Subtype.val owner) (by rfl)
  have each (k : ℕ × ℕ) (hk : k ∈ group) : (M k).card ≤ ((Y.card+2^j-1)/2^j)/u := by
    obtain ⟨active,rem⟩ := Finset.mem_filter.mp hk
    have cap := (((valid.2.2 j jl).2 k active).2.1.2.2.2 s hs).2
    rw [cutStage,ite_eq_left jl] at active; obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp active
    have eq : cutBlock Y num (j,b) 0 = dyadicBlock Y num j h := by
      dsimp only [cutBlock,Nat.add_zero]; exact congrArg _ rem
    apply Finset.card_image_le.trans (cap.trans (Nat.div_le_div_right ?_))
    change (cutBlock Y num (j,b) 0).card ≤ _
    rw [eq]; exact sizes h (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  exact ((Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul group M _ each)).trans
    (Nat.mul_le_mul_right _ (four jl))

end MathlibExt.Combinatorics.UniversalCycles
