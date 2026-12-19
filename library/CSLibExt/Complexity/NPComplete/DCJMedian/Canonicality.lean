/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.DCJDistance
public import CSLibExt.Complexity.NPComplete.DCJMedianDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Sum

/-!
# Four-block canonicality for the DCJ median problem

Consider three genomes `Π₁, Π₂, Π₃` on `2 * m` genes (`4 * m` extremities `Fin (2 * (2 * m))`)
where `Π₁` matches each 4-block `{4i, 4i + 1, 4i + 2, 4i + 3}` as `(4i, 4i + 1), (4i + 2, 4i + 3)`
and `Π₂` matches it as `(4i, 4i + 3), (4i + 2, 4i + 1)`.

Using the double-cut-and-join distance formula
`WantedExt.Biology.ComputationalBiology.DCJDistanceWanted.dcj_distance`, any genome `M` can be
converted into a canonical genome `canonGraph x` (which on each 4-block agrees with either `Π₁` or
`Π₂`) without increasing `d_DCJ(Π₁, M) + d_DCJ(Π₂, M) + d_DCJ(Π₃, M)`. When `Π₃` is also a perfect
matching, feasibility of `(2 * m, Π₁, Π₂, Π₃, 3 * m - k)` is therefore equivalent to the existence
of `x : Fin m → Bool` such that `Π₃ ⊔ canonGraph x` has at least `k` cycles.

This adapts the canonicality subclaim of Theorem 5 (Claim 7) of Tannier, Zheng and Sankoff (2009)
to degree-4 blocks only (`w₂ = 0`, `w₄ = m`).

## References

* E. Tannier, C. Zheng and D. Sankoff, *Multichromosomal median and halving problems under
  different genomic distances*, BMC Bioinformatics 10 (2009), 120, doi:10.1186/1471-2105-10-120
  (Theorem 5, Claim 7).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal

open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted

-- A perfect genome: every extremity lies in exactly one adjacency (no telomeres).
def IsPerfectGenome {V : Type} (G : SimpleGraph V) : Prop :=
  IsGenome G ∧ ∀ v, ∃ w, G.Adj v w

-- The DCJ potential `2 * C + I` of two genomes on `N` genes.
noncomputable def dcjPot {N : ℕ} (A B : SimpleGraph (Fin (2 * N))) : ℕ :=
  2 * numCycles A B + numOddPaths A B

-- First reference genome on `2 * m` genes: pairs `(4i, 4i + 1)` and `(4i + 2, 4i + 3)`.
def pi1Graph (m : ℕ) : SimpleGraph (Fin (2 * (2 * m))) where
  Adj u v := u.val / 2 = v.val / 2 ∧ u ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

-- Second reference genome on `2 * m` genes: pairs `(4i, 4i + 3)` and `(4i + 2, 4i + 1)`.
def pi2Graph (m : ℕ) : SimpleGraph (Fin (2 * (2 * m))) where
  Adj u v := u.val / 4 = v.val / 4 ∧ u.val % 4 + v.val % 4 = 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h => by omega⟩

-- Canonical genome selected by `x : Fin m → Bool`: on block `i`, matches `Π₂` when `x i` is
-- `true` and `Π₁` when `x i` is `false`.
def canonGraph {m : ℕ} (x : Fin m → Bool) : SimpleGraph (Fin (2 * (2 * m))) where
  Adj u v := u.val / 4 = v.val / 4 ∧
    if x ⟨u.val / 4, by omega⟩ then u.val % 4 + v.val % 4 = 3
    else u.val / 2 = v.val / 2 ∧ u ≠ v
  symm := ⟨fun u v h => by
    refine ⟨h.1.symm, ?_⟩
    have hidx : (⟨v.val / 4, by omega⟩ : Fin m) = ⟨u.val / 4, by omega⟩ := Fin.ext h.1.symm
    rw [hidx]
    split_ifs at h ⊢ with hx
    · omega
    · exact ⟨h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun u h => by
    have h2 := h.2
    split_ifs at h2 with hx
    · omega
    · exact h2.2 rfl⟩

theorem isPerfectGenome_pi1Graph (m : ℕ) : IsPerfectGenome (pi1Graph m) := by
  refine ⟨fun v x y hx hy => Fin.ext (by
    have hxv := Fin.val_ne_of_ne hx.2; have hyv := Fin.val_ne_of_ne hy.2
    have h1 := hx.1; have h2 := hy.1; omega), fun v => ?_⟩
  by_cases h : v.val % 2 = 0
  · exact ⟨⟨v.val + 1, by omega⟩, by simp only [pi1Graph, ne_eq, Fin.ext_iff]; omega⟩
  · exact ⟨⟨v.val - 1, by omega⟩, by simp only [pi1Graph, ne_eq, Fin.ext_iff]; omega⟩

theorem isPerfectGenome_pi2Graph (m : ℕ) : IsPerfectGenome (pi2Graph m) := by
  refine ⟨fun v x y hx hy => Fin.ext (by
    have h1 := hx.1; have h2 := hy.1; have h3 := hx.2; have h4 := hy.2; omega), fun v => ?_⟩
  exact ⟨⟨4 * (v.val / 4) + (3 - v.val % 4), by omega⟩, by
    simp only [pi2Graph]; omega⟩

theorem isPerfectGenome_canonGraph {m : ℕ} (x : Fin m → Bool) :
    IsPerfectGenome (canonGraph x) := by
  refine ⟨fun v a b ha hb => ?_, fun v => ?_⟩
  · have h1 := ha.1; have h2 := hb.1; have ha2 := ha.2; have hb2 := hb.2
    split_ifs at ha2 hb2 with hx
    · exact Fin.ext (by omega)
    · exact Fin.ext (by
        have hav := Fin.val_ne_of_ne ha2.2; have hbv := Fin.val_ne_of_ne hb2.2; omega)
  · cases hx : x ⟨v.val / 4, by omega⟩
    · by_cases h : v.val % 2 = 0
      · refine ⟨⟨v.val + 1, by omega⟩, ?_⟩
        change v.val / 4 = (v.val + 1) / 4 ∧
          if x ⟨v.val / 4, by omega⟩ then _ else
            v.val / 2 = (v.val + 1) / 2 ∧ v ≠ ⟨v.val + 1, by omega⟩
        simp only [hx, Bool.false_eq_true, ↓reduceIte, ne_eq, Fin.ext_iff]
        omega
      · refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
        change v.val / 4 = (v.val - 1) / 4 ∧
          if x ⟨v.val / 4, by omega⟩ then _ else
            v.val / 2 = (v.val - 1) / 2 ∧ v ≠ ⟨v.val - 1, by omega⟩
        simp only [hx, Bool.false_eq_true, ↓reduceIte, ne_eq, Fin.ext_iff]
        omega
    · refine ⟨⟨4 * (v.val / 4) + (3 - v.val % 4), by omega⟩, ?_⟩
      change v.val / 4 = (4 * (v.val / 4) + (3 - v.val % 4)) / 4 ∧
        if x ⟨v.val / 4, by omega⟩ then
          v.val % 4 + (4 * (v.val / 4) + (3 - v.val % 4)) % 4 = 3
        else _
      simp only [hx, ↓reduceIte]
      omega

-- ### Symmetry of `IsDCJ`, `dcjPot` and `DCJWithin`

private theorem dcjWithin_iff_pot {N : ℕ} {A B : SimpleGraph (Fin (2 * N))}
    (hA : IsGenome A) (hB : IsGenome B) (k : ℕ) :
    DCJWithin A B k ↔ 2 * N ≤ 2 * k + dcjPot A B := by
  obtain ⟨d, hd, hwd, hmin⟩ := dcj_distance A B hA hB
  unfold dcjPot
  constructor
  · intro hk; have := hmin k hk; omega
  · intro hk
    obtain ⟨l, hl, hh, ht, hc⟩ := hwd
    exact ⟨l, by omega, hh, ht, hc⟩

private theorem dcjPot_symm {N : ℕ} (A B : SimpleGraph (Fin (2 * N))) :
    dcjPot A B = dcjPot B A := by
  unfold dcjPot numCycles numOddPaths
  have heq : A ⊔ B = B ⊔ A := sup_comm A B
  have h1 : ∀ (X : SimpleGraph (Fin (2 * N))), X = A ⊔ B →
      Nat.card {K : X.ConnectedComponent //
        ∀ v, X.connectedComponentMk v = K → (∃ w, A.Adj v w) ∧ ∃ w, B.Adj v w} =
      Nat.card {K : (B ⊔ A).ConnectedComponent // IsCycleComponent B A K} := by
    intro X hX; subst hX; rw [heq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun K => ?_)
    unfold IsCycleComponent
    exact ⟨fun h v hv => (h v hv).symm, fun h v hv => (h v hv).symm⟩
  have h2 : ∀ (X : SimpleGraph (Fin (2 * N))), X = A ⊔ B →
      Nat.card {K : X.ConnectedComponent //
        ¬ (∀ v, X.connectedComponentMk v = K → (∃ w, A.Adj v w) ∧ ∃ w, B.Adj v w) ∧
        Odd (Nat.card {v // X.connectedComponentMk v = K})} =
      Nat.card {K : (B ⊔ A).ConnectedComponent // IsOddPathComponent B A K} := by
    intro X hX; subst hX; rw [heq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun K => ?_)
    unfold IsOddPathComponent IsCycleComponent
    constructor <;> rintro ⟨hc, ho⟩ <;> exact ⟨fun h => hc fun v hv => (h v hv).symm, ho⟩
  have hc1 : Nat.card {K : (A ⊔ B).ConnectedComponent // IsCycleComponent A B K} =
      Nat.card {K : (B ⊔ A).ConnectedComponent // IsCycleComponent B A K} := h1 (A ⊔ B) rfl
  have hc2 : Nat.card {K : (A ⊔ B).ConnectedComponent // IsOddPathComponent A B K} =
      Nat.card {K : (B ⊔ A).ConnectedComponent // IsOddPathComponent B A K} := h2 (A ⊔ B) rfl
  rw [hc1, hc2]

private theorem isGenome_deleteEdges {V : Type} {G : SimpleGraph V} (hG : IsGenome G)
    (s : Set (Sym2 V)) : IsGenome (G.deleteEdges s) :=
  fun v x y hx hy => hG v x y hx.1 hy.1

private theorem isGenome_join {V : Type} {G : SimpleGraph V} (hG : IsGenome G) {p q : V}
    (hp : ∀ x, ¬ G.Adj p x) (hq : ∀ x, ¬ G.Adj q x) :
    IsGenome (G ⊔ SimpleGraph.edge p q) := by
  intro v x y hx hy
  simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hx hy
  rcases hx with hx | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩
  · rcases hy with hy | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · exact hG v x y hx hy
    · exact absurd hx (hp x)
    · exact absurd hx (hq x)
  · rcases hy with hy | ⟨⟨-, rfl⟩ | ⟨h, -⟩, -⟩
    · exact absurd hy (hp y)
    · rfl
    · exact absurd h hne
  · rcases hy with hy | ⟨⟨h, -⟩ | ⟨-, rfl⟩, -⟩
    · exact absurd hy (hq y)
    · exact absurd h hne
    · rfl

private theorem isGenome_of_isDCJ {V : Type} {G H : SimpleGraph V} (hG : IsGenome G)
    (h : IsDCJ G H) : IsGenome H := by
  rcases h with ⟨p, q, -, rfl⟩ | ⟨p, q, -, hp, hq, rfl⟩ | ⟨p, q, r, hpq, hr, rfl⟩ |
      ⟨p, q, r, s, hpq, hrs, hne, rfl⟩
  · exact isGenome_deleteEdges hG _
  · exact isGenome_join hG hp hq
  · refine isGenome_join (isGenome_deleteEdges hG _) ?_ ?_
    · intro x hx
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hx
      exact hx.2 (by rw [hG p x q hx.1 hpq])
    · intro x hx; exact hr x hx.1
  · have hpr : p ≠ r := by rintro rfl; exact hne (by rw [hG p q s hpq hrs])
    have hps : p ≠ s := by rintro rfl; exact hne (by rw [hG p q r hpq hrs.symm, Sym2.eq_swap])
    have hqr : q ≠ r := by rintro rfl; exact hne (by rw [hG q p s hpq.symm hrs, Sym2.eq_swap])
    have hqs : q ≠ s := by rintro rfl; exact hne (by rw [hG q p r hpq.symm hrs.symm])
    have hd : IsGenome (G.deleteEdges {s(p, q), s(r, s)}) := isGenome_deleteEdges hG _
    have hdel : ∀ a ∈ ({p, q, r, s} : Set V), ∀ x,
        ¬ (G.deleteEdges {s(p, q), s(r, s)}).Adj a x := by
      intro a ha x hx
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases ha with ha | ha | ha | ha <;> subst ha
      · exact hx.2 (Or.inl (by rw [hG a x q hx.1 hpq]))
      · exact hx.2 (Or.inl (by rw [hG a x p hx.1 hpq.symm, Sym2.eq_swap]))
      · exact hx.2 (Or.inr (by rw [hG a x s hx.1 hrs]))
      · exact hx.2 (Or.inr (by rw [hG a x r hx.1 hrs.symm, Sym2.eq_swap]))
    have h1 : IsGenome (G.deleteEdges {s(p, q), s(r, s)} ⊔ SimpleGraph.edge p r) :=
      isGenome_join hd (hdel p (by simp)) (hdel r (by simp))
    refine isGenome_join h1 ?_ ?_
    · intro x hx
      simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hx
      rcases hx with hx | ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
      · exact hdel q (by simp) x hx
      · exact hpq.ne h.symm
      · exact hqr h
    · intro x hx
      simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hx
      rcases hx with hx | ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
      · exact hdel s (by simp) x hx
      · exact hps h.symm
      · exact hrs.ne h.symm

private theorem isDCJ_symm {V : Type} {G H : SimpleGraph V} (hG : IsGenome G)
    (h : IsDCJ G H) : IsDCJ H G := by
  rcases h with ⟨p, q, hpq, rfl⟩ | ⟨p, q, hpq, hp, hq, rfl⟩ | ⟨p, q, r, hpq, hr, rfl⟩ |
      ⟨p, q, r, s, hpq, hrs, hne, rfl⟩
  · refine Or.inr (Or.inl ⟨p, q, hpq.ne, ?_, ?_, ?_⟩)
    · intro x hx
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hx
      exact hx.2 (by rw [hG p x q hx.1 hpq])
    · intro x hx
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hx
      exact hx.2 (by rw [hG q x p hx.1 hpq.symm, Sym2.eq_swap])
    · symm; ext a b
      simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        SimpleGraph.edge_adj]
      constructor
      · rintro (⟨h, -⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
        · exact h
        · exact hpq
        · exact hpq.symm
      · intro hab
        by_cases he : s(a, b) = s(p, q)
        · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hpq.ne⟩
          · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hpq.ne.symm⟩
        · exact Or.inl ⟨hab, he⟩
  · refine Or.inl ⟨p, q, ?_, ?_⟩
    · simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hpq]
    · symm; ext a b
      simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, SimpleGraph.sup_adj,
        SimpleGraph.edge_adj]
      constructor
      · rintro ⟨hab | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩, hne⟩
        · exact hab
        · exact absurd rfl hne
        · exact absurd Sym2.eq_swap hne
      · intro hab
        refine ⟨Or.inl hab, fun he => ?_⟩
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hp b hab
        · exact hq b hab
  · have hpr : p ≠ r := by rintro rfl; exact hr q hpq
    have hqr : q ≠ r := by rintro rfl; exact hr p hpq.symm
    refine Or.inr (Or.inr (Or.inl ⟨p, r, q, ?_, ?_, ?_⟩))
    · simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hpr]
    · intro x hx
      simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        SimpleGraph.edge_adj] at hx
      rcases hx with ⟨hqx, hne⟩ | ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
      · exact hne (by rw [hG q x p hqx hpq.symm, Sym2.eq_swap])
      · exact hpq.ne h.symm
      · exact hqr h
    · symm; ext a b
      simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        SimpleGraph.edge_adj]
      constructor
      · rintro (⟨⟨hab, -⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩, hne⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
        · exact hab
        · exact absurd rfl hne
        · exact absurd Sym2.eq_swap hne
        · exact hpq
        · exact hpq.symm
      · intro hab
        by_cases he : s(a, b) = s(p, q)
        · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hpq.ne⟩
          · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hpq.ne.symm⟩
        · refine Or.inl ⟨Or.inl ⟨hab, he⟩, fun h' => ?_⟩
          rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hr a hab.symm
          · exact hr b hab
  · have hpr : p ≠ r := by rintro rfl; exact hne (by rw [hG p q s hpq hrs])
    have hps : p ≠ s := by rintro rfl; exact hne (by rw [hG p q r hpq hrs.symm, Sym2.eq_swap])
    have hqr : q ≠ r := by rintro rfl; exact hne (by rw [hG q p s hpq.symm hrs, Sym2.eq_swap])
    have hqs : q ≠ s := by rintro rfl; exact hne (by rw [hG q p r hpq.symm hrs.symm])
    have hne' : s(p, r) ≠ s(q, s) := by
      intro h; rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hpq.ne h1
      · exact hps h1
    refine Or.inr (Or.inr (Or.inr ⟨p, r, q, s, ?_, ?_, hne', ?_⟩))
    · simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hpr]
    · simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hqs]
    · symm; ext a b
      simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff, SimpleGraph.edge_adj]
      constructor
      · rintro ((⟨(⟨hab, -⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩) | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩,
            hnd⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩) | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
        · exact hab
        · exact absurd (Or.inl rfl) hnd
        · exact absurd (Or.inl Sym2.eq_swap) hnd
        · exact absurd (Or.inr rfl) hnd
        · exact absurd (Or.inr Sym2.eq_swap) hnd
        · exact hpq
        · exact hpq.symm
        · exact hrs
        · exact hrs.symm
      · intro hab
        by_cases h1 : s(a, b) = s(p, q)
        · rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hpq.ne⟩)
          · exact Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hpq.ne.symm⟩)
        · by_cases h2 : s(a, b) = s(r, s)
          · rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hrs.ne⟩
            · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hrs.ne.symm⟩
          · refine Or.inl (Or.inl ⟨Or.inl (Or.inl ⟨hab, fun h => h.elim h1 h2⟩), ?_⟩)
            rintro (he | he)
            · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hqr (hG a b q hab hpq).symm
              · exact hqr (hG b a q hab.symm hpq).symm
            · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hps (hG a b p hab hpq.symm).symm
              · exact hps (hG b a p hab.symm hpq.symm).symm

private theorem dcjPot_dcj_le {N : ℕ} {G H B : SimpleGraph (Fin (2 * N))}
    (hG : IsGenome G) (hB : IsGenome B) (h : IsDCJ G H) :
    dcjPot G B ≤ dcjPot H B + 2 := by
  have hH : IsGenome H := isGenome_of_isDCJ hG h
  obtain ⟨d, hd, ⟨l, hl, hh, ht, hc⟩, _⟩ := dcj_distance G B hG hB
  have hHG : IsDCJ H G := isDCJ_symm hG h
  have hW : DCJWithin H B (d + 1) := by
    refine ⟨H :: l, by simp; omega, rfl, ?_, hc.cons ?_⟩
    · cases l with
      | nil => simp at hh
      | cons c cs => rwa [List.getLast?_cons_cons]
    · intro y hy
      rw [hh, Option.mem_some_iff] at hy
      exact hy ▸ hHG
  have hle := (dcjWithin_iff_pot hH hB (d + 1)).1 hW
  unfold dcjPot at hle ⊢
  omega

-- ### Component weights and the unified cycle-split lemma

private noncomputable def compWt {N : ℕ} (A B : SimpleGraph (Fin (2 * N)))
    (K : (A ⊔ B).ConnectedComponent) : ℕ :=
  open Classical in
  if IsCycleComponent A B K then 2 else if IsOddPathComponent A B K then 1 else 0

private theorem dcjPot_eq_sum_compWt {N : ℕ} (A B : SimpleGraph (Fin (2 * N)))
    [Fintype (A ⊔ B).ConnectedComponent] :
    dcjPot A B = ∑ K : (A ⊔ B).ConnectedComponent, compWt A B K := by
  classical
  unfold dcjPot numCycles numOddPaths
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  unfold compWt
  by_cases hc : IsCycleComponent A B K
  · have ho : ¬ IsOddPathComponent A B K := fun h => h.1 hc
    simp [hc, ho]
  · by_cases ho : IsOddPathComponent A B K <;> simp [hc, ho]

private noncomputable def makeEdge {V : Type} (G : SimpleGraph V) (p q : V) : SimpleGraph V :=
  open Classical in
  if hp : ∃ p', G.Adj p p' then
    if hq : ∃ q', G.Adj q q' then
      G.deleteEdges {s(p, hp.choose), s(q, hq.choose)} ⊔
        SimpleGraph.edge p q ⊔ SimpleGraph.edge hp.choose hq.choose
    else
      G.deleteEdges {s(p, hp.choose)} ⊔ SimpleGraph.edge p q
  else
    if hq : ∃ q', G.Adj q q' then
      G.deleteEdges {s(q, hq.choose)} ⊔ SimpleGraph.edge q p
    else
      G ⊔ SimpleGraph.edge p q

private theorem isDCJ_makeEdge {V : Type} {G : SimpleGraph V} {p q : V}
    (hpq : p ≠ q) (hn : ¬ G.Adj p q) : IsDCJ G (makeEdge G p q) := by
  classical
  unfold makeEdge
  split_ifs with hp hq hq
  · have hpp' := hp.choose_spec
    have hqq' := hq.choose_spec
    have hne : s(p, hp.choose) ≠ s(q, hq.choose) := by
      intro h
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact hpq h1
      · exact hn (h1 ▸ h2 ▸ hqq'.symm)
    exact Or.inr (Or.inr (Or.inr ⟨p, hp.choose, q, hq.choose, hpp', hqq', hne, rfl⟩))
  · push Not at hq
    exact Or.inr (Or.inr (Or.inl ⟨p, hp.choose, q, hp.choose_spec, hq, rfl⟩))
  · push Not at hp
    exact Or.inr (Or.inr (Or.inl ⟨q, hq.choose, p, hq.choose_spec, hp, rfl⟩))
  · push Not at hp hq
    exact Or.inr (Or.inl ⟨p, q, hpq, hp, hq, rfl⟩)

private theorem makeEdge_adj_p {V : Type} {G : SimpleGraph V} (hG : IsGenome G) {p q x : V}
    (hpq : p ≠ q) (hn : ¬ G.Adj p q) : (makeEdge G p q).Adj p x ↔ x = q := by
  have hH : IsGenome (makeEdge G p q) := isGenome_of_isDCJ hG (isDCJ_makeEdge hpq hn)
  have hpqH : (makeEdge G p q).Adj p q := by
    classical
    unfold makeEdge
    split_ifs <;> simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hpq, hpq.symm]
  exact ⟨fun h => hH p x q h hpqH, fun h => h ▸ hpqH⟩

private theorem makeEdge_adj_q {V : Type} {G : SimpleGraph V} (hG : IsGenome G) {p q x : V}
    (hpq : p ≠ q) (hn : ¬ G.Adj p q) : (makeEdge G p q).Adj q x ↔ x = p := by
  have hH : IsGenome (makeEdge G p q) := isGenome_of_isDCJ hG (isDCJ_makeEdge hpq hn)
  have hqpH : (makeEdge G p q).Adj q p := ((makeEdge_adj_p hG hpq hn).2 rfl).symm
  exact ⟨fun h => hH q x p h hqpH, fun h => h ▸ hqpH⟩

private theorem makeEdge_adj_out {V : Type} {G : SimpleGraph V} {p q x y : V}
    (hxp : x ≠ p) (hxq : x ≠ q) (hGxp : ¬ G.Adj x p) (hGxq : ¬ G.Adj x q) :
    (makeEdge G p q).Adj x y ↔ G.Adj x y := by
  classical
  unfold makeEdge
  split_ifs with hp hq hq
  · have hpp' := hp.choose_spec
    have hqq' := hq.choose_spec
    have hxp' : x ≠ hp.choose := by rintro rfl; exact hGxp hpp'.symm
    have hxq' : x ≠ hq.choose := by rintro rfl; exact hGxq hqq'.symm
    simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, SimpleGraph.edge_adj]
    constructor
    · rintro ((⟨h, -⟩ | ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, -⟩) | ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, -⟩)
      · exact h
      · exact absurd rfl hxp
      · exact absurd rfl hxq
      · exact absurd rfl hxp'
      · exact absurd rfl hxq'
    · intro h
      refine Or.inl (Or.inl ⟨h, ?_⟩)
      rintro (he | he)
      · rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hxp rfl
        · exact hxp' rfl
      · rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hxq rfl
        · exact hxq' rfl
  · have hpp' := hp.choose_spec
    have hxp' : x ≠ hp.choose := by rintro rfl; exact hGxp hpp'.symm
    simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      SimpleGraph.edge_adj]
    constructor
    · rintro (⟨h, -⟩ | ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, -⟩)
      · exact h
      · exact absurd rfl hxp
      · exact absurd rfl hxq
    · intro h
      refine Or.inl ⟨h, fun he => ?_⟩
      rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hxp rfl
      · exact hxp' rfl
  · have hqq' := hq.choose_spec
    have hxq' : x ≠ hq.choose := by rintro rfl; exact hGxq hqq'.symm
    simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      SimpleGraph.edge_adj]
    constructor
    · rintro (⟨h, -⟩ | ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, -⟩)
      · exact h
      · exact absurd rfl hxq
      · exact absurd rfl hxp
    · intro h
      refine Or.inl ⟨h, fun he => ?_⟩
      rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hxq rfl
      · exact hxq' rfl
  · simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro (h | ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, -⟩)
      · exact h
      · exact absurd rfl hxp
      · exact absurd rfl hxq
    · exact Or.inl

private theorem makeEdge_adj_partners {V : Type} {G : SimpleGraph V} (hG : IsGenome G)
    {p q p' q' : V} (hpq : p ≠ q)
    (hpp' : G.Adj p p') (hqq' : G.Adj q q') :
    (makeEdge G p q).Adj p' q' := by
  classical
  have hp : ∃ u, G.Adj p u := ⟨p', hpp'⟩
  have hq : ∃ u, G.Adj q u := ⟨q', hqq'⟩
  have h1 : hp.choose = p' := hG p _ _ hp.choose_spec hpp'
  have h2 : hq.choose = q' := hG q _ _ hq.choose_spec hqq'
  have hp'q' : p' ≠ q' := by rintro rfl; exact hpq (hG p' p q hpp'.symm hqq'.symm)
  unfold makeEdge
  simp [hp, hq, h1, h2, SimpleGraph.sup_adj, SimpleGraph.edge_adj, hp'q']

private theorem makeEdge_telomere_left {V : Type} {G : SimpleGraph V} (hG : IsGenome G)
    {p q p' : V} (hn : ¬ G.Adj p q) (hpp' : G.Adj p p') (hq : ∀ x, ¬ G.Adj q x) :
    ∀ x, ¬ (makeEdge G p q).Adj p' x := by
  classical
  have hp : ∃ u, G.Adj p u := ⟨p', hpp'⟩
  have h1 : hp.choose = p' := hG p _ _ hp.choose_spec hpp'
  have hq' : ¬ ∃ u, G.Adj q u := by rintro ⟨u, hu⟩; exact hq u hu
  have hp'q : p' ≠ q := by rintro rfl; exact hn hpp'
  intro x hx
  unfold makeEdge at hx
  simp only [hp, hq', ↓reduceDIte, h1, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
    Set.mem_singleton_iff, SimpleGraph.edge_adj] at hx
  rcases hx with ⟨hx, hne⟩ | ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
  · exact hne (by rw [hG p' x p hx hpp'.symm, Sym2.eq_swap])
  · exact hpp'.ne h.symm
  · exact hp'q h

private theorem makeEdge_telomere_right {V : Type} {G : SimpleGraph V} (hG : IsGenome G)
    {p q q' : V} (hn : ¬ G.Adj p q) (hp : ∀ x, ¬ G.Adj p x) (hqq' : G.Adj q q') :
    ∀ x, ¬ (makeEdge G p q).Adj q' x := by
  classical
  have hp' : ¬ ∃ u, G.Adj p u := by rintro ⟨u, hu⟩; exact hp u hu
  have hq : ∃ u, G.Adj q u := ⟨q', hqq'⟩
  have h2 : hq.choose = q' := hG q _ _ hq.choose_spec hqq'
  have hq'p : q' ≠ p := by rintro rfl; exact hn hqq'.symm
  intro x hx
  unfold makeEdge at hx
  simp only [hp', hq, ↓reduceDIte, h2, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
    Set.mem_singleton_iff, SimpleGraph.edge_adj] at hx
  rcases hx with ⟨hx, hne⟩ | ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
  · exact hne (by rw [hG q' x q hx hqq'.symm, Sym2.eq_swap])
  · exact hqq'.ne h.symm
  · exact hq'p h

private theorem reach_outside_set {V : Type} {X Y : SimpleGraph V} {S : Set V}
    (hXY : ∀ u ∉ S, ∀ v, X.Adj u v → v ∉ S → Y.Adj u v)
    {u v : V} (w : X.Walk u v) (hS : ∀ x ∈ w.support, x ∉ S) : Y.Reachable u v := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab w ih =>
    have ha : a ∉ S := hS a (by simp)
    have hb : b ∉ S := hS b (by simp)
    have hrest : ∀ x ∈ w.support, x ∉ S := fun x hx => hS x (by simp [hx])
    exact (hXY a ha b hab hb).reachable.trans (ih hrest)

private theorem walk_first_entry {V : Type} {X : SimpleGraph V} {S : Set V}
    {u v : V} (w : X.Walk u v) (hu : u ∉ S) (hv : v ∈ S) :
    ∃ x y, x ∉ S ∧ y ∈ S ∧ X.Adj x y ∧
      ∃ w' : X.Walk u x, ∀ z ∈ w'.support, z ∉ S := by
  classical
  induction w with
  | nil => exact absurd hv hu
  | @cons a b c hab w ih =>
    by_cases hb : b ∈ S
    · refine ⟨a, b, hu, hb, hab, .nil, fun z hz => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ hu
    · obtain ⟨x, y, hx, hy, hxy, w', hw'⟩ := ih hb hv
      refine ⟨x, y, hx, hy, hxy, .cons hab w', fun z hz => ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hu
      · exact hw' z hz

private theorem mem_of_closed_walk {V : Type} {X : SimpleGraph V} {C : Finset V}
    (hC : ∀ v ∈ C, ∀ w, X.Adj v w → w ∈ C) {u v : V} (w : X.Walk u v) (hu : u ∈ C) :
    v ∈ C := by
  induction w with
  | nil => exact hu
  | @cons a b c hab _ ih => exact ih (hC a hu b hab)

private theorem compWt_eq_of_same_verts {N : ℕ} {G H B : SimpleGraph (Fin (2 * N))}
    {K₁ : (G ⊔ B).ConnectedComponent} {K₂ : (H ⊔ B).ConnectedComponent}
    (hmem : ∀ v, (G ⊔ B).connectedComponentMk v = K₁ ↔ (H ⊔ B).connectedComponentMk v = K₂)
    (hdeg : ∀ v, (G ⊔ B).connectedComponentMk v = K₁ → ((∃ w, G.Adj v w) ↔ (∃ w, H.Adj v w))) :
    compWt G B K₁ = compWt H B K₂ := by
  classical
  have hcyc : IsCycleComponent G B K₁ ↔ IsCycleComponent H B K₂ := by
    unfold IsCycleComponent
    exact ⟨fun h v hv =>
        ⟨(hdeg v ((hmem v).2 hv)).1 (h v ((hmem v).2 hv)).1, (h v ((hmem v).2 hv)).2⟩,
      fun h v hv => ⟨(hdeg v hv).2 (h v ((hmem v).1 hv)).1, (h v ((hmem v).1 hv)).2⟩⟩
  have hcard : Nat.card {v // (G ⊔ B).connectedComponentMk v = K₁} =
      Nat.card {v // (H ⊔ B).connectedComponentMk v = K₂} :=
    Nat.card_congr (Equiv.subtypeEquivRight hmem)
  have hodd : IsOddPathComponent G B K₁ ↔ IsOddPathComponent H B K₂ := by
    unfold IsOddPathComponent; rw [hcyc, hcard]
  unfold compWt
  simp [hcyc, hodd]

-- Unified cycle-split gain lemma: if `makeEdge G p q` turns an even set `C` containing `p, q`
-- into a cycle component of `H ⊔ B`, then `dcjPot H B = dcjPot G B + 2`.
private theorem dcjPot_split_cycle {N : ℕ} {G B : SimpleGraph (Fin (2 * N))}
    (hG : IsGenome G) {p q : Fin (2 * N)} (hpq : p ≠ q) (hn : ¬ G.Adj p q)
    (C : Finset (Fin (2 * N))) (hCeven : Even C.card) (hpC : p ∈ C) (hqC : q ∈ C)
    (hC_reachG : ∀ v ∈ C, (G ⊔ B).Reachable p v)
    (hC_reachH : ∀ v ∈ C, (makeEdge G p q ⊔ B).Reachable p v)
    (hC_B : ∀ v ∈ C, ∀ w, B.Adj v w → w ∈ C)
    (hC_Bex : ∀ v ∈ C, ∃ w, B.Adj v w)
    (hC_G : ∀ v ∈ C, v ≠ p → v ≠ q → ∃ w ∈ C, G.Adj v w)
    (hGp_out : ∀ w ∈ C, ¬ G.Adj p w) (hGq_out : ∀ w ∈ C, ¬ G.Adj q w) :
    dcjPot G B + 2 = dcjPot (makeEdge G p q) B := by
  classical
  set H := makeEdge G p q
  have hH : IsGenome H := isGenome_of_isDCJ hG (isDCJ_makeEdge hpq hn)
  have hC_H : ∀ v ∈ C, ∀ w, H.Adj v w → w ∈ C := by
    intro v hv w hvw
    by_cases hvp : v = p
    · subst hvp; rwa [(makeEdge_adj_p hG hpq hn).1 hvw]
    by_cases hvq : v = q
    · subst hvq; rwa [(makeEdge_adj_q hG hpq hn).1 hvw]
    have hvG : ¬ G.Adj v p ∧ ¬ G.Adj v q :=
      ⟨fun h => hGp_out v hv h.symm, fun h => hGq_out v hv h.symm⟩
    have hGvw : G.Adj v w := (makeEdge_adj_out hvp hvq hvG.1 hvG.2).1 hvw
    obtain ⟨u, huC, hvu⟩ := hC_G v hv hvp hvq
    rwa [hG v w u hGvw hvu]
  have hC_HB : ∀ v ∈ C, ∀ w, (H ⊔ B).Adj v w → w ∈ C := fun v hv w h =>
    h.elim (hC_H v hv w) (hC_B v hv w)
  have hKC_mem : ∀ v, (H ⊔ B).Reachable p v ↔ v ∈ C := fun v =>
    ⟨fun ⟨w⟩ => mem_of_closed_walk hC_HB w hpC, hC_reachH v⟩
  have hKC_cyc : IsCycleComponent H B ((H ⊔ B).connectedComponentMk p) := by
    intro v hv
    have hvC : v ∈ C := (hKC_mem v).1 (SimpleGraph.ConnectedComponent.eq.1 hv).symm
    refine ⟨?_, hC_Bex v hvC⟩
    by_cases hvp : v = p
    · subst hvp; exact ⟨q, (makeEdge_adj_p hG hpq hn).2 rfl⟩
    by_cases hvq : v = q
    · subst hvq; exact ⟨p, (makeEdge_adj_q hG hpq hn).2 rfl⟩
    obtain ⟨w, _, hvw⟩ := hC_G v hvC hvp hvq
    exact ⟨w, (makeEdge_adj_out hvp hvq (fun h => hGp_out v hvC h.symm)
      (fun h => hGq_out v hvC h.symm)).2 hvw⟩
  have hGH_out : ∀ u ∉ (C : Set _), ∀ v, (G ⊔ B).Adj u v → v ∉ (C : Set _) →
      (H ⊔ B).Adj u v := by
    intro u hu v huv hv
    rcases huv with huv | huv
    · refine Or.inl ((makeEdge_adj_out (by rintro rfl; exact hu hpC)
        (by rintro rfl; exact hu hqC) ?_ ?_).2 huv)
      · intro hup; exact hv (hG u v p huv hup ▸ hpC)
      · intro huq; exact hv (hG u v q huv huq ▸ hqC)
    · exact Or.inr huv
  have hHG_out : ∀ u ∉ (C : Set _), ∀ v, (H ⊔ B).Adj u v → v ∉ (C : Set _) →
      (G ⊔ B).Reachable u v := by
    intro u hu v huv hv
    rcases huv with huv | huv
    · by_cases hup : G.Adj u p
      · by_cases hqex : ∃ q', G.Adj q q'
        · obtain ⟨q', hqq'⟩ := hqex
          have h1 : H.Adj u q' := makeEdge_adj_partners hG hpq hup.symm hqq'
          have hvq' : v = q' := hH u v q' huv h1
          subst hvq'
          exact (SimpleGraph.Adj.reachable (Or.inl hup)).trans
            ((hC_reachG q hqC).trans (SimpleGraph.Adj.reachable (Or.inl hqq')))
        · push Not at hqex
          exact absurd huv (makeEdge_telomere_left hG hn hup.symm hqex v)
      · by_cases huq : G.Adj u q
        · by_cases hpex : ∃ p', G.Adj p p'
          · obtain ⟨p', hpp'⟩ := hpex
            have h1 : H.Adj u p' := (makeEdge_adj_partners hG hpq hpp' huq.symm).symm
            have hvp' : v = p' := hH u v p' huv h1
            subst hvp'
            exact (SimpleGraph.Adj.reachable (Or.inl huq)).trans
              ((hC_reachG q hqC).symm.trans (SimpleGraph.Adj.reachable (Or.inl hpp')))
          · push Not at hpex
            exact absurd huv (makeEdge_telomere_right hG hn hpex huq.symm v)
        · exact SimpleGraph.Adj.reachable (Or.inl ((makeEdge_adj_out
            (by rintro rfl; exact hu hpC) (by rintro rfl; exact hu hqC) hup huq).1 huv))
    · exact SimpleGraph.Adj.reachable (Or.inr huv)
  have hHR_to_GR : ∀ u v, u ∉ C → (H ⊔ B).Reachable u v → (G ⊔ B).Reachable u v := by
    intro u v hu ⟨w⟩
    have hnot : ∀ z ∈ w.support, z ∉ (C : Set _) := by
      intro z hz hzC
      have hru : (H ⊔ B).Reachable u z := (w.takeUntil z hz).reachable
      exact hu ((hKC_mem u).1 (((hKC_mem z).2 hzC).trans hru.symm))
    clear hu
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab w ih =>
      have ha : a ∉ (C : Set _) := hnot a (by simp)
      have hb : b ∉ (C : Set _) := hnot b (by simp)
      exact (hHG_out a ha b hab hb).trans (ih fun z hz => hnot z (by simp [hz]))
  have hreach_entry : ∀ u, u ∉ C → (G ⊔ B).Reachable p u →
      ∃ x, x ∉ C ∧ (G.Adj p x ∨ G.Adj q x) ∧ (H ⊔ B).Reachable u x := by
    intro u hu hpu
    obtain ⟨w⟩ := hpu.symm
    obtain ⟨x, y, hx, hy, hxy, w', hw'⟩ := walk_first_entry w hu hpC
    have hGxy : G.Adj x y := by
      rcases hxy with hGxy | hBxy
      · exact hGxy
      · exact absurd (hC_B y hy x hBxy.symm) hx
    have hypq : y = p ∨ y = q := by
      by_contra h
      push Not at h
      obtain ⟨z, hzC, hyz⟩ := hC_G y hy h.1 h.2
      exact hx (hG y x z hGxy.symm hyz ▸ hzC)
    exact ⟨x, hx, hypq.elim (fun h => Or.inl (h ▸ hGxy.symm)) (fun h => Or.inr (h ▸ hGxy.symm)),
      reach_outside_set hGH_out w' hw'⟩
  have hrem_conn : ∀ u v, u ∉ C → v ∉ C → (G ⊔ B).Reachable p u → (G ⊔ B).Reachable p v →
      (H ⊔ B).Reachable u v := by
    intro u v hu hv hpu hpv
    obtain ⟨x, _, hx, hux⟩ := hreach_entry u hu hpu
    obtain ⟨y, _, hy, hvy⟩ := hreach_entry v hv hpv
    refine hux.trans (SimpleGraph.Reachable.trans ?_ hvy.symm)
    rcases hx with hpx | hqx <;> rcases hy with hpy | hqy
    · rw [hG p x y hpx hpy]
    · exact SimpleGraph.Adj.reachable (Or.inl (makeEdge_adj_partners hG hpq hpx hqy))
    · exact SimpleGraph.Adj.reachable (Or.inl (makeEdge_adj_partners hG hpq hpy hqx).symm)
    · rw [hG q x y hqx hqy]
  have hout_eq : ∀ u v, ¬ (G ⊔ B).Reachable p u →
      ((G ⊔ B).Reachable u v ↔ (H ⊔ B).Reachable u v) := by
    intro u v hu
    have huC : u ∉ C := fun h => hu (hC_reachG u h)
    constructor
    · rintro ⟨w⟩
      refine reach_outside_set hGH_out w fun z hz hzC => hu ?_
      exact (hC_reachG z hzC).trans (w.takeUntil z hz).reachable.symm
    · exact hHR_to_GR u v huC
  have hout_adj : ∀ u, ¬ (G ⊔ B).Reachable p u → ∀ w, G.Adj u w ↔ H.Adj u w := by
    intro u hu w
    have huC : u ∉ C := fun h => hu (hC_reachG u h)
    have hup : ¬ G.Adj u p := fun h => hu (SimpleGraph.Adj.reachable (Or.inl h.symm))
    have huq : ¬ G.Adj u q := fun h =>
      hu ((hC_reachG q hqC).trans (SimpleGraph.Adj.reachable (Or.inl h.symm)))
    exact (makeEdge_adj_out (by rintro rfl; exact huC hpC)
      (by rintro rfl; exact huC hqC) hup huq).symm
  let : Fintype (G ⊔ B).ConnectedComponent := Fintype.ofFinite _
  let : Fintype (H ⊔ B).ConnectedComponent := Fintype.ofFinite _
  rw [dcjPot_eq_sum_compWt G B, dcjPot_eq_sum_compWt H B]
  set K₀ := (G ⊔ B).connectedComponentMk p
  set KC := (H ⊔ B).connectedComponentMk p
  by_cases hrem : ∃ u, (G ⊔ B).Reachable p u ∧ u ∉ C
  · -- Case 1: `K₀ \ C` is nonempty, so `K₀` splits into `KC` (weight 2) and `Krem` (weight `K₀`).
    obtain ⟨u₀, hu₀G, hu₀C⟩ := hrem
    set Krem := (H ⊔ B).connectedComponentMk u₀
    let toF : Option (G ⊔ B).ConnectedComponent → (H ⊔ B).ConnectedComponent
      | none => KC
      | some K => Quot.lift (fun v => if (G ⊔ B).Reachable p v then Krem else
          (H ⊔ B).connectedComponentMk v) (by
          intro a b hab
          have hiff : (G ⊔ B).Reachable p a ↔ (G ⊔ B).Reachable p b :=
            ⟨fun h => h.trans hab, fun h => h.trans hab.symm⟩
          by_cases ha : (G ⊔ B).Reachable p a
          · simp [ha, hiff.1 ha]
          · have hb : ¬ (G ⊔ B).Reachable p b := fun h => ha (hiff.2 h)
            simp only [ha, hb, ↓reduceIte]
            exact SimpleGraph.ConnectedComponent.eq.2 ((hout_eq a b ha).1 hab)) K
    let invF : (H ⊔ B).ConnectedComponent → Option (G ⊔ B).ConnectedComponent :=
      Quot.lift (fun v => if v ∈ C then none else some ((G ⊔ B).connectedComponentMk v)) (by
        intro a b hab
        have hCiff : a ∈ C ↔ b ∈ C :=
          ⟨fun ha => mem_of_closed_walk hC_HB hab.some ha,
            fun hb => mem_of_closed_walk hC_HB hab.symm.some hb⟩
        by_cases ha : a ∈ C
        · simp [ha, hCiff.1 ha]
        · have hb : b ∉ C := fun h => ha (hCiff.2 h)
          simp only [ha, hb, ↓reduceIte, Option.some.injEq]
          exact SimpleGraph.ConnectedComponent.eq.2 (hHR_to_GR a b ha hab))
    have hleft : Function.LeftInverse invF toF := by
      rintro (_ | K)
      · change (if p ∈ C then none else some ((G ⊔ B).connectedComponentMk p)) = none
        simp [hpC]
      · induction K using SimpleGraph.ConnectedComponent.ind with
        | _ v =>
          change invF (if (G ⊔ B).Reachable p v then Krem else (H ⊔ B).connectedComponentMk v) =
            some ((G ⊔ B).connectedComponentMk v)
          by_cases hv : (G ⊔ B).Reachable p v
          · simp only [hv, ↓reduceIte]
            change (if u₀ ∈ C then none else some ((G ⊔ B).connectedComponentMk u₀)) = _
            simp only [hu₀C, ↓reduceIte, Option.some.injEq]
            exact SimpleGraph.ConnectedComponent.eq.2 (hu₀G.symm.trans hv)
          · have hvC : v ∉ C := fun h => hv (hC_reachG v h)
            simp only [hv, ↓reduceIte]
            change (if v ∈ C then none else some ((G ⊔ B).connectedComponentMk v)) = _
            simp [hvC]
    have hright : Function.RightInverse invF toF := by
      intro K
      induction K using SimpleGraph.ConnectedComponent.ind with
      | _ v =>
        change toF (if v ∈ C then none else some ((G ⊔ B).connectedComponentMk v)) =
          (H ⊔ B).connectedComponentMk v
        by_cases hvC : v ∈ C
        · simp only [hvC, ↓reduceIte, toF, KC]
          exact SimpleGraph.ConnectedComponent.eq.2 (hC_reachH v hvC)
        · simp only [hvC, ↓reduceIte, toF]
          change (if (G ⊔ B).Reachable p v then Krem else (H ⊔ B).connectedComponentMk v) = _
          split_ifs with hvG
          · exact SimpleGraph.ConnectedComponent.eq.2 (hrem_conn u₀ v hu₀C hvC hu₀G hvG)
          · rfl
    let e : Option (G ⊔ B).ConnectedComponent ≃ (H ⊔ B).ConnectedComponent :=
      ⟨toF, invF, hleft, hright⟩
    rw [← Equiv.sum_comp e, Fintype.sum_option]
    have hKC_wt : compWt H B (e none) = 2 := by
      change compWt H B KC = 2
      simp [compWt, hKC_cyc]
    rw [hKC_wt, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun K _ => ?_
    induction K using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      change compWt G B ((G ⊔ B).connectedComponentMk v) =
        compWt H B (if (G ⊔ B).Reachable p v then Krem else (H ⊔ B).connectedComponentMk v)
      by_cases hv : (G ⊔ B).Reachable p v
      · simp only [hv, ↓reduceIte]
        have hKv : (G ⊔ B).connectedComponentMk v = K₀ :=
          SimpleGraph.ConnectedComponent.eq.2 hv.symm
        rw [hKv]
        have hKrem_mem : ∀ w, (H ⊔ B).connectedComponentMk w = Krem ↔
            (G ⊔ B).connectedComponentMk w = K₀ ∧ w ∉ C := by
          intro w
          rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
          constructor
          · intro h
            have hwC : w ∉ C := fun hwC =>
              hu₀C ((hKC_mem u₀).1 (((hKC_mem w).2 hwC).trans h))
            exact ⟨(hHR_to_GR w u₀ hwC h).trans hu₀G.symm, hwC⟩
          · rintro ⟨hwG, hwC⟩
            exact hrem_conn w u₀ hwC hu₀C hwG.symm hu₀G
        have hcard : Nat.card {w // (G ⊔ B).connectedComponentMk w = K₀} =
            Nat.card {w // (H ⊔ B).connectedComponentMk w = Krem} + C.card := by
          have hsub : C ⊆ Finset.univ.filter (fun w => (G ⊔ B).connectedComponentMk w = K₀) := by
            intro w hwC
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact SimpleGraph.ConnectedComponent.eq.2 (hC_reachG w hwC).symm
          have hfilt : Finset.univ.filter (fun w => (H ⊔ B).connectedComponentMk w = Krem) =
              Finset.univ.filter (fun w => (G ⊔ B).connectedComponentMk w = K₀) \ C := by
            ext w; simp [hKrem_mem]
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
            Fintype.card_subtype, hfilt, Finset.card_sdiff_add_card_eq_card hsub]
        have hodd_iff : Odd (Nat.card {w // (G ⊔ B).connectedComponentMk w = K₀}) ↔
            Odd (Nat.card {w // (H ⊔ B).connectedComponentMk w = Krem}) := by
          rw [hcard]
          obtain ⟨t, ht⟩ := hCeven
          constructor <;> rintro ⟨k, hk⟩
          · exact ⟨k - t, by omega⟩
          · exact ⟨k + t, by omega⟩
        have hcyc_iff : IsCycleComponent G B K₀ ↔ IsCycleComponent H B Krem := by
          unfold IsCycleComponent
          constructor
          · intro hc w hw
            obtain ⟨hwG, hwC⟩ := (hKrem_mem w).1 hw
            refine ⟨?_, (hc w hwG).2⟩
            by_cases hwp : G.Adj w p
            · obtain ⟨q', hqq'⟩ := (hc q (SimpleGraph.ConnectedComponent.eq.2
                (hC_reachG q hqC).symm)).1
              exact ⟨q', makeEdge_adj_partners hG hpq hwp.symm hqq'⟩
            · by_cases hwq : G.Adj w q
              · obtain ⟨p', hpp'⟩ := (hc p rfl).1
                exact ⟨p', (makeEdge_adj_partners hG hpq hpp' hwq.symm).symm⟩
              · obtain ⟨z, hwz⟩ := (hc w hwG).1
                exact ⟨z, (makeEdge_adj_out (by rintro rfl; exact hwC hpC)
                  (by rintro rfl; exact hwC hqC) hwp hwq).2 hwz⟩
          · intro hc w hwG
            by_cases hwC : w ∈ C
            · refine ⟨?_, hC_Bex w hwC⟩
              by_cases hwp : w = p
              · subst hwp
                by_contra hno; push Not at hno
                obtain ⟨x, hxC, hx, _⟩ := hreach_entry u₀ hu₀C hu₀G
                rcases hx with hpx | hqx
                · exact hno x hpx
                · have hxm : (H ⊔ B).connectedComponentMk x = Krem :=
                    (hKrem_mem x).2 ⟨SimpleGraph.ConnectedComponent.eq.2
                      ((hC_reachG q hqC).trans (SimpleGraph.Adj.reachable (Or.inl hqx))).symm, hxC⟩
                  obtain ⟨z, hxz⟩ := (hc x hxm).1
                  exact makeEdge_telomere_right hG hn hno hqx z hxz
              · by_cases hwq : w = q
                · subst hwq
                  by_contra hno; push Not at hno
                  obtain ⟨x, hxC, hx, _⟩ := hreach_entry u₀ hu₀C hu₀G
                  rcases hx with hpx | hqx
                  · have hxm : (H ⊔ B).connectedComponentMk x = Krem :=
                      (hKrem_mem x).2 ⟨SimpleGraph.ConnectedComponent.eq.2
                        (SimpleGraph.Adj.reachable (Or.inl hpx)).symm, hxC⟩
                    obtain ⟨z, hxz⟩ := (hc x hxm).1
                    exact makeEdge_telomere_left hG hn hpx hno z hxz
                  · exact hno x hqx
                · obtain ⟨z, _, hwz⟩ := hC_G w hwC hwp hwq
                  exact ⟨z, hwz⟩
            · have hwm : (H ⊔ B).connectedComponentMk w = Krem := (hKrem_mem w).2 ⟨hwG, hwC⟩
              refine ⟨?_, (hc w hwm).2⟩
              by_cases hwp : G.Adj w p
              · exact ⟨p, hwp⟩
              · by_cases hwq : G.Adj w q
                · exact ⟨q, hwq⟩
                · obtain ⟨z, hwz⟩ := (hc w hwm).1
                  exact ⟨z, (makeEdge_adj_out (by rintro rfl; exact hwC hpC)
                    (by rintro rfl; exact hwC hqC) hwp hwq).1 hwz⟩
        have hoddP : IsOddPathComponent G B K₀ ↔ IsOddPathComponent H B Krem := by
          unfold IsOddPathComponent; rw [hcyc_iff, hodd_iff]
        unfold compWt; simp [hcyc_iff, hoddP]
      · simp only [hv, ↓reduceIte]
        refine compWt_eq_of_same_verts (fun w => ?_) (fun w hw => ?_)
        · rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
          exact ⟨fun h => (hout_eq v w hv).1 h.symm |>.symm,
            fun h => (hout_eq v w hv).2 h.symm |>.symm⟩
        · have hw' : ¬ (G ⊔ B).Reachable p w := fun hp =>
            hv (hp.trans (SimpleGraph.ConnectedComponent.eq.1 hw))
          exact ⟨fun ⟨z, hz⟩ => ⟨z, (hout_adj w hw' z).1 hz⟩,
            fun ⟨z, hz⟩ => ⟨z, (hout_adj w hw' z).2 hz⟩⟩
  · -- Case 0: `K₀ = C` (every vertex reachable from `p` in `G ⊔ B` lies in `C`).
    push Not at hrem
    have hp_telo : ∀ w, ¬ G.Adj p w := fun w hpw =>
      hGp_out w (hrem w (SimpleGraph.Adj.reachable (Or.inl hpw))) hpw
    have hR_eq : ∀ u v, (G ⊔ B).Reachable u v ↔ (H ⊔ B).Reachable u v := by
      intro u v
      by_cases hu : (G ⊔ B).Reachable p u
      · have huC : u ∈ C := hrem u hu
        exact ⟨fun h => ((hKC_mem u).2 huC).symm.trans ((hKC_mem v).2 (hrem v (hu.trans h))),
          fun h => hu.symm.trans (hC_reachG v ((hKC_mem v).1 (((hKC_mem u).2 huC).trans h)))⟩
      · exact hout_eq u v hu
    let e : (G ⊔ B).ConnectedComponent ≃ (makeEdge G p q ⊔ B).ConnectedComponent :=
      Quot.congrRight hR_eq
    rw [← Equiv.sum_comp e]
    have hrest : ∑ K ∈ Finset.univ.erase K₀, compWt G B K =
        ∑ K ∈ Finset.univ.erase K₀, compWt H B (e K) := by
      refine Finset.sum_congr rfl fun K hK => ?_
      have hne : K ≠ K₀ := (Finset.mem_erase.1 hK).1
      induction K using SimpleGraph.ConnectedComponent.ind with
      | _ v =>
        have hv : ¬ (G ⊔ B).Reachable p v := fun h =>
          hne (SimpleGraph.ConnectedComponent.eq.2 h.symm)
        refine compWt_eq_of_same_verts (fun w => ?_) (fun w hw => ?_)
        · change (G ⊔ B).connectedComponentMk w = (G ⊔ B).connectedComponentMk v ↔
            (H ⊔ B).connectedComponentMk w = (H ⊔ B).connectedComponentMk v
          rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
          exact hR_eq w v
        · have hw' : ¬ (G ⊔ B).Reachable p w := fun hp =>
            hv (hp.trans (SimpleGraph.ConnectedComponent.eq.1 hw))
          exact ⟨fun ⟨z, hz⟩ => ⟨z, (hout_adj w hw' z).1 hz⟩,
            fun ⟨z, hz⟩ => ⟨z, (hout_adj w hw' z).2 hz⟩⟩
    have hK₀_wt : compWt G B K₀ = 0 := by
      have hnc : ¬ IsCycleComponent G B K₀ := fun hc => by
        obtain ⟨w, hw⟩ := (hc p rfl).1
        exact hp_telo w hw
      have hcard : Nat.card {v // (G ⊔ B).connectedComponentMk v = K₀} = C.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, K₀,
          SimpleGraph.ConnectedComponent.eq]
        exact ⟨fun h => hrem v h.symm, fun h => (hC_reachG v h).symm⟩
      have hno : ¬ IsOddPathComponent G B K₀ := fun ho =>
        (Nat.not_odd_iff_even.2 hCeven) (hcard ▸ ho.2)
      simp [compWt, hnc, hno]
    have heK₀_wt : compWt H B (e K₀) = 2 := by
      change compWt H B KC = 2
      simp [compWt, hKC_cyc]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ K₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ K₀), hK₀_wt, heK₀_wt, hrest]
    omega

-- ### Block-level canonicalization

private def ext0 {m : ℕ} (i : Fin m) : Fin (2 * (2 * m)) := ⟨4 * i.val, by omega⟩
private def ext1 {m : ℕ} (i : Fin m) : Fin (2 * (2 * m)) := ⟨4 * i.val + 1, by omega⟩
private def ext2 {m : ℕ} (i : Fin m) : Fin (2 * (2 * m)) := ⟨4 * i.val + 2, by omega⟩
private def ext3 {m : ℕ} (i : Fin m) : Fin (2 * (2 * m)) := ⟨4 * i.val + 3, by omega⟩

private def blockSet {m : ℕ} (i : Fin m) : Finset (Fin (2 * (2 * m))) :=
  {ext0 i, ext1 i, ext2 i, ext3 i}

private theorem block_ne {m : ℕ} (i : Fin m) :
    ext0 i ≠ ext1 i ∧ ext0 i ≠ ext2 i ∧ ext0 i ≠ ext3 i ∧
    ext1 i ≠ ext2 i ∧ ext1 i ≠ ext3 i ∧ ext2 i ≠ ext3 i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [ext0, ext1, ext2, ext3, Fin.ext_iff]

private theorem blockSet_card {m : ℕ} (i : Fin m) : (blockSet i).card = 4 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := block_ne i
  simp [blockSet, h01, h02, h03, h12, h13, h23]

private theorem pi1_block_adj {m : ℕ} (i : Fin m) :
    (pi1Graph m).Adj (ext0 i) (ext1 i) ∧ (pi1Graph m).Adj (ext2 i) (ext3 i) := by
  refine ⟨⟨by simp [ext0, ext1]; omega, (block_ne i).1⟩,
    ⟨by simp [ext2, ext3]; omega, (block_ne i).2.2.2.2.2⟩⟩

private theorem pi2_block_adj {m : ℕ} (i : Fin m) :
    (pi2Graph m).Adj (ext0 i) (ext3 i) ∧ (pi2Graph m).Adj (ext2 i) (ext1 i) := by
  refine ⟨⟨by simp only [ext0, ext3]; omega, by simp only [ext0, ext3]; omega⟩,
    ⟨by simp only [ext2, ext1]; omega, by simp only [ext2, ext1]; omega⟩⟩

private theorem pi1_mem_block {m : ℕ} (i : Fin m) {v w : Fin (2 * (2 * m))}
    (hv : v ∈ blockSet i) (hvw : (pi1Graph m).Adj v w) : w ∈ blockSet i := by
  have h1 := hvw.1
  simp only [blockSet, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl <;>
    simp only [ext0, ext1, ext2, ext3, Fin.ext_iff] at h1 ⊢ <;> omega

private theorem pi2_mem_block {m : ℕ} (i : Fin m) {v w : Fin (2 * (2 * m))}
    (hv : v ∈ blockSet i) (hvw : (pi2Graph m).Adj v w) : w ∈ blockSet i := by
  have h1 := hvw.1; have h2 := hvw.2
  simp only [blockSet, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl <;>
    simp only [ext0, ext1, ext2, ext3, Fin.ext_iff] at h1 h2 ⊢ <;> omega

private def IsCanonAt {m : ℕ} (M : SimpleGraph (Fin (2 * (2 * m)))) (i : Fin m) : Prop :=
  (M.Adj (ext0 i) (ext1 i) ∧ M.Adj (ext2 i) (ext3 i)) ∨
    (M.Adj (ext0 i) (ext3 i) ∧ M.Adj (ext2 i) (ext1 i))

-- Applying `makeEdge M p q` inside block `i` preserves all already-canonical blocks `j ≠ i`.
private theorem makeEdge_preserves_canon {m : ℕ} {M : SimpleGraph (Fin (2 * (2 * m)))}
    (hM : IsGenome M) {i j : Fin m} (hij : j ≠ i) {p q : Fin (2 * (2 * m))}
    (hp : p ∈ blockSet i) (hq : q ∈ blockSet i) (hjc : IsCanonAt M j) :
    IsCanonAt (makeEdge M p q) j := by
  have hdisj : ∀ u ∈ blockSet j, u ≠ p ∧ u ≠ q ∧ ¬ M.Adj u p ∧ ¬ M.Adj u q := by
    intro u hu
    have hdiv : u.val / 4 = j.val := by
      simp only [blockSet, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> simp only [ext0, ext1, ext2, ext3] <;> omega
    have hdivp : p.val / 4 = i.val := by
      simp only [blockSet, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp only [ext0, ext1, ext2, ext3] <;> omega
    have hdivq : q.val / 4 = i.val := by
      simp only [blockSet, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp only [ext0, ext1, ext2, ext3] <;> omega
    have hup : u ≠ p := fun h => hij (Fin.ext (by omega))
    have huq : u ≠ q := fun h => hij (Fin.ext (by omega))
    have hu_in : ∃ w ∈ blockSet j, M.Adj u w := by
      simp only [blockSet, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hjc with ⟨h01, h23⟩ | ⟨h03, h21⟩ <;> rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨ext1 j, by simp [blockSet], h01⟩
      · exact ⟨ext0 j, by simp [blockSet], h01.symm⟩
      · exact ⟨ext3 j, by simp [blockSet], h23⟩
      · exact ⟨ext2 j, by simp [blockSet], h23.symm⟩
      · exact ⟨ext3 j, by simp [blockSet], h03⟩
      · exact ⟨ext2 j, by simp [blockSet], h21.symm⟩
      · exact ⟨ext1 j, by simp [blockSet], h21⟩
      · exact ⟨ext0 j, by simp [blockSet], h03.symm⟩
    obtain ⟨w, hw, huw⟩ := hu_in
    have hdivw : w.val / 4 = j.val := by
      simp only [blockSet, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp only [ext0, ext1, ext2, ext3] <;> omega
    refine ⟨hup, huq, fun h => hij (Fin.ext ?_), fun h => hij (Fin.ext ?_)⟩
    · have : w = p := hM u w p huw h; omega
    · have : w = q := hM u w q huw h; omega
  have keep : ∀ u v, u ∈ blockSet j → M.Adj u v → (makeEdge M p q).Adj u v := by
    intro u v hu huv
    obtain ⟨h1, h2, h3, h4⟩ := hdisj u hu
    exact (makeEdge_adj_out h1 h2 h3 h4).2 huv
  rcases hjc with ⟨h01, h23⟩ | ⟨h03, h21⟩
  · exact Or.inl ⟨keep _ _ (by simp [blockSet]) h01, keep _ _ (by simp [blockSet]) h23⟩
  · exact Or.inr ⟨keep _ _ (by simp [blockSet]) h03, keep _ _ (by simp [blockSet]) h21⟩

-- Creating a missing edge of a genome `B` raises `dcjPot _ B` by `2`.
private theorem dcjPot_makeEdge_of_adj {N : ℕ} {G B : SimpleGraph (Fin (2 * N))}
    (hG : IsGenome G) (hB : IsGenome B) {p q : Fin (2 * N)}
    (hBpq : B.Adj p q) (hn : ¬ G.Adj p q) :
    dcjPot G B + 2 = dcjPot (makeEdge G p q) B := by
  have hpq : p ≠ q := hBpq.ne
  refine dcjPot_split_cycle hG hpq hn {p, q} (by simp [Finset.card_pair hpq])
    (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (Or.inr hBpq)
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (Or.inr hBpq)
  · intro v hv w hvw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with hv | hv <;> subst hv
    · exact Or.inr (hB _ w q hvw hBpq)
    · exact Or.inl (hB _ w p hvw hBpq.symm)
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨q, hBpq⟩
    · exact ⟨p, hBpq.symm⟩
  · intro v hv h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> contradiction
  · intro w hw h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact h.ne rfl
    · exact hn h
  · intro w hw h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hn h.symm
    · exact h.ne rfl

-- Completing the second edge of a 4-block already containing one edge of `Π₁` (or `Π₂`) raises
-- `dcjPot _ B` by `2`.
private theorem dcjPot_complete_pair {m : ℕ} {M B : SimpleGraph (Fin (2 * (2 * m)))}
    (hM : IsGenome M) (i : Fin m) {a0 b0 a1 b1 : Fin (2 * (2 * m))}
    (hset : ({a0, b0, a1, b1} : Finset _) = blockSet i)
    (hne : a0 ≠ b0 ∧ a0 ≠ a1 ∧ a0 ≠ b1 ∧ b0 ≠ a1 ∧ b0 ≠ b1 ∧ a1 ≠ b1)
    (hMa : M.Adj a0 b0) (hn : ¬ M.Adj a1 b1)
    (hB1 : B.Adj a0 b1) (hB2 : B.Adj b0 a1)
    (hBclosed : ∀ v ∈ blockSet i, ∀ w, B.Adj v w → w ∈ blockSet i) :
    dcjPot M B + 2 = dcjPot (makeEdge M a1 b1) B := by
  have hcard : ({a0, b0, a1, b1} : Finset _).card = 4 := by
    rw [hset]; exact blockSet_card i
  refine dcjPot_split_cycle hM hne.2.2.2.2.2 hn {a0, b0, a1, b1}
    (by rw [hcard]; exact ⟨2, rfl⟩) (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have hr1 : (M ⊔ B).Reachable a1 b0 := SimpleGraph.Adj.reachable (Or.inr hB2.symm)
    have hr2 : (M ⊔ B).Reachable b0 a0 := SimpleGraph.Adj.reachable (Or.inl hMa.symm)
    have hr3 : (M ⊔ B).Reachable a0 b1 := SimpleGraph.Adj.reachable (Or.inr hB1)
    rcases hv with rfl | rfl | rfl | rfl
    · exact hr1.trans hr2
    · exact hr1
    · exact SimpleGraph.Reachable.refl _
    · exact (hr1.trans hr2).trans hr3
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have hHa0 : (makeEdge M a1 b1).Adj a0 b0 := by
      refine (makeEdge_adj_out hne.2.1 hne.2.2.1 ?_ ?_).2 hMa
      · intro h; exact hne.2.2.2.1 (hM a0 b0 a1 hMa h)
      · intro h; exact hne.2.2.2.2.1 (hM a0 b0 b1 hMa h)
    have hr1 : (makeEdge M a1 b1 ⊔ B).Reachable a1 b0 :=
      SimpleGraph.Adj.reachable (Or.inr hB2.symm)
    have hr2 : (makeEdge M a1 b1 ⊔ B).Reachable b0 a0 :=
      SimpleGraph.Adj.reachable (Or.inl hHa0.symm)
    have hr3 : (makeEdge M a1 b1 ⊔ B).Reachable a0 b1 :=
      SimpleGraph.Adj.reachable (Or.inr hB1)
    rcases hv with rfl | rfl | rfl | rfl
    · exact hr1.trans hr2
    · exact hr1
    · exact SimpleGraph.Reachable.refl _
    · exact (hr1.trans hr2).trans hr3
  · intro v hv w hvw
    rw [hset] at hv ⊢
    exact hBclosed v hv w hvw
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨b1, hB1⟩
    · exact ⟨a1, hB2⟩
    · exact ⟨b0, hB2.symm⟩
    · exact ⟨a0, hB1.symm⟩
  · intro v hv h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨b0, by simp, hMa⟩
    · exact ⟨a0, by simp, hMa.symm⟩
    · exact absurd rfl h1
    · exact absurd rfl h2
  · intro w hw h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw <;> subst hw
    · exact hne.2.2.2.1 (hM _ b0 a1 hMa h.symm)
    · exact hne.2.1 (hM _ a0 a1 hMa.symm h.symm)
    · exact h.ne rfl
    · exact hn h
  · intro w hw h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw <;> subst hw
    · exact hne.2.2.2.2.1 (hM _ b0 b1 hMa h.symm)
    · exact hne.2.2.1 (hM _ a0 b1 hMa.symm h.symm)
    · exact hn h.symm
    · exact h.ne rfl

-- Subcase 2a: when block `i` has `(ext0 i, ext2 i)` and `(ext1 i, ext3 i)` in `M`, swapping them
-- to `(ext0 i, ext1 i)` and `(ext2 i, ext3 i)` raises `dcjPot _ Π₁` by `2`, leaves `dcjPot _ Π₂`
-- unchanged, and is a single DCJ.
private theorem fix_same_side_block {m : ℕ} {M P₃ : SimpleGraph (Fin (2 * (2 * m)))}
    (hM : IsGenome M) (hP₃ : IsGenome P₃) (i : Fin m)
    (h02 : M.Adj (ext0 i) (ext2 i)) (h13 : M.Adj (ext1 i) (ext3 i)) :
    ∃ M', IsGenome M' ∧ IsCanonAt M' i ∧ (∀ j, IsCanonAt M j → IsCanonAt M' j) ∧
      dcjPot M (pi1Graph m) + dcjPot M (pi2Graph m) + dcjPot M P₃ ≤
      dcjPot M' (pi1Graph m) + dcjPot M' (pi2Graph m) + dcjPot M' P₃ := by
  classical
  obtain ⟨h01, h02ne, h03, h12, h13ne, h23⟩ := block_ne i
  have hne01 : ¬ M.Adj (ext0 i) (ext1 i) := fun h => h12 (hM _ _ _ h h02)
  set M' := makeEdge M (ext0 i) (ext1 i)
  have hdcj : IsDCJ M M' := isDCJ_makeEdge h01 hne01
  have hM' : IsGenome M' := isGenome_of_isDCJ hM hdcj
  have hM'01 : M'.Adj (ext0 i) (ext1 i) := (makeEdge_adj_p hM h01 hne01).2 rfl
  have hM'23 : M'.Adj (ext2 i) (ext3 i) := makeEdge_adj_partners hM h01 h02 h13
  have hcanon : IsCanonAt M' i := Or.inl ⟨hM'01, hM'23⟩
  have hpres : ∀ j, IsCanonAt M j → IsCanonAt M' j := by
    intro j hj
    by_cases hji : j = i
    · exact hji ▸ hcanon
    · exact makeEdge_preserves_canon hM hji (by simp [blockSet]) (by simp [blockSet]) hj
  have hpot1 : dcjPot M (pi1Graph m) + 2 = dcjPot M' (pi1Graph m) :=
    dcjPot_makeEdge_of_adj hM (isPerfectGenome_pi1Graph m).1 (pi1_block_adj i).1 hne01
  have hpot3 : dcjPot M P₃ ≤ dcjPot M' P₃ + 2 := dcjPot_dcj_le hM hP₃ hdcj
  have hagree : ∀ u ∉ blockSet i, ∀ w, M.Adj u w ↔ M'.Adj u w := by
    intro u hu w
    have hu0 : u ≠ ext0 i := fun h => hu (by simp [blockSet, h])
    have hu1 : u ≠ ext1 i := fun h => hu (by simp [blockSet, h])
    have hG0 : ¬ M.Adj u (ext0 i) := fun h => hu (by
      have := hM _ _ _ h.symm h02; simp [blockSet, this])
    have hG1 : ¬ M.Adj u (ext1 i) := fun h => hu (by
      have := hM _ _ _ h.symm h13; simp [blockSet, this])
    exact (makeEdge_adj_out hu0 hu1 hG0 hG1).symm
  have hclM : ∀ v ∈ blockSet i, ∀ w, (M ⊔ pi2Graph m).Adj v w → w ∈ blockSet i := by
    intro v hv w hvw
    rcases hvw with hvw | hvw
    · simp only [blockSet, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (hM _ _ _ hvw h02)))
      · exact Or.inr (Or.inr (Or.inr (hM _ _ _ hvw h13)))
      · exact Or.inl (hM _ _ _ hvw h02.symm)
      · exact Or.inr (Or.inl (hM _ _ _ hvw h13.symm))
    · exact pi2_mem_block i hv hvw
  have hclM' : ∀ v ∈ blockSet i, ∀ w, (M' ⊔ pi2Graph m).Adj v w → w ∈ blockSet i := by
    intro v hv w hvw
    rcases hvw with hvw | hvw
    · simp only [blockSet, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (hM' _ _ _ hvw hM'01))
      · exact Or.inl (hM' _ _ _ hvw hM'01.symm)
      · exact Or.inr (Or.inr (Or.inr (hM' _ _ _ hvw hM'23)))
      · exact Or.inr (Or.inr (Or.inl (hM' _ _ _ hvw hM'23.symm)))
    · exact pi2_mem_block i hv hvw
  have hconnM : ∀ u ∈ blockSet i, ∀ v ∈ blockSet i, (M ⊔ pi2Graph m).Reachable u v := by
    have r02 : (M ⊔ pi2Graph m).Reachable (ext0 i) (ext2 i) :=
      SimpleGraph.Adj.reachable (Or.inl h02)
    have r21 : (M ⊔ pi2Graph m).Reachable (ext2 i) (ext1 i) :=
      SimpleGraph.Adj.reachable (Or.inr (pi2_block_adj i).2)
    have r03 : (M ⊔ pi2Graph m).Reachable (ext0 i) (ext3 i) :=
      SimpleGraph.Adj.reachable (Or.inr (pi2_block_adj i).1)
    have r0 : ∀ v ∈ blockSet i, (M ⊔ pi2Graph m).Reachable (ext0 i) v := by
      intro v hv
      simp only [blockSet, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact r02.trans r21
      · exact r02
      · exact r03
    exact fun u hu v hv => (r0 u hu).symm.trans (r0 v hv)
  have hconnM' : ∀ u ∈ blockSet i, ∀ v ∈ blockSet i, (M' ⊔ pi2Graph m).Reachable u v := by
    have r01 : (M' ⊔ pi2Graph m).Reachable (ext0 i) (ext1 i) :=
      SimpleGraph.Adj.reachable (Or.inl hM'01)
    have r12 : (M' ⊔ pi2Graph m).Reachable (ext1 i) (ext2 i) :=
      SimpleGraph.Adj.reachable (Or.inr (pi2_block_adj i).2.symm)
    have r03 : (M' ⊔ pi2Graph m).Reachable (ext0 i) (ext3 i) :=
      SimpleGraph.Adj.reachable (Or.inr (pi2_block_adj i).1)
    have r0 : ∀ v ∈ blockSet i, (M' ⊔ pi2Graph m).Reachable (ext0 i) v := by
      intro v hv
      simp only [blockSet, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact r01
      · exact r01.trans r12
      · exact r03
    exact fun u hu v hv => (r0 u hu).symm.trans (r0 v hv)
  have hR_eq : ∀ u v, (M ⊔ pi2Graph m).Reachable u v ↔ (M' ⊔ pi2Graph m).Reachable u v := by
    intro u v
    by_cases hu : u ∈ blockSet i
    · exact ⟨fun ⟨w⟩ => hconnM' u hu v (mem_of_closed_walk hclM w hu),
        fun ⟨w⟩ => hconnM u hu v (mem_of_closed_walk hclM' w hu)⟩
    · constructor
      · rintro ⟨w⟩
        refine reach_outside_set (fun a ha b (hab : (M ⊔ pi2Graph m).Adj a b) _ =>
          hab.elim (fun h => Or.inl ((hagree a ha b).1 h)) Or.inr) w ?_
        intro z hz hzB
        exact hu (mem_of_closed_walk hclM (w.takeUntil z hz).reverse hzB)
      · rintro ⟨w⟩
        refine reach_outside_set (fun a ha b (hab : (M' ⊔ pi2Graph m).Adj a b) _ =>
          hab.elim (fun h => Or.inl ((hagree a ha b).2 h)) Or.inr) w ?_
        intro z hz hzB
        exact hu (mem_of_closed_walk hclM' (w.takeUntil z hz).reverse hzB)
  have hdeg : ∀ u, (∃ w, M.Adj u w) ↔ (∃ w, M'.Adj u w) := by
    intro u
    by_cases hu : u ∈ blockSet i
    · simp only [blockSet, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨fun _ => ⟨_, hM'01⟩, fun _ => ⟨_, h02⟩⟩
      · exact ⟨fun _ => ⟨_, hM'01.symm⟩, fun _ => ⟨_, h13⟩⟩
      · exact ⟨fun _ => ⟨_, hM'23⟩, fun _ => ⟨_, h02.symm⟩⟩
      · exact ⟨fun _ => ⟨_, hM'23.symm⟩, fun _ => ⟨_, h13.symm⟩⟩
    · exact ⟨fun ⟨w, hw⟩ => ⟨w, (hagree u hu w).1 hw⟩, fun ⟨w, hw⟩ => ⟨w, (hagree u hu w).2 hw⟩⟩
  have hpot2 : dcjPot M (pi2Graph m) = dcjPot M' (pi2Graph m) := by
    let : Fintype (M ⊔ pi2Graph m).ConnectedComponent := Fintype.ofFinite _
    let : Fintype (M' ⊔ pi2Graph m).ConnectedComponent := Fintype.ofFinite _
    rw [dcjPot_eq_sum_compWt, dcjPot_eq_sum_compWt]
    let e : (M ⊔ pi2Graph m).ConnectedComponent ≃ (M' ⊔ pi2Graph m).ConnectedComponent :=
      Quot.congrRight hR_eq
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun K _ => ?_
    induction K using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      refine compWt_eq_of_same_verts (fun w => ?_) (fun w _ => hdeg w)
      change (M ⊔ pi2Graph m).connectedComponentMk w = (M ⊔ pi2Graph m).connectedComponentMk v ↔
        (M' ⊔ pi2Graph m).connectedComponentMk w = (M' ⊔ pi2Graph m).connectedComponentMk v
      rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
      exact hR_eq w v
  exact ⟨M', hM', hcanon, hpres, by omega⟩

-- Fixing any single non-canonical block `i` without decreasing the sum of the three potentials.
private theorem fix_block {m : ℕ} {M P₃ : SimpleGraph (Fin (2 * (2 * m)))}
    (hM : IsGenome M) (hP₃ : IsGenome P₃) (i : Fin m) (hnc : ¬ IsCanonAt M i) :
    ∃ M', IsGenome M' ∧ IsCanonAt M' i ∧ (∀ j, IsCanonAt M j → IsCanonAt M' j) ∧
      dcjPot M (pi1Graph m) + dcjPot M (pi2Graph m) + dcjPot M P₃ ≤
      dcjPot M' (pi1Graph m) + dcjPot M' (pi2Graph m) + dcjPot M' P₃ := by
  classical
  obtain ⟨h01, h02ne, h03, h12, h13ne, h23⟩ := block_ne i
  have hpi1 := isPerfectGenome_pi1Graph m
  have hpi2 := isPerfectGenome_pi2Graph m
  have step_complete : ∀ (G : SimpleGraph (Fin (2 * (2 * m)))), IsGenome G →
      ∀ (a0 b0 a1 b1 : Fin (2 * (2 * m))),
      ({a0, b0, a1, b1} : Finset _) = blockSet i →
      (a0 ≠ b0 ∧ a0 ≠ a1 ∧ a0 ≠ b1 ∧ b0 ≠ a1 ∧ b0 ≠ b1 ∧ a1 ≠ b1) →
      G.Adj a0 b0 → ¬ G.Adj a1 b1 →
      (((pi1Graph m).Adj a1 b1 ∧ (pi2Graph m).Adj a0 b1 ∧ (pi2Graph m).Adj b0 a1) ∨
       ((pi2Graph m).Adj a1 b1 ∧ (pi1Graph m).Adj a0 b1 ∧ (pi1Graph m).Adj b0 a1)) →
      IsGenome (makeEdge G a1 b1) ∧
      (makeEdge G a1 b1).Adj a0 b0 ∧ (makeEdge G a1 b1).Adj a1 b1 ∧
      (∀ j, j ≠ i → IsCanonAt G j → IsCanonAt (makeEdge G a1 b1) j) ∧
      dcjPot G (pi1Graph m) + dcjPot G (pi2Graph m) + dcjPot G P₃ + 2 ≤
      dcjPot (makeEdge G a1 b1) (pi1Graph m) + dcjPot (makeEdge G a1 b1) (pi2Graph m) +
        dcjPot (makeEdge G a1 b1) P₃ := by
    intro G hG a0 b0 a1 b1 hset hne hGa hn hBcase
    have hdcj := isDCJ_makeEdge hne.2.2.2.2.2 hn
    have hG' := isGenome_of_isDCJ hG hdcj
    have hkeep : (makeEdge G a1 b1).Adj a0 b0 := by
      refine (makeEdge_adj_out hne.2.1 hne.2.2.1 ?_ ?_).2 hGa
      · intro h; exact hne.2.2.2.1 (hG _ _ _ hGa h)
      · intro h; exact hne.2.2.2.2.1 (hG _ _ _ hGa h)
    have hnew : (makeEdge G a1 b1).Adj a1 b1 := (makeEdge_adj_p hG hne.2.2.2.2.2 hn).2 rfl
    have hpres : ∀ j, j ≠ i → IsCanonAt G j → IsCanonAt (makeEdge G a1 b1) j := by
      intro j hj hc
      have ha1 : a1 ∈ blockSet i := by rw [← hset]; simp
      have hb1 : b1 ∈ blockSet i := by rw [← hset]; simp
      exact makeEdge_preserves_canon hG hj ha1 hb1 hc
    have hpot3 : dcjPot G P₃ ≤ dcjPot (makeEdge G a1 b1) P₃ + 2 := dcjPot_dcj_le hG hP₃ hdcj
    rcases hBcase with ⟨hp1, hp2a, hp2b⟩ | ⟨hp2, hp1a, hp1b⟩
    · have h1 := dcjPot_makeEdge_of_adj hG hpi1.1 hp1 hn
      have h2 := dcjPot_complete_pair hG i hset hne hGa hn hp2a hp2b
        (fun v hv w hw => pi2_mem_block i hv hw)
      exact ⟨hG', hkeep, hnew, hpres, by omega⟩
    · have h2 := dcjPot_makeEdge_of_adj hG hpi2.1 hp2 hn
      have h1 := dcjPot_complete_pair hG i hset hne hGa hn hp1a hp1b
        (fun v hv w hw => pi1_mem_block i hv hw)
      exact ⟨hG', hkeep, hnew, hpres, by omega⟩
  by_cases hM01 : M.Adj (ext0 i) (ext1 i)
  · have hn23 : ¬ M.Adj (ext2 i) (ext3 i) := fun h => hnc (Or.inl ⟨hM01, h⟩)
    obtain ⟨hG', h1, h2, hpr, hpot⟩ := step_complete M hM (ext0 i) (ext1 i) (ext2 i) (ext3 i)
      rfl ⟨h01, h02ne, h03, h12, h13ne, h23⟩ hM01 hn23
      (Or.inl ⟨(pi1_block_adj i).2, (pi2_block_adj i).1, (pi2_block_adj i).2.symm⟩)
    exact ⟨_, hG', Or.inl ⟨h1, h2⟩,
      fun j hj => if hji : j = i then by rw [hji]; exact Or.inl ⟨h1, h2⟩ else hpr j hji hj,
      by omega⟩
  by_cases hM23 : M.Adj (ext2 i) (ext3 i)
  · obtain ⟨hG', h1, h2, hpr, hpot⟩ := step_complete M hM (ext2 i) (ext3 i) (ext0 i) (ext1 i)
      (by ext x; simp [blockSet]; tauto)
      ⟨h23, h02ne.symm, h12.symm, h03.symm, h13ne.symm, h01⟩ hM23 hM01
      (Or.inl ⟨(pi1_block_adj i).1, (pi2_block_adj i).2, (pi2_block_adj i).1.symm⟩)
    exact ⟨_, hG', Or.inl ⟨h2, h1⟩,
      fun j hj => if hji : j = i then by rw [hji]; exact Or.inl ⟨h2, h1⟩ else hpr j hji hj,
      by omega⟩
  by_cases hM03 : M.Adj (ext0 i) (ext3 i)
  · have hn21 : ¬ M.Adj (ext2 i) (ext1 i) := fun h => hnc (Or.inr ⟨hM03, h⟩)
    obtain ⟨hG', h1, h2, hpr, hpot⟩ := step_complete M hM (ext0 i) (ext3 i) (ext2 i) (ext1 i)
      (by ext x; simp [blockSet]; tauto)
      ⟨h03, h02ne, h01, h23.symm, h13ne.symm, h12.symm⟩ hM03 hn21
      (Or.inr ⟨(pi2_block_adj i).2, (pi1_block_adj i).1, (pi1_block_adj i).2.symm⟩)
    exact ⟨_, hG', Or.inr ⟨h1, h2⟩,
      fun j hj => if hji : j = i then by rw [hji]; exact Or.inr ⟨h1, h2⟩ else hpr j hji hj,
      by omega⟩
  by_cases hM21 : M.Adj (ext2 i) (ext1 i)
  · obtain ⟨hG', h1, h2, hpr, hpot⟩ := step_complete M hM (ext2 i) (ext1 i) (ext0 i) (ext3 i)
      (by ext x; simp [blockSet]; tauto)
      ⟨h12.symm, h02ne.symm, h23, h01.symm, h13ne, h03⟩ hM21 hM03
      (Or.inr ⟨(pi2_block_adj i).1, (pi1_block_adj i).2, (pi1_block_adj i).1.symm⟩)
    exact ⟨_, hG', Or.inr ⟨h2, h1⟩,
      fun j hj => if hji : j = i then by rw [hji]; exact Or.inr ⟨h2, h1⟩ else hpr j hji hj,
      by omega⟩
  -- None of the 4 canonical edges is in `M`. Check Subcase 2a (`ext0-ext2` and `ext1-ext3`).
  by_cases hsame : M.Adj (ext0 i) (ext2 i) ∧ M.Adj (ext1 i) (ext3 i)
  · exact fix_same_side_block hM hP₃ i hsame.1 hsame.2
  -- Subcase 2b: two steps (`makeEdge` for `0-1`, then `makeEdge` for `2-3`).
  set M₁ := makeEdge M (ext0 i) (ext1 i)
  have hdcj1 : IsDCJ M M₁ := isDCJ_makeEdge h01 hM01
  have hM₁ : IsGenome M₁ := isGenome_of_isDCJ hM hdcj1
  have hM₁01 : M₁.Adj (ext0 i) (ext1 i) := (makeEdge_adj_p hM h01 hM01).2 rfl
  have hM₁n23 : ¬ M₁.Adj (ext2 i) (ext3 i) := by
    intro h
    by_cases h20 : M.Adj (ext2 i) (ext0 i)
    · by_cases h31 : M.Adj (ext3 i) (ext1 i)
      · exact hsame ⟨h20.symm, h31.symm⟩
      · have h30 : ¬ M.Adj (ext3 i) (ext0 i) := fun hx => hM03 hx.symm
        exact hM23 ((makeEdge_adj_out h03.symm h13ne.symm h30 h31).1 h.symm).symm
    · have h21 : ¬ M.Adj (ext2 i) (ext1 i) := hM21
      exact hM23 ((makeEdge_adj_out h02ne.symm h12.symm h20 h21).1 h)
  have hp1_1 : dcjPot M (pi1Graph m) + 2 = dcjPot M₁ (pi1Graph m) :=
    dcjPot_makeEdge_of_adj hM hpi1.1 (pi1_block_adj i).1 hM01
  have hp2_1 : dcjPot M (pi2Graph m) ≤ dcjPot M₁ (pi2Graph m) + 2 :=
    dcjPot_dcj_le hM hpi2.1 hdcj1
  have hp3_1 : dcjPot M P₃ ≤ dcjPot M₁ P₃ + 2 := dcjPot_dcj_le hM hP₃ hdcj1
  obtain ⟨hM₂, h1, h2, hpr2, hpot2⟩ := step_complete M₁ hM₁ (ext0 i) (ext1 i) (ext2 i) (ext3 i)
    rfl ⟨h01, h02ne, h03, h12, h13ne, h23⟩ hM₁01 hM₁n23
    (Or.inl ⟨(pi1_block_adj i).2, (pi2_block_adj i).1, (pi2_block_adj i).2.symm⟩)
  refine ⟨makeEdge M₁ (ext2 i) (ext3 i), hM₂, Or.inl ⟨h1, h2⟩, fun j hj => ?_, by omega⟩
  by_cases hji : j = i
  · rw [hji]; exact Or.inl ⟨h1, h2⟩
  · exact hpr2 j hji (makeEdge_preserves_canon hM hji (by simp [blockSet]) (by simp [blockSet]) hj)

-- Every genome `M` on `Fin (2 * (2 * m))` can be replaced by a canonical genome `canonGraph x`
-- without decreasing the sum of the three DCJ potentials against `Π₁, Π₂, P₃`.
theorem exists_canonGraph_pot_ge {m : ℕ} {M P₃ : SimpleGraph (Fin (2 * (2 * m)))}
    (hM : IsGenome M) (hP₃ : IsGenome P₃) :
    ∃ x : Fin m → Bool,
      dcjPot M (pi1Graph m) + dcjPot M (pi2Graph m) + dcjPot M P₃ ≤
      dcjPot (canonGraph x) (pi1Graph m) + dcjPot (canonGraph x) (pi2Graph m) +
        dcjPot (canonGraph x) P₃ := by
  classical
  suffices h : ∀ (r : ℕ) (G : SimpleGraph (Fin (2 * (2 * m)))), IsGenome G →
      (Finset.univ.filter (fun i : Fin m => ¬ IsCanonAt G i)).card ≤ r →
      ∃ G', IsGenome G' ∧ (∀ i, IsCanonAt G' i) ∧
        dcjPot G (pi1Graph m) + dcjPot G (pi2Graph m) + dcjPot G P₃ ≤
        dcjPot G' (pi1Graph m) + dcjPot G' (pi2Graph m) + dcjPot G' P₃ by
    obtain ⟨G', hG', hall, hle⟩ := h m M hM (by
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin m)).card :=
            Finset.card_filter_le _ _
        _ = m := by simp)
    let x : Fin m → Bool := fun i => decide (G'.Adj (ext0 i) (ext3 i))
    have hEq : G' = canonGraph x := by
      ext u v
      set i : Fin m := ⟨u.val / 4, by omega⟩
      have huB : u ∈ blockSet i := by
        simp only [blockSet, Finset.mem_insert, Finset.mem_singleton, ext0, ext1, ext2, ext3,
          Fin.ext_iff, i]
        omega
      rcases hall i with ⟨h01, h23⟩ | ⟨h03, h21⟩
      · have hxi : x i = false := by
          simp only [x, decide_eq_false_iff_not]
          intro h03
          exact (block_ne i).2.2.2.2.1 (hG' _ _ _ h01 h03)
        change G'.Adj u v ↔ u.val / 4 = v.val / 4 ∧
          if x i then u.val % 4 + v.val % 4 = 3 else u.val / 2 = v.val / 2 ∧ u ≠ v
        simp only [hxi, Bool.false_eq_true, ↓reduceIte]
        clear_value i
        simp only [blockSet, Finset.mem_insert, Finset.mem_singleton] at huB
        rcases huB with rfl | rfl | rfl | rfl
        · exact ⟨fun h => by rw [hG' _ _ _ h h01]; exact ⟨by simp only [ext0, ext1]; omega,
            ⟨by simp only [ext0, ext1]; omega, (block_ne i).1⟩⟩,
            fun ⟨h1, h2, h3⟩ => by
              have hv : v = ext1 i := Fin.ext (by
                have := Fin.val_ne_of_ne h3; simp only [ext0, ext1] at h1 h2 this ⊢; omega)
              exact hv ▸ h01⟩
        · exact ⟨fun h => by rw [hG' _ _ _ h h01.symm]; exact ⟨by simp only [ext0, ext1]; omega,
            ⟨by simp only [ext0, ext1]; omega, (block_ne i).1.symm⟩⟩,
            fun ⟨h1, h2, h3⟩ => by
              have hv : v = ext0 i := Fin.ext (by
                have := Fin.val_ne_of_ne h3; simp only [ext0, ext1] at h1 h2 this ⊢; omega)
              exact hv ▸ h01.symm⟩
        · exact ⟨fun h => by rw [hG' _ _ _ h h23]; exact ⟨by simp only [ext2, ext3]; omega,
            ⟨by simp only [ext2, ext3]; omega, (block_ne i).2.2.2.2.2⟩⟩,
            fun ⟨h1, h2, h3⟩ => by
              have hv : v = ext3 i := Fin.ext (by
                have := Fin.val_ne_of_ne h3; simp only [ext2, ext3] at h1 h2 this ⊢; omega)
              exact hv ▸ h23⟩
        · exact ⟨fun h => by rw [hG' _ _ _ h h23.symm]; exact ⟨by simp only [ext2, ext3]; omega,
            ⟨by simp only [ext2, ext3]; omega, (block_ne i).2.2.2.2.2.symm⟩⟩,
            fun ⟨h1, h2, h3⟩ => by
              have hv : v = ext2 i := Fin.ext (by
                have := Fin.val_ne_of_ne h3; simp only [ext2, ext3] at h1 h2 this ⊢; omega)
              exact hv ▸ h23.symm⟩
      · have hxi : x i = true := by simp [x, h03]
        change G'.Adj u v ↔ u.val / 4 = v.val / 4 ∧
          if x i then u.val % 4 + v.val % 4 = 3 else u.val / 2 = v.val / 2 ∧ u ≠ v
        simp only [hxi, ↓reduceIte]
        clear_value i
        simp only [blockSet, Finset.mem_insert, Finset.mem_singleton] at huB
        rcases huB with rfl | rfl | rfl | rfl
        · exact ⟨fun h => by rw [hG' _ _ _ h h03]; simp only [ext0, ext3]; omega,
            fun ⟨h1, h2⟩ => by
              have hv : v = ext3 i := Fin.ext (by simp only [ext0, ext3] at h1 h2 ⊢; omega)
              exact hv ▸ h03⟩
        · exact ⟨fun h => by rw [hG' _ _ _ h h21.symm]; simp only [ext1, ext2]; omega,
            fun ⟨h1, h2⟩ => by
              have hv : v = ext2 i := Fin.ext (by simp only [ext1, ext2] at h1 h2 ⊢; omega)
              exact hv ▸ h21.symm⟩
        · exact ⟨fun h => by rw [hG' _ _ _ h h21]; simp only [ext1, ext2]; omega,
            fun ⟨h1, h2⟩ => by
              have hv : v = ext1 i := Fin.ext (by simp only [ext1, ext2] at h1 h2 ⊢; omega)
              exact hv ▸ h21⟩
        · exact ⟨fun h => by rw [hG' _ _ _ h h03.symm]; simp only [ext0, ext3]; omega,
            fun ⟨h1, h2⟩ => by
              have hv : v = ext0 i := Fin.ext (by simp only [ext0, ext3] at h1 h2 ⊢; omega)
              exact hv ▸ h03.symm⟩
    exact ⟨x, hEq ▸ hle⟩
  intro r
  induction r with
  | zero =>
    intro G hG hcard
    refine ⟨G, hG, fun i => ?_, le_rfl⟩
    by_contra hnc
    have hmem : i ∈ Finset.univ.filter (fun j : Fin m => ¬ IsCanonAt G j) := by simp [hnc]
    have := Finset.card_pos.2 ⟨i, hmem⟩
    omega
  | succ r ih =>
    intro G hG hcard
    by_cases hall : ∀ i : Fin m, IsCanonAt G i
    · exact ⟨G, hG, hall, le_rfl⟩
    · push Not at hall
      obtain ⟨i, hnc⟩ := hall
      obtain ⟨G₁, hG₁, hci, hpres, hle1⟩ := fix_block hG hP₃ i hnc
      have hsub : Finset.univ.filter (fun j : Fin m => ¬ IsCanonAt G₁ j) ⊆
          (Finset.univ.filter (fun j : Fin m => ¬ IsCanonAt G j)).erase i := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
        refine ⟨?_, fun hc => hj (hpres j hc)⟩
        rintro rfl
        exact hj hci
      have himem : i ∈ Finset.univ.filter (fun j : Fin m => ¬ IsCanonAt G j) := by simp [hnc]
      have hcard₁ : (Finset.univ.filter (fun j : Fin m => ¬ IsCanonAt G₁ j)).card ≤ r := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem himem] at h1
        omega
      obtain ⟨G', hG', hall', hle2⟩ := ih G₁ hG₁ hcard₁
      exact ⟨G', hG', hall', hle1.trans hle2⟩

-- ### Exact cycle count for canonical genomes and feasibility equivalence

theorem dcjPot_of_perfect {N : ℕ} {A B : SimpleGraph (Fin (2 * N))}
    (hA : IsPerfectGenome A) (hB : IsPerfectGenome B) :
    dcjPot A B = 2 * Nat.card (A ⊔ B).ConnectedComponent := by
  have hall : ∀ K : (A ⊔ B).ConnectedComponent, IsCycleComponent A B K := by
    intro K v _
    exact ⟨hA.2 v, hB.2 v⟩
  have hC : numCycles A B = Nat.card (A ⊔ B).ConnectedComponent := by
    unfold numCycles
    exact Nat.card_congr (Equiv.subtypeUnivEquiv hall)
  have hI : numOddPaths A B = 0 := by
    unfold numOddPaths
    have : IsEmpty {K : (A ⊔ B).ConnectedComponent // IsOddPathComponent A B K} :=
      ⟨fun ⟨K, hK⟩ => hK.1 (hall K)⟩
    exact Nat.card_eq_zero.2 (Or.inl this)
  unfold dcjPot
  rw [hC, hI, Nat.add_zero]

private theorem canon_pi1_reach {m : ℕ} (x : Fin m → Bool) {u v : Fin (2 * (2 * m))} :
    (pi1Graph m ⊔ canonGraph x).Reachable u v ↔
      u.val / 4 = v.val / 4 ∧ (x ⟨u.val / 4, by omega⟩ = true ∨ u.val / 2 = v.val / 2) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨rfl, Or.inr rfl⟩
    | @cons a b c hab _ ih =>
      have hdiv : a.val / 4 = b.val / 4 := by
        rcases hab with h | h
        · have := h.1; omega
        · exact h.1
      have hidx : (⟨a.val / 4, by omega⟩ : Fin m) = ⟨b.val / 4, by omega⟩ := Fin.ext hdiv
      refine ⟨hdiv.trans ih.1, ?_⟩
      rw [hidx]
      rcases ih.2 with hx | h2
      · exact Or.inl hx
      · rcases hab with h | h
        · exact Or.inr (h.1.trans h2)
        · by_cases hxb : x ⟨b.val / 4, by omega⟩ = true
          · exact Or.inl hxb
          · have hxa : x ⟨a.val / 4, by omega⟩ = false := by
              rw [hidx]; cases hx' : x ⟨b.val / 4, by omega⟩ <;> simp_all
            have h2ab := h.2
            simp only [hxa, Bool.false_eq_true, ↓reduceIte] at h2ab
            exact Or.inr (h2ab.1.trans h2)
  · rintro ⟨hdiv, hcase⟩
    set i : Fin m := ⟨u.val / 4, by omega⟩
    rcases hcase with hx | h2
    · have r0 : ∀ w : Fin (2 * (2 * m)), w.val / 4 = i.val →
          (pi1Graph m ⊔ canonGraph x).Reachable (ext0 i) w := by
        intro w hw
        have r01 : (pi1Graph m ⊔ canonGraph x).Reachable (ext0 i) (ext1 i) :=
          SimpleGraph.Adj.reachable (Or.inl (pi1_block_adj i).1)
        have r03 : (pi1Graph m ⊔ canonGraph x).Reachable (ext0 i) (ext3 i) := by
          refine SimpleGraph.Adj.reachable (Or.inr ?_)
          change (ext0 i).val / 4 = (ext3 i).val / 4 ∧
            if x ⟨(ext0 i).val / 4, by omega⟩ then _ else _
          have hidx : (⟨(ext0 i).val / 4, by omega⟩ : Fin m) = i :=
            Fin.ext (by simp only [ext0]; omega)
          rw [hidx]; simp only [hx, ↓reduceIte, ext0, ext3]; omega
        have r32 : (pi1Graph m ⊔ canonGraph x).Reachable (ext3 i) (ext2 i) :=
          SimpleGraph.Adj.reachable (Or.inl (pi1_block_adj i).2.symm)
        have hmem : w = ext0 i ∨ w = ext1 i ∨ w = ext2 i ∨ w = ext3 i := by
          simp only [ext0, ext1, ext2, ext3, Fin.ext_iff]; omega
        rcases hmem with rfl | rfl | rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact r01
        · exact r03.trans r32
        · exact r03
      exact (r0 u rfl).symm.trans (r0 v hdiv.symm)
    · by_cases huv : u = v
      · exact huv ▸ SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨h2, huv⟩)

private theorem canon_pi2_reach {m : ℕ} (x : Fin m → Bool) {u v : Fin (2 * (2 * m))} :
    (pi2Graph m ⊔ canonGraph x).Reachable u v ↔
      u.val / 4 = v.val / 4 ∧
        (x ⟨u.val / 4, by omega⟩ = false ∨ u = v ∨ u.val % 4 + v.val % 4 = 3) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    | @cons a b c hab _ ih =>
      have hdiv : a.val / 4 = b.val / 4 := by
        rcases hab with h | h <;> exact h.1
      have hidx : (⟨a.val / 4, by omega⟩ : Fin m) = ⟨b.val / 4, by omega⟩ := Fin.ext hdiv
      refine ⟨hdiv.trans ih.1, ?_⟩
      rw [hidx]
      rcases ih.2 with hx | rfl | hsum
      · exact Or.inl hx
      · rcases hab with h | h
        · exact Or.inr (Or.inr h.2)
        · by_cases hxb : x ⟨b.val / 4, by omega⟩ = false
          · exact Or.inl hxb
          · have hxa : x ⟨a.val / 4, by omega⟩ = true := by
              rw [hidx]; cases hx' : x ⟨b.val / 4, by omega⟩ <;> simp_all
            have h2ab := h.2
            simp only [hxa, ↓reduceIte] at h2ab
            exact Or.inr (Or.inr h2ab)
      · rcases hab with h | h
        · exact Or.inr (Or.inl (Fin.ext (by have := h.2; have := ih.1; omega)))
        · by_cases hxb : x ⟨b.val / 4, by omega⟩ = false
          · exact Or.inl hxb
          · have hxa : x ⟨a.val / 4, by omega⟩ = true := by
              rw [hidx]; cases hx' : x ⟨b.val / 4, by omega⟩ <;> simp_all
            have h2ab := h.2
            simp only [hxa, ↓reduceIte] at h2ab
            exact Or.inr (Or.inl (Fin.ext (by have := ih.1; omega)))
  · rintro ⟨hdiv, hcase⟩
    set i : Fin m := ⟨u.val / 4, by omega⟩
    rcases hcase with hx | rfl | hsum
    · have r0 : ∀ w : Fin (2 * (2 * m)), w.val / 4 = i.val →
          (pi2Graph m ⊔ canonGraph x).Reachable (ext0 i) w := by
        intro w hw
        have r03 : (pi2Graph m ⊔ canonGraph x).Reachable (ext0 i) (ext3 i) :=
          SimpleGraph.Adj.reachable (Or.inl (pi2_block_adj i).1)
        have r01 : (pi2Graph m ⊔ canonGraph x).Reachable (ext0 i) (ext1 i) := by
          refine SimpleGraph.Adj.reachable (Or.inr ?_)
          change (ext0 i).val / 4 = (ext1 i).val / 4 ∧
            if x ⟨(ext0 i).val / 4, by omega⟩ then _ else _
          have hidx : (⟨(ext0 i).val / 4, by omega⟩ : Fin m) = i :=
            Fin.ext (by simp only [ext0]; omega)
          rw [hidx, hx]
          simp only [Bool.false_eq_true, ↓reduceIte, ext0, ext1, ne_eq, Fin.ext_iff]
          omega
        have r12 : (pi2Graph m ⊔ canonGraph x).Reachable (ext1 i) (ext2 i) :=
          SimpleGraph.Adj.reachable (Or.inl (pi2_block_adj i).2.symm)
        have hmem : w = ext0 i ∨ w = ext1 i ∨ w = ext2 i ∨ w = ext3 i := by
          simp only [ext0, ext1, ext2, ext3, Fin.ext_iff]; omega
        rcases hmem with rfl | rfl | rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact r01
        · exact r01.trans r12
        · exact r03
      exact (r0 u rfl).symm.trans (r0 v hdiv.symm)
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨hdiv, hsum⟩)

theorem dcjPot_pi1_add_pi2_canonGraph {m : ℕ} (x : Fin m → Bool) :
    dcjPot (pi1Graph m) (canonGraph x) + dcjPot (pi2Graph m) (canonGraph x) = 6 * m := by
  rw [dcjPot_of_perfect (isPerfectGenome_pi1Graph m) (isPerfectGenome_canonGraph x),
    dcjPot_of_perfect (isPerfectGenome_pi2Graph m) (isPerfectGenome_canonGraph x)]
  let f1 : (pi1Graph m ⊔ canonGraph x).ConnectedComponent → Fin m × Fin 3 :=
    Quot.lift (fun v =>
      let i : Fin m := ⟨v.val / 4, by omega⟩
      if x i then (i, 0) else if v.val % 4 < 2 then (i, 0) else (i, 1)) (by
      intro a b hab
      obtain ⟨hdiv, hcase⟩ := (canon_pi1_reach x).1 hab
      have hidx : (⟨a.val / 4, by omega⟩ : Fin m) = ⟨b.val / 4, by omega⟩ := Fin.ext hdiv
      dsimp only
      rw [hidx]
      rcases hcase with hx | h2
      · rw [hidx] at hx; simp [hx]
      · split_ifs <;> first | rfl | omega)
  let f2 : (pi2Graph m ⊔ canonGraph x).ConnectedComponent → Fin m × Fin 3 :=
    Quot.lift (fun v =>
      let i : Fin m := ⟨v.val / 4, by omega⟩
      if !x i then (i, 2) else if v.val % 4 = 0 ∨ v.val % 4 = 3 then (i, 1) else (i, 2)) (by
      intro a b hab
      obtain ⟨hdiv, hcase⟩ := (canon_pi2_reach x).1 hab
      have hidx : (⟨a.val / 4, by omega⟩ : Fin m) = ⟨b.val / 4, by omega⟩ := Fin.ext hdiv
      dsimp only
      rw [hidx]
      rcases hcase with hx | rfl | hsum
      · rw [hidx] at hx; simp [hx]
      · rfl
      · split_ifs <;> first | rfl | omega)
  let inv : Fin m × Fin 3 →
      (pi1Graph m ⊔ canonGraph x).ConnectedComponent ⊕
      (pi2Graph m ⊔ canonGraph x).ConnectedComponent
    | (i, ⟨0, _⟩) => Sum.inl ((pi1Graph m ⊔ canonGraph x).connectedComponentMk (ext0 i))
    | (i, ⟨1, _⟩) =>
      if x i then Sum.inr ((pi2Graph m ⊔ canonGraph x).connectedComponentMk (ext0 i))
      else Sum.inl ((pi1Graph m ⊔ canonGraph x).connectedComponentMk (ext2 i))
    | (i, ⟨2, _⟩) => Sum.inr ((pi2Graph m ⊔ canonGraph x).connectedComponentMk (ext1 i))
  have hleft : Function.LeftInverse inv (Sum.elim f1 f2) := by
    rintro (K | K)
    · induction K using SimpleGraph.ConnectedComponent.ind with
      | _ v =>
        change inv (if x ⟨v.val / 4, by omega⟩ then (⟨v.val / 4, by omega⟩, 0)
            else if v.val % 4 < 2 then (⟨v.val / 4, by omega⟩, 0)
            else (⟨v.val / 4, by omega⟩, 1)) =
          Sum.inl ((pi1Graph m ⊔ canonGraph x).connectedComponentMk v)
        cases hx : x ⟨v.val / 4, by omega⟩
        · by_cases hlt : v.val % 4 < 2
          · simp only [Bool.false_eq_true, ↓reduceIte, hlt, inv, Sum.inl.injEq,
              SimpleGraph.ConnectedComponent.eq]
            exact (canon_pi1_reach x).2 ⟨by simp only [ext0]; omega,
              Or.inr (by simp only [ext0]; omega)⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, hlt, inv, hx, Sum.inl.injEq,
              SimpleGraph.ConnectedComponent.eq]
            exact (canon_pi1_reach x).2 ⟨by simp only [ext2]; omega,
              Or.inr (by simp only [ext2]; omega)⟩
        · simp only [↓reduceIte, inv, Sum.inl.injEq, SimpleGraph.ConnectedComponent.eq]
          refine (canon_pi1_reach x).2 ⟨by simp only [ext0]; omega, Or.inl ?_⟩
          have hidx : (⟨(ext0 (m := m) ⟨v.val / 4, by omega⟩).val / 4, by omega⟩ : Fin m) =
              ⟨v.val / 4, by omega⟩ := Fin.ext (by simp only [ext0]; omega)
          rwa [hidx]
    · induction K using SimpleGraph.ConnectedComponent.ind with
      | _ v =>
        change inv (if !x ⟨v.val / 4, by omega⟩ then (⟨v.val / 4, by omega⟩, 2)
            else if v.val % 4 = 0 ∨ v.val % 4 = 3 then (⟨v.val / 4, by omega⟩, 1)
            else (⟨v.val / 4, by omega⟩, 2)) =
          Sum.inr ((pi2Graph m ⊔ canonGraph x).connectedComponentMk v)
        cases hx : x ⟨v.val / 4, by omega⟩
        · simp only [Bool.not_false, ↓reduceIte, inv, Sum.inr.injEq,
            SimpleGraph.ConnectedComponent.eq]
          refine (canon_pi2_reach x).2 ⟨by simp only [ext1]; omega, Or.inl ?_⟩
          have hidx : (⟨(ext1 (m := m) ⟨v.val / 4, by omega⟩).val / 4, by omega⟩ : Fin m) =
              ⟨v.val / 4, by omega⟩ := Fin.ext (by simp only [ext1]; omega)
          rwa [hidx]
        · by_cases h03 : v.val % 4 = 0 ∨ v.val % 4 = 3
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h03, inv, hx, Sum.inr.injEq,
              SimpleGraph.ConnectedComponent.eq]
            refine (canon_pi2_reach x).2 ⟨by simp only [ext0]; omega, Or.inr ?_⟩
            rcases h03 with h0 | h3
            · exact Or.inl (Fin.ext (by simp only [ext0]; omega))
            · exact Or.inr (by simp only [ext0]; omega)
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h03, inv, Sum.inr.injEq,
              SimpleGraph.ConnectedComponent.eq]
            refine (canon_pi2_reach x).2 ⟨by simp only [ext1]; omega, Or.inr ?_⟩
            by_cases h1 : v.val % 4 = 1
            · exact Or.inl (Fin.ext (by simp only [ext1]; omega))
            · exact Or.inr (by simp only [ext1]; omega)
  have hright : Function.RightInverse inv (Sum.elim f1 f2) := by
    rintro ⟨i, ⟨j, hj⟩⟩
    match j, hj with
    | 0, _ =>
      change (if x ⟨(ext0 i).val / 4, by omega⟩ then (⟨(ext0 i).val / 4, by omega⟩, (0 : Fin 3))
        else if (ext0 i).val % 4 < 2 then (⟨(ext0 i).val / 4, by omega⟩, 0)
        else (⟨(ext0 i).val / 4, by omega⟩, 1)) = (i, 0)
      have hidx : (⟨(ext0 i).val / 4, by omega⟩ : Fin m) = i :=
        Fin.ext (by simp only [ext0]; omega)
      have hmod : (ext0 i).val % 4 < 2 := by simp only [ext0]; omega
      rw [hidx]; split_ifs <;> rfl
    | 1, _ =>
      dsimp only [inv]
      cases hx : x i
      · simp only [Bool.false_eq_true, ↓reduceIte, Sum.elim_inl]
        change (if x ⟨(ext2 i).val / 4, by omega⟩ then (⟨(ext2 i).val / 4, by omega⟩, (0 : Fin 3))
          else if (ext2 i).val % 4 < 2 then (⟨(ext2 i).val / 4, by omega⟩, 0)
          else (⟨(ext2 i).val / 4, by omega⟩, 1)) = (i, 1)
        have hidx : (⟨(ext2 i).val / 4, by omega⟩ : Fin m) = i :=
          Fin.ext (by simp only [ext2]; omega)
        have hmod : ¬ (ext2 i).val % 4 < 2 := by simp only [ext2]; omega
        rw [hidx, hx]; simp [hmod]
      · simp only [↓reduceIte, Sum.elim_inr]
        change (if !x ⟨(ext0 i).val / 4, by omega⟩ then (⟨(ext0 i).val / 4, by omega⟩, (2 : Fin 3))
          else if (ext0 i).val % 4 = 0 ∨ (ext0 i).val % 4 = 3 then
            (⟨(ext0 i).val / 4, by omega⟩, 1)
          else (⟨(ext0 i).val / 4, by omega⟩, 2)) = (i, 1)
        have hidx : (⟨(ext0 i).val / 4, by omega⟩ : Fin m) = i :=
          Fin.ext (by simp only [ext0]; omega)
        have hmod : (ext0 i).val % 4 = 0 := by simp only [ext0]; omega
        rw [hidx, hx]; simp [hmod]
    | 2, _ =>
      change (if !x ⟨(ext1 i).val / 4, by omega⟩ then (⟨(ext1 i).val / 4, by omega⟩, (2 : Fin 3))
        else if (ext1 i).val % 4 = 0 ∨ (ext1 i).val % 4 = 3 then
          (⟨(ext1 i).val / 4, by omega⟩, 1)
        else (⟨(ext1 i).val / 4, by omega⟩, 2)) = (i, 2)
      have hidx : (⟨(ext1 i).val / 4, by omega⟩ : Fin m) = i :=
        Fin.ext (by simp only [ext1]; omega)
      have hmod : ¬ ((ext1 i).val % 4 = 0 ∨ (ext1 i).val % 4 = 3) := by simp only [ext1]; omega
      rw [hidx]; split_ifs <;> simp_all
  have heq : Nat.card ((pi1Graph m ⊔ canonGraph x).ConnectedComponent ⊕
      (pi2Graph m ⊔ canonGraph x).ConnectedComponent) = Nat.card (Fin m × Fin 3) :=
    Nat.card_congr ⟨Sum.elim f1 f2, inv, hleft, hright⟩
  have : Finite (pi1Graph m ⊔ canonGraph x).ConnectedComponent := inferInstance
  have : Finite (pi2Graph m ⊔ canonGraph x).ConnectedComponent := inferInstance
  rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_fin] at heq
  omega

-- Feasibility of a four-block DCJ median instance with perfect third genome `P₃` and budget
-- `3 * m - k` (`k ≤ 3 * m`) holds if and only if some canonical genome `canonGraph x` yields at
-- least `k` components (cycles) in `P₃ ⊔ canonGraph x`.
theorem dcjMedianFeasible_iff_cycles {m k : ℕ} (hk : k ≤ 3 * m)
    {inst : DCJMedianInstance}
    (hN : numGenes inst = 2 * m)
    (h1 : genome inst inst.2.1 = hN ▸ pi1Graph m)
    (h2 : genome inst inst.2.2.1 = hN ▸ pi2Graph m)
    {P₃ : SimpleGraph (Fin (2 * (2 * m)))} (hP₃ : IsPerfectGenome P₃)
    (h3 : genome inst inst.2.2.2.1 = hN ▸ P₃)
    (hK : inst.2.2.2.2 = 3 * m - k) :
    DCJMedianFeasible inst ↔
      ∃ x : Fin m → Bool, k ≤ Nat.card (P₃ ⊔ canonGraph x).ConnectedComponent := by
  have hpi1 := isPerfectGenome_pi1Graph m
  have hpi2 := isPerfectGenome_pi2Graph m
  have hcast : ∀ (n : ℕ) (hn : n = 2 * m) (G₁ G₂ G₃ : SimpleGraph (Fin (2 * n))),
      G₁ = hn ▸ pi1Graph m → G₂ = hn ▸ pi2Graph m → G₃ = hn ▸ P₃ →
      ((∃ M : SimpleGraph (Fin (2 * n)), IsGenome M ∧
        ∃ k₁ k₂ k₃, k₁ + k₂ + k₃ ≤ 3 * m - k ∧
          DCJWithin G₁ M k₁ ∧ DCJWithin G₂ M k₂ ∧ DCJWithin G₃ M k₃) ↔
      (∃ M : SimpleGraph (Fin (2 * (2 * m))), IsGenome M ∧
        ∃ k₁ k₂ k₃, k₁ + k₂ + k₃ ≤ 3 * m - k ∧
          DCJWithin (pi1Graph m) M k₁ ∧ DCJWithin (pi2Graph m) M k₂ ∧ DCJWithin P₃ M k₃)) := by
    rintro _ rfl _ _ _ rfl rfl rfl; rfl
  have htrans : DCJMedianFeasible inst ↔
      ∃ M : SimpleGraph (Fin (2 * (2 * m))), IsGenome M ∧
        ∃ k₁ k₂ k₃, k₁ + k₂ + k₃ ≤ 3 * m - k ∧
          DCJWithin (pi1Graph m) M k₁ ∧ DCJWithin (pi2Graph m) M k₂ ∧ DCJWithin P₃ M k₃ := by
    unfold DCJMedianFeasible
    rw [hK]
    exact hcast (numGenes inst) hN _ _ _ h1 h2 h3
  rw [htrans]
  constructor
  · rintro ⟨M, hM, k₁, k₂, k₃, hsum, hw1, hw2, hw3⟩
    have hp1 := (dcjWithin_iff_pot hpi1.1 hM k₁).1 hw1
    have hp2 := (dcjWithin_iff_pot hpi2.1 hM k₂).1 hw2
    have hp3 := (dcjWithin_iff_pot hP₃.1 hM k₃).1 hw3
    obtain ⟨x, hx⟩ := exists_canonGraph_pot_ge (m := m) (P₃ := P₃) hM hP₃.1
    rw [dcjPot_symm M (pi1Graph m), dcjPot_symm M (pi2Graph m), dcjPot_symm M P₃,
      dcjPot_symm (canonGraph x) (pi1Graph m), dcjPot_symm (canonGraph x) (pi2Graph m),
      dcjPot_symm (canonGraph x) P₃, dcjPot_pi1_add_pi2_canonGraph x,
      dcjPot_of_perfect hP₃ (isPerfectGenome_canonGraph x)] at hx
    refine ⟨x, ?_⟩
    omega
  · rintro ⟨x, hx⟩
    have hcx := isPerfectGenome_canonGraph x
    obtain ⟨d₁, hd₁, hw₁, _⟩ := dcj_distance (pi1Graph m) (canonGraph x) hpi1.1 hcx.1
    obtain ⟨d₂, hd₂, hw₂, _⟩ := dcj_distance (pi2Graph m) (canonGraph x) hpi2.1 hcx.1
    obtain ⟨d₃, hd₃, hw₃, _⟩ := dcj_distance P₃ (canonGraph x) hP₃.1 hcx.1
    have h12 := dcjPot_pi1_add_pi2_canonGraph x
    have h3p := dcjPot_of_perfect hP₃ hcx
    unfold dcjPot at h12 h3p
    refine ⟨canonGraph x, hcx.1, d₁, d₂, d₃, ?_, hw₁, hw₂, hw₃⟩
    omega

end MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal
