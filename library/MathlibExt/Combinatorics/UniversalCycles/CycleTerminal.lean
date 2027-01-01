/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.CyclePlant
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Simultaneously planting all terminal hypergraph absorbers
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem restriction {V : Type*} (U W : Finset V) (hw : W ⊆ U)
    (P : V → Prop) [DecidablePred P] {b : ℕ} (h : U.card - b ≤ (U.filter P).card) :
    W.card - b ≤ (W.filter P).card := by
  classical
  have sub : W \ W.filter P ⊆ U \ U.filter P := by
    intro x hx
    obtain ⟨hxW, hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hw hxW, fun ht ↦ hn (Finset.mem_filter.mpr
      ⟨hxW, (Finset.mem_filter.mp ht).2⟩)⟩
  have hc := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hc
  omega

private theorem parts {I V : Type*} [Fintype I] (d : ℕ) (U : Finset V)
    (h : Fintype.card I * d ≤ U.card) : ∃ P : I → Finset V, (∀ i, P i ⊆ U ∧ (P i).card = d) ∧
      ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := I × Fin d) (β := ↥U) (by simpa using h)
  let emb := f.trans (Function.Embedding.subtype (· ∈ U))
  let P (i : I) := Finset.univ.image fun j : Fin d ↦ emb (i, j)
  refine ⟨P, fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact (f (i, j)).property
  · dsimp only [P]
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd (emb.injective h))]; simp
  · intro i j hne
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨b, _, he⟩ := Finset.mem_image.mp h₂
    exact hne (congrArg Prod.fst (emb.injective he.symm))

private theorem combine {I V : Type*} [Fintype I] [DecidableEq V] {k : ℕ}
    (A : I → Finset (Finset V)) (R : I → Finset (Finset V))
    (dj : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (ext : ∀ i j, Disjoint (A i) (R j))
    (p : ∀ i, HasCyclePartition k (A i)) (p' : ∀ i, HasCyclePartition k (A i ∪ R i)) :
    HasCyclePartition k (Finset.univ.biUnion A) ∧
      ∀ i, HasCyclePartition k (Finset.univ.biUnion A ∪ R i) := by
  classical
  have union (J : Finset I) : HasCyclePartition k (J.biUnion A) :=
    cycle_partition_union J A (fun i _ j _ h ↦ dj i j h) (fun i _ ↦ p i)
  refine ⟨union _, fun i ↦ ?_⟩
  let J := (Finset.univ : Finset I).erase i
  have heq : A i ∪ J.biUnion A = Finset.univ.biUnion A := by
    rw [← Finset.biUnion_insert,
      show insert i J = Finset.univ from Finset.insert_erase (Finset.mem_univ _)]
  have sep : Disjoint (J.biUnion A) (A i ∪ R i) := by
    apply Finset.disjoint_left.mpr
    intro e he hh
    obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_union.mp hh).elim
      (Finset.disjoint_left.mp (dj j i (Finset.mem_erase.mp hj).1) h)
      (Finset.disjoint_left.mp (ext j i) h)
  have hp := cycle_partition_pair (union J) (p' i) sep
  rw [← heq, Finset.union_comm (A i), Finset.union_assoc]; exact hp

/-- **Universal finite-host terminal absorber for tight double cycles.** Fix $k\ge2$ and a
terminal size $m$. There is a positive constant $h$ depending only on $k, m$. In a nonempty
finite host let $g$ inject the $m$ roots, and let a disjoint pool $U$ have at least
$h(h+bh)$ vertices. Assume any family $T$ of at most $h$ sets of size $k-1$ has at least
$|U|-b|T|$ common extending vertices in $U$ for host edges. Then one family $A$ of at most
$h^2$ host edges, none entirely on the roots, has the following property. Both $A$ itself
and $A$ together with the image of any family of $k$-sets on the roots with size divisible
by $2k$ and all degrees divisible by $k$ partition exactly into tight double cycles.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: reserving all terminal absorbers; tight-cycle construction)][glockKuhnLoOsthus2023]. -/
public theorem plant_terminal_cycle_absorber (k m : ℕ) (hk : 2 ≤ k) :
    ∃ h : ℕ, 0 < h ∧ ∀ n b : ℕ, 0 < n → ∀ (g : Fin m ↪ Fin n) (G : Finset (Finset (Fin n)))
      (U : Finset (Fin n)), Disjoint U (Finset.univ.image g) → h * (h + b * h) ≤ U.card →
      (∀ T : Finset (Finset (Fin n)), T.card ≤ h → (∀ s ∈ T, s.card = k - 1) →
        U.card - b * T.card ≤ (U.filter fun x ↦ ∀ s ∈ T, x ∉ s ∧ insert x s ∈ G).card) →
      ∃ A ⊆ G, A.card ≤ h * h ∧
        (∀ e ∈ A, e ⊆ U ∪ Finset.univ.image g ∧ ∃ v ∈ e, v ∈ U) ∧ HasCyclePartition k A ∧
        ∀ H : Finset (Finset (Fin m)), (∀ e ∈ H, e.card = k) → 2 * k ∣ H.card →
          (∀ v, k ∣ (H.filter (v ∈ ·)).card) →
            HasCyclePartition k (A ∪ H.image (Finset.image g)) := by
  classical
  let K := (Finset.univ : Finset (Fin m)).powersetCard k
  let L := K.powerset.filter fun H ↦ 2 * k ∣ H.card ∧ ∀ v, k ∣ (H.filter (v ∈ ·)).card
  let I := ↥L
  have sub (i : I) : i.val ⊆ K := Finset.mem_powerset.mp (Finset.mem_filter.mp i.property).1
  have good (i : I) := plant_single_cycle_absorber hk i.val
    (fun e he ↦ (Finset.mem_powersetCard.mp (sub i he)).2) (Finset.mem_filter.mp i.property).2.1
    (Finset.mem_filter.mp i.property).2.2
  choose H plant using good
  let h := max L.card (Finset.univ.sup H) + 1
  have hi (i : I) : H i ≤ h := (Finset.le_sup (Finset.mem_univ i)).trans
    ((le_max_right _ _).trans (Nat.le_succ _))
  have hL : Fintype.card I ≤ h := by
    rw [show Fintype.card I = L.card from Fintype.card_coe _]
    exact (le_max_left _ _).trans (Nat.le_succ _)
  refine ⟨h, Nat.succ_pos _, ?_⟩
  intro n b hn g G U dis hroom hg
  let D := Finset.univ.image g
  obtain ⟨P, pools, pdj⟩ := parts (I := I) (h + b * h) U ((Nat.mul_le_mul_right _ hL).trans hroom)
  have one (i : I) := plant i n b hn g G (P i) (dis.mono_left (pools i).1)
    (by rw [(pools i).2]; exact Nat.add_le_add (hi i) (Nat.mul_le_mul_left b (hi i)))
    (fun T ht hs ↦ restriction U (P i) (pools i).1 _ (hg T (ht.trans (hi i)) hs))
  choose A hA size support hp hp' using one
  let R (i : I) := i.val.image (Finset.image g)
  have dj (i j : I) (hne : i ≠ j) : Disjoint (A i) (A j) := by
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨v, hv, hin⟩ := (support i e h₁).2
    rcases Finset.mem_union.mp ((support j e h₂).1 hv) with h | h
    · exact Finset.disjoint_left.mp (pdj i j hne) hin h
    · exact Finset.disjoint_left.mp dis ((pools i).1 hin) h
  have root (i : I) (e : Finset (Fin n)) (he : e ∈ R i) : e ⊆ D := by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.image_mono g (Finset.subset_univ _)
  have noRoot (i : I) (e : Finset (Fin n)) (he : e ∈ A i) : ¬e ⊆ D := by
    obtain ⟨v, hv, hin⟩ := (support i e he).2
    exact fun h ↦ Finset.disjoint_left.mp dis ((pools i).1 hin) (h hv)
  obtain ⟨part, all⟩ := combine A R dj (fun i j ↦ Finset.disjoint_left.mpr fun e he h ↦
    noRoot i e he (root j e h)) hp hp'
  refine ⟨Finset.univ.biUnion A, ?_, ?_, ?_, part, ?_⟩
  · intro e he
    obtain ⟨i, _, hm⟩ := Finset.mem_biUnion.mp he
    exact hA i hm
  · apply Finset.card_biUnion_le.trans
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (size i).trans (hi i)
    exact hh.trans (by simpa using Nat.mul_le_mul_right h hL)
  · intro e he
    obtain ⟨i, _, hm⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hs, v, hv, hpool⟩ := support i e hm
    exact ⟨hs.trans (Finset.union_subset_union (pools i).1 Finset.Subset.rfl),
      v, hv, (pools i).1 hpool⟩
  · intro H' hu hd hv
    exact all ⟨H', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun e he ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu e he⟩), hd, hv⟩⟩

end MathlibExt.Combinatorics.UniversalCycles
