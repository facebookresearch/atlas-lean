/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.TaggedCover
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One rounding decision for local tests and cross-sheet repetitions
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Disjoint-union nibble on local and owner tests simultaneously.** Take $k\ge2$,
spread bound $C/m$ and positive desired precision. On at most $m$ sheets let each local
host have a spread rational fractional cover and prescribe tests of size at most $m$.
The number of local test labels and the size of the global face universe are each at most
$m^d$. For large enough $m$, one packing decision leaves at most $\epsilon m$ in every
local test and at most $\epsilon m$ owners of every specified face. An absent face on a
sheet does not count as uncovered there. The cap is on the test scale $m$ and does not
claim relative error on a test of arbitrarily small size.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; simultaneous direct-sum rounding)][glockKuhnLoOsthus2023]. -/
public theorem tagged_star_rounding (k d : ℕ) (hk : 2 ≤ k) (C ε : ℚ) (hc : 0 < C) (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ m ≥ N, ∀ {I E J : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
      [Fintype J] (K : I → Type*) [∀ i, Fintype (K i)] (H : I → Finset E) (U : Finset E)
      (P : ∀ i, K i → Finset E) (w : ∀ i, K i → ℚ) (T : I → J → Finset E),
      Fintype.card I ≤ m → U.card ≤ m ^ d → Fintype.card J ≤ m ^ d → (∀ i, H i ⊆ U) →
      (∀ i j, T i j ⊆ H i) → (∀ i j, (T i j).card ≤ m) →
      (∀ i j, (P i j).card = k ∧ 0 ≤ w i j ∧ P i j ⊆ H i) →
      (∀ i, ∀ e ∈ H i, (∑ j, if e ∈ P i j then w i j else 0) = 1) →
      (∀ i, ∀ e ∈ H i, ∀ f ∈ H i, e ≠ f →
        (∑ j, if e ∈ P i j ∧ f ∈ P i j then w i j else 0) ≤ C / m) →
      ∃ S : ∀ i, Finset (K i), (∀ i, (↑(S i) : Set (K i)).PairwiseDisjoint (P i)) ∧
        (∀ i j, (((T i j) \ (S i).biUnion (P i)).card : ℚ) ≤ ε * m) ∧
        ∀ e ∈ U, ((Finset.univ.filter fun i ↦ e ∈ H i \ (S i).biUnion (P i)).card : ℚ) ≤ ε * m := by
  classical
  obtain ⟨N,np,go⟩ := round_spread_fractional k (d+2) hk C ε (by exact_mod_cast hc)
    (by exact_mod_cast he)
  refine ⟨max 2 N,lt_of_lt_of_le (by decide : 0 < 2) (le_max_left ..),?_⟩
  intro m big I E J fi di de fj K fk H U P w T owners faces jobs total sub short legal full pair
  let G := Finset.univ.biUnion fun i ↦ labeledFamily i (H i)
  let tile (z : (i : I) × K i) := labeledFamily z.1 (P z.1 z.2)
  let weight (z : (i : I) × K i) := w z.1 z.2
  let B (e : E) := (Finset.univ.filter fun i ↦ e ∈ H i).image (fun i ↦ (i,e))
  let Test := (I × J) ⊕ ↥U
  let tests : Test → Finset (I × E) :=
    Sum.elim (fun v ↦ labeledFamily v.1 (T v.1 v.2)) (fun e ↦ B e)
  have inG (i : I) (e : E) (h : e ∈ H i) : (i,e) ∈ G :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem_labeledFamily.mpr ⟨rfl,h⟩⟩
  have inc (s) : tests s ⊆ G := by
    rcases s with ⟨i,j⟩ | e
    · intro x hx; obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hx; exact inG i _ (sub i j hf)
    · intro x hx; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact inG i _ (Finset.mem_filter.mp hi).2
  have cardL (i : I) (s : Finset E) : (labeledFamily i s).card = s.card :=
    Finset.card_image_of_injective _ (fun x y h ↦ congrArg Prod.snd h)
  have small (s) : (tests s).card ≤ m := by
    rcases s with ⟨i,j⟩ | e
    · exact (cardL i _).le.trans (short i j)
    · exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans owners)
  have pcount : Fintype.card I * m^d ≤ m^(d+1) := (Nat.mul_le_mul_right _ owners).trans_eq (by ring)
  have host : G.card ≤ m^(d+1) := Finset.card_biUnion_le.trans (le_trans (Finset.sum_le_sum
    (s := Finset.univ) (fun i _ ↦ (cardL i _).le.trans
      ((Finset.card_le_card (total i)).trans faces)))
    (by simpa using pcount))
  have m2 := (le_max_left 2 N).trans big
  have bias : m^d ≤ m^(d+1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  have both : Fintype.card Test ≤ m^(d+2) := by
    change Fintype.card ((I × J) ⊕ ↥U) ≤ _; rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe]
    have a := (Nat.mul_le_mul_left (Fintype.card I) jobs).trans pcount
    calc _ ≤ m^(d+1) * 2 := by omega
         _ ≤ _ := (Nat.mul_le_mul_left _ m2).trans_eq (pow_succ ..).symm
  obtain ⟨ok,one,joint⟩ := tagged_fractional_cover H P w k (C/m) (by positivity) legal full pair
  obtain ⟨chosen,sep,bound⟩ := go m ((le_max_right ..).trans big) G tile weight tests ok one
    (fun x hx y hy ne ↦ by exact_mod_cast joint x hx y hy ne) inc small (by
      have le : G.card ≤ m^(d+2) := host.trans (Nat.pow_le_pow_right (by omega) (by omega)); omega)
  let S (i : I) := Finset.univ.filter fun j : K i ↦ Sigma.mk i j ∈ chosen
  have parts (i) := project_labeled_packing P chosen sep i
  let used := chosen.biUnion tile
  refine ⟨S,fun i ↦ (parts i).1,fun i j ↦ ?_,fun e he ↦ ?_⟩
  · let F := T i j \ (S i).biUnion (P i)
    have le : F.card ≤ ((tests (.inl (i,j))) \ used).card :=
      Finset.card_le_card_of_injOn (Prod.mk i) (fun e h ↦ Finset.mem_sdiff.mpr
        ⟨mem_labeledFamily.mpr ⟨rfl,(Finset.mem_sdiff.mp h).1⟩,fun gone ↦
          (Finset.mem_sdiff.mp h).2 (((parts i).2 e).mpr gone)⟩)
        (fun _ _ _ _ eq ↦ congrArg Prod.snd eq)
    have cap : (((tests (.inl (i,j))) \ used).card : ℚ) ≤ ε * m := by
      exact_mod_cast bound (.inl (i,j))
    exact (show (F.card : ℚ) ≤ _ by exact_mod_cast le).trans cap
  · let F := Finset.univ.filter fun i ↦ e ∈ H i \ (S i).biUnion (P i)
    have le : F.card ≤ ((tests (.inr ⟨e,he⟩)) \ used).card :=
      Finset.card_le_card_of_injOn (fun i ↦ (i,e)) (fun i hi ↦ by
        obtain ⟨live,out⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem (fun j ↦ (j,e)) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,live⟩),fun gone ↦ out (((parts i).2 e).mpr gone)⟩)
        (fun _ _ _ _ eq ↦ congrArg Prod.fst eq)
    have cap : (((tests (.inr ⟨e,he⟩)) \ used).card : ℚ) ≤ ε * m := by
      exact_mod_cast bound (.inr ⟨e,he⟩)
    exact (show (F.card : ℚ) ≤ _ by exact_mod_cast le).trans cap

end MathlibExt.Combinatorics.UniversalCycles
