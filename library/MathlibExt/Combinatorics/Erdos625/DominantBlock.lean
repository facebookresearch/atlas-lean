/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.Multiblock
import MathlibExt.Combinatorics.Erdos625.OverlapBudget
public import MathlibExt.Combinatorics.Erdos625.ThresholdScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace SimpleGraph

open Finset

variable {V : Type*} [DecidableEq V]

private theorem pair_anchors {P : Finset (Finset V)} {A S U : Finset V}
    (hP : (P : Set (Finset V)).PairwiseDisjoint id) (hA : A ∈ P) (hS : S ⊆ A)
    (hd : Disjoint A U) (hu : U.card = 2) :
    (2 : ℝ) ^ (∑ B ∈ P, (B ∩ (S ∪ U)).card.choose 2) / 2 ^ (S ∪ U).card.choose 2 ≤
      4 / 2 ^ (2 * S.card) := by
  have hAS : A ∩ (S ∪ U) = S := by
    rw [inter_union_distrib_left, inter_eq_right.mpr hS, disjoint_iff_inter_eq_empty.mp hd,
      union_empty]
  have hB (B : Finset V) (hB : B ∈ P.erase A) : B ∩ (S ∪ U) = B ∩ U := by
    have hb := mem_erase.mp hB
    have hbS : Disjoint B S := (hP hb.2 hA hb.1).mono_right hS
    rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp hbS, empty_union]
  have hg := single_set_collision_budget U (P.erase A) (hP.subset (erase_subset ..))
  have hsum : (∑ B ∈ P.erase A, (B ∩ (S ∪ U)).card.choose 2) ≤ 3 := by
    rw [sum_congr rfl (fun B h => congrArg (fun T : Finset V => T.card.choose 2) (hB B h))]
    exact hg.trans ((Nat.choose_le_choose 2 (by rw [hu]; omega : U.card - _ + 1 ≤ 3)).trans_eq rfl)
  have htot := add_sum_erase P (fun B => (B ∩ (S ∪ U)).card.choose 2) hA
  rw [hAS] at htot
  have hsize : (S ∪ U).card.choose 2 = S.card.choose 2 + 2 * S.card + 1 := by
    rw [card_union_of_disjoint (hd.mono_left hS), hu]
    apply (Nat.cast_inj (R := ℝ)).mp
    simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show (∑ B ∈ P, (B ∩ (S ∪ U)).card.choose 2) + 2 * S.card ≤ 2 + (S ∪ U).card.choose 2 by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add]
  rw [pow_add (2 : ℝ) 2 ((S ∪ U).card.choose 2)] at hpow
  norm_num at hpow ⊢
  exact hpow

/-- **A large intersection accompanied by two outside vertices.** For a natural number $l$ and a
family $P$ of blocks, the event means that some independent set $W$ has at least $l$ vertices
inside one block $A\in P$ and at least two outside $A$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§5, proof of Proposition 4.3)][heckelPanagiotou2024],
for the ordinary planted-partition argument.
The formula above defines the version used here. -/
@[expose] public def largeIntersectionPair (P : Finset (Finset V)) (l : ℕ) (G : SimpleGraph V) :=
  ∃ A ∈ P, ∃ W : Finset V, l ≤ (A ∩ W).card ∧ 2 ≤ (W \ A).card ∧ G.IsIndepSet W

private abbrev anchorCodes [Fintype V] (P : Finset (Finset V)) (l : ℕ) :=
  Σ A : P, A.val.powersetCard l × ((univ : Finset V) \ A.val).powersetCard 2

private def testOf [Fintype V] {P : Finset (Finset V)} {l : ℕ} (x : anchorCodes P l) :=
  x.2.1.val ∪ x.2.2.val

private theorem trim [Fintype V] {P : Finset (Finset V)} {l : ℕ} {G : SimpleGraph V}
    (h : largeIntersectionPair P l G) : ∃ x : anchorCodes P l, G.IsIndepSet (testOf x) := by
  obtain ⟨A, hA, W, hl, hr, hI⟩ := h
  obtain ⟨S, hS, hcS⟩ := exists_subset_card_eq hl
  obtain ⟨U, hU, hcU⟩ := exists_subset_card_eq hr
  have ho : U ⊆ (univ : Finset V) \ A :=
    fun x hx => mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp (hU hx)).2⟩
  let X : anchorCodes P l := ⟨⟨A, hA⟩, ⟨S, mem_powersetCard.mpr ⟨hS.trans inter_subset_left, hcS⟩⟩,
    U, mem_powersetCard.mpr ⟨ho, hcU⟩⟩
  have hsub : testOf X ⊆ W := union_subset (hS.trans inter_subset_right) (hU.trans sdiff_subset)
  exact ⟨X, fun _ hx _ hy hne => hI (hsub hx) (hsub hy) hne⟩

private theorem anchor_count [Fintype V] (P : Finset (Finset V)) {a : ℕ} (l : ℕ)
    (hs : ∀ A ∈ P, A.card ≤ a) :
    Fintype.card (anchorCodes P l) ≤ P.card * (a.choose l * (Fintype.card V).choose 2) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : P, a.choose l * (Fintype.card V).choose 2 := by
      refine sum_le_sum fun A _ => ?_
      simp only [Fintype.card_prod, Fintype.card_coe, card_powersetCard]
      exact Nat.mul_le_mul (Nat.choose_le_choose _ (hs _ A.property))
        (Nat.choose_le_choose _ (card_le_univ _))
    _ = _ := by simp

/-- **Probability bound for a dominant intersection.** Suppose $P$ is a pairwise disjoint block
family on $n$ vertices, all block sizes in $[2,a]$. Condition the uniform graph on all blocks
being independent or complete. The probability that a clique or independent set has at least
$l$ vertices inside a single block and at least two outside is at most
$8|P|\binom al\binom n2\,2^{-2l}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§5, proof of Proposition 4.3)][heckelPanagiotou2024],
for the ordinary planted-partition argument.
The estimate here counts a dominant intersection and two outside vertices. -/
public theorem dominant_intersection_probability [Fintype V] (P : Finset (Finset V)) {a : ℕ} (l : ℕ)
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) (hs : ∀ A ∈ P, 2 ≤ A.card ∧ A.card ≤ a) :
    let I := {G : SimpleGraph V // ∀ A ∈ P, G.IsIndepSet A ∨ G.IsClique A}
    (Nat.card {G : I // largeIntersectionPair P l G.val ∨ largeIntersectionPair P l G.valᶜ} : ℝ) /
        Nat.card I ≤ 8 * P.card * a.choose l * (Fintype.card V).choose 2 / 2 ^ (2 * l) := by
  classical
  intro I
  let C := anchorCodes P l
  let F := univ.image (testOf (P := P) (l := l))
  let q (G : I) := ∃ W ∈ F, G.val.IsIndepSet W ∨ G.val.IsClique W
  have hsub (G : I) (h : largeIntersectionPair P l G.val ∨ largeIntersectionPair P l G.valᶜ) :
      q G := by
    rcases h with h | h
    · obtain ⟨x, hx⟩ := trim h
      exact ⟨_, mem_image_of_mem _ (mem_univ x), Or.inl hx⟩
    · obtain ⟨x, hx⟩ := trim h
      exact ⟨_, mem_image_of_mem _ (mem_univ x), Or.inr (by simpa only [isIndepSet_compl] using hx)⟩
  let inc (x : {G : I // largeIntersectionPair P l G.val ∨ largeIntersectionPair P l G.valᶜ}) :
      Subtype q := ⟨x.val, hsub x.val x.property⟩
  have hc := Nat.card_le_card_of_injective inc (fun _ _ he => Subtype.ext (Subtype.mk.inj he))
  have hbound := homogeneous_test_union_le P F hd (fun A hA => (hs A hA).1)
  refine ((div_le_div_of_nonneg_right (by exact_mod_cast hc)
    (Nat.cast_nonneg _)).trans hbound).trans ?_
  have hpt (W : Finset V) (hW : W ∈ F) : (2 : ℝ) ^ (∑ B ∈ P, (B ∩ W).card.choose 2) /
      2 ^ W.card.choose 2 ≤ 4 / 2 ^ (2 * l) := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hW
    obtain ⟨hS, hcS⟩ := mem_powersetCard.mp x.2.1.property
    obtain ⟨hU, hcU⟩ := mem_powersetCard.mp x.2.2.property
    have hdis := (subset_sdiff.mp hU).2.symm
    simpa only [testOf, hcS] using pair_anchors hd x.1.property hS hdis hcU
  have hsum := Finset.sum_le_sum hpt
  simp only [sum_const, nsmul_eq_mul] at hsum
  have hcnt : F.card ≤ P.card * (a.choose l * (Fintype.card V).choose 2) :=
    (card_image_le.trans_eq card_univ).trans (anchor_count P l (fun A hA => (hs A hA).2))
  calc
    _ ≤ 2 * ((F.card : ℝ) * (4 / 2 ^ (2 * l))) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ 2 * ((P.card * (a.choose l * ((Fintype.card V).choose 2 : ℝ))) * (4 / 2 ^ (2 * l))) := by
      gcongr; exact_mod_cast hcnt
    _ = _ := by ring

namespace BoundedColoring

open Real Filter Topology

private theorem tilted_binomial {a l : ℕ} (hl : l ≤ a) : (a.choose l : ℝ) ≤ (17 : ℝ)^a / 16^l := by
  have hb := single_le_sum (s := range (a + 1))
    (f := fun i => (16 : ℕ)^i * 1^(a-i) * a.choose i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le hl))
  have he := add_pow (16 : ℕ) 1 a
  simp only [one_pow, mul_one, Nat.cast_id] at hb he
  rw [← he] at hb
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast (show a.choose l * 16^l ≤ 17^a by simpa only [mul_comm (a.choose l)] using hb)

private theorem dominant_weight {n a : ℕ} (hn : 1 < n)
    (ha : 19 / 20 * (2 / log 2) * log n ≤ (a : ℝ)) :
    let l := a - a / 32
    (a.choose l : ℝ) / 2 ^ (2 * l) ≤ (n : ℝ) ^ (-(49 / 16 : ℝ)) := by
  intro l
  have hl : l ≤ a := Nat.sub_le ..
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnlog : 0 < log n := log_pos (by exact_mod_cast hn)
  have h17 := log_le_log (by positivity : (0 : ℝ) < 17^8)
    (by norm_num : (17 : ℝ)^8 ≤ (2 : ℝ)^33)
  simp only [log_pow, Nat.cast_ofNat] at h17
  have h16 : log 16 = 4 * log 2 := by rw [← show (2 : ℝ)^4 = 16 by norm_num, log_pow]; norm_num
  have hal : (31 : ℝ) * a ≤ 32 * l := by exact_mod_cast (show 31 * a ≤ 32 * l by dsimp [l]; omega)
  have halog : 19 / 10 * log n ≤ (a : ℝ) * log 2 := by
    have he : 19 / 20 * (2 / log 2) * log n * log 2 = 19 / 10 * log n := by field_simp; ring
    simpa only [he] using mul_le_mul_of_nonneg_right ha h2.le
  apply (div_le_div_of_nonneg_right (tilted_binomial hl) (by positivity : 0 ≤ (2 : ℝ)^(2*l))).trans
  rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos hn0 _), log_rpow hn0,
    log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_pow, log_pow, Nat.cast_mul, Nat.cast_ofNat, h16]
  nlinarith only [mul_le_mul_of_nonneg_left h17 (Nat.cast_nonneg (α := ℝ) a), halog,
    mul_le_mul_of_nonneg_right hal h2.le, hnlog]

/-- **Dominant intersections in a planted cocoloring are rare.** Write $a=\lfloor\alpha_0(n)\rfloor$
and $l=a-\lfloor a/32\rfloor$. For all sufficiently large $n$, uniformly over families $P$ of
at most $n$ pairwise disjoint blocks of sizes in $[2,a]$, condition on all blocks of $P$ being
homogeneous in the uniform graph. The probability of a clique or independent set having at least
$l$ vertices of one block and at least two outside it is at most $8n^{-1/16}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§5, proof of Proposition 4.3)][heckelPanagiotou2024],
for the ordinary planted-partition argument.
The estimate here counts a dominant intersection and two outside vertices. -/
public theorem dominant_intersection_rare : ∀ᶠ n : ℕ in atTop,
    let a := ⌊alphaReal n⌋₊
    let l := a - a / 32
    ∀ P : Finset (Finset (Fin n)), (P : Set (Finset (Fin n))).PairwiseDisjoint id →
      P.card ≤ n → (∀ A ∈ P, 2 ≤ A.card ∧ A.card ≤ a) →
      let I := {G : SimpleGraph (Fin n) // ∀ A ∈ P, G.IsIndepSet A ∨ G.IsClique A}
      (Nat.card {G : I // largeIntersectionPair P l G.val ∨ largeIntersectionPair P l G.valᶜ} : ℝ) /
        Nat.card I ≤ 8 * (n : ℝ) ^ (-(1 / 16 : ℝ)) := by
  filter_upwards [alpha_lower_nineteen_twentieths, eventually_ge_atTop 2] with n ha hn
  intro a l P hd hcard hs I
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := dominant_intersection_probability P l hd hs
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  have hw := dominant_weight hn ha
  have hc : (n.choose 2 : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
  calc
    _ = 8 * P.card * n.choose 2 * ((a.choose l : ℝ) / 2 ^ (2 * l)) := by ring
    _ ≤ 8 * n * (n : ℝ)^2 * (n : ℝ) ^ (-(49 / 16 : ℝ)) := by gcongr
    _ = 8 * ((n : ℝ)^3 * (n : ℝ) ^ (-(49 / 16 : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add hn0]; norm_num

end BoundedColoring

end SimpleGraph
