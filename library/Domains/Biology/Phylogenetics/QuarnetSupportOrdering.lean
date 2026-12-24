/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.SquirrelReconstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The support-ordered contraction and sunlet tour identities

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Eq. (4),
open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>, Appendix A,
Lemmas A.3 and A.5 and proof of Theorem 1.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.QuarnetPuzzling

open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted (IsThick)

/-- A thick split has at least one four-set with two labels from each side.

Derived here by choosing two-element subsets of the two complementary sides.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A3, Eq. (4). -/
theorem exists_twoTwo {n : ℕ} {A : Finset (Taxon n)} (hA : IsThick n A) :
    ∃ L : FourSet (Taxon n), TwoTwo A L.val := by
  have hc : 2 ≤ Aᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := hA.2.2
    omega
  obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq hA.2.1
  obtain ⟨R, hR, hRc⟩ := Finset.exists_subset_card_eq hc
  have hdis : Disjoint P R := Finset.disjoint_left.mpr fun x hx hy =>
    Finset.mem_compl.mp (hR hy) (hP hx)
  refine ⟨⟨P ∪ R, by rw [Finset.card_union_of_disjoint hdis, hPc, hRc]⟩, ?_⟩
  have aP : A ∩ (P ∪ R) = P := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hx, hp | hr⟩
      · exact hp
      · exact (Finset.mem_compl.mp (hR hr) hx).elim
    · exact fun hp => ⟨hP hp, .inl hp⟩
  have aR : Aᶜ ∩ (P ∪ R) = R := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hx, hp | hr⟩
      · exact (Finset.mem_compl.mp hx (hP hp)).elim
      · exact hr
    · exact fun hr => ⟨hR hr, .inr hr⟩
  exact ⟨aP.symm ▸ hPc, aR.symm ▸ hRc⟩

/-- With unit weights a unanimous thick split has support one, while any missing
or conflicting quartet gives support strictly less than one.

Derived here by comparing the cardinalities in the split-support ratio.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A3, Eq. (4)
and open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>,
Appendix A (proof of Theorem 1). -/
theorem unit_support_unanimity {n : ℕ} (Q : DenseInput (Taxon n))
    {A : Finset (Taxon n)} (hA : IsThick n A) :
    (IsUnanimous Q A → splitSupport Q.unitWeights A = 1) ∧
    (¬ IsUnanimous Q A → splitSupport Q.unitWeights A < 1) := by
  classical
  let _ := Fintype.ofFinite (FourSet (Taxon n))
  let Ls := Finset.univ.filter (fun L : FourSet (Taxon n) => TwoTwo A L.val)
  let agrees := fun L : FourSet (Taxon n) =>
    (Q.shape L).quartetSides = some (restrictedSides A L.val)
  have ha (L : FourSet (Taxon n)) : agrees L ↔ Q.shape L = .quartet (restrictedSides A L.val) := by
    dsimp [agrees]
    cases Q.shape L <;> simp [Shape.quartetSides]
  have hposN : 0 < Ls.card := by
    obtain ⟨L, hL⟩ := exists_twoTwo hA
    exact Finset.card_pos.mpr ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ L, hL⟩⟩
  have hpos : (0 : ℝ) < Ls.card := by exact_mod_cast hposN
  have hscore : splitSupport Q.unitWeights A = ((Ls.filter agrees).card : ℝ) / Ls.card := by
    unfold splitSupport
    change (∑ _L ∈ Ls.filter agrees, (1 : ℝ)) / ∑ _L ∈ Ls, (1 : ℝ) = _
    simp [Finset.sum_const, nsmul_eq_mul]
  constructor
  · intro h
    have hsame : Ls.filter agrees = Ls := Finset.filter_eq_self.mpr fun L hL =>
      (ha L).2 (h L (Finset.mem_filter.mp hL).2)
    rw [hscore, hsame, div_self hpos.ne']
  · intro h
    have hlt : (Ls.filter agrees).card < Ls.card := by
      apply Finset.card_lt_card
      apply Finset.filter_ssubset.mpr
      by_contra! h'
      apply h
      intro L hL
      exact (ha L).1 (h' L (Finset.mem_filter.mpr ⟨Finset.mem_univ L, hL⟩))
    rw [hscore, div_lt_one hpos]
    exact_mod_cast hlt

private theorem split_prefix {α : Type*} (p : α → Prop) (l : List α)
    (h : l.Pairwise (fun a b => p a → p b)) :
    ∃ a b, l = a ++ b ∧ (∀ x ∈ a, ¬ p x) ∧ ∀ x ∈ b, p x := by
  classical
  induction l with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons x t ih =>
    rw [List.pairwise_cons] at h
    by_cases hx : p x
    · refine ⟨[], x :: t, rfl, by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact h.1 y hy hx
    · obtain ⟨a, b, hEq, ha, hb⟩ := ih h.2
      refine ⟨x :: a, b, by simp [hEq], ?_, hb⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact ha y hy

/-- If every refining edge has strictly lower support than every consensus edge,
one of the contraction prefixes recovers the consensus tree. This also applies
when the consensus is the star.

Derived here by splitting the sorted list into the prefix of nonconsensus edges
and the suffix of consensus edges.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A3
and open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>,
Appendix A (proof of Theorem 1). -/
theorem consensus_mem_candidateTrees {n : ℕ} (Q : WeightedInput (Taxon n))
    (T₀ T₁ : BlobTree n) (ranked : List (Finset (Taxon n))) (href : T₀.splits ⊆ T₁.splits)
    (horder : IsSupportOrder Q T₁ ranked)
    (hsep : ∀ A ∈ T₁.splits, A ∉ T₀.splits → ∀ B ∈ T₀.splits,
      splitSupport Q A < splitSupport Q B) : T₀ ∈ candidateTrees T₁ ranked := by
  have hh : ranked.Pairwise (fun a b => a ∈ T₀.splits → b ∈ T₀.splits) := by
    apply horder.2.2.imp_of_mem
    intro a b _ hb hab ha
    by_contra hb₀
    have hb₁ : b ∈ T₁.splits := horder.2.1 ▸ List.mem_toFinset.mpr hb
    exact (not_lt_of_ge hab) (hsep b hb₁ hb₀ a ha)
  obtain ⟨a, b, hr, ha, hb⟩ := split_prefix (fun x => x ∈ T₀.splits) ranked hh
  have hlt : a.length < ranked.length + 1 := by simp [hr]
  have htake : ranked.take a.length = a := by simp [hr]
  have hc : contract T₁ (ranked.take a.length).toFinset = T₀ := by
    have hs : (contract T₁ (ranked.take a.length).toFinset).splits = T₀.splits := by
      rw [htake]
      ext x
      simp only [contract, Finset.mem_sdiff, List.mem_toFinset]
      constructor
      · rintro ⟨hx, hxa⟩
        have hx' : x ∈ ranked := List.mem_toFinset.mp (horder.2.1.symm ▸ hx)
        rw [hr, List.mem_append] at hx'
        exact hb x (hx'.resolve_left hxa)
      · intro hx
        exact ⟨href hx, fun hxa => ha x hxa hx⟩
    cases T₀
    cases T₁
    cases hs
    rfl
  exact List.mem_map.mpr ⟨a.length, List.mem_range.mpr hlt, hc⟩

/-- For unit weights, the consensus is among the sorted contraction candidates of
any binary refinement of it.

Derived here: a consensus split has support one and every added split has strictly
smaller support, so the sorted prefix contracts exactly the added splits.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Step A3
and open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>,
Appendix A (proof of Theorem 1). -/
theorem unit_consensus_mem_candidateTrees {n : ℕ} (Q : DenseInput (Taxon n))
    (T₀ T₁ : BlobTree n) (ranked : List (Finset (Taxon n))) (h₀ : IsConsensus Q T₀)
    (href : IsBinaryRefinement T₀ T₁) (hrank : IsSupportOrder Q.unitWeights T₁ ranked) :
    T₀ ∈ candidateTrees T₁ ranked := by
  apply consensus_mem_candidateTrees Q.unitWeights T₀ T₁ ranked href.1 hrank
  intro A hA hA₀ B hB₀
  have hAt := T₁.thick A hA
  obtain ⟨hBt, hBu⟩ := (h₀ B).mp hB₀
  rw [(unit_support_unanimity Q hBt).1 hBu]
  exact (unit_support_unanimity Q hAt).2 (fun hAu => hA₀ ((h₀ A).mpr ⟨hAt, hAu⟩))

/-- Twice the sunlet distance in one-based increasing indices `i < j`, starting
with the leaf below the reticulation at position one. The case `j ≤ i` is not
used to evaluate the polynomial.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, Eq. (5);
open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>, Lemma A.3. -/
noncomputable def twiceSunletDistance (m i j : ℝ) : ℝ :=
  if i = 1 then m ^ 2 - 9 * m - 2 * j ^ 2 + (2 * m + 4) * j + 6
  else m ^ 2 - 11 * m - i ^ 2 - j ^ 2 + (2 * m + 1) * j + 3 * i + 10

/-- The polynomial of Lemma A.3 satisfies both Kalmanson inequalities. The first
is strict; the second is strict when the first label is below the reticulation.

Derived here: when `i=1`, the first gap is `(k-j)(2m+1-j-k)`, not the different
factorization printed in the public preprint; the corrected factor remains positive.

Source: Holtgrefe et al., <https://doi.org/10.1093/molbev/msaf067>, consistency discussion;
open UEA author manuscript,
<https://ueaeprints.uea.ac.uk/id/eprint/98904/1/Squirrel_manuscript_biorxiv2.pdf>,
Appendix A, Lemmas A.3 and A.5. -/
theorem twiceSunletDistance_kalmanson {m i j k l : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l ≤ m) :
    twiceSunletDistance m i j + twiceSunletDistance m k l <
      twiceSunletDistance m i k + twiceSunletDistance m j l ∧
    twiceSunletDistance m i l + twiceSunletDistance m j k ≤
      twiceSunletDistance m i k + twiceSunletDistance m j l ∧
    (i = 1 → twiceSunletDistance m i l + twiceSunletDistance m j k <
      twiceSunletDistance m i k + twiceSunletDistance m j l) := by
  have hiR : 1 ≤ (i : ℝ) := by exact_mod_cast hi
  have hijR : (i : ℝ) < j := by exact_mod_cast hij
  have hjkR : (j : ℝ) < k := by exact_mod_cast hjk
  have hklR : (k : ℝ) < l := by exact_mod_cast hkl
  have hlR : (l : ℝ) ≤ m := by exact_mod_cast hl
  have hkR : 3 ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
  have hj : (j : ℝ) ≠ 1 := by linarith
  have hk : (k : ℝ) ≠ 1 := by linarith
  by_cases hi' : i = 1
  · have hiR' : (i : ℝ) = 1 := by exact_mod_cast hi'
    simp only [twiceSunletDistance, ite_eq_left hiR', ite_eq_right hj, ite_eq_right hk]
    have h₁ : 0 < ((k : ℝ) - j) * (2 * m + 1 - j - k) :=
      mul_pos (by linarith) (by linarith)
    have h₂ : 0 < ((l : ℝ) - k) * (l + k - 3) :=
      mul_pos (by linarith) (by linarith)
    refine ⟨?_, ?_, fun _ => ?_⟩ <;> nlinarith
  · have hiR' : (i : ℝ) ≠ 1 := by exact_mod_cast hi'
    simp only [twiceSunletDistance, ite_eq_right hiR', ite_eq_right hj, ite_eq_right hk]
    have h₁ : 0 < (2 * (m : ℝ) - 2) * (k - j) := mul_pos (by linarith) (by linarith)
    refine ⟨by nlinarith, ?_, fun h => (hi' h).elim⟩
    apply le_of_eq
    ring

end Domains.Biology.Phylogenetics.QuarnetPuzzling
