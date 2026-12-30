/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PCP.FGLSSGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.List.GetD

/-!
# Independence number of the FGLSS conflict graph

The largest number of random strings accepted with one proof is the independence number.
A finite bit string, extended by zeros, attains the maximum even among infinite proofs.
-/

public section

namespace Cslib.Complexity.PCP

variable {queries : List Bool × List Bool → List ℕ}
variable {accepts : List Bool × List Bool × List Bool → Bool} {x : List Bool} {r : ℕ}

private theorem exists_proof_of_isIndepSet {s : Finset (FGLSSView queries accepts x r)}
    (hs : (fglssGraph queries accepts x r).IsIndepSet s) :
    ∃ bits : List Bool, ∀ v ∈ s, ∀ i, v.answer i = bits.getD i.val false := by
  classical
  let positions := s.biUnion fun v => (queries (x, List.ofFn v.coins)).toFinset
  let n := positions.sup id + 1
  let bit (j : ℕ) := decide (∃ w ∈ s, ∃ hj : j ∈ (queries (x, List.ofFn w.coins)).toFinset,
    w.answer ⟨j, hj⟩ = true)
  refine ⟨List.ofFn (fun j : Fin n => bit j.val), ?_⟩
  intro v hv i
  have hi : i.val ∈ positions := Finset.mem_biUnion.mpr ⟨v, hv, i.property⟩
  have hlt : i.val < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hlt), List.getElem_ofFn]
  change v.answer i = bit i.val
  apply Bool.eq_iff_iff.mpr
  rw [show bit i.val = true ↔ _ from decide_eq_true_iff]
  constructor
  · exact fun h => ⟨v, hv, i.property, h⟩
  · rintro ⟨w, hw, hj, h⟩
    by_contra hne
    have hadj : (fglssGraph queries accepts x r).Adj v w :=
      fglssGraph_adj_iff.mpr ⟨i.val, List.mem_toFinset.mp i.property, List.mem_toFinset.mp hj,
        fun e => hne (e.trans h)⟩
    exact hs hv hw hadj.ne hadj

/-- The random strings accepted on input `x` with a given proof. The verifier receives the
answers in query order, including repeated positions, as in `Cslib.Complexity.Classes.PCP`. -/
@[expose] def acceptingCoins (queries : List Bool × List Bool → List ℕ)
    (accepts : List Bool × List Bool × List Bool → Bool) (x : List Bool) (r : ℕ)
    (proof : ℕ → Bool) : Set (Fin r → Bool) :=
  {ρ | accepts (x, List.ofFn ρ, (queries (x, List.ofFn ρ)).map proof) = true}

/-- The set version of `accepts_iff_exists_fglssView`. Projecting all accepting views that
agree with a proof onto their random strings gives exactly the strings accepted with that proof. -/
theorem acceptingCoins_eq_image (proof : ℕ → Bool) :
    acceptingCoins queries accepts x r proof = FGLSSView.coins ''
      {v : FGLSSView queries accepts x r | ∀ i, v.answer i = proof i.val} := by
  ext ρ
  simp only [acceptingCoins, Set.mem_ofPred_eq, Set.mem_image, accepts_iff_exists_fglssView,
    and_comm]

private theorem ncard_acceptingCoins_le (proof : ℕ → Bool) :
    (acceptingCoins queries accepts x r proof).ncard ≤
      (fglssGraph queries accepts x r).indepNum := by
  let s := {v : FGLSSView queries accepts x r | ∀ i, v.answer i = proof i.val}
  have hs : (fglssGraph queries accepts x r).IsIndepSet s := by
    intro v hv w hw _ hadj
    obtain ⟨p, hp, hq, hne⟩ := fglssGraph_adj_iff.mp hadj
    exact hne ((hv ⟨p, List.mem_toFinset.mpr hp⟩).trans (hw ⟨p, List.mem_toFinset.mpr hq⟩).symm)
  rw [acceptingCoins_eq_image]
  refine (Set.ncard_image_le s.toFinite).trans ?_
  rw [Set.ncard_eq_toFinset_card s]
  apply SimpleGraph.IsIndepSet.card_le_indepNum
  simpa using hs

variable (queries accepts x r) in
/-- For a nonadaptive verifier on input `x` with `r` random bits, the independence number of
its FGLSS conflict graph is the greatest acceptance count over all Boolean proofs. Some finite
bit string, read with zeros beyond its end, attains this count.

Source: U. Feige, S. Goldwasser, L. Lovász, S. Safra and M. Szegedy, "Interactive Proofs and
the Hardness of Approximating Cliques", Journal of the ACM 43(2), 1996 (not read; unverified).

Source: [O. Goldreich, *Computational Complexity: A Conceptual Perspective* (Cambridge
University Press, 2008)][goldreich2008complexity] (not read; unverified). -/
theorem fglssGraph_indepNum :
    IsGreatest (Set.range fun proof => (acceptingCoins queries accepts x r proof).ncard)
      (fglssGraph queries accepts x r).indepNum ∧
    ∃ bits : List Bool, (acceptingCoins queries accepts x r (fun i => bits.getD i false)).ncard =
      (fglssGraph queries accepts x r).indepNum := by
  obtain ⟨s, hs, hcard⟩ := (fglssGraph queries accepts x r).exists_isNIndepSet_indepNum
  obtain ⟨bits, hbits⟩ := exists_proof_of_isIndepSet hs
  let proof (i : ℕ) := bits.getD i false
  have heq : (acceptingCoins queries accepts x r proof).ncard =
      (fglssGraph queries accepts x r).indepNum := by
    apply le_antisymm (ncard_acceptingCoins_le proof)
    rw [← hcard, ← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn FGLSSView.coins
    · intro v hv
      exact (accepts_iff_exists_fglssView _ proof).mpr ⟨v, rfl, hbits v hv⟩
    · intro v hv w hw hc
      by_contra hne
      exact hs hv hw hne (fglssGraph_adj_of_coins_eq hc hne)
  refine ⟨⟨⟨proof, heq⟩, ?_⟩, bits, heq⟩
  rintro _ ⟨p, rfl⟩
  exact ncard_acceptingCoins_le p

/-- Under uniform random bits the maximum acceptance probability exists. Multiplying it by
the number of random strings gives the independence number of the FGLSS conflict graph. -/
theorem fglssGraph_indepNum_eq_mul_max_probability :
    ∃ P : ℝ, IsGreatest (Set.range fun proof =>
      ((acceptingCoins queries accepts x r proof).ncard : ℝ) / 2 ^ r) P ∧
      ((fglssGraph queries accepts x r).indepNum : ℝ) = 2 ^ r * P := by
  obtain ⟨bits, hbits⟩ := (fglssGraph_indepNum queries accepts x r).2
  refine ⟨((fglssGraph queries accepts x r).indepNum : ℝ) / 2 ^ r,
    ⟨⟨fun i => bits.getD i false, ?_⟩, ?_⟩, ?_⟩
  · simp only [hbits]
  · rintro _ ⟨proof, rfl⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast ncard_acceptingCoins_le proof
  · rw [mul_div_cancel₀ _ (by positivity)]

/-- With `r` random bits, the FGLSS independence number is at most `2 ^ r`. -/
theorem fglssGraph_indepNum_le : (fglssGraph queries accepts x r).indepNum ≤ 2 ^ r := by
  obtain ⟨proof, h⟩ := (fglssGraph_indepNum queries accepts x r).1.1
  rw [← h]
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using
    (acceptingCoins queries accepts x r proof).ncard_le_card

variable {L : Set (List Bool)} {randomBits : List Bool → ℕ}

/-- If every member of `L` has a proof accepted on all random strings, the FGLSS graph at
each member has independence number equal to the number of random strings. -/
theorem fglssGraph_indepNum_of_perfect_completeness
    (complete : ∀ y ∈ L, ∃ proof, ∀ ρ, ρ ∈ acceptingCoins queries accepts y (randomBits y) proof)
    (hx : x ∈ L) :
    (fglssGraph queries accepts x (randomBits x)).indepNum = 2 ^ randomBits x := by
  obtain ⟨proof, hp⟩ := complete x hx
  have hall := Set.eq_univ_of_forall hp
  apply le_antisymm fglssGraph_indepNum_le
  simpa [hall, Nat.card_eq_fintype_card, Fintype.card_fun] using
    ncard_acceptingCoins_le (queries := queries) (accepts := accepts) (x := x)
      (r := randomBits x) proof

/-- If every proof on every input outside `L` is accepted with probability at most one half
under uniform random bits, twice the FGLSS independence number at any such input is at most
the number of random strings. -/
theorem fglssGraph_indepNum_of_half_soundness
    (sound : ∀ y ∉ L, ∀ proof,
      ((acceptingCoins queries accepts y (randomBits y) proof).ncard : ℝ) /
        2 ^ randomBits y ≤ 1 / 2)
    (hx : x ∉ L) :
    2 * (fglssGraph queries accepts x (randomBits x)).indepNum ≤ 2 ^ randomBits x := by
  obtain ⟨proof, h⟩ := (fglssGraph_indepNum queries accepts x (randomBits x)).1.1
  have hp := sound x hx proof
  rw [← h]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at hp
  exact_mod_cast hp

end Cslib.Complexity.PCP
