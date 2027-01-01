/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Bridge

/-!
# Uniform budgets for filling a cyclic word

Use geometrically decreasing incidence budgets. The ratio between consecutive budgets is
independent of the size of the set. At the top level forbid a completed edge altogether.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Budgeted assignment at bounded template degree.** Let $q>0$ and $r+1\le m\le B$. All
current windows have at most $r+1$ letters, and the at most $m$ affected windows have at most
$r$. For every $s$ with $|s|\le r$, at most $2Bq^{r-|s|}$ windows currently contain $s$. If
$|F|+m2^r(2(r+1)q+2B(r+1))<n$, there is a letter outside $F$ whose insertion in all affected
windows preserves these incidence bounds. For every affected window of current size $r$, the
enlarged window is contained in no old window.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted placement; bounded-degree incidence update)][glockKuhnLoOsthus2023]. -/
public theorem bounded_degree_letter {I : Type*} [Fintype I] [DecidableEq I] {n r B q m : ℕ}
    (hm : r + 1 ≤ m) (hB : m ≤ B) (hq : 0 < q) (W : I → Finset (Fin n))
    (R : Finset I) (F : Finset (Fin n))
    (hW : ∀ i, (W i).card ≤ r + 1) (hR : R.card ≤ m) (hsmall : ∀ i ∈ R, (W i).card ≤ r)
    (hold : ∀ s : Finset (Fin n), s.card ≤ r →
      (Finset.univ.filter fun i ↦ s ⊆ W i).card ≤ 2 * B * q ^ (r - s.card))
    (hroom : F.card + (m * 2 ^ r) * (2 * (r + 1) * q + 2 * B * (r + 1)) < n) :
    ∃ x ∉ F, (∀ i ∈ R, (W i).card = r → ∀ j, ¬insert x (W i) ⊆ W j) ∧
      ∀ s : Finset (Fin n), s.card ≤ r →
        (Finset.univ.filter fun i ↦ s ⊆ if i ∈ R then insert x (W i) else W i).card ≤
          2 * B * q ^ (r - s.card) := by
  classical
  let T := R.biUnion fun i ↦ (W i).powerset
  let h := fun s : Finset (Fin n) ↦ if s.card < r then B * q ^ (r - (s.card + 1)) else 1
  have hT (i : I) (hi : i ∈ R) : (W i).powerset ⊆ T :=
    fun _ hs ↦ Finset.mem_biUnion.mpr ⟨i, hi, hs⟩
  have hTs (s : Finset (Fin n)) (hs : s ∈ T) : s.card ≤ r := by
    obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.card_le_card (Finset.mem_powerset.mp hsi)).trans (hsmall i hi)
  have hcard : T.card ≤ m * 2 ^ r := calc
    T.card ≤ ∑ i ∈ R, (W i).powerset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ R, 2 ^ r := Finset.sum_le_sum fun i hi ↦ by
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) (hsmall i hi)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (2 ^ r) hR
  have hbase (d : ℕ) : B ≤ B * q ^ d := Nat.le_mul_of_pos_right B (pow_pos hq _)
  have hpos (s : Finset (Fin n)) (_hs : s ∈ T) : 0 < h s := by
    dsimp [h]
    split_ifs
    · exact Nat.lt_of_lt_of_le (by omega : 0 < B) (hbase _)
    · decide
  have hslack (s : Finset (Fin n)) (_hs : s ∈ T) (hlt : s.card < r) :
      h s + R.card ≤ 2 * B * q ^ (r - (s.card + 1)) + 1 := by
    simp only [h, hlt, ↓reduceIte, Nat.mul_assoc]
    have hb := hbase (r - (s.card + 1))
    omega
  have hcost (s : Finset (Fin n)) (hs : s ∈ T) :
      (Finset.univ.filter fun i ↦ s ⊆ W i).card * (r + 1) / h s ≤
        2 * (r + 1) * q + 2 * B * (r + 1) := by
    have hb := Nat.mul_le_mul_right (r + 1) (hold s (hTs s hs))
    by_cases hlt : s.card < r
    · apply le_trans (b := 2 * (r + 1) * q) _ (Nat.le_add_right _ _)
      apply Nat.div_le_of_le_mul
      apply hb.trans
      simp only [h, hlt, ↓reduceIte]
      rw [show r - s.card = (r - (s.card + 1)) + 1 by omega, pow_succ]
      exact le_of_eq (by ac_rfl)
    · have heq : s.card = r := Nat.le_antisymm (hTs s hs) (by omega)
      apply le_trans (b := 2 * B * (r + 1)) _ (Nat.le_add_left _ _)
      simpa [h, hlt, heq] using hb
  have hsum : (∑ s ∈ T, (Finset.univ.filter fun i ↦ s ⊆ W i).card * (r + 1) / h s) ≤
      T.card * (2 * (r + 1) * q + 2 * B * (r + 1)) := by
    simpa using Finset.sum_le_sum hcost
  obtain ⟨x, hx, hlight, hnew⟩ := exists_bounded_update W hW R F T h
    (fun s ↦ 2 * B * q ^ (r - s)) hT hold hpos hslack
    (lt_of_le_of_lt (Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_right _ hcard)) _) hroom)
  refine ⟨x, hx, ?_, hnew⟩
  intro i hi htop j hj
  have hhit := hlight (W i) (hT i hi (Finset.mem_powerset_self _))
  have hone : h (W i) = 1 := by simp [h, htop]
  rw [hone] at hhit
  exact (Nat.not_lt_of_ge (Finset.card_pos.mpr
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)) hhit

/-- **Filling under geometric incidence budgets.** Fix natural numbers $r,B,q,n$ with
$B\ge r+1$ and $q>0$. Let $(W_i)$ be a finite indexed family of sets of at most $r+1$
letters from an alphabet of size $n$. Suppose $R$ is a set of at most $r+1$ affected indices,
with $|W_i|\le r$ for $i\in R$. For $|S|\le r$, at most $2Bq^{r-|S|}$ windows contain $S$.
Let $F$ be a forbidden set. If $|F|+(r+1)2^r(2(r+1)q+2B(r+1))<n$, a letter outside $F$
can be added to all affected windows preserving every incidence budget. For an affected
window of size $r$, its union with the new letter is not contained in any old window.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: sparse spanning walks;
deterministic budgets)][glockJoosKuhnOsthus2020]. -/
public theorem exists_budgeted_letter {I : Type*} [Fintype I] [DecidableEq I] {n r B q : ℕ}
    (hB : r + 1 ≤ B) (hq : 0 < q) (W : I → Finset (Fin n)) (R : Finset I) (F : Finset (Fin n))
    (hW : ∀ i, (W i).card ≤ r + 1) (hR : R.card ≤ r + 1) (hsmall : ∀ i ∈ R, (W i).card ≤ r)
    (hold : ∀ s : Finset (Fin n), s.card ≤ r →
      (Finset.univ.filter fun i ↦ s ⊆ W i).card ≤ 2 * B * q ^ (r - s.card))
    (hroom : F.card + ((r + 1) * 2 ^ r) * (2 * (r + 1) * q + 2 * B * (r + 1)) < n) :
    ∃ x ∉ F, (∀ i ∈ R, (W i).card = r → ∀ j, ¬insert x (W i) ⊆ W j) ∧
      ∀ s : Finset (Fin n), s.card ≤ r →
        (Finset.univ.filter fun i ↦ s ⊆ if i ∈ R then insert x (W i) else W i).card ≤
          2 * B * q ^ (r - s.card) :=
  bounded_degree_letter le_rfl hB hq W R F hW hR hsmall hold hroom

end MathlibExt.Combinatorics.UniversalCycles
