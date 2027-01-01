/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.KRamseyGraphs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Frankl–Wilson explicit Ramsey graphs

For a prime $p$, let $G_p$ be the graph whose vertices are the $(p^2 - 1)$-element subsets of a
$p^3$-element set, two distinct sets being adjacent when the size of their intersection is
congruent to $-1$ modulo $p$. Then $G_p$ has no clique and no independent set on more than
$\binom{p^3}{p-1}$ vertices, so it is $K$-Ramsey with $K = \binom{p^3}{p-1} + 1$. In terms of its
number of vertices $N = \binom{p^3}{p^2-1}$, this gives $K = 2^{O(\sqrt{\log N \log \log N})}$.

## Main results

* `MetaMathlibExt.FranklWilsonRamsey.franklWilsonGraph`: the graph $G_p$.
* `MetaMathlibExt.FranklWilsonRamsey.franklWilsonGraph_ramsey`: the clique and independent-set
  bounds, the $K$-Ramsey property of $G_p$ on $N$ vertices, and the bound
  $\log K = O(\sqrt{\log N \log \log N})$.

## References

* P. Frankl and R. M. Wilson, *Intersection theorems with geometric consequences*, Combinatorica
  1(4), 1981 (not read; unverified)
-/

public section

namespace MetaMathlibExt.FranklWilsonRamsey

open Finset Module

/-! ### The uniform polynomial-method bound -/

section PolynomialMethod

variable (K : Type*) [Field K] (n : ℕ)

/-- The indicator of the sets that contain `I`. -/
private def containsInd (I : Finset (Fin n)) : Finset (Fin n) → K :=
  fun X => if I ⊆ X then 1 else 0

/-- The span of the indicators `containsInd I` with `I` of size at most `d`. -/
private def lowSpan (d : ℕ) : Submodule K (Finset (Fin n) → K) :=
  Submodule.span K (Set.range fun I : {I : Finset (Fin n) // I.card ≤ d} => containsInd K n I.1)

variable {K n}

private theorem lowSpan_mono {d d' : ℕ} (h : d ≤ d') : lowSpan K n d ≤ lowSpan K n d' :=
  Submodule.span_mono (by
    rintro _ ⟨I, rfl⟩
    exact ⟨⟨I.1, I.2.trans h⟩, rfl⟩)

private theorem containsInd_mem {d : ℕ} (I : Finset (Fin n)) (hI : I.card ≤ d) :
    containsInd K n I ∈ lowSpan K n d :=
  Submodule.subset_span ⟨⟨I, hI⟩, rfl⟩

private theorem one_mem_lowSpan : (1 : Finset (Fin n) → K) ∈ lowSpan K n 0 := by
  have h : containsInd K n ∅ = 1 := by
    funext X
    simp [containsInd]
  rw [← h]
  exact containsInd_mem ∅ (by simp)

/-- Multiplying by the intersection size with a fixed set raises the degree by at most one. -/
private theorem inter_card_mul_mem (A : Finset (Fin n)) {d : ℕ} {φ : Finset (Fin n) → K}
    (hφ : φ ∈ lowSpan K n d) :
    (fun X => ((A ∩ X).card : K)) * φ ∈ lowSpan K n (d + 1) := by
  have key : lowSpan K n d ≤
      (lowSpan K n (d + 1)).comap (LinearMap.mulLeft K (fun X => ((A ∩ X).card : K))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨I, rfl⟩
    have hsum : (fun X => ((A ∩ X).card : K)) * containsInd K n I.1 =
        ∑ a ∈ A, containsInd K n (insert a I.1) := by
      funext X
      simp only [Pi.mul_apply, Finset.sum_apply, containsInd, Finset.insert_subset_iff]
      rw [← Finset.filter_mem_eq_inter, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ X <;> by_cases hI : I.1 ⊆ X <;> simp [ha, hI]
    change (fun X => ((A ∩ X).card : K)) * containsInd K n I.1 ∈ lowSpan K n (d + 1)
    rw [hsum]
    exact Submodule.sum_mem _ fun a _ =>
      containsInd_mem _ ((Finset.card_insert_le a I.1).trans (Nat.succ_le_succ I.2))
  exact key hφ

/-- The function `X ↦ ∏_{l ∈ L} (|A ∩ X| - l)` has degree at most `|L|`. -/
private theorem prod_mem_lowSpan (A : Finset (Fin n)) (L : Finset K) :
    (fun X => ∏ l ∈ L, (((A ∩ X).card : K) - l)) ∈ lowSpan K n L.card := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty]
    exact one_mem_lowSpan
  | insert l L hl ih =>
    rw [Finset.card_insert_of_notMem hl]
    have h : (fun X => ∏ m ∈ insert l L, (((A ∩ X).card : K) - m)) =
        (fun X => ((A ∩ X).card : K)) * (fun X => ∏ m ∈ L, (((A ∩ X).card : K) - m)) -
          l • (fun X => ∏ m ∈ L, (((A ∩ X).card : K) - m)) := by
      funext X
      simp [Finset.prod_insert hl, sub_mul]
    rw [h]
    exact Submodule.sub_mem _ (inter_card_mul_mem A ih)
      (Submodule.smul_mem _ _ (lowSpan_mono (Nat.le_succ _) ih))

/-- The function `X ↦ [I ⊆ X] (|X| - k)` has degree at most `|I| + 1`. -/
private theorem containsInd_mul_mem (I : Finset (Fin n)) (k : ℕ) :
    (fun X => containsInd K n I X * ((X.card : K) - k)) ∈ lowSpan K n (I.card + 1) := by
  have h : (fun X => containsInd K n I X * ((X.card : K) - k)) =
      (fun X => ((Finset.univ ∩ X).card : K)) * containsInd K n I -
        (k : K) • containsInd K n I := by
    funext X
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Finset.univ_inter]
    ring
  rw [h]
  exact Submodule.sub_mem _ (inter_card_mul_mem _ (containsInd_mem I le_rfl))
    (Submodule.smul_mem _ _ (lowSpan_mono (Nat.le_succ _) (containsInd_mem I le_rfl)))

/-- **Uniform modular intersection bound.** Let `F` be a family of `k`-element subsets of an
`n`-element set and `L` a set of values in a field `K` such that the intersection size of any two
distinct members of `F`, read in `K`, lies in `L`. If `k` read in `K` is not in `L`, and no natural
number below `|L|` reads in `K` as `k`, then `|F| ≤ n.choose |L|`. -/
private theorem card_le_choose (F : Finset (Finset (Fin n))) (k : ℕ) (L : Finset K)
    (hF : ∀ A ∈ F, A.card = k)
    (hL : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ((A ∩ B).card : K) ∈ L)
    (hk : (k : K) ∉ L) (hsmall : ∀ j < L.card, (j : K) ≠ k) :
    F.card ≤ n.choose L.card := by
  classical
  set s := L.card with hs
  let f : F → Finset (Fin n) → K := fun A X => ∏ l ∈ L, (((A.1 ∩ X).card : K) - l)
  let g : {I : Finset (Fin n) // I.card < s} → Finset (Fin n) → K :=
    fun I X => containsInd K n I.1 X * ((X.card : K) - k)
  let v : F ⊕ {I : Finset (Fin n) // I.card < s} → Finset (Fin n) → K := Sum.elim f g
  have hmem : ∀ i, v i ∈ lowSpan K n s := by
    rintro (A | I)
    · exact prod_mem_lowSpan A.1 L
    · exact lowSpan_mono I.2 (containsInd_mul_mem I.1 k)
  -- `f A` vanishes at the other members of `F`, and not at `A`.
  have hf_ne : ∀ A B : F, A ≠ B → f A B.1 = 0 := fun A B hAB =>
    Finset.prod_eq_zero (hL A.1 A.2 B.1 B.2 (fun h => hAB (Subtype.ext h))) (sub_self _)
  have hf_self : ∀ B : F, f B B.1 ≠ 0 := fun B => by
    refine Finset.prod_ne_zero_iff.mpr fun l hl => sub_ne_zero.mpr fun h => hk ?_
    rw [Finset.inter_self, hF B.1 B.2] at h
    exact h ▸ hl
  have hg_F : ∀ (I : {I : Finset (Fin n) // I.card < s}) (B : F), g I B.1 = 0 := fun I B => by
    simp [g, hF B.1 B.2]
  have hv : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_at : ∀ X, ∑ i, c i * v i X = 0 := fun X => by
      simpa [Finset.sum_apply] using congrFun hc X
    -- The coefficients of the `f A` vanish: evaluate at the members of `F`.
    have hcf : ∀ B : F, c (Sum.inl B) = 0 := by
      intro B
      have h := hc_at B.1
      rw [Fintype.sum_sum_type] at h
      simp only [v, Sum.elim_inl, Sum.elim_inr, hg_F, mul_zero, Finset.sum_const_zero,
        add_zero] at h
      rw [Finset.sum_eq_single B (fun A _ hAB => by rw [hf_ne A B hAB, mul_zero])
        (fun h => absurd (Finset.mem_univ B) h)] at h
      exact (mul_eq_zero.mp h).resolve_right (hf_self B)
    -- The coefficients of the `g I` vanish, by induction on `|I|`.
    have hcg : ∀ m, ∀ J : {I : Finset (Fin n) // I.card < s}, J.1.card = m →
        c (Sum.inr J) = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro J hJ
        have h := hc_at J.1
        rw [Fintype.sum_sum_type] at h
        simp only [v, Sum.elim_inl, Sum.elim_inr, hcf, zero_mul, Finset.sum_const_zero,
          zero_add] at h
        rw [Finset.sum_eq_single J (fun I _ hIJ => ?_) (fun h => absurd (Finset.mem_univ J) h)]
          at h
        · have hne : ((J.1.card : K) - k) ≠ 0 :=
            sub_ne_zero.mpr (hsmall _ J.2)
          simpa [g, containsInd, hne] using h
        · by_cases hsub : I.1 ⊆ J.1
          · have hlt : I.1.card < m :=
              hJ ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hsub, fun h => hIJ (Subtype.ext h)⟩)
            rw [ih _ hlt I rfl, zero_mul]
          · simp [g, containsInd, hsub]
    rintro (B | J)
    · exact hcf B
    · exact hcg _ J rfl
  -- Count dimensions.
  let v' : F ⊕ {I : Finset (Fin n) // I.card < s} → lowSpan K n s := fun i => ⟨v i, hmem i⟩
  have hv' : LinearIndependent K v' :=
    LinearIndependent.of_comp (lowSpan K n s).subtype hv
  have h1 := hv'.fintype_card_le_finrank
  have h2 : finrank K (lowSpan K n s) ≤ Fintype.card {I : Finset (Fin n) // I.card ≤ s} :=
    finrank_range_le_card _
  have h3 : Fintype.card {I : Finset (Fin n) // I.card ≤ s} =
      Fintype.card {I : Finset (Fin n) // I.card < s} + n.choose s := by
    have hcard := Fintype.card_finset_len (α := Fin n) s
    rw [Fintype.card_fin] at hcard
    rw [← hcard, Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype,
      ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun I _ h h' => by omega)]
    congr 1
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  rw [Fintype.card_sum, Fintype.card_coe] at h1
  omega

end PolynomialMethod

/-! ### The Frankl–Wilson graph -/

open WantedExt.TheoryOfComputation.KRamseyGraphsWanted

/-- **The Frankl–Wilson graph.** For a prime $p$, the graph whose vertices are the
$(p^2 - 1)$-element subsets of `Fin (p ^ 3)`, two distinct sets $A$ and $B$ being adjacent when
$|A \cap B| \equiv -1 \pmod p$. The primality of $p$ is an assumption of the setting; the definition
does not use it.

Source: P. Frankl and R. M. Wilson, *Intersection theorems with geometric consequences*,
Combinatorica 1(4), 1981 (not read; unverified) -/
def franklWilsonGraph (p : ℕ) (_hp : p.Prime) :
    SimpleGraph {A : Finset (Fin (p ^ 3)) // A.card = p ^ 2 - 1} where
  Adj A B := A ≠ B ∧ (((A.1 ∩ B.1).card : ℕ) : ZMod p) = -1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two distinct vertices meet in fewer than `p ^ 2 - 1` points. -/
private theorem inter_card_lt {p : ℕ} {A B : {A : Finset (Fin (p ^ 3)) // A.card = p ^ 2 - 1}}
    (h : A ≠ B) : (A.1 ∩ B.1).card < p ^ 2 - 1 := by
  refine lt_of_lt_of_eq (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left, fun hAB => h (Subtype.ext ?_)⟩)) A.2
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [A.2, B.2])
  rw [← hAB]
  exact Finset.inter_subset_right

/-- `p - 1` reads as `-1` in `ZMod p`. -/
private theorem natCast_pred_eq_neg_one {p : ℕ} (hp : p.Prime) : ((p - 1 : ℕ) : ZMod p) = -1 := by
  rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- A natural number below `p - 1` does not read as `-1` in `ZMod p`. -/
private theorem natCast_ne_neg_one {p j : ℕ} (hp : p.Prime) (hj : j < p - 1) :
    (j : ZMod p) ≠ -1 := by
  rw [← natCast_pred_eq_neg_one hp]
  intro h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by have := hp.one_le; omega)] at h
  omega

/-- `p ^ 2 - 1` reads as `-1` in `ZMod p`. -/
private theorem natCast_sq_sub_one {p : ℕ} (hp : p.Prime) : ((p ^ 2 - 1 : ℕ) : ZMod p) = -1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, ZMod.natCast_self,
    zero_pow two_ne_zero, Nat.cast_one, zero_sub]

/-- **Clique bound.** A clique of the Frankl–Wilson graph has at most `(p ^ 3).choose (p - 1)`
vertices: its intersection sizes take the `p - 1` values `j p + p - 1` with `j < p - 1`. -/
private theorem clique_card_le {p : ℕ} (hp : p.Prime)
    {s : Finset {A : Finset (Fin (p ^ 3)) // A.card = p ^ 2 - 1}}
    (hs : (franklWilsonGraph p hp).IsClique (s : Set _)) : s.card ≤ (p ^ 3).choose (p - 1) := by
  have hp2 := hp.two_le
  let L : Finset ℚ := (Finset.range (p - 1)).image fun j => ((j * p + (p - 1) : ℕ) : ℚ)
  have hLcard : L.card = p - 1 := by
    rw [Finset.card_image_of_injective _ fun a b h => by
      have h' : a * p + (p - 1) = b * p + (p - 1) := by exact_mod_cast h
      exact Nat.eq_of_mul_eq_mul_right hp.pos (by omega), Finset.card_range]
  have key := card_le_choose (K := ℚ) (s.map (Function.Embedding.subtype _)) (p ^ 2 - 1) L
    (by
      intro A hA
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hA
      exact a.2)
    (by
      intro A hA B hB hAB
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hB
      have hab : a ≠ b := fun h => hAB (by rw [h])
      have hadj := (hs ha hb hab).2
      have hlt := inter_card_lt hab
      set m := (a.1 ∩ b.1).card
      have hdvd : p ∣ m + 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hadj, neg_add_cancel]
      obtain ⟨t, ht⟩ := hdvd
      have ht0 : t ≠ 0 := by rintro rfl; omega
      obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
      have hjp : j + 1 < p := by
        by_contra hge
        have : p * p ≤ p * (j + 1) := Nat.mul_le_mul_left p (by omega)
        have hsq : p ^ 2 = p * p := sq p
        omega
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [Function.Embedding.subtype_apply]
      have : j * p + (p - 1) = m := by
        rw [Nat.mul_add, mul_one] at ht
        rw [mul_comm]
        omega
      rw [this])
    (by
      intro hk
      obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hk
      have hj' : j * p + (p - 1) = p ^ 2 - 1 := by exact_mod_cast hjk
      have hj1 : j + 1 ≤ p - 1 := by
        have := Finset.mem_range.mp hj
        omega
      have h1 : (j + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hj1
      rw [Nat.add_mul, one_mul, Nat.sub_mul, one_mul] at h1
      have hsq : p ^ 2 = p * p := sq p
      have : p ≤ p * p := Nat.le_mul_self p
      omega)
    (by
      intro j hj hjk
      rw [hLcard] at hj
      have hj' : j = p ^ 2 - 1 := by exact_mod_cast hjk
      have : p ≤ p ^ 2 := Nat.le_self_pow two_ne_zero p
      omega)
  rwa [Finset.card_map, hLcard] at key

/-- **Independent-set bound.** An independent set of the Frankl–Wilson graph has at most
`(p ^ 3).choose (p - 1)` vertices: modulo `p`, its intersection sizes take the `p - 1` values
`0, …, p - 2`, and its sets have size `-1` modulo `p`. -/
private theorem indepSet_card_le {p : ℕ} (hp : p.Prime)
    {s : Finset {A : Finset (Fin (p ^ 3)) // A.card = p ^ 2 - 1}}
    (hs : (franklWilsonGraph p hp).IsIndepSet (s : Set _)) :
    s.card ≤ (p ^ 3).choose (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  let L : Finset (ZMod p) := (Finset.range (p - 1)).image fun j : ℕ => (j : ZMod p)
  have hLcard : L.card = p - 1 := by
    rw [Finset.card_image_of_injOn fun a ha b hb h => by
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      have h' := (ZMod.natCast_eq_natCast_iff' a b p).mp h
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h',
      Finset.card_range]
  have key := card_le_choose (K := ZMod p) (s.map (Function.Embedding.subtype _)) (p ^ 2 - 1) L
    (by
      intro A hA
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hA
      exact a.2)
    (by
      intro A hA B hB hAB
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hB
      have hab : a ≠ b := fun h => hAB (by rw [h])
      have hnadj : ¬ (((a.1 ∩ b.1).card : ℕ) : ZMod p) = -1 := fun h => hs ha hb hab ⟨hab, h⟩
      simp only [Function.Embedding.subtype_apply]
      set m := (a.1 ∩ b.1).card
      have hmod : m % p ≠ p - 1 := by
        intro h
        apply hnadj
        rw [← ZMod.natCast_mod, h, natCast_pred_eq_neg_one hp]
      refine Finset.mem_image.mpr ⟨m % p, Finset.mem_range.mpr ?_, ZMod.natCast_mod m p⟩
      have := Nat.mod_lt m hp.pos
      omega)
    (by
      intro hk
      obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hk
      rw [natCast_sq_sub_one hp] at hjk
      exact natCast_ne_neg_one hp (Finset.mem_range.mp hj) hjk)
    (by
      intro j hj hjk
      rw [hLcard] at hj
      rw [natCast_sq_sub_one hp] at hjk
      exact natCast_ne_neg_one hp hj hjk)
  rwa [Finset.card_map, hLcard] at key

/-! ### The growth of `K` in terms of `N` -/

/-- With `K = (p ^ 3).choose (p - 1) + 1` and `N = (p ^ 3).choose (p ^ 2 - 1)`,
`log K ≤ 9 √(log N log log N)` for every prime `p`. -/
private theorem log_bound {p : ℕ} (hp : p.Prime) :
    Real.log (((p ^ 3).choose (p - 1) + 1 : ℕ) : ℝ) ≤
      9 * Real.sqrt (Real.log (((p ^ 3).choose (p ^ 2 - 1) : ℕ) : ℝ) *
        Real.log (Real.log (((p ^ 3).choose (p ^ 2 - 1) : ℕ) : ℝ))) := by
  have hlog2 := Real.log_two_gt_d9
  rcases hp.eq_two_or_odd' with rfl | hodd
  · -- `p = 2`: `K = 9` and `N = 56`.
    have hK : ((2 ^ 3).choose (2 - 1) + 1 : ℕ) = 9 := by decide
    have hN : ((2 ^ 3).choose (2 ^ 2 - 1) : ℕ) = 56 := by decide
    rw [hK, hN]
    have h9 : Real.log ((9 : ℕ) : ℝ) ≤ 8 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((9 : ℕ) : ℝ) by norm_num)
      norm_num at this ⊢
      linarith
    have h56 : 2 ≤ Real.log ((56 : ℕ) : ℝ) := by
      have h8 : Real.log 8 ≤ Real.log ((56 : ℕ) : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
      have h8' : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        norm_num
      linarith
    have hll : Real.log 2 ≤ Real.log (Real.log ((56 : ℕ) : ℝ)) :=
      Real.log_le_log (by norm_num) h56
    have hprod : 1 ≤ Real.log ((56 : ℕ) : ℝ) * Real.log (Real.log ((56 : ℕ) : ℝ)) := by
      nlinarith
    have hsqrt : 1 ≤ Real.sqrt (Real.log ((56 : ℕ) : ℝ) * Real.log (Real.log ((56 : ℕ) : ℝ))) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hprod
    linarith
  · -- `p ≥ 3`.
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      obtain ⟨k, hk⟩ := hodd
      omega
    have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hlogp : 1 ≤ Real.log p := by
      have h3 : 1 < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        exact Real.exp_one_lt_three
      linarith [Real.log_le_log (by norm_num) hpR]
    -- The upper bound `log K ≤ 3 p log p`.
    have hK : Real.log (((p ^ 3).choose (p - 1) + 1 : ℕ) : ℝ) ≤ 3 * p * Real.log p := by
      have hc : (p ^ 3).choose (p - 1) ≤ p ^ (3 * (p - 1)) := by
        rw [pow_mul]
        exact Nat.choose_le_pow _ _
      have h1 : 1 ≤ p ^ (3 * (p - 1)) := Nat.one_le_pow _ _ hp.pos
      have hle : (((p ^ 3).choose (p - 1) + 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) ^ (3 * (p - 1)) := by
        have : (p ^ 3).choose (p - 1) + 1 ≤ 2 * p ^ (3 * (p - 1)) := by omega
        exact_mod_cast this
      have hpos : (0 : ℝ) < (((p ^ 3).choose (p - 1) + 1 : ℕ) : ℝ) := by positivity
      have hlog2p : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) (by linarith)
      have hcast : ((3 * (p - 1) : ℕ) : ℝ) = 3 * (p : ℝ) - 3 := by
        rw [Nat.cast_mul, Nat.cast_sub hp.one_le]
        push_cast
        ring
      calc Real.log (((p ^ 3).choose (p - 1) + 1 : ℕ) : ℝ)
          ≤ Real.log (2 * (p : ℝ) ^ (3 * (p - 1))) := Real.log_le_log hpos hle
        _ = Real.log 2 + ((3 * (p - 1) : ℕ) : ℝ) * Real.log p := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        _ ≤ 3 * p * Real.log p := by
          rw [hcast]
          nlinarith
    -- The lower bound `(p - 1) ^ (p ^ 2 - 1) ≤ N`.
    have hr : ((p ^ 2 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]
      push_cast
      ring
    have hNlow : ((p : ℝ) - 1) ^ (p ^ 2 - 1) ≤ (((p ^ 3).choose (p ^ 2 - 1) : ℕ) : ℝ) := by
      have h1 := Nat.pow_le_choose (α := ℝ) (p ^ 2 - 1) (p ^ 3)
      have hfact : (((p ^ 2 - 1).factorial : ℕ) : ℝ) ≤ ((p ^ 2 - 1 : ℕ) : ℝ) ^ (p ^ 2 - 1) := by
        exact_mod_cast Nat.factorial_le_pow _
      have hsub : ((p ^ 3 + 1 - (p ^ 2 - 1) : ℕ) : ℝ) = (p : ℝ) ^ 3 - (p : ℝ) ^ 2 + 2 := by
        have hle : p ^ 2 - 1 ≤ p ^ 3 + 1 := by
          have : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by norm_num)
          omega
        rw [Nat.cast_sub hle, hr]
        push_cast
        ring
      have hbase : ((p : ℝ) - 1) * ((p ^ 2 - 1 : ℕ) : ℝ) ≤ ((p ^ 3 + 1 - (p ^ 2 - 1) : ℕ) : ℝ) := by
        rw [hsub, hr]
        nlinarith
      have hrpos : (0 : ℝ) < ((p ^ 2 - 1 : ℕ) : ℝ) := by
        rw [hr]
        nlinarith
      have hfpos : (0 : ℝ) < (((p ^ 2 - 1).factorial : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_pos _
      have hpow : ((p : ℝ) - 1) ^ (p ^ 2 - 1) * ((p ^ 2 - 1 : ℕ) : ℝ) ^ (p ^ 2 - 1) ≤
          ((p ^ 3 + 1 - (p ^ 2 - 1) : ℕ) : ℝ) ^ (p ^ 2 - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (by linarith) hrpos.le) hbase _
      calc ((p : ℝ) - 1) ^ (p ^ 2 - 1)
          ≤ ((p ^ 3 + 1 - (p ^ 2 - 1) : ℕ) : ℝ) ^ (p ^ 2 - 1) /
              ((p ^ 2 - 1 : ℕ) : ℝ) ^ (p ^ 2 - 1) := by
            rw [le_div_iff₀ (pow_pos hrpos _)]
            exact hpow
        _ ≤ ((p ^ 3 + 1 - (p ^ 2 - 1) : ℕ) : ℝ) ^ (p ^ 2 - 1) /
              (((p ^ 2 - 1).factorial : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hfpos hfact
        _ ≤ (((p ^ 3).choose (p ^ 2 - 1) : ℕ) : ℝ) := h1
    set N := (((p ^ 3).choose (p ^ 2 - 1) : ℕ) : ℝ) with hNdef
    -- `log N ≥ a` with `a = (p ^ 2 - 1) log p / 2 ≥ p`.
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hlogp1 : Real.log p ≤ 2 * Real.log ((p : ℝ) - 1) := by
      rw [← Real.log_rpow hp1, show ((p : ℝ) - 1) ^ (2 : ℝ) = ((p : ℝ) - 1) ^ (2 : ℕ) by norm_cast]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have hlogN : ((p : ℝ) ^ 2 - 1) * Real.log p / 2 ≤ Real.log N := by
      have := Real.log_le_log (pow_pos hp1 _) hNlow
      rw [Real.log_pow, hr] at this
      nlinarith
    have ha : (p : ℝ) ≤ ((p : ℝ) ^ 2 - 1) * Real.log p / 2 := by nlinarith
    have hloglogN : Real.log p ≤ Real.log (Real.log N) :=
      Real.log_le_log (by linarith) (le_trans ha hlogN)
    have hprod : ((p : ℝ) * Real.log p / 2) ^ 2 ≤ Real.log N * Real.log (Real.log N) := by
      have h0 : 0 ≤ Real.log p := by linarith
      calc ((p : ℝ) * Real.log p / 2) ^ 2
          ≤ ((p : ℝ) ^ 2 - 1) * Real.log p / 2 * Real.log p := by
            have h2 : (0 : ℝ) ≤ (p : ℝ) ^ 2 - 2 := by nlinarith
            nlinarith [mul_nonneg (sq_nonneg (Real.log p)) h2]
        _ ≤ Real.log N * Real.log (Real.log N) :=
          mul_le_mul hlogN hloglogN h0 (by linarith)
    have hsqrt : (p : ℝ) * Real.log p / 2 ≤
        Real.sqrt (Real.log N * Real.log (Real.log N)) := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (p : ℝ) * Real.log p / 2 by positivity)]
      exact Real.sqrt_le_sqrt hprod
    have hsq0 := Real.sqrt_nonneg (Real.log N * Real.log (Real.log N))
    linarith

/-! ### Frankl–Wilson Ramsey graphs -/

/-- **Frankl–Wilson explicit Ramsey graphs.** For a prime $p$, the Frankl–Wilson graph $G_p$
(`franklWilsonGraph`), on the $(p^2 - 1)$-element subsets of a $p^3$-element set, has no clique
and no independent set on more than $\binom{p^3}{p-1}$ vertices. It has
$N = \binom{p^3}{p^2-1}$ vertices, and carried to `Fin N` by any bijection it is a $K$-Ramsey
graph (`kRamseyGraph`) with $K = \binom{p^3}{p-1} + 1$. In terms of $N$,
$K = 2^{O(\sqrt{\log N \log \log N})}$: there is a constant $C$ with
$\log K \le C \sqrt{\log N \log \log N}$ for every prime $p$, with natural logarithms (a change
of base changes only the constant). The construction is explicit in that `franklWilsonGraph`
gives the adjacency rule; the statement makes no running-time claim.

Source: P. Frankl and R. M. Wilson, *Intersection theorems with geometric consequences*,
Combinatorica 1(4), 1981 (not read; unverified) -/
theorem franklWilsonGraph_ramsey :
    (∀ (p : ℕ) (hp : p.Prime),
      (∀ s : Finset {A : Finset (Fin (p ^ 3)) // A.card = p ^ 2 - 1},
        (franklWilsonGraph p hp).IsClique (s : Set _) → s.card ≤ (p ^ 3).choose (p - 1)) ∧
      (∀ s : Finset {A : Finset (Fin (p ^ 3)) // A.card = p ^ 2 - 1},
        (franklWilsonGraph p hp).IsIndepSet (s : Set _) → s.card ≤ (p ^ 3).choose (p - 1)) ∧
      Fintype.card {A : Finset (Fin (p ^ 3)) // A.card = p ^ 2 - 1} =
        (p ^ 3).choose (p ^ 2 - 1) ∧
      ∀ e : {A : Finset (Fin (p ^ 3)) // A.card = p ^ 2 - 1} ≃ Fin ((p ^ 3).choose (p ^ 2 - 1)),
        ∃ G : (kRamseyGraph ((p ^ 3).choose (p ^ 2 - 1)) ((p ^ 3).choose (p - 1) + 1) false).1,
          (cast (kRamseyGraph ((p ^ 3).choose (p ^ 2 - 1)) ((p ^ 3).choose (p - 1) + 1)
            false).2 G).1 = (franklWilsonGraph p hp).map e.toEmbedding) ∧
    ∃ C : ℝ, ∀ p : ℕ, p.Prime →
      Real.log (((p ^ 3).choose (p - 1) + 1 : ℕ) : ℝ) ≤
        C * Real.sqrt (Real.log (((p ^ 3).choose (p ^ 2 - 1) : ℕ) : ℝ) *
          Real.log (Real.log (((p ^ 3).choose (p ^ 2 - 1) : ℕ) : ℝ))) := by
  refine ⟨fun p hp => ⟨fun s hs => clique_card_le hp hs, fun s hs => indepSet_card_le hp hs,
    ?_, fun e => ?_⟩, ⟨9, fun p hp => log_bound hp⟩⟩
  · rw [Fintype.card_finset_len, Fintype.card_fin]
  · have hne : Nonempty {A : Finset (Fin (p ^ 3)) // A.card = p ^ 2 - 1} := by
      rw [← Fintype.card_pos_iff, Fintype.card_finset_len, Fintype.card_fin]
      refine Nat.choose_pos ?_
      have : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by norm_num)
      omega
    have hcf : ((franklWilsonGraph p hp).map e.toEmbedding).CliqueFree
        ((p ^ 3).choose (p - 1) + 1) := by
      rw [SimpleGraph.cliqueFree_map_iff]
      intro t ht
      have := clique_card_le hp ht.isClique
      rw [ht.card_eq] at this
      omega
    have hcf' : ((franklWilsonGraph p hp).map e.toEmbedding)ᶜ.CliqueFree
        ((p ^ 3).choose (p - 1) + 1) := by
      intro t ht
      have hind : (franklWilsonGraph p hp).IsIndepSet
          ((t.map e.symm.toEmbedding : Finset _) : Set _) := by
        intro u hu v hv huv hadj
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hu hv
        obtain ⟨a, ha, rfl⟩ := hu
        obtain ⟨b, hb, rfl⟩ := hv
        have hab : a ≠ b := fun h => huv (by rw [h])
        have hc := ht.isClique ha hb hab
        rw [SimpleGraph.compl_adj] at hc
        exact hc.2 ((SimpleGraph.map_adj _ _ _ _).mpr ⟨_, _, hadj, by simp, by simp⟩)
      have := indepSet_card_le hp hind
      rw [Finset.card_map, ht.card_eq] at this
      omega
    refine ⟨cast (kRamseyGraph ((p ^ 3).choose (p ^ 2 - 1)) ((p ^ 3).choose (p - 1) + 1)
      false).2.symm ⟨_, hcf, hcf'⟩, ?_⟩
    rw [cast_cast, cast_eq]

end MetaMathlibExt.FranklWilsonRamsey
