/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.MaximalDistinctSumFreeSets
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import MathlibExt.Combinatorics.Additive.Kneser
import MathlibExt.Combinatorics.Additive.VosperTheorem

/-!
# Large sum-free sets in groups of type I(p)

Let $A$ be a sum-free subset of a finite abelian group $G$, and let $K$ be the stabilizer of
$A+A$. The sumset $A+A$ is a union of $K$-cosets, the image of $A$ in $G/K$ is sum-free, and
Kneser's addition theorem gives $3|A| \le |G| + |K|$. By induction, if $|G|$ has no prime factor
congruent to $2$ modulo $3$, then $|A| \le |G|/3$. In a group of type I(p), a sum-free set of
density more than $1/3 + 1/(3(p+1))$ is contained in the preimage of a sum-free set of size
$k+1$ in a quotient of order $p=3k+2$. Vosper's theorem identifies that quotient set as a dilate
of the middle third of $\mathbb{Z}_p$.

## References

* Ben Green and Imre Z. Ruzsa, *Sum-free sets in abelian groups*, arXiv:math/0307142,
  Lemmas 5.2 and 5.6 and Proposition 5.3.
* Nathanaël Hassler and Andrew Treglown, *Notes on Sum-Free Sets in Abelian Groups*,
  INTEGERS 26 (2026), Article A97, Lemma 2.
-/

namespace MetaMathlibExt

open scoped Pointwise

namespace exists_addMonoidHom_zmod_of_large_sumFree

/-- A natural number congruent to `2` modulo `3` has a prime factor congruent to `2` modulo `3`. -/
private theorem exists_prime_dvd_of_mod_three_eq_two {m : ℕ} (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm1 : m ≠ 1 := by omega
    have hq : m.minFac.Prime := Nat.minFac_prime hm1
    obtain ⟨r, hr⟩ := Nat.minFac_dvd m
    by_cases h2 : m.minFac % 3 = 2
    · exact ⟨m.minFac, hq, h2, ⟨r, hr⟩⟩
    have h0 : m.minFac % 3 ≠ 0 := by
      intro h
      have h3 : 3 ∣ m := (Nat.dvd_of_mod_eq_zero h).trans ⟨r, hr⟩
      omega
    have hr2 : r % 3 = 2 := by
      have := hm
      rw [hr, Nat.mul_mod] at this
      have h1 : m.minFac % 3 = 1 := by omega
      rw [h1, one_mul, Nat.mod_mod] at this
      exact this
    have hq2 := hq.two_le
    have hr0 : r ≠ 0 := by
      rintro rfl
      omega
    have hrm : r < m := by
      rw [hr]
      nlinarith [Nat.pos_of_ne_zero hr0]
    obtain ⟨q, hqp, hq3, hqr⟩ := ih r hrm hr2
    exact ⟨q, hqp, hq3, hqr.trans (Dvd.intro_left _ hr.symm)⟩

/-- **Green–Ruzsa, Lemma 5.2.** A sum-free set `S` lies in the preimage of a sum-free set `B`
of a quotient by a subgroup `K` with `3|S| ≤ |G| + |K|`. -/
private theorem exists_addSubgroup {G : Type*} [AddCommGroup G] [Finite G] (S : Finset G)
    (hS : IsSumFreeSet (S : Set G)) :
    ∃ K : AddSubgroup G, 3 * S.card ≤ Nat.card G + Nat.card K ∧
      ∃ B : Finset (G ⧸ K), IsSumFreeSet (B : Set (G ⧸ K)) ∧ (∀ x ∈ S, (x : G ⧸ K) ∈ B) ∧
        S.card ≤ B.card * Nat.card K := by
  classical
  have := Fintype.ofFinite G
  obtain rfl | hSne := S.eq_empty_or_nonempty
  · refine ⟨⊥, by simp, ∅, ?_, by simp, by simp⟩
    rw [Finset.coe_empty]
    exact isSumFreeSet_empty
  set T := S + S with hT
  set K := AddAction.stabilizer G (T : Set G) with hK
  have hdisj : Disjoint T S := by
    rw [Finset.disjoint_left]
    intro z hz hzS
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    exact hS x hx y hy hzS
  have hTS : T.card + S.card ≤ Nat.card G := by
    rw [← Finset.card_union_of_disjoint hdisj, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have hSK : S.card ≤ ((S : Set G) + (K : Set G)).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (Set.subset_add_left _ K.zero_mem) (Set.toFinite _)
  have hkn := add_kneser hSne hSne
  rw [← hT, ← hK] at hkn
  refine ⟨K, by omega, S.image (QuotientAddGroup.mk : G → G ⧸ K), ?_,
    fun x hx => Finset.mem_image_of_mem _ hx, ?_⟩
  · rintro u hu v hv huv
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv huv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    obtain ⟨z, hz, hzxy⟩ := huv
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq] at hzxy
    have hg := AddAction.mem_stabilizer_iff.mp (K.neg_mem hzxy)
    have hmem : (-(-z + (x + y))) +ᵥ (x + y) ∈ (-(-z + (x + y))) +ᵥ (T : Set G) :=
      Set.vadd_mem_vadd_set (Finset.mem_coe.mpr (Finset.add_mem_add hx hy))
    have hz' : (-(-z + (x + y))) +ᵥ (x + y) = z := by
      rw [vadd_eq_add]
      abel
    rw [hg, hz'] at hmem
    exact Finset.disjoint_left.mp hdisj (Finset.mem_coe.mp hmem) hz
  · rw [mul_comm]
    refine Finset.card_le_mul_card_image S _ fun b hb => ?_
    obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp hb
    rw [← Set.ncard_coe_finset, ← SetLike.coe_sort_coe, Nat.card_coe_set_eq,
      ← Set.ncard_vadd_set x₀ (K : Set G)]
    refine Set.ncard_le_ncard (fun x hx => ?_) (Set.toFinite _)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
    obtain ⟨-, hx⟩ := hx
    rw [eq_comm, QuotientAddGroup.eq] at hx
    exact ⟨-x₀ + x, hx, show x₀ + (-x₀ + x) = x by rw [add_neg_cancel_left]⟩

/-- **Green–Ruzsa, Proposition 5.3 (Diananda–Yap), types II and III.** If no prime congruent to
`2` modulo `3` divides `|G|`, then every sum-free set of `G` has at most `|G| / 3` elements. -/
private theorem three_mul_card_le {n : ℕ} :
    ∀ (G : Type*) [AddCommGroup G] [Finite G], Nat.card G = n →
      (∀ q : ℕ, q.Prime → q % 3 = 2 → ¬ q ∣ n) →
      ∀ S : Finset G, IsSumFreeSet (S : Set G) → 3 * S.card ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hn hq S hS
    by_contra hlt
    push Not at hlt
    have hn3 : n % 3 ≠ 2 := fun h => by
      obtain ⟨q, hqp, hq3, hqn⟩ := exists_prime_dvd_of_mod_three_eq_two h
      exact hq q hqp hq3 hqn
    obtain ⟨K, hK, B, hB, -, hSB⟩ := exists_addSubgroup S hS
    have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
    have hpos : 0 < n := hn ▸ Nat.card_pos
    have hK2 : 2 ≤ Nat.card K := by omega
    have hm : Nat.card (G ⧸ K) < n := by
      rw [← hn, hcard]
      have : 0 < Nat.card (G ⧸ K) := Nat.card_pos
      nlinarith
    have hdvd : Nat.card (G ⧸ K) ∣ n := hn ▸ AddSubgroup.card_quotient_dvd_card K
    have hB3 := ih _ hm (G ⧸ K) rfl (fun q hqp hq3 hqm => hq q hqp hq3 (hqm.trans hdvd)) B hB
    rw [hn] at hcard
    have : 3 * S.card ≤ n := by
      rw [hcard]
      calc 3 * S.card ≤ 3 * (B.card * Nat.card K) := by omega
        _ ≤ Nat.card (G ⧸ K) * Nat.card K := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ hB3
    omega

/-- A sum-free subset of `ZMod p`, `p = 3k + 2` prime, with at least `k + 1` elements is a
dilate of the middle third `{k + 1, …, 2k + 1}` (Green–Ruzsa, end of the proof of Lemma 5.6,
via Vosper's theorem). -/
private theorem exists_dilate_middle {p k : ℕ} [hp : Fact p.Prime] (hpk : p = 3 * k + 2)
    (B : Finset (ZMod p)) (hB : IsSumFreeSet (B : Set (ZMod p))) (hcard : k + 1 ≤ B.card) :
    ∃ c : ZMod p, ∀ b ∈ B, (c * b).val ∈ Finset.Icc (k + 1) (2 * k + 1) := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- `p = 2`: every element of `B` is nonzero, hence equal to `1`.
    refine ⟨1, fun b hb => ?_⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hB 0 hb 0 hb (by simpa using hb)
    have hlt := ZMod.val_lt b
    have hne : b.val ≠ 0 := (ZMod.val_ne_zero b).mpr hb0
    rw [one_mul, Finset.mem_Icc]
    omega
  -- The sumset `B + B` misses `B`, so Cauchy–Davenport forces `|B| = k + 1`.
  have hdisj : Disjoint (B + B) B := by
    rw [Finset.disjoint_left]
    intro z hz hzB
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    exact hB x hx y hy hzB
  have hsum : (B + B).card + B.card ≤ p := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (ZMod.card p)
  have hcd := ZMod.cauchy_davenport hp.out hBne hBne
  have hB1 : B.card = k + 1 := by omega
  have hBB : (B + B).card = B.card + B.card - 1 := by omega
  have hne : B + B ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, ZMod.card] at hsum
    omega
  obtain hmin | ⟨hfull, -⟩ | ⟨d, a, -, ⟨-, hAP⟩, -⟩ := (vosper_eq_iff B B hBne hBne hne).mp hBB
  · rw [min_self] at hmin
    omega
  · omega
  -- `B = {a, a + d, …, a + k d}`.
  have mem_iff (x : ZMod p) : x ∈ B ↔ ∃ n : ℕ, n < k + 1 ∧ x = a + n • d := by
    rw [← Finset.mem_coe, hAP, hB1]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
  have hd : d ≠ 0 := by
    rintro rfl
    have hsub : B ⊆ {a} := fun x hx => by
      obtain ⟨n, -, rfl⟩ := (mem_iff x).mp hx
      simp
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  have mem (n : ℕ) (hn : n < k + 1) : a + (n : ZMod p) * d ∈ B :=
    (mem_iff _).mpr ⟨n, hn, by rw [nsmul_eq_mul]⟩
  -- The first term is `(k + 1) d`.
  set v := (a * d⁻¹).val with hv
  have ha : a = (v : ZMod p) * d := by
    rw [hv, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hd]
  have hvp : v < p := ZMod.val_lt _
  have hvk : v = k + 1 := by
    by_contra hvk
    rcases Nat.lt_or_gt_of_ne hvk with hlt | hgt
    · -- `a + a = a + v d` lies in `B`.
      refine hB a (by simpa using mem 0 (by omega)) a (by simpa using mem 0 (by omega))
        (Finset.mem_coe.mpr ?_)
      convert mem v (by omega) using 1
      rw [← ha]
    · -- With `w = p - v`, `(a + i₁ d) + (a + i₂ d) = a` for `i₁ + i₂ = w`.
      have hx := mem (min (p - v) k) (by omega)
      have hy := mem (p - v - min (p - v) k) (by omega)
      refine hB _ hx _ hy (Finset.mem_coe.mpr ?_)
      convert mem 0 (by omega) using 1
      have hw : ((min (p - v) k : ℕ) : ZMod p) + ((p - v - min (p - v) k : ℕ) : ZMod p) =
          ((p - v : ℕ) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
      have hpv : (v : ZMod p) + ((p - v : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, Nat.add_sub_cancel' hvp.le, ZMod.natCast_self]
      calc a + (min (p - v) k : ℕ) * d + (a + (p - v - min (p - v) k : ℕ) * d)
          = a + ((v : ZMod p) + ((min (p - v) k : ℕ) : ZMod p) +
              ((p - v - min (p - v) k : ℕ) : ZMod p)) * d := by rw [ha]; ring
        _ = a := by rw [add_assoc, hw, hpv, zero_mul, add_zero]
        _ = a + ((0 : ℕ) : ZMod p) * d := by simp
  refine ⟨d⁻¹, fun b hb => ?_⟩
  obtain ⟨n, hn, rfl⟩ := (mem_iff b).mp hb
  have : d⁻¹ * (a + n • d) = ((k + 1 + n : ℕ) : ZMod p) := by
    rw [nsmul_eq_mul, ha, hvk, ← add_mul, mul_comm, mul_assoc, mul_inv_cancel₀ hd, mul_one]
    push_cast
    ring
  rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Finset.mem_Icc]
  omega

end exists_addMonoidHom_zmod_of_large_sumFree

open exists_addMonoidHom_zmod_of_large_sumFree in
/-- **Green–Ruzsa structure lemma.** Let $G$ be a finite abelian group of type $\mathrm{I}(p)$ and
let $k$ be a natural number with $p = 3k + 2$. If $A \subseteq G$ is sum-free and
$|A| > \left(\frac{1}{3} + \frac{1}{3(p + 1)}\right)|G|$, then there is a group homomorphism
$\psi : G \to \mathbb{Z}_p$ with $\psi(a) \in \{k + 1, \dots, 2k + 1\}$ for every $a \in A$,
where $\mathbb{Z}_p$ is identified with $\{0, 1, \dots, p - 1\}$.

Source: Nathanaël Hassler and Andrew Treglown, *Notes on Sum-Free Sets in Abelian Groups*,
INTEGERS 26 (2026), Article A97, Lemma 2 (`integers-2026-A97-lem-2`). -/
public theorem exists_addMonoidHom_zmod_of_large_sumFree {G : Type*} [AddCommGroup G]
    [Fintype G] {p k : ℕ} (hG : IsTypeOneGroup G p) (hpk : p = 3 * k + 2) {A : Set G}
    (hA : IsSumFreeSet A)
    (hcard : ((1 : ℝ) / 3 + 1 / (3 * (p + 1))) * Fintype.card G < A.ncard) :
    ∃ ψ : G →+ ZMod p, ∀ a ∈ A, (ψ a).val ∈ Finset.Icc (k + 1) (2 * k + 1) := by
  classical
  have : Fact p.Prime := ⟨hG.1⟩
  set n := Fintype.card G with hn
  set S := A.toFinset with hSdef
  have hSA : (S : Set G) = A := Set.coe_toFinset A
  have hScard : S.card = A.ncard := (Set.ncard_eq_toFinset_card' A).symm
  -- Clear denominators: `(p + 2) n < 3 (p + 1) |S|`.
  have hlt : (p + 2) * n < 3 * (p + 1) * S.card := by
    have hp1 : (0 : ℝ) < 3 * (p + 1) := by positivity
    have key : ((1 : ℝ) / 3 + 1 / (3 * (p + 1))) * n * (3 * (p + 1)) = (p + 2) * n := by
      field_simp
      ring
    rw [← hScard] at hcard
    have h := mul_lt_mul_of_pos_right hcard hp1
    rw [key] at h
    exact_mod_cast (by linarith : ((p + 2) * n : ℝ) < 3 * (p + 1) * S.card)
  obtain ⟨K, hK, B, hB, hSmem, hSB⟩ := exists_addSubgroup S (hSA ▸ hA)
  have hcardG : Nat.card G = n := Nat.card_eq_fintype_card
  have hcardQ := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
  rw [hcardG] at hK hcardQ
  set m := Nat.card (G ⧸ K) with hm
  have hKpos : 0 < Nat.card K := Nat.card_pos
  -- The quotient has order at most `p`.
  have hmp : m ≤ p := by
    have h1 : (p + 2) * n < (p + 1) * (n + Nat.card K) := by nlinarith
    have h2 : m * Nat.card K < (p + 1) * Nat.card K := by nlinarith
    have := Nat.lt_of_mul_lt_mul_right h2
    omega
  -- It has order exactly `p`, since otherwise Diananda–Yap bounds `|B|` by `m / 3`.
  have hmp' : m = p := by
    by_contra hne
    have hq : ∀ q : ℕ, q.Prime → q % 3 = 2 → ¬ q ∣ m := by
      intro q hqp hq3 hqm
      have hqn : q ∣ n := hqm.trans ⟨Nat.card K, hcardQ⟩
      have hpq := hG.2.2.2 q hqp hq3 (by rwa [← hn])
      have hqle := Nat.le_of_dvd Nat.card_pos hqm
      omega
    have hB3 := three_mul_card_le (G ⧸ K) rfl hq B hB
    have : 3 * S.card ≤ n := by
      rw [hcardQ]
      calc 3 * S.card ≤ 3 * (B.card * Nat.card K) := by omega
        _ ≤ m * Nat.card K := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ hB3
    nlinarith
  -- `B` has at least `k + 1` elements.
  have hBk : k + 1 ≤ B.card := by
    by_contra hBk
    push Not at hBk
    have h1 : (p + 2) * (p * Nat.card K) < 3 * (p + 1) * (B.card * Nat.card K) := by
      rw [← hmp', ← hcardQ]
      calc (m + 2) * n < 3 * (m + 1) * S.card := by rw [hmp']; exact hlt
        _ ≤ 3 * (m + 1) * (B.card * Nat.card K) := Nat.mul_le_mul_left _ hSB
    have h2 : (p + 2) * p < 3 * (p + 1) * B.card := by
      have := Nat.lt_of_mul_lt_mul_right (a := Nat.card K) (by
        calc (p + 2) * p * Nat.card K = (p + 2) * (p * Nat.card K) := by ring
          _ < 3 * (p + 1) * (B.card * Nat.card K) := h1
          _ = 3 * (p + 1) * B.card * Nat.card K := by ring)
      exact this
    subst hpk
    nlinarith
  -- Identify the quotient with `ZMod p` and dilate.
  have : IsAddCyclic (G ⧸ K) := isAddCyclic_of_prime_card hmp'
  let e : (G ⧸ K) ≃+ ZMod p := addEquivOfAddCyclicCardEq (hmp'.trans (Nat.card_zmod p).symm)
  have hB' : IsSumFreeSet ((B.image e : Finset (ZMod p)) : Set (ZMod p)) := by
    rintro _ hx _ hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy hxy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    obtain ⟨z, hz, hzxy⟩ := hxy
    rw [← map_add, e.injective.eq_iff] at hzxy
    exact hB x hx y hy (hzxy ▸ hz)
  have hcard' : k + 1 ≤ (B.image e).card := by
    rwa [Finset.card_image_of_injective _ e.injective]
  obtain ⟨c, hc⟩ := exists_dilate_middle hpk _ hB' hcard'
  refine ⟨(AddMonoidHom.mulLeft c).comp (e.toAddMonoidHom.comp (QuotientAddGroup.mk' K)),
    fun a ha => ?_⟩
  apply hc
  exact Finset.mem_image_of_mem e (hSmem a (Set.mem_toFinset.mpr ha))

end MetaMathlibExt
