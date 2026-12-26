/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.Multinomial
public import Mathlib.Order.Partition.Finpartition
import MathlibExt.Combinatorics.Finpartition.Card
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Joint-cumulant coordinates for haplotype frequencies

For positive normalized frequencies on the binary haplotypes of `M` loci, the joint cumulants of
the locus indicators reparametrize the frequencies.

## Proof

* **Removing a block.** For a partition `P` of `s` and a block `C`, `P.avoid C` partitions `s \ C`
  with the other blocks, and adding the block back recovers `P`. Summing over partitions with a
  distinguished block is therefore summing over proper subsets `w ⊂ s` and partitions of `w`.
* **One step of the moment-cumulant formula.** For `a ∈ s`, summing `κ(B) m(s \ B)` over the sets
  `B ⊆ s` containing `a` counts every partition `P` of `s` with the weight
  `μ(|P|) + (|P| - 1) μ(|P| - 1)`, where `μ(k) = (-1)^(k-1) (k-1)!`; this is `1` for the
  one-block partition and `0` otherwise, so the sum is `m(s)` (when `m(∅) = 1`).
* **The moment-cumulant formula** `∑_P ∏_{b ∈ P} κ(b) = m(s)` follows by strong induction, through
  the same block decomposition at a point `a ∈ s`.
* **Independence.** If the moments factor across two disjoint groups of loci, the recursion
  above shows, by induction, that every cumulant of a set meeting both groups vanishes.

## References

* B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via hierarchical
  linkage disequilibrium in haplotype association studies", Biometrical Journal (2019), Lemma 1
  and Equations (2)–(3), https://doi.org/10.1002/bimj.201800053.
-/

@[expose] public section

namespace WantedExt.Biology.JointCumulantReparametrizationWanted

open Finset ProbabilityTheory

/-- A binary haplotype on `M` loci: the allele, coded `true` or `false`, at each locus. -/
abbrev Haplotype (M : ℕ) := Fin M → Bool

/-- The allele count at a locus in a vector of haplotype-category counts. -/
def alleleCount {M : ℕ} (x : Haplotype M → ℕ) (i : Fin M) : ℕ :=
  ∑ h, x h * (h i).toNat

/-- The mixed allele moment under the haplotype frequency vector. -/
noncomputable def moment {M : ℕ} (θ : Haplotype M → ℝ) (s : Finset (Fin M)) : ℝ :=
  ∑ h, θ h * ∏ i ∈ s, (if h i then (1 : ℝ) else 0)

/-- Ordinary joint cumulants, with partitions of distinct locus indices. -/
noncomputable def cumulant {M : ℕ} (θ : Haplotype M → ℝ) (s : Finset (Fin M)) : ℝ :=
  ∑ p : Finpartition s,
    (-1 : ℝ) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : ℝ) *
      ∏ b ∈ p.parts, moment θ b

/-- For a function `δ` on locus sets and a locus set `s`, the partition polynomial: the sum,
over all partitions of `s` into nonempty blocks, of the product of `δ` over the blocks. -/
noncomputable def momentOfCumulants {M : ℕ} (δ : Finset (Fin M) → ℝ)
    (s : Finset (Fin M)) : ℝ :=
  ∑ p : Finpartition s, ∏ b ∈ p.parts, δ b

/-- For a function `δ` on locus sets and a haplotype `h`, the inclusion-exclusion sum, over the
subsets `t` of the loci where `h` carries the allele coded `false`, of $(-1)^{|t|}$ times
$\mathrm{momentOfCumulants}(\delta)$ at the union of `t` with the loci where `h` carries the allele
coded `true`. -/
noncomputable def frequencyOfCumulants {M : ℕ} (δ : Finset (Fin M) → ℝ)
    (h : Haplotype M) : ℝ :=
  ∑ t ∈ (univ.filter fun i => h i = false).powerset,
    (-1 : ℝ) ^ t.card * momentOfCumulants δ ((univ.filter fun i => h i = true) ∪ t)

/-- For a function `δ` on locus sets and a locus set `s`, the sum, over the partitions of `s`
into at least two nonempty blocks, of the product of `δ` over the blocks. -/
noncomputable def lowerOrderRemainder {M : ℕ} (δ : Finset (Fin M) → ℝ)
    (s : Finset (Fin M)) : ℝ :=
  ∑ p : Finpartition s with 1 < p.parts.card, ∏ b ∈ p.parts, δ b


namespace Impl

variable {α : Type*} [DecidableEq α]

/-! ### Partitions with a distinguished block -/

private lemma top_parts {s : Finset α} (hs : s.Nonempty) : (⊤ : Finpartition s).parts = {s} := by
  have hsub : (⊤ : Finpartition s).parts ⊆ {s} := Finpartition.parts_top_subset s
  have hne : (⊤ : Finpartition s).parts.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finpartition.parts_eq_empty_iff, Finset.bot_eq_empty]
    exact hs.ne_empty
  exact (Finset.Nonempty.subset_singleton_iff hne).1 hsub

private lemma avoid_parts {s : Finset α} (P : Finpartition s) {C : Finset α}
    (hC : C ∈ P.parts) : (P.avoid C).parts = P.parts.erase C := by
  ext c
  rw [Finpartition.mem_avoid, Finset.mem_erase]
  constructor
  · rintro ⟨d, hd, hdC, rfl⟩
    have hne : d ≠ C := by rintro rfl; exact hdC le_rfl
    have hdj : Disjoint d C := P.disjoint hd hC hne
    rw [Finset.sdiff_eq_self_of_disjoint hdj]
    exact ⟨hne, hd⟩
  · rintro ⟨hne, hc⟩
    have hdisj : Disjoint c C := P.disjoint hc hC hne
    exact ⟨c, hc, fun hle => P.ne_bot hc (hdisj.eq_bot_of_le hle),
      Finset.sdiff_eq_self_of_disjoint hdisj⟩

private lemma sigma_mk_eq {w w' : Finset α} (Q : Finpartition w) (Q' : Finpartition w')
    (h : w = w') (hp : Q.parts = Q'.parts) :
    (⟨w, Q⟩ : Σ w : Finset α, Finpartition w) = ⟨w', Q'⟩ := by
  subst h
  congr 1
  exact Finpartition.ext hp

/-- Summing over partitions of `s` with a distinguished block is summing over proper subsets
`w ⊂ s` and partitions of `w`, the distinguished block being `s \ w`. -/
private lemma sum_parts_sum {R : Type*} [AddCommMonoid R] (s : Finset α)
    (F : Finset (Finset α) → Finset α → R) :
    ∑ P : Finpartition s, ∑ C ∈ P.parts, F (P.parts.erase C) C =
      ∑ w ∈ s.powerset.filter (· ≠ s), ∑ Q : Finpartition w, F Q.parts (s \ w) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨s \ x.2, x.1.avoid x.2⟩)
    (fun y hy => ⟨y.2.extend (b := s \ y.1) (c := s) ?_ disjoint_sdiff_self_right ?_, s \ y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · obtain ⟨hy1, -⟩ := Finset.mem_sigma.1 hy
    rw [Finset.mem_filter, Finset.mem_powerset] at hy1
    rw [Ne, Finset.bot_eq_empty, Finset.sdiff_eq_empty_iff_subset]
    exact fun h => hy1.2 (Finset.Subset.antisymm hy1.1 h)
  · obtain ⟨hy1, -⟩ := Finset.mem_sigma.1 hy
    rw [Finset.mem_filter, Finset.mem_powerset] at hy1
    exact Finset.union_sdiff_of_subset hy1.1
  · rintro ⟨P, C⟩ hx
    obtain ⟨-, hC⟩ := Finset.mem_sigma.1 hx
    refine Finset.mem_sigma.2 ⟨?_, Finset.mem_univ _⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.sdiff_subset, fun h => ?_⟩
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hC
    have hxs : x ∈ s := P.le hC hx
    rw [← h] at hxs
    exact (Finset.mem_sdiff.1 hxs).2 hx
  · rintro ⟨w, Q⟩ hy
    exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, by simp⟩
  · rintro ⟨P, C⟩ hx
    obtain ⟨-, hC⟩ := Finset.mem_sigma.1 hx
    have hCs : C ⊆ s := P.le hC
    refine Sigma.ext (Finpartition.ext ?_) (heq_of_eq ?_)
    · simp only [Finpartition.extend_parts, avoid_parts P hC, Finset.sdiff_sdiff_eq_self hCs,
        Finset.insert_erase hC]
    · exact Finset.sdiff_sdiff_eq_self hCs
  · rintro ⟨w, Q⟩ hy
    obtain ⟨hy1, -⟩ := Finset.mem_sigma.1 hy
    rw [Finset.mem_filter, Finset.mem_powerset] at hy1
    have hb : s \ w ∈ (Q.extend (b := s \ w) (c := s) (by
        rw [Ne, Finset.bot_eq_empty, Finset.sdiff_eq_empty_iff_subset]
        exact fun h => hy1.2 (Finset.Subset.antisymm hy1.1 h)) disjoint_sdiff_self_right
        (Finset.union_sdiff_of_subset hy1.1)).parts := by simp
    refine sigma_mk_eq _ _ (Finset.sdiff_sdiff_eq_self hy1.1) ?_
    rw [avoid_parts _ hb, Finpartition.extend_parts, Finset.erase_insert]
    intro hmem
    have hle := Q.le hmem
    have hne := Q.ne_bot hmem
    exact hne (Finset.disjoint_of_subset_right hle disjoint_sdiff_self_left |>.eq_bot_of_le le_rfl)
  · rintro ⟨P, C⟩ hx
    obtain ⟨-, hC⟩ := Finset.mem_sigma.1 hx
    simp only
    rw [avoid_parts P hC, Finset.sdiff_sdiff_eq_self (P.le hC)]

/-- Exactly one block of a partition of `s` contains a point `a ∈ s`. -/
private lemma sum_parts_ite_mem {R : Type*} [AddCommMonoid R] {s : Finset α} (P : Finpartition s)
    {a : α} (ha : a ∈ s) (g : Finset α → R) :
    ∑ C ∈ P.parts, (if a ∈ C then g C else 0) = g (P.part a) := by
  rw [Finset.sum_eq_single_of_mem (P.part a) (P.part_mem.2 ha)]
  · rw [ite_eq_left (P.mem_part_self.2 ha)]
  · intro C hC hne
    rw [ite_eq_right]
    intro haC
    exact hne (P.part_eq_of_mem hC haC).symm

private lemma card_filter_not_mem {s : Finset α} (P : Finpartition s) {a : α} (ha : a ∈ s) :
    (P.parts.filter fun C => a ∉ C).card = P.parts.card - 1 := by
  have h1 : (P.parts.filter fun C => a ∈ C) = {P.part a} := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hC, haC⟩; exact (P.part_eq_of_mem hC haC).symm
    · rintro rfl; exact ⟨P.part_mem.2 ha, P.mem_part_self.2 ha⟩
  have h2 := Finset.card_filter_add_card_filter_not (s := P.parts) (fun C => a ∈ C)
  rw [h1, Finset.card_singleton] at h2
  omega

/-- **Block decomposition.** For `a ∈ s`, the sum over partitions of `s` of the product of `δ`
over the blocks splits by the block containing `a`. -/
private lemma sum_prod_parts (s : Finset α) {a : α} (ha : a ∈ s) (δ : Finset α → ℝ) :
    ∑ P : Finpartition s, ∏ b ∈ P.parts, δ b =
      ∑ w ∈ s.powerset.filter (fun w => a ∉ w),
        δ (s \ w) * ∑ Q : Finpartition w, ∏ b ∈ Q.parts, δ b := by
  have h1 : ∀ P : Finpartition s, ∏ b ∈ P.parts, δ b =
      ∑ C ∈ P.parts, (if a ∈ C then δ C * ∏ b ∈ P.parts.erase C, δ b else 0) := fun P => by
    rw [sum_parts_ite_mem P ha (fun C => δ C * ∏ b ∈ P.parts.erase C, δ b),
      Finset.mul_prod_erase _ _ (P.part_mem.2 ha)]
  rw [Finset.sum_congr rfl fun P _ => h1 P,
    sum_parts_sum s (fun Qp C => if a ∈ C then δ C * ∏ b ∈ Qp, δ b else 0),
    Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.mem_powerset] at hw
  by_cases haw : a ∈ w
  · have hne : w ≠ s ∨ True := Or.inr trivial
    simp only [haw, not_true_eq_false, ↓reduceIte, Finset.mem_sdiff, and_false,
      Finset.sum_const_zero, ite_self]
  · have hws : w ≠ s := fun h => haw (h ▸ ha)
    have has : a ∈ s \ w := Finset.mem_sdiff.2 ⟨ha, haw⟩
    simp only [hws, ne_eq, not_false_eq_true, ↓reduceIte, has, haw, Finset.mul_sum]

/-! ### The moment-cumulant formula -/

/-- The weight `(-1)^(k-1) (k-1)!` of a partition into `k` blocks. -/
private noncomputable def mu (k : ℕ) : ℝ := (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ)

/-- The cumulant formula for an arbitrary function `m` on locus sets. -/
private noncomputable def cumOf (m : Finset α → ℝ) (s : Finset α) : ℝ :=
  ∑ p : Finpartition s, mu p.parts.card * ∏ b ∈ p.parts, m b

private lemma mu_add {n : ℕ} (hn : 1 ≤ n) :
    mu n + ((n - 1 : ℕ) : ℝ) * mu (n - 1) = if n = 1 then 1 else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases k with _ | k
  · simp [mu]
  · simp only [mu, Nat.add_sub_cancel, show k + 1 + 1 ≠ 1 by omega, ↓reduceIte,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    ring

private lemma sum_ite_card_one {s : Finset α} (hs : s.Nonempty) (g : Finpartition s → ℝ) :
    ∑ P : Finpartition s, (if P.parts.card = 1 then g P else 0) = g ⊤ := by
  rw [Finset.sum_eq_single (⊤ : Finpartition s)]
  · rw [ite_eq_left (by rw [top_parts hs, Finset.card_singleton])]
  · intro P _ hP
    rw [ite_eq_right]
    rwa [← Finpartition.eq_top_iff_card_parts_eq_one P hs]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **One step of the moment-cumulant formula.** -/
private lemma sum_cumOf_mul (m : Finset α → ℝ) (hm : m ∅ = 1) (s : Finset α) {a : α}
    (ha : a ∈ s) :
    ∑ B ∈ s.powerset.filter (fun B => a ∈ B), cumOf m B * m (s \ B) = m s := by
  have hs : s.Nonempty := ⟨a, ha⟩
  have hsplit : s.powerset.filter (fun B => a ∈ B) =
      insert s ((s.powerset.filter (· ≠ s)).filter fun B => a ∈ B) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert]
    constructor
    · rintro ⟨hB, haB⟩
      by_cases h : B = s
      · exact Or.inl h
      · exact Or.inr ⟨⟨hB, h⟩, haB⟩
    · rintro (rfl | ⟨⟨hB, -⟩, haB⟩)
      · exact ⟨subset_rfl, ha⟩
      · exact ⟨hB, haB⟩
  rw [hsplit, Finset.sum_insert (by simp), Finset.sdiff_self, hm, mul_one, Finset.sum_filter]
  -- the proper part, as a sum over partitions with a distinguished block
  have hprop : ∑ B ∈ s.powerset.filter (· ≠ s), (if a ∈ B then cumOf m B * m (s \ B) else 0) =
      ∑ P : Finpartition s, ∑ C ∈ P.parts,
        (if a ∉ C then mu (P.parts.erase C).card * (∏ b ∈ P.parts.erase C, m b) * m C
          else 0) := by
    rw [sum_parts_sum s (fun Qp C => if a ∉ C then mu Qp.card * (∏ b ∈ Qp, m b) * m C else 0)]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hw
    have hiff : a ∉ s \ w ↔ a ∈ w := by
      rw [Finset.mem_sdiff]; constructor
      · intro h; by_contra hw'; exact h ⟨ha, hw'⟩
      · rintro h ⟨-, h'⟩; exact h' h
    by_cases haw : a ∈ w
    · rw [ite_eq_left haw, cumOf, Finset.sum_mul]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [ite_eq_left (hiff.2 haw)]
    · rw [ite_eq_right haw]
      exact (Finset.sum_eq_zero fun Q _ => by rw [ite_eq_right (fun h => haw (hiff.1 h))]).symm
  rw [hprop, cumOf, ← Finset.sum_add_distrib]
  have hterm : ∀ P : Finpartition s,
      mu P.parts.card * ∏ b ∈ P.parts, m b + ∑ C ∈ P.parts,
        (if a ∉ C then mu (P.parts.erase C).card * (∏ b ∈ P.parts.erase C, m b) * m C else 0) =
      if P.parts.card = 1 then ∏ b ∈ P.parts, m b else 0 := by
    intro P
    have hC : ∀ C ∈ P.parts, (if a ∉ C then mu (P.parts.erase C).card *
        (∏ b ∈ P.parts.erase C, m b) * m C else 0) =
        if a ∉ C then mu (P.parts.card - 1) * ∏ b ∈ P.parts, m b else 0 := by
      intro C hC
      by_cases haC : a ∈ C
      · simp [haC]
      · rw [ite_eq_left haC, ite_eq_left haC, Finset.card_erase_of_mem hC, mul_assoc,
          mul_comm (∏ b ∈ P.parts.erase C, m b), Finset.mul_prod_erase _ _ hC]
    rw [Finset.sum_congr rfl hC, ← Finset.sum_filter, Finset.sum_const, card_filter_not_mem P ha,
      nsmul_eq_mul, ← mul_assoc, mul_comm ((P.parts.card - 1 : ℕ) : ℝ), ← add_mul,
      mul_comm (mu (P.parts.card - 1)), mu_add (Finpartition.one_le_card_parts_of_nonempty P hs)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun P _ => hterm P, sum_ite_card_one hs, top_parts hs,
    Finset.prod_singleton]

private lemma sum_compl (s : Finset α) {a : α} (ha : a ∈ s) (f : Finset α → Finset α → ℝ) :
    ∑ w ∈ s.powerset.filter (fun w => a ∉ w), f (s \ w) w =
      ∑ B ∈ s.powerset.filter (fun B => a ∈ B), f B (s \ B) := by
  refine Finset.sum_nbij' (fun w => s \ w) (fun B => s \ B) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_powerset] at hw ⊢
    exact ⟨Finset.sdiff_subset, Finset.mem_sdiff.2 ⟨ha, hw.2⟩⟩
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_powerset] at hB ⊢
    exact ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.1 h).2 hB.2⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_powerset] at hw
    exact Finset.sdiff_sdiff_eq_self hw.1
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_powerset] at hB
    exact Finset.sdiff_sdiff_eq_self hB.1
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_powerset] at hw
    rw [Finset.sdiff_sdiff_eq_self hw.1]

/-- **The moment-cumulant formula.** -/
private lemma sum_prod_cumOf (m : Finset α → ℝ) (hm : m ∅ = 1) (s : Finset α) :
    ∑ P : Finpartition s, ∏ b ∈ P.parts, cumOf m b = m s := by
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · have hP : ∀ P : Finpartition (∅ : Finset α), ∏ b ∈ P.parts, cumOf m b = 1 := fun P => by
      rw [P.parts_eq_empty_iff.2 Finset.bot_eq_empty.symm, Finset.prod_empty]
    rw [Finset.sum_congr rfl fun P _ => hP P, Finset.sum_const, Finset.card_univ,
      Finpartition.card_eq_bell, Finset.card_empty, Nat.bell_zero, hm]
    simp
  · rw [sum_prod_parts s ha]
    have hw : ∀ w ∈ s.powerset.filter (fun w => a ∉ w),
        cumOf m (s \ w) * ∑ Q : Finpartition w, ∏ b ∈ Q.parts, cumOf m b =
          cumOf m (s \ w) * m w := by
      intro w hw'
      rw [Finset.mem_filter, Finset.mem_powerset] at hw'
      rw [ih w (Finset.ssubset_iff_subset_ne.2 ⟨hw'.1, fun h => hw'.2 (h ▸ ha)⟩)]
    rw [Finset.sum_congr rfl hw, sum_compl s ha (fun B w => cumOf m B * m w)]
    exact sum_cumOf_mul m hm s ha

/-! ### Consequences of the moment-cumulant formula -/

private lemma cumOf_singleton (m : Finset α → ℝ) (i : α) : cumOf m {i} = m {i} := by
  have hs : ({i} : Finset α).Nonempty := Finset.singleton_nonempty i
  have hcard : ∀ P : Finpartition ({i} : Finset α), P.parts.card = 1 := fun P =>
    le_antisymm (P.card_parts_le_card.trans (Finset.card_singleton i).le)
      (Finpartition.one_le_card_parts_of_nonempty P hs)
  rw [cumOf, Finset.sum_eq_single (⊤ : Finpartition ({i} : Finset α))]
  · rw [top_parts hs, Finset.card_singleton, Finset.prod_singleton]
    simp [mu]
  · intro P _ hP
    exact absurd ((Finpartition.eq_top_iff_card_parts_eq_one P hs).2 (hcard P)) hP
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_filter_mem_insert (t : Finset α) {a : α} (ha : a ∉ t) (f : Finset α → ℝ) :
    ∑ B ∈ (insert a t).powerset.filter (fun B => a ∈ B), f B =
      ∑ w ∈ t.powerset, f (insert a w) := by
  refine (Finset.sum_nbij' (fun w => insert a w) (fun B => B.erase a) ?_ ?_ ?_ ?_ ?_).symm
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_powerset] at hw ⊢
    exact ⟨Finset.insert_subset_insert a hw, Finset.mem_insert_self a w⟩
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_powerset] at hB ⊢
    intro x hx
    have := hB.1 (Finset.mem_of_mem_erase hx)
    rcases Finset.mem_insert.1 this with rfl | h
    · exact absurd hx (Finset.notMem_erase _ _)
    · exact h
  · intro w hw
    simp only [Finset.mem_powerset] at hw
    exact Finset.erase_insert (fun h => ha (hw h))
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_powerset] at hB
    exact Finset.insert_erase hB.2
  · intro w _; rfl

omit [DecidableEq α] in
private lemma sum_powerset_singleton (j : α) (f : Finset α → ℝ) :
    ∑ w ∈ ({j} : Finset α).powerset, f w = f ∅ + f {j} := by
  classical
  have h := Finset.sum_powerset_insert (Finset.notMem_empty j) f
  rw [Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton, insert_empty_eq] at h
  exact h

private lemma cumOf_pair (m : Finset α → ℝ) (hm : m ∅ = 1) {i j : α} (hij : i ≠ j) :
    cumOf m {i, j} = m {i, j} - cumOf m {i} * cumOf m {j} := by
  have h := sum_cumOf_mul m hm {i, j} (Finset.mem_insert_self i {j})
  rw [sum_filter_mem_insert {j} (by simpa using hij), sum_powerset_singleton, insert_empty_eq,
    Finset.sdiff_self, hm, mul_one] at h
  have hd : ({i, j} : Finset α) \ {i} = {j} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · rintro rfl; exact ⟨Or.inr rfl, fun h => hij h.symm⟩
  rw [hd, ← cumOf_singleton m j] at h
  linarith

private lemma cumOf_triple (m : Finset α → ℝ) (hm : m ∅ = 1) {i j k : α} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    cumOf m {i, j, k} = m {i, j, k} - cumOf m {i} * m {j, k} - cumOf m {j} * m {i, k} -
      cumOf m {k} * m {i, j} + 2 * cumOf m {i} * cumOf m {j} * cumOf m {k} := by
  have h := sum_cumOf_mul m hm {i, j, k} (Finset.mem_insert_self i {j, k})
  have hi : i ∉ ({j, k} : Finset α) := by simp [hij, hik]
  have hj : j ∉ ({k} : Finset α) := by simpa using hjk
  rw [sum_filter_mem_insert {j, k} hi, Finset.sum_powerset_insert hj, sum_powerset_singleton,
    sum_powerset_singleton, insert_empty_eq, insert_empty_eq, Finset.sdiff_self, hm,
    mul_one] at h
  have d1 : ({i, j, k} : Finset α) \ {i} = {j, k} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), fun h => hij h.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), fun h => hik h.symm⟩
  have d2 : ({i, j, k} : Finset α) \ {i, k} = {j} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact absurd (Or.inl h1) h2
      · exact h1
      · exact absurd (Or.inr h1) h2
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), fun h => h.elim (fun h => hij h.symm) (fun h => hjk h)⟩
  have d3 : ({i, j, k} : Finset α) \ {i, j} = {k} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact absurd (Or.inl h1) h2
      · exact absurd (Or.inr h1) h2
      · exact h1
    · rintro rfl
      exact ⟨Or.inr (Or.inr rfl), fun h => h.elim (fun h => hik h.symm) (fun h => hjk h.symm)⟩
  rw [d1, d2, d3] at h
  have hij' := cumOf_pair m hm hij
  have hik' := cumOf_pair m hm hik
  rw [← cumOf_singleton m j, ← cumOf_singleton m k] at h
  linear_combination h - cumOf m {j} * hik' - cumOf m {k} * hij'

/-- **Cumulants of sets meeting two independent groups vanish.** -/
private lemma cumOf_eq_zero_of_mul (m : Finset α → ℝ) (hm : m ∅ = 1) {u v : Finset α}
    (huv : Disjoint u v) (hmul : ∀ A ⊆ u, ∀ B ⊆ v, m (A ∪ B) = m A * m B) :
    ∀ t : Finset α, t ⊆ u ∪ v → (t ∩ u).Nonempty → (t ∩ v).Nonempty → cumOf m t = 0 := by
  intro t
  induction t using Finset.strongInduction with
  | H t ih =>
  intro htuv ⟨a, hau⟩ htv
  have ha : a ∈ t := (Finset.mem_inter.1 hau).1
  have hau' : a ∈ u := (Finset.mem_inter.1 hau).2
  have htu_ne : t ∩ u ≠ t := by
    obtain ⟨x, hx⟩ := htv
    intro h
    have hxu : x ∈ u := by
      have := (Finset.mem_inter.1 hx).1
      rw [← h] at this
      exact (Finset.mem_inter.1 this).2
    exact Finset.disjoint_left.1 huv hxu (Finset.mem_inter.1 hx).2
  have hrec := sum_cumOf_mul m hm t ha
  have hsub : insert t ((t ∩ u).powerset.filter (fun B => a ∈ B)) ⊆
      t.powerset.filter (fun B => a ∈ B) := by
    intro B hB
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset] at hB
    rw [Finset.mem_filter, Finset.mem_powerset]
    rcases hB with rfl | ⟨hB, haB⟩
    · exact ⟨subset_rfl, ha⟩
    · exact ⟨hB.trans Finset.inter_subset_left, haB⟩
  rw [← Finset.sum_subset hsub ?_] at hrec
  · have hnot : t ∉ (t ∩ u).powerset.filter (fun B => a ∈ B) := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact fun h => htu_ne (Finset.Subset.antisymm Finset.inter_subset_left h.1)
    rw [Finset.sum_insert hnot, Finset.sdiff_self, hm, mul_one] at hrec
    have hsplit : ∀ B ∈ (t ∩ u).powerset.filter (fun B => a ∈ B),
        cumOf m B * m (t \ B) = cumOf m B * m ((t ∩ u) \ B) * m (t ∩ v) := by
      intro B hB
      rw [Finset.mem_filter, Finset.mem_powerset] at hB
      have hset : t \ B = ((t ∩ u) \ B) ∪ (t ∩ v) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro ⟨hxt, hxB⟩
          rcases Finset.mem_union.1 (htuv hxt) with hxu | hxv
          · exact Or.inl ⟨⟨hxt, hxu⟩, hxB⟩
          · exact Or.inr ⟨hxt, hxv⟩
        · rintro (⟨⟨hxt, -⟩, hxB⟩ | ⟨hxt, hxv⟩)
          · exact ⟨hxt, hxB⟩
          · refine ⟨hxt, fun hxB => ?_⟩
            exact Finset.disjoint_left.1 huv (Finset.mem_inter.1 (hB.1 hxB)).2 hxv
      rw [hset, hmul _ (Finset.sdiff_subset.trans Finset.inter_subset_right) _
        Finset.inter_subset_right, mul_assoc]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_mul, sum_cumOf_mul m hm (t ∩ u) hau] at hrec
    have ht : m t = m (t ∩ u) * m (t ∩ v) := by
      have hset : t = (t ∩ u) ∪ (t ∩ v) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 htuv]
      conv_lhs => rw [hset]
      exact hmul _ Finset.inter_subset_right _ Finset.inter_subset_right
    linarith
  · intro B hB hBnot
    rw [Finset.mem_filter, Finset.mem_powerset] at hB
    rw [Finset.mem_insert, not_or, Finset.mem_filter, Finset.mem_powerset] at hBnot
    have hBt : B ⊂ t := Finset.ssubset_iff_subset_ne.2 ⟨hB.1, hBnot.1⟩
    have hBv : (B ∩ v).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      refine hBnot.2 ⟨fun x hx => Finset.mem_inter.2 ⟨hB.1 hx, ?_⟩, hB.2⟩
      rcases Finset.mem_union.1 (htuv (hB.1 hx)) with hxu | hxv
      · exact hxu
      · have : x ∈ B ∩ v := Finset.mem_inter.2 ⟨hx, hxv⟩
        rw [hcon] at this
        exact absurd this (Finset.notMem_empty x)
    rw [ih B hBt (hB.1.trans htuv) ⟨a, Finset.mem_inter.2 ⟨hB.2, hau'⟩⟩ hBv, zero_mul]

/-- The cumulant of a nonempty set is its moment minus the sum over its partitions into at least
two blocks. -/
private lemma cumOf_eq_sub (m : Finset α → ℝ) (hm : m ∅ = 1) {s : Finset α} (hs : s.Nonempty) :
    cumOf m s = m s -
      ∑ p : Finpartition s with 1 < p.parts.card, ∏ b ∈ p.parts, cumOf m b := by
  have h := sum_prod_cumOf m hm s
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Finpartition s =>
    1 < p.parts.card)] at h
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : Finpartition s => ¬ 1 < p.parts.card),
      ∏ b ∈ p.parts, cumOf m b = cumOf m s := by
    rw [Finset.sum_eq_single (⊤ : Finpartition s)]
    · rw [top_parts hs, Finset.prod_singleton]
    · intro P hP hne
      rw [Finset.mem_filter] at hP
      exact absurd ((Finpartition.eq_top_iff_card_parts_eq_one P hs).2 (le_antisymm
        (not_lt.1 hP.2) (Finpartition.one_le_card_parts_of_nonempty P hs))) hne
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [top_parts hs, Finset.card_singleton]; exact lt_irrefl 1⟩) h
  rw [h2] at h
  linarith

/-! ### Haplotype moments and the one-trial multinomial law -/

section Haplotypes

variable {M : ℕ}

private lemma cumulant_eq (θ : Haplotype M → ℝ) : cumulant θ = cumOf (moment θ) := rfl

private lemma moment_empty (θ : Haplotype M → ℝ) (hθsum : ∑ h, θ h = 1) : moment θ ∅ = 1 := by
  simp [moment, hθsum]

private lemma multinomialReal_single (θ : Haplotype M → ℝ) (h : Haplotype M) :
    multinomialReal 1 θ (Pi.single h 1) = θ h := by
  have hsum : ∑ i, (Pi.single h 1 : Haplotype M → ℕ) i = 1 := by
    rw [Finset.sum_pi_single']; simp
  rw [multinomialReal, ite_eq_left hsum, Nat.multinomial_single, Nat.cast_one, one_mul,
    Fintype.prod_eq_single h (fun i hi => by rw [Pi.single_eq_of_ne hi, pow_zero]),
    Pi.single_eq_same, pow_one]

private lemma mem_piAntidiag_one (x : Haplotype M → ℕ) :
    x ∈ piAntidiag (univ : Finset (Haplotype M)) 1 ↔ ∃ h, Pi.single h 1 = x := by
  rw [mem_piAntidiag]
  constructor
  · rintro ⟨hx, -⟩
    obtain ⟨h, hh⟩ : ∃ h, x h ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero fun h _ => hcon h] at hx
      exact zero_ne_one hx
    have hx' : ∑ i, x i = 1 := hx
    have hle : x h ≤ 1 := hx ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ h)
    have h1 : x h = 1 := by omega
    refine ⟨h, funext fun h' => ?_⟩
    by_cases hh' : h' = h
    · subst hh'; rw [Pi.single_eq_same, h1]
    · rw [Pi.single_eq_of_ne hh']
      have hpair : x h + x h' ≤ ∑ i, x i := by
        rw [← Finset.sum_pair (Ne.symm hh')]
        exact Finset.sum_le_sum_of_subset (subset_univ _)
      omega
  · rintro ⟨h, rfl⟩
    exact ⟨by rw [Finset.sum_pi_single']; simp, fun i _ => mem_univ i⟩

private lemma piAntidiag_one :
    piAntidiag (univ : Finset (Haplotype M)) 1 = univ.image fun h => Pi.single h 1 := by
  ext x
  rw [mem_piAntidiag_one, Finset.mem_image]
  simp

private lemma alleleCount_single (h : Haplotype M) (i : Fin M) :
    alleleCount (Pi.single h 1) i = (h i).toNat := by
  rw [alleleCount, Fintype.sum_eq_single h (fun h' hh' => by rw [Pi.single_eq_of_ne hh', zero_mul]),
    Pi.single_eq_same, one_mul]

private lemma toNat_cast (b : Bool) : ((b.toNat : ℕ) : ℝ) = if b then 1 else 0 := by
  cases b <;> simp

/-- Moments as sums over the one-trial multinomial law. -/
private lemma moment_eq_sum (θ : Haplotype M → ℝ) (hθ : ∀ h, 0 ≤ θ h) (hθsum : ∑ h, θ h = 1)
    (s : Finset (Fin M)) :
    moment θ s = ∑ x ∈ piAntidiag (univ : Finset (Haplotype M)) 1,
      (multinomial 1 θ hθ hθsum x).toReal * ∏ i ∈ s, (alleleCount x i : ℝ) := by
  rw [piAntidiag_one, Finset.sum_image (fun h _ h' _ hhh' => by
    have := congrFun hhh' h
    rw [Pi.single_eq_same] at this
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at this
    exact one_ne_zero this)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [multinomial_apply, multinomialReal_single, ENNReal.toReal_ofReal (hθ h)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [alleleCount_single, toNat_cast]

/-- Integrals against the one-trial multinomial law are finite sums. -/
private lemma integral_eq_sum (θ : Haplotype M → ℝ) (hθ : ∀ h, 0 ≤ θ h) (hθsum : ∑ h, θ h = 1)
    (f : (Haplotype M → ℕ) → ℝ) :
    ∫ x, f x ∂(multinomial 1 θ hθ hθsum).toMeasure =
      ∑ x ∈ piAntidiag (univ : Finset (Haplotype M)) 1,
        (multinomial 1 θ hθ hθsum x).toReal * f x := by
  set p := multinomial 1 θ hθ hθsum
  set S := piAntidiag (univ : Finset (Haplotype M)) 1
  have hzero : ∀ x ∉ S, p x = 0 := fun x hx => by
    rw [multinomial_apply, multinomialReal_of_notMem hx, ENNReal.ofReal_zero]
  have hsupp : p.support ⊆ ⋃ x ∈ S, ({x} : Set (Haplotype M → ℕ)) := by
    intro x hx
    rw [PMF.mem_support_iff] at hx
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_right']
    by_contra hS
    exact hx (hzero x hS)
  have hint : MeasureTheory.Integrable f p.toMeasure := by
    rw [← PMF.restrict_toMeasure_support p]
    refine MeasureTheory.IntegrableOn.mono_set ?_ hsupp
    rw [MeasureTheory.integrableOn_finset_iUnion]
    intro x _
    exact MeasureTheory.integrableOn_singleton
  rw [PMF.integral_eq_tsum p f hint, tsum_eq_sum (s := S) (fun x hx => by
    rw [hzero x hx, ENNReal.toReal_zero, zero_smul])]
  simp only [smul_eq_mul]

/-- **Independence factors the moments.** -/
private lemma moment_union_of_indep (θ : Haplotype M → ℝ) (hθ : ∀ h, 0 ≤ θ h)
    (hθsum : ∑ h, θ h = 1) {u v : Finset (Fin M)} (huv : Disjoint u v)
    (hind : IndepFun (fun x (i : u) => alleleCount x i) (fun x (i : v) => alleleCount x i)
      (multinomial 1 θ hθ hθsum).toMeasure)
    {A B : Finset (Fin M)} (hA : A ⊆ u) (hB : B ⊆ v) :
    moment θ (A ∪ B) = moment θ A * moment θ B := by
  set μ := (multinomial 1 θ hθ hθsum).toMeasure
  set f : (u → ℕ) → ℝ := fun w => ∏ i : u, if (i : Fin M) ∈ A then (w i : ℝ) else 1 with hf
  set g : (v → ℕ) → ℝ := fun w => ∏ i : v, if (i : Fin M) ∈ B then (w i : ℝ) else 1 with hg
  have hprod : ∀ (C D : Finset (Fin M)) (hCD : C ⊆ D) (F : Fin M → ℝ),
      ∏ i : D, (if (i : Fin M) ∈ C then F i else 1) = ∏ i ∈ C, F i := by
    intro C D hCD F
    rw [Finset.prod_coe_sort D (fun i => if i ∈ C then F i else 1), Finset.prod_ite_mem,
      Finset.inter_eq_right.2 hCD]
  have hfx : ∀ x, f (fun i : u => alleleCount x i) = ∏ i ∈ A, (alleleCount x i : ℝ) := fun x =>
    hprod A u hA (fun i => (alleleCount x i : ℝ))
  have hgx : ∀ x, g (fun i : v => alleleCount x i) = ∏ i ∈ B, (alleleCount x i : ℝ) := fun x =>
    hprod B v hB (fun i => (alleleCount x i : ℝ))
  have hdisj : Disjoint A B :=
    Finset.disjoint_of_subset_left hA (Finset.disjoint_of_subset_right hB huv)
  have hmom : ∀ C, moment θ C = ∫ x, ∏ i ∈ C, (alleleCount x i : ℝ) ∂μ := fun C => by
    rw [integral_eq_sum θ hθ hθsum, moment_eq_sum θ hθ hθsum]
  set U : (Haplotype M → ℕ) → (u → ℕ) := fun x i => alleleCount x i with hUdef
  set V : (Haplotype M → ℕ) → (v → ℕ) := fun x i => alleleCount x i with hVdef
  have hU : Measurable U := measurable_of_countable _
  have hV : Measurable V := measurable_of_countable _
  have key := hind.integral_comp_mul_comp hU.aemeasurable hV.aemeasurable
    (measurable_of_countable f).aestronglyMeasurable
    (measurable_of_countable g).aestronglyMeasurable
  have h1 : ((f ∘ U) * (g ∘ V)) = fun x => ∏ i ∈ A ∪ B, (alleleCount x i : ℝ) := by
    funext x
    simp only [Pi.mul_apply, Function.comp_apply, hUdef, hVdef, hfx, hgx, Finset.prod_union hdisj]
  have h2 : (f ∘ U) = fun x => ∏ i ∈ A, (alleleCount x i : ℝ) := by
    funext x; simp only [Function.comp_apply, hUdef, hfx]
  have h3 : (g ∘ V) = fun x => ∏ i ∈ B, (alleleCount x i : ℝ) := by
    funext x; simp only [Function.comp_apply, hVdef, hgx]
  rw [h1, h2, h3] at key
  rw [hmom, hmom, hmom]
  exact key

/-- **Inclusion-exclusion recovers the frequencies.** -/
private lemma frequency_eq (θ : Haplotype M → ℝ) (h : Haplotype M) :
    ∑ t ∈ (univ.filter fun i => h i = false).powerset,
      (-1 : ℝ) ^ t.card * moment θ ((univ.filter fun i => h i = true) ∪ t) = θ h := by
  set T := univ.filter fun i => h i = true
  set Fs := univ.filter fun i => h i = false
  set ind : Haplotype M → Fin M → ℝ := fun h' i => if h' i then (1 : ℝ) else 0 with hind
  have hmom : ∀ t ∈ Fs.powerset, moment θ (T ∪ t) =
      ∑ h', θ h' * ((∏ i ∈ T, ind h' i) * ∏ i ∈ t, ind h' i) := by
    intro t ht
    rw [Finset.mem_powerset] at ht
    have hTt : Disjoint T t := by
      rw [Finset.disjoint_left]
      intro i hiT hit
      have h1 := (Finset.mem_filter.1 hiT).2
      have h2 := (Finset.mem_filter.1 (ht hit)).2
      rw [h1] at h2
      exact Bool.noConfusion h2
    simp only [moment, Finset.prod_union hTt, hind]
  rw [Finset.sum_congr rfl fun t ht => by rw [hmom t ht]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single h]
  · have hT : ∏ i ∈ T, ind h i = 1 :=
      Finset.prod_eq_one fun i hi => by simp [hind, (Finset.mem_filter.1 hi).2]
    have hterm : ∀ t ∈ Fs.powerset, (-1 : ℝ) ^ t.card * (θ h * ((∏ i ∈ T, ind h i) *
        ∏ i ∈ t, ind h i)) = if t = ∅ then θ h else 0 := by
      intro t ht
      rw [Finset.mem_powerset] at ht
      by_cases ht0 : t = ∅
      · subst ht0; simp [hT]
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 ht0
        have hfalse : h i = false := (Finset.mem_filter.1 (ht hi)).2
        rw [Finset.prod_eq_zero hi (by simp [hind, hfalse]), ite_eq_right ht0]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Fs.powerset ∅]
    simp
  · intro h' _ hne
    by_cases hT : ∀ i ∈ T, h' i = true
    · have hT1 : ∏ i ∈ T, ind h' i = 1 :=
        Finset.prod_eq_one fun i hi => by simp [hind, hT i hi]
      set X := Fs.filter fun i => h' i = true
      have hX : X.Nonempty := by
        by_contra hcon
        rw [Finset.not_nonempty_iff_eq_empty] at hcon
        apply hne
        funext i
        by_cases hi : h i = true
        · rw [hi]; exact hT i (Finset.mem_filter.2 ⟨mem_univ i, hi⟩)
        · rw [Bool.not_eq_true] at hi
          rw [hi]
          by_contra hi'
          rw [Bool.not_eq_false] at hi'
          have : i ∈ X := Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_univ i, hi⟩, hi'⟩
          rw [hcon] at this
          exact Finset.notMem_empty i this
      have hXF : X.powerset ⊆ Fs.powerset := Finset.powerset_mono.2 (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hXF ?_]
      · have hon : ∀ t ∈ X.powerset, (-1 : ℝ) ^ t.card * (θ h' * ((∏ i ∈ T, ind h' i) *
            ∏ i ∈ t, ind h' i)) = θ h' * (-1 : ℝ) ^ t.card := by
          intro t ht
          rw [Finset.mem_powerset] at ht
          have h1 : ∏ i ∈ t, ind h' i = 1 :=
            Finset.prod_eq_one fun i hi => by simp [hind, (Finset.mem_filter.1 (ht hi)).2]
          rw [hT1, h1]
          ring
        rw [Finset.sum_congr rfl hon, ← Finset.mul_sum]
        have hpow : ∑ t ∈ X.powerset, (-1 : ℝ) ^ t.card = 0 := by
          have := Finset.sum_powerset_neg_one_pow_card (x := X)
          rw [ite_eq_right (Finset.nonempty_iff_ne_empty.1 hX)] at this
          exact_mod_cast this
        rw [hpow, mul_zero]
      · intro t ht htX
        rw [Finset.mem_powerset] at ht htX
        obtain ⟨i, hit, hiX⟩ := Finset.not_subset.1 htX
        have hfalse : h' i = false := by
          by_contra hcon
          rw [Bool.not_eq_false] at hcon
          exact hiX (Finset.mem_filter.2 ⟨ht hit, hcon⟩)
        rw [Finset.prod_eq_zero hit (by simp [hind, hfalse])]
        ring
    · push Not at hT
      obtain ⟨i, hiT, hi⟩ := hT
      have hfalse : h' i = false := by simpa using hi
      have h0 : ∏ i ∈ T, ind h' i = 0 := Finset.prod_eq_zero hiT (by simp [hind, hfalse])
      exact Finset.sum_eq_zero fun t _ => by rw [h0]; ring
  · intro h; exact absurd (mem_univ _) h

end Haplotypes

end Impl

/-- **Joint-cumulant coordinates for nonnegative haplotype frequencies.** For nonnegative
frequencies `θ` on the binary haplotypes of `M` loci summing to `1`, with `law` the one-trial
multinomial law on category counts:
* the one-hot masses of `law` are the frequencies, and the allele-count moments under `law` are the
  binary-coordinate moments `moment θ`;
* the partition polynomial of the cumulants recovers every moment, and inclusion-exclusion recovers
  every frequency;
* the first three cumulants are the allele frequency, the covariance and the third-order formula;
* a cumulant vanishes if its loci split into two nonempty disjoint groups whose allele-count vectors
  are independent under `law`;
* every nonempty cumulant is its moment minus the sum over partitions into at least two blocks,
  and that sum depends only on the cumulants of nonempty proper subsets.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via
hierarchical linkage disequilibrium in haplotype association studies", Biometrical Journal
(2019), Lemma 1 and Equations (2)–(3), https://doi.org/10.1002/bimj.201800053, for positive
frequencies; the extension to nonnegative frequencies is derived here. -/
public theorem cumulant_reparametrization_of_nonneg (M : ℕ) (θ : Haplotype M → ℝ)
    (hθ : ∀ h, 0 ≤ θ h) (hθsum : ∑ h, θ h = 1) :
    let law := multinomial 1 θ hθ hθsum
    (∀ h : Haplotype M, law (Pi.single h 1) = ENNReal.ofReal (θ h)) ∧
    (∀ s : Finset (Fin M),
      moment θ s = ∑ x ∈ piAntidiag (univ : Finset (Haplotype M)) 1,
        (law x).toReal * ∏ i ∈ s, (alleleCount x i : ℝ)) ∧
    (∀ s : Finset (Fin M), momentOfCumulants (cumulant θ) s = moment θ s) ∧
    (∀ h : Haplotype M, frequencyOfCumulants (cumulant θ) h = θ h) ∧
    (∀ i : Fin M, cumulant θ {i} = moment θ {i}) ∧
    (∀ i j : Fin M, i ≠ j →
      cumulant θ {i, j} = moment θ {i, j} - cumulant θ {i} * cumulant θ {j}) ∧
    (∀ i j k : Fin M, i ≠ j → i ≠ k → j ≠ k →
      cumulant θ {i, j, k} = moment θ {i, j, k} -
        cumulant θ {i} * moment θ {j, k} - cumulant θ {j} * moment θ {i, k} -
        cumulant θ {k} * moment θ {i, j} +
        2 * cumulant θ {i} * cumulant θ {j} * cumulant θ {k}) ∧
    (∀ u v : Finset (Fin M), u.Nonempty → v.Nonempty → Disjoint u v →
      IndepFun (fun x (i : u) => alleleCount x i)
        (fun x (i : v) => alleleCount x i) law.toMeasure →
      cumulant θ (u ∪ v) = 0) ∧
    (∀ s : Finset (Fin M), s.Nonempty →
      cumulant θ s = moment θ s - lowerOrderRemainder (cumulant θ) s) ∧
    (∀ (s : Finset (Fin M)) (δ ε : Finset (Fin M) → ℝ),
      (∀ t : Finset (Fin M), t.Nonempty → t ⊂ s → δ t = ε t) →
      lowerOrderRemainder δ s = lowerOrderRemainder ε s) := by
  intro law
  have hm0 := Impl.moment_empty θ hθsum
  have hmc : ∀ s, momentOfCumulants (cumulant θ) s = moment θ s := fun s =>
    Impl.sum_prod_cumOf (moment θ) hm0 s
  refine ⟨fun h => ?_, fun s => Impl.moment_eq_sum θ hθ hθsum s, hmc, fun h => ?_,
    fun i => Impl.cumOf_singleton (moment θ) i, fun i j hij => Impl.cumOf_pair (moment θ) hm0 hij,
    fun i j k hij hik hjk => Impl.cumOf_triple (moment θ) hm0 hij hik hjk,
    fun u v hu hv huv hind => ?_, fun s hs => Impl.cumOf_eq_sub (moment θ) hm0 hs,
    fun s δ ε hδε => ?_⟩
  · change multinomial 1 θ hθ hθsum (Pi.single h 1) = _
    rw [multinomial_apply, Impl.multinomialReal_single]
  · rw [frequencyOfCumulants]
    simp only [hmc]
    exact Impl.frequency_eq θ h
  · refine Impl.cumOf_eq_zero_of_mul (moment θ) hm0 huv
      (fun A hA B hB => Impl.moment_union_of_indep θ hθ hθsum huv hind hA hB) (u ∪ v) subset_rfl
      ?_ ?_
    · rwa [Finset.union_inter_cancel_left]
    · rwa [Finset.union_inter_cancel_right]
  · unfold lowerOrderRemainder
    refine Finset.sum_congr rfl fun P hP => Finset.prod_congr rfl fun b hb =>
      hδε b (P.nonempty_of_mem_parts hb) ?_
    rw [Finset.mem_filter] at hP
    refine Finset.ssubset_iff_subset_ne.2 ⟨P.le hb, fun hbs => ?_⟩
    obtain ⟨c, hc, hcb⟩ := Finset.exists_mem_ne hP.2 b
    have hdisj : Disjoint c b := P.disjoint hc hb hcb
    rw [hbs] at hdisj
    exact P.ne_bot hc (hdisj.eq_bot_of_le (P.le hc))

/-- For positive normalized frequencies on the binary haplotypes of `M` loci, the joint
cumulants of all nonempty locus subsets reparametrize the frequencies: the partition
polynomial recovers every mixed moment and inclusion-exclusion recovers every frequency.
The one-trial multinomial law is on category counts; its one-hot masses are the haplotype
frequencies. Its allele-count moments therefore agree with the binary-coordinate moments.

The first three orders give allele frequency, pairwise LD (covariance), and third-order LD.
A cumulant vanishes if its indices split into two nonempty disjoint groups whose full
allele-count vectors are independent under this law. The remainder in the hierarchical
identity depends only on cumulants of nonempty proper subsets. These are algebraic
refinements of the reparametrization; likelihood optimization and standardized LD are
separate applications.
The proof uses only that the frequencies are nonnegative; their positivity and the
bound `θ h < 1` restate the source's setting.

Source: B. Balliu, J. J. Houwing-Duistermaat and S. Böhringer, "Powerful testing via
hierarchical linkage disequilibrium in haplotype association studies", Biometrical Journal
(2019), Lemma 1 and Equations (2)–(3), https://doi.org/10.1002/bimj.201800053. -/
public theorem cumulant_reparametrization (M : ℕ) (θ : Haplotype M → ℝ)
    (hθ : ∀ h, 0 < θ h ∧ θ h < 1) (hθsum : ∑ h, θ h = 1) :
    let law := multinomial 1 θ (fun h => (hθ h).1.le) hθsum
    (∀ h : Haplotype M, law (Pi.single h 1) = ENNReal.ofReal (θ h)) ∧
    (∀ s : Finset (Fin M),
      moment θ s = ∑ x ∈ piAntidiag (univ : Finset (Haplotype M)) 1,
        (law x).toReal * ∏ i ∈ s, (alleleCount x i : ℝ)) ∧
    (∀ s : Finset (Fin M), momentOfCumulants (cumulant θ) s = moment θ s) ∧
    (∀ h : Haplotype M, frequencyOfCumulants (cumulant θ) h = θ h) ∧
    (∀ i : Fin M, cumulant θ {i} = moment θ {i}) ∧
    (∀ i j : Fin M, i ≠ j →
      cumulant θ {i, j} = moment θ {i, j} - cumulant θ {i} * cumulant θ {j}) ∧
    (∀ i j k : Fin M, i ≠ j → i ≠ k → j ≠ k →
      cumulant θ {i, j, k} = moment θ {i, j, k} -
        cumulant θ {i} * moment θ {j, k} - cumulant θ {j} * moment θ {i, k} -
        cumulant θ {k} * moment θ {i, j} +
        2 * cumulant θ {i} * cumulant θ {j} * cumulant θ {k}) ∧
    (∀ u v : Finset (Fin M), u.Nonempty → v.Nonempty → Disjoint u v →
      IndepFun (fun x (i : u) => alleleCount x i)
        (fun x (i : v) => alleleCount x i) law.toMeasure →
      cumulant θ (u ∪ v) = 0) ∧
    (∀ s : Finset (Fin M), s.Nonempty →
      cumulant θ s = moment θ s - lowerOrderRemainder (cumulant θ) s) ∧
    (∀ (s : Finset (Fin M)) (δ ε : Finset (Fin M) → ℝ),
      (∀ t : Finset (Fin M), t.Nonempty → t ⊂ s → δ t = ε t) →
      lowerOrderRemainder δ s = lowerOrderRemainder ε s) :=
  cumulant_reparametrization_of_nonneg M θ (fun h => (hθ h).1.le) hθsum

end WantedExt.Biology.JointCumulantReparametrizationWanted
