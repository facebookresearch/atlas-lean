/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc

/-!
# Recurrence for permutations with cycle lengths at most `r`, by excedances

This module proves the recurrence for the `r`-minus-associated Stirling Eulerian numbers
(`MetaMathlibExt.rMinusAssociatedStirlingEulerian_succ`): permutations of `n + 1` with all
cycle lengths at most `r` and `m` excedances are counted by splitting off the cycle
containing `0`. For a cycle block of size `j + 1`, there are `C(n, j)` choices of the other
block members, and the excedance count splits across the two blocks, giving a convolution
with circular Eulerian numbers; the singleton-block case contributes the fixed-point term.
Order-preserving relabellings transfer excedance counts and cycle structure between blocks
and initial segments of `ℕ`.

`rMinusFirstPoints_weight_succ` uses the same splitting bijection when the first `s + 1`
points lie in distinct cycles. Only unmarked points may join `0`, so the remaining marked
points form the initial segment of the relabelled complement.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated Stirling Eulerian
  Numbers and Their $q$-Analogues*, Journal of Integer Sequences 28 (2025), Article 25.5.7,
  Theorem 10.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Permutations with all cycles of length at most $r$, by cycle sizes.** A permutation
$\sigma$ of $\{0, \dots, n-1\}$ is an $r$-minus-associated cycle permutation if and only if, for
every point $i$, the cycle of $\sigma$ through $i$ (a fixed point counting as a cycle of length
$1$) has at most $r$ elements:
$$\#\{\, j : \sigma^k(i) = j \text{ for some } k \in \mathbb{Z} \,\} \le r.$$ -/
theorem isRMinusAssociatedCyclePerm_iff_card_sameCycle_le {r n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsRMinusAssociatedCyclePerm r n σ ↔
      ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ≤ r := by
  have key : ∀ i, σ i ≠ i →
      Finset.univ.filter (σ.SameCycle i) = (σ.cycleOf i).support := by
    intro i hi
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Equiv.Perm.mem_support_cycleOf_iff]
    exact ⟨fun h => ⟨h, Equiv.Perm.mem_support.mpr hi⟩, fun h => h.1⟩
  have fixed : ∀ i, σ i = i → Finset.univ.filter (σ.SameCycle i) = {i} := by
    intro i hi
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      exact (h.eq_of_left hi).symm
    · rintro rfl
      exact Equiv.Perm.SameCycle.refl σ j
  constructor
  · rintro ⟨h1, h2⟩ i
    by_cases hi : σ i = i
    · rw [fixed i hi, Finset.card_singleton]
      exact h1 i hi
    · rw [key i hi]
      apply h2
      rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map]
      exact ⟨σ.cycleOf i, Finset.mem_val.mpr
        (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hi)),
        rfl⟩
  · intro h
    constructor
    · intro i hi
      have hle := h i
      rw [fixed i hi, Finset.card_singleton] at hle
      exact hle
    · intro k hk
      rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map] at hk
      obtain ⟨c, hc, rfl⟩ := hk
      have hc' : c ∈ σ.cycleFactorsFinset := Finset.mem_val.mp hc
      obtain ⟨a, ha⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc').1.nonempty_support
      have hca : c = σ.cycleOf a := Equiv.Perm.cycle_is_cycleOf ha hc'
      have hσa : σ a ≠ a :=
        Equiv.Perm.mem_support.mp (Equiv.Perm.mem_cycleFactorsFinset_support_le hc' ha)
      simp only [Function.comp_apply]
      rw [hca, ← key a hσa]
      exact h a

/-- Powers of a conjugated permutation, applied. -/
private theorem permCongr_pow_apply {α β : Type*} (e : α ≃ β) (τ : Equiv.Perm α)
    (a : α) (m : ℕ) : ((e.permCongr τ) ^ m) (e a) = e ((τ ^ m) a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih,
        Equiv.permCongr_apply, e.symm_apply_apply, Equiv.Perm.mul_apply]

/-- `SameCycle` is preserved under `permCongr`. -/
private theorem sameCycle_permCongr {α β : Type*} [Finite α] [Finite β]
    (e : α ≃ β) (τ : Equiv.Perm α) (a b : α) :
    (e.permCongr τ).SameCycle (e a) (e b) ↔ τ.SameCycle a b := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    rw [permCongr_pow_apply] at hm
    exact ⟨(m : ℤ), by rw [zpow_natCast]; exact e.injective hm⟩
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    exact ⟨(m : ℤ), by rw [zpow_natCast, permCongr_pow_apply, hm]⟩

/-- Powers of a `subtypeCongr` permutation split over the two sides. -/
private theorem subtypeCongr_pow {ε : Type*} {p : ε → Prop} [DecidablePred p]
    (ep : Equiv.Perm { a // p a }) (en : Equiv.Perm { a // ¬p a }) (m : ℕ) :
    (ep.subtypeCongr en) ^ m = (ep ^ m).subtypeCongr (en ^ m) := by
  have h := map_pow (Equiv.Perm.subtypeCongrHom p) (ep, en) m
  simpa using h.symm

/-- `SameCycle` for `subtypeCongr` on the left subtype. -/
private theorem sameCycle_subtypeCongr_left {ε : Type*} {p : ε → Prop}
    [DecidablePred p] [Finite ε] [Finite { a // p a }]
    (ep : Equiv.Perm { a // p a }) (en : Equiv.Perm { a // ¬p a })
    {x y : ε} (hx : p x) (hy : p y) :
    (ep.subtypeCongr en).SameCycle x y ↔ ep.SameCycle ⟨x, hx⟩ ⟨y, hy⟩ := by
  have pow_apply : ∀ m : ℕ, ((ep.subtypeCongr en) ^ m) x = ((ep ^ m) ⟨x, hx⟩ : ε) := by
    intro m
    rw [subtypeCongr_pow, Equiv.Perm.subtypeCongr.left_apply]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    rw [pow_apply] at hm
    exact ⟨(m : ℤ), by rw [zpow_natCast]; exact Subtype.ext hm⟩
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    exact ⟨(m : ℤ), by rw [zpow_natCast, pow_apply]; exact congrArg Subtype.val hm⟩

/-- `SameCycle` for `subtypeCongr` on the right subtype. -/
private theorem sameCycle_subtypeCongr_right {ε : Type*} {p : ε → Prop}
    [DecidablePred p] [Finite ε] [Finite { a // ¬p a }]
    (ep : Equiv.Perm { a // p a }) (en : Equiv.Perm { a // ¬p a })
    {x y : ε} (hx : ¬p x) (hy : ¬p y) :
    (ep.subtypeCongr en).SameCycle x y ↔ en.SameCycle ⟨x, hx⟩ ⟨y, hy⟩ := by
  have pow_apply : ∀ m : ℕ, ((ep.subtypeCongr en) ^ m) x = ((en ^ m) ⟨x, hx⟩ : ε) := by
    intro m
    rw [subtypeCongr_pow, Equiv.Perm.subtypeCongr.right_apply]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    rw [pow_apply] at hm
    exact ⟨(m : ℤ), by rw [zpow_natCast]; exact Subtype.ext hm⟩
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    exact ⟨(m : ℤ), by rw [zpow_natCast, pow_apply]; exact congrArg Subtype.val hm⟩

/-- Points on opposite sides of a `subtypeCongr` are never in the same cycle. -/
private theorem not_sameCycle_subtypeCongr {ε : Type*} {p : ε → Prop}
    [DecidablePred p] [Finite ε]
    (ep : Equiv.Perm { a // p a }) (en : Equiv.Perm { a // ¬p a })
    {x y : ε} (hx : p x) (hy : ¬p y) : ¬(ep.subtypeCongr en).SameCycle x y := by
  intro h
  obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
  rw [subtypeCongr_pow, Equiv.Perm.subtypeCongr.left_apply _ _ hx] at hm
  have hmem : p (((ep ^ m) ⟨x, hx⟩ : { a // p a }).val) := ((ep ^ m) ⟨x, hx⟩).property
  rw [hm] at hmem
  exact hy hmem

/-- Every point is in the same cycle as its image. -/
private theorem sameCycle_self_apply {α : Type*} (σ : Equiv.Perm α) (x : α) :
    σ.SameCycle x (σ x) :=
  Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl

/-- Every point is in the same cycle as its preimage. -/
private theorem sameCycle_inv_self {α : Type*} (σ : Equiv.Perm α) (x : α) :
    σ.SameCycle (σ⁻¹ x) x :=
  Equiv.Perm.sameCycle_symm_apply_left.mpr Equiv.Perm.SameCycle.rfl

/-- `σ` preserves the `SameCycle 0` class. -/
private theorem pres_of_mem_class {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hmem : ∀ x, x ∈ S ↔ σ.SameCycle 0 x)
    (x : Fin (n + 1)) (hx : x ∈ S) : σ x ∈ S := by
  rw [hmem]
  exact ((hmem x).mp hx).trans (sameCycle_self_apply σ x)

/-- `σ⁻¹` preserves the `SameCycle 0` class. -/
private theorem pres_inv_of_mem_class {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hmem : ∀ x, x ∈ S ↔ σ.SameCycle 0 x)
    (x : Fin (n + 1)) (hx : x ∈ S) : σ⁻¹ x ∈ S := by
  rw [hmem]
  have h2 : σ.SameCycle (σ⁻¹ x) x := sameCycle_inv_self σ x
  exact ((hmem x).mp hx).trans h2.symm

/-- `σ` preserves the complement of the `SameCycle 0` class. -/
private theorem pres_compl_of_mem_class {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hmem : ∀ x, x ∈ S ↔ σ.SameCycle 0 x)
    (x : Fin (n + 1)) (hx : x ∉ S) : σ x ∉ S := by
  intro hcon
  apply hx
  have h := pres_inv_of_mem_class σ S hmem (σ x) hcon
  simpa using h

/-- `σ⁻¹` preserves the complement of the `SameCycle 0` class. -/
private theorem pres_inv_compl_of_mem_class {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hmem : ∀ x, x ∈ S ↔ σ.SameCycle 0 x)
    (x : Fin (n + 1)) (hx : x ∉ S) : σ⁻¹ x ∉ S := by
  intro hcon
  apply hx
  have h := pres_of_mem_class σ S hmem (σ⁻¹ x) hcon
  simpa using h

/-- Restriction of `σ` to a preserved finset `S`. -/
private def restrictS {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hS : ∀ x ∈ S, σ x ∈ S)
    (hS' : ∀ x ∈ S, σ⁻¹ x ∈ S) : Equiv.Perm ↥S where
  toFun a := ⟨σ a, hS a a.property⟩
  invFun a := ⟨σ⁻¹ a, hS' a a.property⟩
  left_inv a := Subtype.ext (by simp)
  right_inv a := Subtype.ext (by simp)

/-- Restriction of `σ` to the complement of a preserved finset `S`. -/
private def restrictT {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hT : ∀ x ∉ S, σ x ∉ S)
    (hT' : ∀ x ∉ S, σ⁻¹ x ∉ S) : Equiv.Perm { x // x ∉ S } where
  toFun a := ⟨σ a, hT a a.property⟩
  invFun a := ⟨σ⁻¹ a, hT' a a.property⟩
  left_inv a := Subtype.ext (by simp)
  right_inv a := Subtype.ext (by simp)

/-- Combining the two restrictions recovers `σ`. -/
private theorem combine_restrict {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hS : ∀ x ∈ S, σ x ∈ S)
    (hS' : ∀ x ∈ S, σ⁻¹ x ∈ S) (hT : ∀ x ∉ S, σ x ∉ S)
    (hT' : ∀ x ∉ S, σ⁻¹ x ∉ S) :
    (restrictS σ S hS hS').subtypeCongr (restrictT σ S hT hT') = σ := by
  ext x
  by_cases hx : x ∈ S
  · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hx]
    rfl
  · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hx]
    rfl

/-- The excedance count splits over `S` and its complement. -/
private theorem exc_split {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) :
    excedanceCount (n + 1) σ =
      (S.filter (fun x => x < σ x)).card + (Sᶜ.filter (fun x => x < σ x)).card := by
  unfold excedanceCount
  conv_lhs => rw [← Finset.union_compl S, Finset.filter_union]
  rw [Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun x hx1 hx2 =>
    (Finset.mem_compl.mp (Finset.mem_filter.mp hx2).1) (Finset.mem_filter.mp hx1).1)

/-- The finset complement, as an order isomorphism of subtypes. -/
private def complBridge {n : ℕ} (S : Finset (Fin (n + 1))) :
    ↥(Sᶜ) ≃o { x // x ∉ S } where
  toFun a := ⟨a.val, Finset.mem_compl.mp a.property⟩
  invFun a := ⟨a.val, Finset.mem_compl.mpr a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Order isomorphism from `Fin (j+1)` to a finset `S` of that cardinality. -/
private def eS {n j : ℕ} (S : Finset (Fin (n + 1))) (hS : S.card = j + 1) :
    Fin (j + 1) ≃o ↥S :=
  Finset.orderIsoOfFin S hS

/-- Order isomorphism from `Fin (n-j)` to the complement of `S`. -/
private def eT {n j : ℕ} (S : Finset (Fin (n + 1))) (hT : Sᶜ.card = n - j) :
    Fin (n - j) ≃o { x // x ∉ S } :=
  (Finset.orderIsoOfFin Sᶜ hT).trans (complBridge S)

/-- Combining a permutation of `S` with one of its complement, transported from `Fin`. -/
private def combine {n j : ℕ} (S : Finset (Fin (n + 1))) (hS : S.card = j + 1)
    (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) : Equiv.Perm (Fin (n + 1)) :=
  ((eS S hS).toEquiv.permCongr τ).subtypeCongr ((eT S hT).toEquiv.permCongr π)

/-- `combine` acts on `S` via `τ`. -/
private theorem combine_apply_S {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) (a : Fin (j + 1)) :
    combine S hS hT τ π ((eS S hS a).val) = ((eS S hS (τ a)).val) := by
  have hx : ((eS S hS a).val) ∈ S := (eS S hS a).property
  have key : ((eS S hS).toEquiv.permCongr τ) ((eS S hS).toEquiv a)
      = (eS S hS).toEquiv (τ a) := by
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have heq : (⟨((eS S hS a).val), hx⟩ : ↥S) = (eS S hS).toEquiv a := Subtype.ext rfl
  rw [combine, Equiv.Perm.subtypeCongr.left_apply _ _ hx, heq, key]
  rfl

/-- `combine` acts on the complement via `π`. -/
private theorem combine_apply_T {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) (b : Fin (n - j)) :
    combine S hS hT τ π ((eT S hT b).val) = ((eT S hT (π b)).val) := by
  have hx : ((eT S hT b).val) ∉ S := (eT S hT b).property
  have key : ((eT S hT).toEquiv.permCongr π) ((eT S hT).toEquiv b)
      = (eT S hT).toEquiv (π b) := by
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have heq : (⟨((eT S hT b).val), hx⟩ : { x // x ∉ S }) = (eT S hT).toEquiv b :=
    Subtype.ext rfl
  rw [combine, Equiv.Perm.subtypeCongr.right_apply _ _ hx, heq, key]
  rfl

/-- Excedance comparison on `S` transfers to `τ`. -/
private theorem combine_lt_S {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) (a : Fin (j + 1)) :
    (((eS S hS a).val) < combine S hS hT τ π ((eS S hS a).val)) ↔ (a < τ a) := by
  rw [combine_apply_S]
  calc (((eS S hS a).val) < ((eS S hS (τ a)).val))
      ↔ ((eS S hS a) < (eS S hS (τ a))) := Iff.rfl
    _ ↔ (a < τ a) := (eS S hS).lt_iff_lt

/-- Excedance comparison on the complement transfers to `π`. -/
private theorem combine_lt_T {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) (b : Fin (n - j)) :
    (((eT S hT b).val) < combine S hS hT τ π ((eT S hT b).val)) ↔ (b < π b) := by
  rw [combine_apply_T]
  calc (((eT S hT b).val) < ((eT S hT (π b)).val))
      ↔ ((eT S hT b) < (eT S hT (π b))) := Iff.rfl
    _ ↔ (b < π b) := (eT S hT).lt_iff_lt

/-- Filtered counts transfer along an order isomorphism onto `S`. -/
private theorem card_filter_orderIso {n k : ℕ} (S : Finset (Fin (n + 1)))
    (e : Fin k ≃o ↥S) (P : Fin (n + 1) → Prop) [DecidablePred P]
    (Q : Fin k → Prop) [DecidablePred Q] (h : ∀ a, Q a ↔ P ↑(e a)) :
    (Finset.univ.filter Q).card = (S.filter P).card := by
  refine Finset.card_bij (fun a _ => ((e a).val)) ?hi ?inj ?surj
  · intro a ha
    rw [Finset.mem_filter]
    refine ⟨(e a).property, ?_⟩
    rw [Finset.mem_filter] at ha
    exact ((h a).mp ha.2)
  · intro a₁ _ a₂ _ heq
    exact e.toEquiv.injective (Subtype.ext heq)
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxS, hxP⟩ := hx
    refine ⟨e.symm ⟨x, hxS⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [h]
      have hval : ((e (e.symm ⟨x, hxS⟩)).val) = x :=
        congrArg Subtype.val (e.apply_symm_apply _)
      rw [hval]
      exact hxP
    · exact congrArg Subtype.val (e.apply_symm_apply _)

/-- Filtered counts transfer along an order isomorphism onto the complement of `S`. -/
private theorem card_filter_orderIso_T {n k : ℕ} (S : Finset (Fin (n + 1)))
    (e : Fin k ≃o { x // x ∉ S }) (P : Fin (n + 1) → Prop) [DecidablePred P]
    (Q : Fin k → Prop) [DecidablePred Q] (h : ∀ a, Q a ↔ P ↑(e a)) :
    (Finset.univ.filter Q).card = (Sᶜ.filter P).card := by
  refine Finset.card_bij (fun a _ => ((e a).val)) ?hi ?inj ?surj
  · intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_compl.mpr (e a).property, ?_⟩
    rw [Finset.mem_filter] at ha
    exact ((h a).mp ha.2)
  · intro a₁ _ a₂ _ heq
    exact e.toEquiv.injective (Subtype.ext heq)
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxS, hxP⟩ := hx
    have hxN : x ∉ S := Finset.mem_compl.mp hxS
    refine ⟨e.symm ⟨x, hxN⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [h]
      have hval : ((e (e.symm ⟨x, hxN⟩)).val) = x :=
        congrArg Subtype.val (e.apply_symm_apply _)
      rw [hval]
      exact hxP
    · exact congrArg Subtype.val (e.apply_symm_apply _)

/-- The `S`-excedances of `combine` equal those of `τ`. -/
private theorem card_exc_combine_S {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) :
    (S.filter (fun x => x < combine S hS hT τ π x)).card = excedanceCount (j + 1) τ := by
  have h := card_filter_orderIso S (eS S hS) (fun x => x < combine S hS hT τ π x)
    (fun a => a < τ a) (fun a => (combine_lt_S S hS hT τ π a).symm)
  rw [excedanceCount]
  exact h.symm

/-- The complement excedances of `combine` equal those of `π`. -/
private theorem card_exc_combine_T {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) :
    (Sᶜ.filter (fun x => x < combine S hS hT τ π x)).card
      = excedanceCount (n - j) π := by
  have h := card_filter_orderIso_T S (eT S hT) (fun x => x < combine S hS hT τ π x)
    (fun b => b < π b) (fun b => (combine_lt_T S hS hT τ π b).symm)
  rw [excedanceCount]
  exact h.symm

/-- `SameCycle` for `combine` on `S`. -/
private theorem combine_sameCycle_S {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) (a b : Fin (j + 1)) :
    (combine S hS hT τ π).SameCycle ↑(eS S hS a) ↑(eS S hS b) ↔ τ.SameCycle a b := by
  have hx : ((eS S hS a).val) ∈ S := (eS S hS a).property
  have hy : ((eS S hS b).val) ∈ S := (eS S hS b).property
  have e1 : (⟨((eS S hS a).val), hx⟩ : ↥S) = (eS S hS).toEquiv a := Subtype.ext rfl
  have e2 : (⟨((eS S hS b).val), hy⟩ : ↥S) = (eS S hS).toEquiv b := Subtype.ext rfl
  rw [combine, sameCycle_subtypeCongr_left _ _ hx hy, e1, e2]
  exact sameCycle_permCongr _ _ _ _

/-- `SameCycle` for `combine` on the complement. -/
private theorem combine_sameCycle_T {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) (a b : Fin (n - j)) :
    (combine S hS hT τ π).SameCycle ↑(eT S hT a) ↑(eT S hT b) ↔ π.SameCycle a b := by
  have hx : ((eT S hT a).val) ∉ S := (eT S hT a).property
  have hy : ((eT S hT b).val) ∉ S := (eT S hT b).property
  have e1 : (⟨((eT S hT a).val), hx⟩ : { x // x ∉ S }) = (eT S hT).toEquiv a :=
    Subtype.ext rfl
  have e2 : (⟨((eT S hT b).val), hy⟩ : { x // x ∉ S }) = (eT S hT).toEquiv b :=
    Subtype.ext rfl
  rw [combine, sameCycle_subtypeCongr_right _ _ hx hy, e1, e2]
  exact sameCycle_permCongr _ _ _ _

/-- Points on opposite sides of a `combine` are never in the same cycle. -/
private theorem combine_not_sameCycle {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) {x y : Fin (n + 1)} (hx : x ∈ S)
    (hy : y ∉ S) : ¬(combine S hS hT τ π).SameCycle x y := by
  rw [combine]
  exact not_sameCycle_subtypeCongr _ _ hx hy

/-- The `SameCycle` class of a point of `S` lies in `S`. -/
private theorem filter_class_eq_S {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) {x : Fin (n + 1)} (hx : x ∈ S) :
    Finset.univ.filter ((combine S hS hT τ π).SameCycle x)
      = S.filter ((combine S hS hT τ π).SameCycle x) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_cases hy : y ∈ S
    · exact ⟨hy, h⟩
    · exact absurd h (combine_not_sameCycle S hS hT τ π hx hy)
  · intro h
    exact h.2

/-- The `SameCycle` class of a point outside `S` lies in the complement. -/
private theorem filter_class_eq_T {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) {x : Fin (n + 1)} (hx : x ∉ S) :
    Finset.univ.filter ((combine S hS hT τ π).SameCycle x)
      = Sᶜ.filter ((combine S hS hT τ π).SameCycle x) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_cases hy : y ∈ S
    · exact absurd h.symm (combine_not_sameCycle S hS hT τ π hy hx)
    · exact ⟨Finset.mem_compl.mpr hy, h⟩
  · intro h
    exact h.2

/-- Class sizes for `combine` on `S` equal those of `τ`. -/
private theorem card_class_combine_S {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) (a : Fin (j + 1)) :
    (Finset.univ.filter ((combine S hS hT τ π).SameCycle ↑(eS S hS a))).card
      = (Finset.univ.filter (τ.SameCycle a)).card := by
  have hx : ((eS S hS a).val) ∈ S := (eS S hS a).property
  rw [filter_class_eq_S S hS hT τ π hx]
  have h := card_filter_orderIso S (eS S hS)
    ((combine S hS hT τ π).SameCycle ↑(eS S hS a)) (τ.SameCycle a)
    (fun b => (combine_sameCycle_S S hS hT τ π a b).symm)
  exact h.symm

/-- Class sizes for `combine` on the complement equal those of `π`. -/
private theorem card_class_combine_T {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) (b : Fin (n - j)) :
    (Finset.univ.filter ((combine S hS hT τ π).SameCycle ↑(eT S hT b))).card
      = (Finset.univ.filter (π.SameCycle b)).card := by
  have hx : ((eT S hT b).val) ∉ S := (eT S hT b).property
  rw [filter_class_eq_T S hS hT τ π hx]
  have h := card_filter_orderIso_T S (eT S hT)
    ((combine S hS hT τ π).SameCycle ↑(eT S hT b)) (π.SameCycle b)
    (fun a => (combine_sameCycle_T S hS hT τ π b a).symm)
  exact h.symm

/-- `IsRMinus` for `combine` reduces to `IsRMinus` for `π`. -/
private theorem isRMinus_combine {n j r : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) (hcirc : ∀ a b, τ.SameCycle a b)
    (hle : j + 1 ≤ r) :
    IsRMinusAssociatedCyclePerm r (n + 1) (combine S hS hT τ π) ↔
      IsRMinusAssociatedCyclePerm r (n - j) π := by
  rw [isRMinusAssociatedCyclePerm_iff_card_sameCycle_le,
    isRMinusAssociatedCyclePerm_iff_card_sameCycle_le]
  constructor
  · intro h b
    rw [← card_class_combine_T S hS hT τ π b]
    exact h _
  · intro h x
    by_cases hx : x ∈ S
    · obtain ⟨a, rfl⟩ : ∃ a, ((eS S hS a).val) = x :=
        ⟨(eS S hS).symm ⟨x, hx⟩, by simp⟩
      rw [card_class_combine_S S hS hT τ π a]
      have hfil : Finset.univ.filter (τ.SameCycle a) = Finset.univ := by
        rw [Finset.filter_true_of_mem]
        intro b _
        exact hcirc a b
      rw [hfil, Finset.card_univ, Fintype.card_fin]
      exact hle
    · obtain ⟨b, rfl⟩ : ∃ b, ((eT S hT b).val) = x :=
        ⟨(eT S hT).symm ⟨x, hx⟩, by simp⟩
      rw [card_class_combine_T S hS hT τ π b]
      exact h b

/-- The `SameCycle 0` class of a `combine` with circular `τ` is `S`. -/
private theorem class_combine {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) (hcirc : ∀ a b, τ.SameCycle a b)
    (h0 : (0 : Fin (n + 1)) ∈ S) (x : Fin (n + 1)) :
    x ∈ S ↔ (combine S hS hT τ π).SameCycle 0 x := by
  constructor
  · intro hx
    obtain ⟨a₀, ha₀⟩ : ∃ a, ((eS S hS a).val) = 0 :=
      ⟨(eS S hS).symm ⟨0, h0⟩, by simp⟩
    obtain ⟨a₁, ha₁⟩ : ∃ a, ((eS S hS a).val) = x :=
      ⟨(eS S hS).symm ⟨x, hx⟩, by simp⟩
    rw [← ha₀, ← ha₁, combine_sameCycle_S]
    exact hcirc _ _
  · intro h
    by_contra hxN
    exact combine_not_sameCycle S hS hT τ π h0 hxN h

/-- The excedance count of a `combine` is the sum of the two sides. -/
private theorem exc_combine {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) :
    excedanceCount (n + 1) (combine S hS hT τ π)
      = excedanceCount (j + 1) τ + excedanceCount (n - j) π := by
  rw [exc_split _ S, card_exc_combine_S, card_exc_combine_T]

/-- Applying the `S`-restriction, as a value. -/
private theorem restrictS_val {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hS : ∀ x ∈ S, σ x ∈ S)
    (hS' : ∀ x ∈ S, σ⁻¹ x ∈ S) (a : ↥S) :
    ((restrictS σ S hS hS' a).val) = σ a.val := rfl

/-- Applying the complement restriction, as a value. -/
private theorem restrictT_val {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hT : ∀ x ∉ S, σ x ∉ S)
    (hT' : ∀ x ∉ S, σ⁻¹ x ∉ S) (a : { x // x ∉ S }) :
    ((restrictT σ S hT hT' a).val) = σ a.val := rfl

/-- Restricting a `subtypeCongr` to `S` recovers the left permutation. -/
private theorem restrict_combine_S {n : ℕ} (S : Finset (Fin (n + 1)))
    (τ_S : Equiv.Perm ↥S) (π_T : Equiv.Perm { x // x ∉ S })
    (hS : ∀ x ∈ S, (τ_S.subtypeCongr π_T) x ∈ S)
    (hS' : ∀ x ∈ S, (τ_S.subtypeCongr π_T)⁻¹ x ∈ S) :
    restrictS (τ_S.subtypeCongr π_T) S hS hS' = τ_S := by
  ext a
  have hx : a.val ∈ S := a.property
  have heq : (⟨a.val, hx⟩ : ↥S) = a := Subtype.ext rfl
  rw [restrictS_val, Equiv.Perm.subtypeCongr.left_apply _ _ hx, heq]

/-- Restricting a `subtypeCongr` to the complement recovers the right permutation. -/
private theorem restrict_combine_T {n : ℕ} (S : Finset (Fin (n + 1)))
    (τ_S : Equiv.Perm ↥S) (π_T : Equiv.Perm { x // x ∉ S })
    (hT : ∀ x ∉ S, (τ_S.subtypeCongr π_T) x ∉ S)
    (hT' : ∀ x ∉ S, (τ_S.subtypeCongr π_T)⁻¹ x ∉ S) :
    restrictT (τ_S.subtypeCongr π_T) S hT hT' = π_T := by
  ext a
  have hx : a.val ∉ S := a.property
  have heq : (⟨a.val, hx⟩ : { x // x ∉ S }) = a := Subtype.ext rfl
  rw [restrictT_val, Equiv.Perm.subtypeCongr.right_apply _ _ hx, heq]

/-- Forward transport of the `S`-restriction to `Fin`. -/
private def forwardS {n j : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hS : S.card = j + 1)
    (hmem : ∀ x, x ∈ S ↔ σ.SameCycle 0 x) : Equiv.Perm (Fin (j + 1)) :=
  ((eS S hS).toEquiv.permCongr).symm
    (restrictS σ S (fun x hx => pres_of_mem_class σ S hmem x hx)
      (fun x hx => pres_inv_of_mem_class σ S hmem x hx))

/-- Forward transport of the complement restriction to `Fin`. -/
private def forwardT {n j : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hT : Sᶜ.card = n - j)
    (hmem : ∀ x, x ∈ S ↔ σ.SameCycle 0 x) : Equiv.Perm (Fin (n - j)) :=
  ((eT S hT).toEquiv.permCongr).symm
    (restrictT σ S (fun x hx => pres_compl_of_mem_class σ S hmem x hx)
      (fun x hx => pres_inv_compl_of_mem_class σ S hmem x hx))

/-- Combining the forward transports recovers `σ`. -/
private theorem combine_forward {n j : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hS : S.card = j + 1) (hT : Sᶜ.card = n - j)
    (hmem : ∀ x, x ∈ S ↔ σ.SameCycle 0 x) :
    combine S hS hT (forwardS σ S hS hmem) (forwardT σ S hT hmem) = σ := by
  unfold combine forwardS forwardT
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact combine_restrict σ S _ _ _ _

/-- Forward transport of a `combine` recovers `τ`. -/
private theorem forward_combine_S {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) (hcirc : ∀ a b, τ.SameCycle a b)
    (h0 : (0 : Fin (n + 1)) ∈ S) :
    forwardS (combine S hS hT τ π) S hS
        (class_combine S hS hT τ π hcirc h0) = τ := by
  unfold forwardS
  have hR : ∀ h1 h2, restrictS (combine S hS hT τ π) S h1 h2
      = (eS S hS).toEquiv.permCongr τ := fun h1 h2 =>
    restrict_combine_S S _ _ h1 h2
  rw [hR]
  exact Equiv.symm_apply_apply _ _

/-- Forward transport of a `combine` recovers `π`. -/
private theorem forward_combine_T {n j : ℕ} (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) (hcirc : ∀ a b, τ.SameCycle a b)
    (h0 : (0 : Fin (n + 1)) ∈ S) :
    forwardT (combine S hS hT τ π) S hT
        (class_combine S hS hT τ π hcirc h0) = π := by
  unfold forwardT
  have hR : ∀ h1 h2, restrictT (combine S hS hT τ π) S h1 h2
      = (eT S hT).toEquiv.permCongr π := fun h1 h2 =>
    restrict_combine_T S _ _ h1 h2
  rw [hR]
  exact Equiv.symm_apply_apply _ _

/-- `SameCycle` for the forward `S`-transport. -/
private theorem forward_sameCycle_S {n j : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hS : S.card = j + 1) (hT : Sᶜ.card = n - j)
    (hmem : ∀ x, x ∈ S ↔ σ.SameCycle 0 x) (a b : Fin (j + 1)) :
    (forwardS σ S hS hmem).SameCycle a b
      ↔ σ.SameCycle ↑(eS S hS a) ↑(eS S hS b) := by
  have hcomb := combine_forward σ S hS hT hmem
  conv_rhs => rw [← hcomb]
  exact (combine_sameCycle_S S hS hT _ _ a b).symm

/-- The forward `S`-transport is circular. -/
private theorem forward_circ_S {n j : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hS : S.card = j + 1) (hT : Sᶜ.card = n - j)
    (hmem : ∀ x, x ∈ S ↔ σ.SameCycle 0 x) (a b : Fin (j + 1)) :
    (forwardS σ S hS hmem).SameCycle a b := by
  rw [forward_sameCycle_S σ S hS hT hmem a b]
  have hx : ((eS S hS a).val) ∈ S := (eS S hS a).property
  have hy : ((eS S hS b).val) ∈ S := (eS S hS b).property
  have h1 := (hmem _).mp hx
  have h2 := (hmem _).mp hy
  exact h1.symm.trans h2

/-- The forward `S`-transport has the `S`-excedance count. -/
private theorem forward_exc_S {n j : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hS : S.card = j + 1) (hT : Sᶜ.card = n - j)
    (hmem : ∀ x, x ∈ S ↔ σ.SameCycle 0 x) :
    excedanceCount (j + 1) (forwardS σ S hS hmem)
      = (S.filter (fun x => x < σ x)).card := by
  have hcomb := combine_forward σ S hS hT hmem
  have h1 := card_exc_combine_S S hS hT (forwardS σ S hS hmem)
    (forwardT σ S hT hmem)
  rw [hcomb] at h1
  exact h1.symm

/-- The forward complement transport has the complement excedance count. -/
private theorem forward_exc_T {n j : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hS : S.card = j + 1) (hT : Sᶜ.card = n - j)
    (hmem : ∀ x, x ∈ S ↔ σ.SameCycle 0 x) :
    excedanceCount (n - j) (forwardT σ S hT hmem)
      = (Sᶜ.filter (fun x => x < σ x)).card := by
  have hcomb := combine_forward σ S hS hT hmem
  have h1 := card_exc_combine_T S hS hT (forwardS σ S hS hmem)
    (forwardT σ S hT hmem)
  rw [hcomb] at h1
  exact h1.symm

/-- The forward complement transport preserves `IsRMinus`. -/
private theorem forward_isRMinus {n j r : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hS : S.card = j + 1) (hT : Sᶜ.card = n - j)
    (hmem : ∀ x, x ∈ S ↔ σ.SameCycle 0 x)
    (hσ : IsRMinusAssociatedCyclePerm r (n + 1) σ) (hle : j + 1 ≤ r) :
    IsRMinusAssociatedCyclePerm r (n - j) (forwardT σ S hT hmem) := by
  have hcomb := combine_forward σ S hS hT hmem
  have hcirc : ∀ a b, (forwardS σ S hS hmem).SameCycle a b :=
    fun a b => forward_circ_S σ S hS hT hmem a b
  have h1 : IsRMinusAssociatedCyclePerm r (n + 1)
      (combine S hS hT (forwardS σ S hS hmem) (forwardT σ S hT hmem)) := by
    rw [hcomb]
    exact hσ
  exact (isRMinus_combine S hS hT _ _ hcirc hle).mp h1

/-- The finset underlying `rMinusAssociatedStirlingEulerian`. -/
private def Lfin (r n m : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (Finset.univ.filter (IsRMinusAssociatedCyclePerm r n)).filter
    (fun σ => excedanceCount n σ = m)

/-- `rMinusAssociatedStirlingEulerian` is the card of `Lfin`. -/
private theorem rMinus_eq_Lfin (r n m : ℕ) :
    rMinusAssociatedStirlingEulerian r n m = (Lfin r n m).card := rfl

/-- The finset underlying `circularEulerian`. -/
private def Cfin (k i : ℕ) : Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter (fun τ =>
    (0 < k ∧ ∀ a b, τ.SameCycle a b) ∧ excedanceCount k τ = i)

/-- `circularEulerian` is the card of `Cfin`. -/
private theorem circ_eq_Cfin (k i : ℕ) :
    circularEulerian k i = (Cfin k i).card := rfl

/-- The `SameCycle 0` class of `σ`, as a finset. -/
private def classFin {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter (σ.SameCycle 0)

/-- The index `j` of `σ`: one less than its `SameCycle 0` class size. -/
private def classIdx {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : ℕ :=
  (classFin σ).card - 1

/-- The excedance count of `σ` on its `SameCycle 0` class. -/
private def classExc {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : ℕ :=
  ((classFin σ).filter (fun x => x < σ x)).card

/-- The fiber index of `σ`: its class index, class, and class excedance count. -/
private def fiberMap {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (ℕ × Finset (Fin (n + 1))) × ℕ :=
  ((classIdx σ, classFin σ), classExc σ)

/-- Valid fiber indices. -/
private def Idx (r n m : ℕ) : Finset ((ℕ × Finset (Fin (n + 1))) × ℕ) :=
  (((Finset.Icc 0 (r - 1)) ×ˢ Finset.univ) ×ˢ (Finset.range (m + 1))).filter
    (fun t => (0 : Fin (n + 1)) ∈ t.1.2 ∧ t.1.2.card = t.1.1 + 1)

/-- `0` lies in its own `SameCycle` class. -/
private theorem mem_classFin_self {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    0 ∈ classFin σ := by
  rw [classFin, Finset.mem_filter]
  exact ⟨Finset.mem_univ 0, Equiv.Perm.SameCycle.refl σ 0⟩

/-- Membership in `classFin` is `SameCycle 0`. -/
private theorem mem_classFin_iff {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (x : Fin (n + 1)) : x ∈ classFin σ ↔ σ.SameCycle 0 x := by
  simp only [classFin, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The `SameCycle 0` class is nonempty. -/
private theorem card_classFin_pos {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    1 ≤ (classFin σ).card :=
  Finset.card_pos.mpr ⟨0, mem_classFin_self σ⟩

/-- The class size in terms of the class index. -/
private theorem card_classFin_eq {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (classFin σ).card = classIdx σ + 1 := by
  unfold classIdx
  have h := card_classFin_pos σ
  omega

/-- Counting the valid `S` for a fixed `j`: there are `C(n,j)` of them. -/
private theorem card_subsets_with_zero {n j : ℕ} :
    (Finset.univ.filter (fun S : Finset (Fin (n + 1)) =>
      (0 : Fin (n + 1)) ∈ S ∧ S.card = j + 1)).card = n.choose j := by
  have h1 : (Finset.univ.filter (fun S : Finset (Fin (n + 1)) =>
      (0 : Fin (n + 1)) ∈ S ∧ S.card = j + 1)).card
      = (Finset.powersetCard j (Finset.univ.erase (0 : Fin (n + 1)))).card := by
    refine Finset.card_bij (fun S _ => S.erase 0) ?hi ?inj ?surj
    · intro S hS
      rw [Finset.mem_filter] at hS
      obtain ⟨-, h0, hcard⟩ := hS
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_erase] at hx ⊢
        exact ⟨hx.1, Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem h0, hcard]
        omega
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_filter] at hS₁ hS₂
      have e1 := Finset.insert_erase hS₁.2.1
      have e2 := Finset.insert_erase hS₂.2.1
      rw [heq] at e1
      exact e1.symm.trans e2
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      obtain ⟨hsub, hcard⟩ := hT
      have h0T : (0 : Fin (n + 1)) ∉ T := by
        intro hcon
        have hmem := Finset.mem_erase.mp (hsub hcon)
        exact hmem.1 rfl
      refine ⟨insert (0 : Fin (n + 1)) T, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.mem_insert_self 0 T, ?_⟩
        rw [Finset.card_insert_of_notMem h0T, hcard]
      · exact Finset.erase_insert h0T
  rw [h1, Finset.card_powersetCard]
  have hcard : (Finset.univ.erase (0 : Fin (n + 1))).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      Fintype.card_fin]
    omega
  rw [hcard]

/-- Circular Eulerian numbers for a single point. -/
private theorem circularEulerian_one (i : ℕ) :
    circularEulerian 1 i = if i = 0 then 1 else 0 := by
  have hfin1 : ∀ y z : Fin 1, y = z := by decide
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Equiv.ext fun x => hfin1 _ _
  have hexc : excedanceCount 1 1 = 0 := by decide
  have hcirc : (0 < 1 ∧ ∀ a b : Fin 1, (1 : Equiv.Perm (Fin 1)).SameCycle a b) := by
    refine ⟨by decide, fun a b => ?_⟩
    rw [Equiv.Perm.sameCycle_one]
    exact hfin1 _ _
  have hP : ((0 < 1 ∧ ∀ a b : Fin 1, (1 : Equiv.Perm (Fin 1)).SameCycle a b)
      ∧ excedanceCount 1 1 = i) ↔ (i = 0) := by
    rw [hexc]
    constructor
    · intro h
      exact h.2.symm
    · intro h
      exact ⟨hcirc, h.symm⟩
  rw [circularEulerian, huniv, Finset.filter_singleton]
  by_cases h : ((0 < 1 ∧ ∀ a b : Fin 1, (1 : Equiv.Perm (Fin 1)).SameCycle a b)
      ∧ excedanceCount 1 1 = i)
  · rw [ite_eq_left h, Finset.card_singleton]
    have hi0 : i = 0 := hP.mp h
    rw [ite_eq_left hi0]
  · rw [ite_eq_right h, Finset.card_empty]
    have hi0 : ¬ i = 0 := fun heq => h (hP.mpr heq)
    rw [ite_eq_right hi0]

/-- From a fiber equation, the class finset. -/
private theorem fiber_hS' {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (j : ℕ) (S : Finset (Fin (n + 1))) (i : ℕ)
    (h : fiberMap σ = ((j, S), i)) : classFin σ = S := by
  have h2 := congrArg (fun t : ((ℕ × Finset (Fin (n + 1))) × ℕ) => t.1.2) h
  simpa [fiberMap] using h2

/-- From a fiber equation, the class excedance count. -/
private theorem fiber_hi' {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (j : ℕ) (S : Finset (Fin (n + 1))) (i : ℕ)
    (h : fiberMap σ = ((j, S), i)) : classExc σ = i := by
  have h2 := congrArg (fun t : ((ℕ × Finset (Fin (n + 1))) × ℕ) => t.2) h
  simpa [fiberMap] using h2

/-- From a fiber equation, class membership. -/
private theorem fiber_hmem {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (j : ℕ) (S : Finset (Fin (n + 1))) (i : ℕ)
    (h : fiberMap σ = ((j, S), i)) : ∀ x, x ∈ S ↔ σ.SameCycle 0 x := by
  have hS' := fiber_hS' σ j S i h
  intro x
  rw [← hS', mem_classFin_iff]

/-- Each fiber has card `C * A`. -/
private theorem card_fiber {r n m j : ℕ} (S : Finset (Fin (n + 1))) (i : ℕ)
    (h0 : (0 : Fin (n + 1)) ∈ S) (hS : S.card = j + 1)
    (hj : j ∈ Finset.Icc 0 (r - 1)) (hi : i ∈ Finset.range (m + 1)) (hr1 : 1 ≤ r) :
    ((Lfin r (n + 1) m).filter (fun σ => fiberMap σ = ((j, S), i))).card
      = (Cfin (j + 1) i).card * (Lfin r (n - j) (m - i)).card := by
  have hT : Sᶜ.card = n - j := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
    omega
  have hj1 : j + 1 ≤ r := by
    have hj' := (Finset.mem_Icc.mp hj).2
    omega
  have hi' : i ≤ m := by
    have hlt := Finset.mem_range.mp hi
    omega
  have hcard_prod : ((Cfin (j + 1) i) ×ˢ (Lfin r (n - j) (m - i))).card
      = (Cfin (j + 1) i).card * (Lfin r (n - j) (m - i)).card :=
    Finset.card_product _ _
  rw [← hcard_prod]
  refine Finset.card_bij
    (fun σ hσ => (forwardS σ S hS (fiber_hmem σ j S i (Finset.mem_filter.mp hσ).2),
      forwardT σ S hT (fiber_hmem σ j S i (Finset.mem_filter.mp hσ).2)))
    ?hi ?inj ?surj
  · intro σ hσ
    have hσ' := Finset.mem_filter.mp hσ
    obtain ⟨hσL, heq⟩ := hσ'
    simp only [Lfin, Finset.mem_filter, Finset.mem_univ, true_and] at hσL
    obtain ⟨hIsR, hexc⟩ := hσL
    have hmem := fiber_hmem σ j S i heq
    have hSeq : classFin σ = S := fiber_hS' σ j S i heq
    have hieq : classExc σ = i := fiber_hi' σ j S i heq
    rw [Finset.mem_product]
    constructor
    · change forwardS σ S hS hmem ∈ Cfin (j + 1) i
      simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨Nat.zero_lt_succ j, ?_⟩, ?_⟩
      · intro a b
        exact forward_circ_S σ S hS hT hmem a b
      · have hexS := forward_exc_S σ S hS hT hmem
        have hexS' : (S.filter (fun x => x < σ x)).card = classExc σ := by
          rw [← hSeq]
          rfl
        rw [hexS', hieq] at hexS
        exact hexS
    · change forwardT σ S hT hmem ∈ Lfin r (n - j) (m - i)
      simp only [Lfin, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · exact forward_isRMinus σ S hS hT hmem hIsR hj1
      · have hexT := forward_exc_T σ S hS hT hmem
        have hsplit := exc_split σ (classFin σ)
        have hcompl : (classFin σ)ᶜ = Sᶜ := by rw [hSeq]
        have hA : ((classFin σ).filter (fun x => x < σ x)).card = i := by
          rw [← hieq]
          rfl
        rw [hcompl] at hsplit
        -- hsplit : exc = i + (Sᶜ.filter).card; hexc : exc = m. So (Sᶜ.filter).card = m - i.
        have hcardT : (Sᶜ.filter (fun x => x < σ x)).card = m - i := by omega
        rw [hcardT] at hexT
        exact hexT
  · intro σ₁ h₁ σ₂ h₂ heq
    have H1 := fiber_hmem σ₁ j S i (Finset.mem_filter.mp h₁).2
    have H2 := fiber_hmem σ₂ j S i (Finset.mem_filter.mp h₂).2
    have c1 := combine_forward σ₁ S hS hT H1
    have c2 := combine_forward σ₂ S hS hT H2
    have hcomb_eq := congrArg
      (fun p : Equiv.Perm (Fin (j + 1)) × Equiv.Perm (Fin (n - j)) =>
        combine S hS hT p.1 p.2) heq
    exact c1.symm.trans (hcomb_eq.trans c2)
  · intro p hp
    obtain ⟨τ, π⟩ := p
    rw [Finset.mem_product] at hp
    obtain ⟨hτ, hπ⟩ := hp
    simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    simp only [Lfin, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    obtain ⟨⟨-, hcirc⟩, hexcτ⟩ := hτ
    obtain ⟨hIsRπ, hexcπ⟩ := hπ
    refine ⟨combine S hS hT τ π, ?_, ?_⟩
    · -- combine ∈ fiber: in Lfin and fiberMap = t.
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [Lfin, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · exact (isRMinus_combine S hS hT τ π hcirc hj1).mpr hIsRπ
        · rw [exc_combine]
          omega
      · -- fiberMap (combine) = ((j, S), i).
        have hClass : classFin (combine S hS hT τ π) = S := by
          ext x
          rw [mem_classFin_iff]
          exact (class_combine S hS hT τ π hcirc h0 x).symm
        have hIdx : classIdx (combine S hS hT τ π) = j := by
          change ((classFin (combine S hS hT τ π)).card - 1) = j
          rw [hClass, hS]
          omega
        have hExc : classExc (combine S hS hT τ π) = i := by
          change (((classFin (combine S hS hT τ π)).filter
            (fun x => x < combine S hS hT τ π x)).card) = i
          rw [hClass, card_exc_combine_S, hexcτ]
        unfold fiberMap
        rw [hIdx, hClass, hExc]
    · -- forward pair = (τ, π).
      rw [Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · exact forward_combine_S S hS hT τ π hcirc h0
      · exact forward_combine_T S hS hT τ π hcirc h0

/-- A sum of `if`s with condition independent of the index. -/
private theorem sum_if_const {ι : Type*} {M : Type*} [AddCommMonoid M]
    (s : Finset ι) (c : Prop) [Decidable c] (f : ι → M) :
    (∑ x ∈ s, if c then f x else 0) = if c then ∑ x ∈ s, f x else 0 := by
  by_cases hc : c <;> simp [hc]

/-- The image of `fiberMap` lies in `Idx`. -/
private theorem image_subset_Idx {r n m : ℕ} :
    Finset.image fiberMap (Lfin r (n + 1) m) ⊆ Idx r n m := by
  intro t ht
  rw [Finset.mem_image] at ht
  obtain ⟨σ, hσL, rfl⟩ := ht
  simp only [Lfin, Finset.mem_filter, Finset.mem_univ, true_and] at hσL
  obtain ⟨hIsR, hexc⟩ := hσL
  have hcard_le : (classFin σ).card ≤ r :=
    (isRMinusAssociatedCyclePerm_iff_card_sameCycle_le σ).mp hIsR 0
  have hj : classIdx σ ∈ Finset.Icc 0 (r - 1) := by
    rw [Finset.mem_Icc]
    unfold classIdx
    omega
  have hi : classExc σ ∈ Finset.range (m + 1) := by
    rw [Finset.mem_range]
    have hsplit := exc_split σ (classFin σ)
    have hce : ((classFin σ).filter (fun x => x < σ x)).card = classExc σ := rfl
    rw [hce] at hsplit
    omega
  rw [Idx, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
  exact ⟨⟨⟨hj, Finset.mem_univ _⟩, hi⟩, mem_classFin_self σ, card_classFin_eq σ⟩

/-- `Lfin` card as a sum over `Idx` fibers. -/
private theorem card_Lfin_eq_sum_Idx {r n m : ℕ} :
    (Lfin r (n + 1) m).card
      = ∑ t ∈ Idx r n m,
        ((Lfin r (n + 1) m).filter (fun σ => fiberMap σ = t)).card := by
  have h1 := Finset.card_eq_sum_card_image fiberMap (Lfin r (n + 1) m)
  rw [h1]
  apply Finset.sum_subset image_subset_Idx
  intro t _ htNim
  rw [Finset.card_eq_zero]
  ext σ
  simp only [Finset.mem_filter, Finset.notMem_empty]
  constructor
  · intro h
    exact absurd (Finset.mem_image.mpr ⟨σ, h.1, h.2⟩) htNim
  · intro h
    exact False.elim h

/-- The `Idx` sum in closed form. -/
private theorem sum_Idx_eq {r n m : ℕ} (hr : 2 ≤ r) :
    ∑ t ∈ Idx r n m, ((Lfin r (n + 1) m).filter (fun σ => fiberMap σ = t)).card
      = ∑ j ∈ Finset.Icc 0 (r - 1), n.choose j *
        ∑ i ∈ Finset.range (m + 1),
          circularEulerian (j + 1) i * rMinusAssociatedStirlingEulerian r (n - j) (m - i) := by
  have hr1 : 1 ≤ r := by omega
  have hfib : ∀ t ∈ Idx r n m,
      ((Lfin r (n + 1) m).filter (fun σ => fiberMap σ = t)).card
      = (Cfin (t.1.1 + 1) t.2).card * (Lfin r (n - t.1.1) (m - t.2)).card := by
    intro t ht
    rw [Idx, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
    obtain ⟨⟨⟨hj, -⟩, hi⟩, h0, hS⟩ := ht
    exact card_fiber t.1.2 t.2 h0 hS hj hi hr1
  rw [Finset.sum_congr rfl hfib]
  simp only [Idx, Finset.sum_filter, Finset.sum_product]
  simp only [sum_if_const]
  simp only [← Finset.sum_filter]
  simp only [Finset.sum_const, card_subsets_with_zero, nsmul_eq_mul,
    ← circ_eq_Cfin, ← rMinus_eq_Lfin]
  rfl

/-- The `j = 0` term equals `A_{n,m}`. -/
private theorem zero_term {r n m : ℕ} :
    n.choose 0 * ∑ i ∈ Finset.range (m + 1),
        circularEulerian (0 + 1) i * rMinusAssociatedStirlingEulerian r (n - 0) (m - i)
      = rMinusAssociatedStirlingEulerian r n m := by
  have hmem : 0 ∈ Finset.range (m + 1) := by
    rw [Finset.mem_range]
    omega
  have h0 : ∀ i ∈ Finset.range (m + 1), i ≠ 0 →
      circularEulerian 1 i * rMinusAssociatedStirlingEulerian r n (m - i) = 0 := by
    intro i _ hi0
    rw [circularEulerian_one, ite_eq_right hi0, zero_mul]
  have hsum : ∑ i ∈ Finset.range (m + 1),
        circularEulerian 1 i * rMinusAssociatedStirlingEulerian r n (m - i)
      = rMinusAssociatedStirlingEulerian r n m := by
    have h := Finset.sum_eq_single_of_mem 0 hmem h0
    rw [h]
    rw [circularEulerian_one, ite_eq_left rfl, Nat.sub_zero, one_mul]
  rw [show (0 : ℕ) + 1 = 1 from rfl, Nat.choose_zero_right, Nat.sub_zero, one_mul]
  exact hsum

/-- **Recurrence for permutations with cycle lengths at most r, by excedances.** Let $r \ge 2$.
An excedance of a permutation $\sigma$ is an $i$ with $\sigma(i) > i$. Let $A^{r-}_{n,m}$ be the
number of permutations of $\{1, \dots, n\}$ all of whose cycles have length at most $r$ and which
have exactly $m$ excedances, and let $C_{\ell,i}$ be the number of circular permutations of
$\ell$ objects (permutations with a single cycle through all points) with exactly $i$
excedances. Then for all natural numbers $n$ and $m$,
$$A^{r-}_{n+1,m} = \sum_{j=1}^{r-1} \binom{n}{j} \sum_{i=0}^{m} C_{j+1,i}\, A^{r-}_{n-j,m-i} +
A^{r-}_{n,m}.$$
A term with $j > n$ vanishes because $\binom{n}{j} = 0$; there $n - j$ is read as $0$.

Rakotoson and Rakotondrajao (Theorem 10) state $m \le n$; the recurrence for arbitrary natural
numbers $n$ and $m$ is derived here.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 10 (`jis-2025-25.5.7-thm-10`). -/
public theorem rMinusAssociatedStirlingEulerian_succ (r n m : ℕ)
    (hr : 2 ≤ r) :
    rMinusAssociatedStirlingEulerian r (n + 1) m =
      ∑ j ∈ Finset.Icc 1 (r - 1), n.choose j *
          ∑ i ∈ Finset.range (m + 1),
            circularEulerian (j + 1) i * rMinusAssociatedStirlingEulerian r (n - j) (m - i) +
        rMinusAssociatedStirlingEulerian r n m := by
  have hmain : rMinusAssociatedStirlingEulerian r (n + 1) m
      = ∑ j ∈ Finset.Icc 0 (r - 1), n.choose j *
        ∑ i ∈ Finset.range (m + 1),
          circularEulerian (j + 1) i * rMinusAssociatedStirlingEulerian r (n - j) (m - i) := by
    rw [rMinus_eq_Lfin, card_Lfin_eq_sum_Idx, sum_Idx_eq hr]
  have hsplit : Finset.Icc 0 (r - 1) = insert 0 (Finset.Icc 1 (r - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h0mem : (0 : ℕ) ∉ Finset.Icc 1 (r - 1) := by
    rw [Finset.mem_Icc]
    omega
  rw [hmain, hsplit, Finset.sum_insert h0mem, zero_term, add_comm]

/-! ### Splitting off the cycle of zero with separated first points -/

/-- When `S` contains zero and misses `1,…,s`, precisely the first `s` ranks in its
complement correspond to the points `1,…,s`. -/
private theorem complement_rank_lt {n j s : ℕ} (hs : s ≤ n) (S : Finset (Fin (n + 1)))
    (hT : Sᶜ.card = n - j) (h0 : 0 ∈ S) (hsep : ∀ i ∈ S, i.val ≤ s → i = 0)
    (i : Fin (n - j)) : (eT S hT i).val.val ≤ s ↔ i.val < s := by
  let A := Finset.univ.filter (fun a => (eT S hT a).val.val ≤ s)
  have hA : A.card = s := by
    let k : Fin (n + 1) := ⟨s, by omega⟩
    have hc : (Finset.Ioc 0 k).card = s := by simp [Fin.card_Ioc, k]
    rw [← hc]
    refine Finset.card_bij (fun a _ => (eT S hT a).val) ?_ ?_ ?_
    · intro a ha
      have hn : (eT S hT a).val ≠ 0 := fun h => (eT S hT a).property (h ▸ h0)
      exact Finset.mem_Ioc.mpr ⟨Fin.pos_of_ne_zero hn, (Finset.mem_filter.mp ha).2⟩
    · exact fun a _ b _ h => (eT S hT).injective (Subtype.ext h)
    · intro b hb
      obtain ⟨hb0, hbk⟩ := Finset.mem_Ioc.mp hb
      have hbS : b ∉ S := fun h => hb0.ne' (hsep b h hbk)
      obtain ⟨a, ha⟩ := (eT S hT).surjective ⟨b, hbS⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ha]; exact hbk⟩,
        congrArg Subtype.val ha⟩
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ A := fun a ha => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_trans (show (eT S hT a).val.val ≤ (eT S hT i).val.val from
        (eT S hT).monotone (Finset.mem_Iic.mp ha)) hi⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic, hA] at hcard
    exact hcard
  · intro hi
    by_contra hn
    have hsub : A ⊆ Finset.Iio i := by
      intro a ha
      exact Finset.mem_Iio.mpr ((eT S hT).lt_iff_lt.mp
        (show (eT S hT a).val.val < (eT S hT i).val.val from
          lt_of_le_of_lt (Finset.mem_filter.mp ha).2 (not_le.mp hn)))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio, hA] at this
    omega

private theorem firstPoints_combine {n j s : ℕ} (hs : s ≤ n) (S : Finset (Fin (n + 1)))
    (hS : S.card = j + 1) (hT : Sᶜ.card = n - j) (h0 : 0 ∈ S)
    (hsep : ∀ i ∈ S, i.val ≤ s → i = 0) (τ : Equiv.Perm (Fin (j + 1)))
    (π : Equiv.Perm (Fin (n - j))) :
    FirstPointsInDistinctCycles (s + 1) (n + 1) (combine S hS hT τ π) ↔
      FirstPointsInDistinctCycles s (n - j) π := by
  have hrank := complement_rank_lt hs S hT h0 hsep
  constructor
  · intro h a b ha hb hab
    apply (eT S hT).injective
    exact Subtype.ext (h _ _ (Nat.lt_succ_of_le ((hrank a).mpr ha))
      (Nat.lt_succ_of_le ((hrank b).mpr hb)) ((combine_sameCycle_T S hS hT τ π a b).mpr hab))
  · intro h a b ha hb hab
    by_cases haS : a ∈ S
    · by_cases hbS : b ∈ S
      · exact (hsep a haS (Nat.le_of_lt_succ ha)).trans (hsep b hbS (Nat.le_of_lt_succ hb)).symm
      · exact (combine_not_sameCycle S hS hT τ π haS hbS hab).elim
    by_cases hbS : b ∈ S
    · exact (combine_not_sameCycle S hS hT τ π hbS haS hab.symm).elim
    obtain ⟨i, rfl⟩ : ∃ i, (eT S hT i).val = a := ⟨(eT S hT).symm ⟨a, haS⟩, by simp⟩
    obtain ⟨k, rfl⟩ : ∃ k, (eT S hT k).val = b := ⟨(eT S hT).symm ⟨b, hbS⟩, by simp⟩
    rw [h i k ((hrank i).mp (Nat.le_of_lt_succ ha)) ((hrank k).mp (Nat.le_of_lt_succ hb))
      ((combine_sameCycle_T S hS hT τ π i k).mp hab)]

/-- On fixing the cycle support of `0`, the excedance weight factors into the circular
weight on that support and the weight on the relabelled complement. -/
private theorem firstPoints_fiber_weight {R : Type*} [Semiring R] (x : R) {n j s : ℕ}
    (r : ℕ) (hs : s ≤ n) (S : Finset (Fin (n + 1))) (hS : S.card = j + 1) (h0 : 0 ∈ S)
    (hsep : ∀ i ∈ S, i.val ≤ s → i = 0) :
    ∑ σ ∈ (Finset.univ.filter (fun σ => IsRMinusAssociatedCyclePerm r (n + 1) σ ∧
        FirstPointsInDistinctCycles (s + 1) (n + 1) σ)).filter (fun σ => classFin σ = S),
        x ^ excedanceCount (n + 1) σ =
      (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (j + 1)) =>
          (0 < j + 1 ∧ ∀ a b, τ.SameCycle a b) ∧ j + 1 ≤ r), x ^ excedanceCount (j + 1) τ) *
        ∑ π ∈ Finset.univ.filter (fun π => IsRMinusAssociatedCyclePerm r (n - j) π ∧
          FirstPointsInDistinctCycles s (n - j) π), x ^ excedanceCount (n - j) π := by
  have hT : Sᶜ.card = n - j := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  have hmem (σ : Equiv.Perm (Fin (n + 1))) (h : classFin σ = S) :
      ∀ i, i ∈ S ↔ σ.SameCycle 0 i := fun i => by rw [← h, mem_classFin_iff]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun p _ => combine S hS hT p.1 p.2)
    (fun σ h => (forwardS σ S hS (hmem σ (Finset.mem_filter.mp h).2),
      forwardT σ S hT (hmem σ (Finset.mem_filter.mp h).2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨τ, π⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨⟨⟨-, hc⟩, hj⟩, hr, hd⟩ := hp
    refine ⟨⟨(isRMinus_combine S hS hT τ π hc hj).mpr hr,
      (firstPoints_combine hs S hS hT h0 hsep τ π).mpr hd⟩, ?_⟩
    exact Finset.ext fun i => (mem_classFin_iff _ i).trans
      (class_combine S hS hT τ π hc h0 i).symm
  · intro σ hσ
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    obtain ⟨⟨hr, hd⟩, he⟩ := hσ
    have hj : j + 1 ≤ r := by
      rw [← hS, ← he]
      exact (isRMinusAssociatedCyclePerm_iff_card_sameCycle_le σ).mp hr 0
    refine ⟨⟨⟨Nat.succ_pos j, forward_circ_S σ S hS hT (hmem σ he)⟩, hj⟩,
      forward_isRMinus σ S hS hT (hmem σ he) hr hj, ?_⟩
    apply (firstPoints_combine hs S hS hT h0 hsep (forwardS σ S hS (hmem σ he)) _).mp
    rwa [combine_forward]
  · rintro ⟨τ, π⟩ hp
    have hc := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2.1.2
    exact Prod.ext (forward_combine_S S hS hT τ π hc h0) (forward_combine_T S hS hT τ π hc h0)
  · exact fun σ hσ => combine_forward σ S hS hT (hmem σ (Finset.mem_filter.mp hσ).2)
  · intro p _
    rw [exc_combine, pow_add]

/-- Weight each permutation by `x` to the number of excedances, for `x` in a semiring.
For `n, s, r : ℕ`, sum over permutations on `n + s + 1` points with all cycle lengths at
most `r` and the first `s + 1` points in distinct cycles. This sum is the sum over `0 ≤ j ≤ n`
of `n.choose j` times the weight sum of single cycles on `j + 1` points of length at most `r`
times the weight sum on `n - j + s` points with the same length bound and the first `s`
points in distinct cycles. The binomial coefficient chooses the unmarked members of the
cycle through zero. -/
public theorem rMinusFirstPoints_weight_succ {R : Type*} [Semiring R] (x : R) (r n s : ℕ) :
    ∑ σ ∈ Finset.univ.filter (fun σ => IsRMinusAssociatedCyclePerm r (n + s + 1) σ ∧
        FirstPointsInDistinctCycles (s + 1) (n + s + 1) σ), x ^ excedanceCount (n + s + 1) σ =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) *
        (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (j + 1)) =>
          (0 < j + 1 ∧ ∀ a b, τ.SameCycle a b) ∧ j + 1 ≤ r), x ^ excedanceCount (j + 1) τ) *
        ∑ π ∈ Finset.univ.filter (fun π => IsRMinusAssociatedCyclePerm r (n - j + s) π ∧
          FirstPointsInDistinctCycles s (n - j + s) π), x ^ excedanceCount (n - j + s) π := by
  let U := Finset.Ioi (⟨s, by omega⟩ : Fin (n + s + 1))
  let A := Finset.univ.filter (fun σ => IsRMinusAssociatedCyclePerm r (n + s + 1) σ ∧
    FirstPointsInDistinctCycles (s + 1) (n + s + 1) σ)
  have hU : U.card = n := by simp [U, Fin.card_Ioi]
  have htail (σ) (hσ : σ ∈ A) : (classFin σ).erase 0 ⊆ U := by
    intro i hi
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
    apply Finset.mem_Ioi.mpr
    change s < i.val
    by_contra! h
    exact hne ((Finset.mem_filter.mp hσ).2.2 i 0 (Nat.lt_succ_of_le h) (Nat.succ_pos _)
      ((mem_classFin_iff σ i).mp hm).symm)
  have hidx (σ) (hσ : σ ∈ A) : classIdx σ ∈ Finset.range (n + 1) := by
    have h := Finset.card_le_card (htail σ hσ)
    rw [hU, Finset.card_erase_of_mem (mem_classFin_self σ)] at h
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)
  rw [← Finset.sum_fiberwise_of_maps_to hidx]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn := Finset.mem_range.mp hj
  have hmap (σ) (hσ : σ ∈ A.filter (fun σ => classIdx σ = j)) :
      (classFin σ).erase 0 ∈ U.powersetCard j := by
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hσ
    refine Finset.mem_powersetCard.mpr ⟨htail σ hm, ?_⟩
    rw [Finset.card_erase_of_mem (mem_classFin_self σ)]
    exact he
  rw [← Finset.sum_fiberwise_of_maps_to hmap, mul_assoc, ← nsmul_eq_mul,
    ← show (U.powersetCard j).card = n.choose j by rw [Finset.card_powersetCard, hU],
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun T hT => ?_
  obtain ⟨ht, hc⟩ := Finset.mem_powersetCard.mp hT
  have hgt (i) (hi : i ∈ T) : s < i.val := by
    have hiU := ht hi
    simp only [U, Finset.mem_Ioi] at hiU
    exact hiU
  have hz : 0 ∉ T := fun h => Nat.not_lt_zero s (hgt 0 h)
  have hS : (insert 0 T).card = j + 1 := by rw [Finset.card_insert_of_notMem hz, hc]
  have hsep : ∀ i ∈ insert 0 T, i.val ≤ s → i = 0 := by
    intro i hi hle
    exact (Finset.mem_insert.mp hi).resolve_right fun h => (hgt i h).not_ge hle
  have hf : ((A.filter fun σ => classIdx σ = j).filter fun σ => (classFin σ).erase 0 = T) =
      A.filter fun σ => classFin σ = insert 0 T := by
    ext σ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨ha, -⟩, he⟩
      exact ⟨ha, by rw [← he, Finset.insert_erase (mem_classFin_self σ)]⟩
    · rintro ⟨ha, he⟩
      exact ⟨⟨ha, by rw [classIdx, he, hS, Nat.add_sub_cancel]⟩, by rw [he, Finset.erase_insert hz]⟩
  rw [hf, show n - j + s = n + s - j by omega]
  exact firstPoints_fiber_weight x r (by omega) _ hS (Finset.mem_insert_self _ _) hsep

end

end MetaMathlibExt
