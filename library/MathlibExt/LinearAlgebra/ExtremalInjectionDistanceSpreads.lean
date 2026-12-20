/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Largest subspace codes at half-dimensional injection distance

Count the nonzero vectors in the middle-dimensional members. Equality partitions the punctured
space and determines both exceptional members. Lines over a degree-$d$ field extension attain
the bound in dimension $2d$.
-/

namespace Submodule

open Finset Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Injection distance between subspaces.** It is the larger of the two dimensions minus
the dimension of the intersection. Dimensions are `Module.finrank`, which is $0$ for an
infinite-dimensional subspace, and the difference is truncated at $0$; for finite-dimensional
subspaces this is the injection distance.

Source: M. Gadouleau and Z. Yan, *Packing and Covering Properties of Subspace Codes for Error
Control in Random Linear Network Coding*, IEEE Trans. Inf. Theory 56 (2010), no. 5, 2097–2108,
[DOI](https://doi.org/10.1109/TIT.2010.2043780), read in
[arXiv:0811.4163v4](https://arxiv.org/pdf/0811.4163v4),
Section II, p. 2, attribute the injection metric to Silva and Kschischang [4, Def. 1]. -/
@[expose] public noncomputable def injectionDistance (P Q : Submodule K V) : ℕ :=
  max (finrank K P) (finrank K Q) - finrank K ↥(P ⊓ Q : Submodule K V)

/-- **Subspace spread.** A finite family of subspaces is a $d$-spread if every member has
dimension $d$, its members meet pairwise only at zero and every nonzero vector belongs to a
member. Dimension is `Module.finrank`, so for $d=0$ infinite-dimensional members also
qualify. -/
@[expose] public def IsFullSpread (d : ℕ) (S : Finset (Submodule K V)) : Prop :=
  (∀ P ∈ S, finrank K P = d) ∧ (S : Set (Submodule K V)).Pairwise Disjoint ∧
    ∀ x : V, x ≠ 0 → ∃ P ∈ S, x ∈ P

namespace InjectionPacking

private abbrev Sep (d : ℕ) (C : Finset (Submodule K V)) :=
  (C : Set (Submodule K V)).Pairwise (fun U W => d ≤ injectionDistance U W)

omit [FiniteDimensional K V] in
private lemma low_eq {d : ℕ} {C : Finset (Submodule K V)} (h : Sep d C) {U W}
    (hu : U ∈ C) (hw : W ∈ C) (hi : finrank K U < d) (hj : finrank K W < d) : U = W := by
  by_contra ne; have := h hu hw ne; unfold injectionDistance at this; omega

private lemma high_eq {d : ℕ} (hdim : finrank K V = 2 * d) {C : Finset (Submodule K V)}
    (h : Sep d C) {U W} (hu : U ∈ C) (hw : W ∈ C) (hi : d < finrank K U)
    (hj : d < finrank K W) : U = W := by
  by_contra ne; have := h hu hw ne; unfold injectionDistance at this
  have := U.finrank_sup_add_finrank_inf_eq W; have := (U ⊔ W).finrank_le
  have := U.finrank_le; have := W.finrank_le; omega

private lemma mid_disj {d : ℕ} (hd : 0 < d) {C : Finset (Submodule K V)} (h : Sep d C)
    {U W} (hu : U ∈ C) (hw : W ∈ C) (ne : U ≠ W) (hi : finrank K U = d)
    (hj : finrank K W = d) : Disjoint U W := by
  rw [disjoint_iff, ← Submodule.finrank_eq_zero]
  have hx : d ≤ injectionDistance U W := h hu hw ne
  unfold injectionDistance at hx; rw [hi, hj, max_self] at hx; omega

variable [Finite K] [Finite V]

private noncomputable def points (P : Submodule K V) : Finset V := by
  classical exact (P : Set V).toFinite.toFinset.erase 0

omit [FiniteDimensional K V] [Finite K] in
private lemma in_points {x : V} {P : Submodule K V} : x ∈ points P ↔ x ≠ 0 ∧ x ∈ P := by
  classical simp [points]

omit [Finite K] in
private lemma count_points (P : Submodule K V) :
    (points P).card = Nat.card K ^ finrank K P - 1 := by
  classical
  rw [points, Finset.card_erase_of_mem (by simp),
    ← Nat.card_eq_card_finite_toFinset]
  change Nat.card P - 1 = _; rw [Module.natCard_eq_pow_finrank (K := K)]

omit [Finite K] in
private lemma count_all : (points (⊤ : Submodule K V)).card = Nat.card K ^ finrank K V - 1 := by
  rw [count_points, finrank_top]

omit [FiniteDimensional K V] [Finite K] in
private lemma disj_points (S : Finset (Submodule K V))
    (h : (S : Set (Submodule K V)).Pairwise Disjoint) :
    (S : Set (Submodule K V)).PairwiseDisjoint points := by
  intro P hp Q hq ne; apply Finset.disjoint_left.mpr; intro x hx hy
  exact (in_points.mp hx).1 ((Submodule.disjoint_def.mp (h hp hq ne)) x
    (in_points.mp hx).2 (in_points.mp hy).2)

open scoped Classical in
omit [Finite K] in
private lemma partial_count {d : ℕ} (S : Finset (Submodule K V))
    (dim : ∀ P ∈ S, finrank K P = d) (dis : (S : Set (Submodule K V)).Pairwise Disjoint) :
    (S.biUnion points).card = S.card * (Nat.card K ^ d - 1) := by
  classical
  rw [Finset.card_biUnion (disj_points S dis)]
  exact sum_const_nat (fun P h => (count_points P).trans (by rw [dim P h]))

open scoped Classical in
omit [FiniteDimensional K V] [Finite K] in
private lemma sub_all (S : Finset (Submodule K V)) :
    S.biUnion points ⊆ points (⊤ : Submodule K V) := by
  classical intro x hx; obtain ⟨P, _, hp⟩ := mem_biUnion.mp hx
  exact in_points.mpr ⟨(in_points.mp hp).1, trivial⟩

open scoped Classical in
omit [FiniteDimensional K V] [Finite K] in
private lemma cover_iff (S : Finset (Submodule K V)) :
    (∀ x : V, x ≠ 0 → ∃ P ∈ S, x ∈ P) ↔ S.biUnion points = points (⊤ : Submodule K V) := by
  classical
  refine ⟨fun h => Finset.Subset.antisymm (sub_all S) ?_, fun h x hx => ?_⟩
  · intro x hx; obtain ⟨P, hp, hxP⟩ := h x (in_points.mp hx).1
    exact mem_biUnion.mpr ⟨P, hp, in_points.mpr ⟨(in_points.mp hx).1, hxP⟩⟩
  · obtain ⟨P, hp, hxP⟩ := mem_biUnion.mp (h ▸ in_points.mpr ⟨hx, trivial⟩ : x ∈ _)
    exact ⟨P, hp, (in_points.mp hxP).2⟩

private lemma factor_count (a : ℕ) (h : 0 < a) : a ^ 2 - 1 = (a + 1) * (a - 1) := by
  have ha : a - 1 + 1 = a := by omega
  have hh := congrArg (fun t => (a + 1) * t) ha
  simp only [Nat.mul_add, Nat.mul_one] at hh
  nlinarith [Nat.sub_add_cancel (show 1 ≤ a ^ 2 by exact pow_pos h _)]

open scoped Classical in
private lemma partial_bound {d : ℕ} (hd : 0 < d) (hdim : finrank K V = 2 * d)
    (S : Finset (Submodule K V)) (dim : ∀ P ∈ S, finrank K P = d)
    (dis : (S : Set (Submodule K V)).Pairwise Disjoint) :
    S.card ≤ Nat.card K ^ d + 1 ∧
      (S.card = Nat.card K ^ d + 1 ↔ ∀ x : V, x ≠ 0 → ∃ P ∈ S, x ∈ P) := by
  classical
  have hq : 1 < Nat.card K := by
    let := Fintype.ofFinite K; simpa using (Fintype.one_lt_card (α := K))
  have ha : 1 < Nat.card K ^ d := one_lt_pow₀ hq hd.ne'
  have htot : (points (⊤ : Submodule K V)).card =
      (Nat.card K ^ d + 1) * (Nat.card K ^ d - 1) := by
    rw [count_all, hdim, Nat.mul_comm 2 d, pow_mul, factor_count _ (by omega)]
  have hprod := partial_count S dim dis
  have hle := Finset.card_le_card (sub_all S)
  rw [hprod, htot] at hle
  have hp : 0 < Nat.card K ^ d - 1 := by omega
  refine ⟨Nat.le_of_mul_le_mul_right hle hp, ?_⟩
  rw [cover_iff]; constructor
  · intro hc; apply Finset.eq_of_subset_of_card_le (sub_all S); rw [hprod, htot, hc]
  · intro hc
    exact Nat.eq_of_mul_eq_mul_right hp (hprod.symm.trans ((congrArg Finset.card hc).trans htot))

open scoped Classical in
private theorem big_top {d : ℕ} (hdim : finrank K V = 2 * d) {C S : Finset (Submodule K V)}
    (sep : Sep d C) (inc : S ⊆ C) (dim : ∀ P ∈ S, finrank K P = d)
    (cov : ∀ x : V, x ≠ 0 → ∃ P ∈ S, x ∈ P) (hc : S.card = Nat.card K ^ d + 1)
    {W} (hw : W ∈ C) (hi : d < finrank K W) : W = ⊤ := by
  classical
  let w := finrank K W
  let q := Nat.card K
  have cover : points W ⊆ S.biUnion (fun P => points (W ⊓ P)) := by
    intro x hx; obtain ⟨P, hp, hxP⟩ := cov x (in_points.mp hx).1
    exact mem_biUnion.mpr ⟨P, hp, in_points.mpr ⟨(in_points.mp hx).1, (in_points.mp hx).2, hxP⟩⟩
  have bound (P) (hp : P ∈ S) : (points (W ⊓ P)).card ≤ q ^ (w - d) - 1 := by
    have dn := dim P hp
    have ne : W ≠ P := by intro e; rw [e, dn] at hi; omega
    have h : d ≤ injectionDistance W P := sep hw (inc hp) ne
    unfold injectionDistance at h; rw [dn, max_eq_left hi.le] at h
    rw [count_points]; apply Nat.sub_le_sub_right
    apply Nat.pow_le_pow_right (Nat.card_pos (α := K)); change finrank K ↥(W ⊓ P) ≤ finrank K W - d
    have := Submodule.finrank_mono (inf_le_left : W ⊓ P ≤ W); omega
  have hle := (Finset.card_le_card cover).trans (S.card_biUnion_le_card_mul _ _ bound)
  rw [count_points, hc] at hle
  have hq : 1 < q := by let := Fintype.ofFinite K; simpa [q] using (Fintype.one_lt_card (α := K))
  have hwq : q ^ w = q ^ d * q ^ (w - d) := by rw [← pow_add]; congr 1; dsimp [w]; omega
  have hnum : q ^ w - 1 ≤ (q ^ d + 1) * (q ^ (w - d) - 1) := hle
  have hs : q ^ (w - d) - 1 + 1 = q ^ (w - d) := Nat.sub_add_cancel (pow_pos (by omega : 0 < q) _)
  have ht : q ^ w - 1 + 1 = q ^ w := Nat.sub_add_cancel (pow_pos (by omega : 0 < q) _)
  by_contra hnt
  have hwd : w < 2 * d := by
    have hlt := W.finrank_le; have hne := mt (@Submodule.eq_top_of_finrank_eq K V _ _ _ _ W) hnt
    dsimp [w]; omega
  have hpow : q ^ (w - d) < q ^ d := Nat.pow_lt_pow_right hq (by dsimp [w] at *; omega)
  nlinarith [congrArg (q ^ d * ·) hs]

open scoped Classical in
private theorem characterize {d : ℕ} (hd : 0 < d) (hdim : finrank K V = 2 * d)
    (C : Finset (Submodule K V)) (sep : Sep d C) :
    C.card ≤ Nat.card K ^ d + 3 ∧ (C.card = Nat.card K ^ d + 3 →
      ∃ S, IsFullSpread d S ∧ C = insert ⊥ (insert ⊤ S)) := by
  classical
  let L := C.filter (fun U : Submodule K V => finrank K U < d)
  let S := C.filter (fun U : Submodule K V => finrank K U = d)
  let H := C.filter (fun U : Submodule K V => d < finrank K U)
  have part : L.card + S.card + H.card = C.card := by
    calc
      _ = ∑ P ∈ C, ((if finrank K P < d then 1 else 0) + (if finrank K P = d then 1 else 0) +
          (if d < finrank K P then 1 else 0) : ℕ) := by simp [sum_add_distrib, L, S, H]
      _ = C.card := by
        conv_rhs => rw [← Nat.mul_one C.card]
        apply sum_const_nat; intro P _; split_ifs <;> omega
  have hl : L.card ≤ 1 := card_le_one.mpr fun U hu W hw => low_eq sep
    (mem_filter.mp hu).1 (mem_filter.mp hw).1 (mem_filter.mp hu).2 (mem_filter.mp hw).2
  have hh : H.card ≤ 1 := card_le_one.mpr fun U hu W hw => high_eq hdim sep
    (mem_filter.mp hu).1 (mem_filter.mp hw).1 (mem_filter.mp hu).2 (mem_filter.mp hw).2
  have inc : S ⊆ C := filter_subset _ _
  have dim : ∀ P ∈ S, finrank K P = d := fun _ hp => (mem_filter.mp hp).2
  have dis : (S : Set (Submodule K V)).Pairwise Disjoint := fun U hu W hw ne =>
    mid_disj hd sep (inc hu) (inc hw) ne (dim U hu) (dim W hw)
  obtain ⟨hs, eqv⟩ := partial_bound hd hdim S dim dis
  refine ⟨by omega, fun heq => ?_⟩
  have sc : S.card = Nat.card K ^ d + 1 := by omega
  have cov := eqv.mp sc
  have low (U) (hu : U ∈ L) : U = ⊥ := by
    apply bot_unique; intro x hx; by_contra hn
    have hn' : x ≠ 0 := hn
    obtain ⟨P, hp, hxP⟩ := cov x hn'
    have hi := (mem_filter.mp hu).2
    have ne : U ≠ P := by rintro rfl; have := dim U hp; omega
    have dist : d ≤ injectionDistance U P := sep (mem_filter.mp hu).1 (inc hp) ne
    unfold injectionDistance at dist; rw [dim P hp, max_eq_right hi.le] at dist
    have hz : U ⊓ P = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact hn (hz ▸ (show x ∈ U ⊓ P from ⟨hx, hxP⟩))
  have big (W) (hw : W ∈ H) : W = ⊤ := big_top hdim sep inc dim cov sc
    (mem_filter.mp hw).1 (mem_filter.mp hw).2
  obtain ⟨U, hu⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨W, hw⟩ := card_pos.mp (show 0 < H.card by omega)
  have hb : (⊥ : Submodule K V) ∈ C := low U hu ▸ (mem_filter.mp hu).1
  have ht : (⊤ : Submodule K V) ∈ C := big W hw ▸ (mem_filter.mp hw).1
  refine ⟨S, ⟨dim, dis, cov⟩, Finset.Subset.antisymm ?_ (insert_subset hb (insert_subset ht inc))⟩
  intro P hp; rcases lt_trichotomy (finrank K P) d with h | h | h
  · exact mem_insert.mpr (.inl (low P (mem_filter.mpr ⟨hp, h⟩)))
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hp, h⟩))
  · exact mem_insert_of_mem (mem_insert.mpr (.inl (big P (mem_filter.mpr ⟨hp, h⟩))))

open scoped Classical in
private theorem augmented {d : ℕ} (hd : 0 < d) (hdim : finrank K V = 2 * d)
    {S : Finset (Submodule K V)} (s : IsFullSpread d S) :
    Sep d (insert ⊥ (insert ⊤ S)) ∧ (insert ⊥ (insert ⊤ S)).card = Nat.card K ^ d + 3 := by
  classical
  obtain ⟨dim, dis, cov⟩ := s
  have sc := (partial_bound hd hdim S dim dis).2.mpr cov
  have hb : (⊥ : Submodule K V) ∉ S := by intro h; have := dim _ h; simp at this; omega
  have ht : (⊤ : Submodule K V) ∉ S := by
    intro h; have := dim _ h; rw [finrank_top, hdim] at this; omega
  have bt : (⊥ : Submodule K V) ≠ ⊤ := by
    intro e; have h := congrArg (fun P : Submodule K V => finrank K P) e
    simp only [finrank_bot, finrank_top, hdim] at h; omega
  refine ⟨?_, by simp [bt, hb, ht, sc]⟩
  have entry (P Q T : Submodule K V) (h : P ⊓ Q = T) : injectionDistance P Q =
      max (finrank K P) (finrank K Q) - finrank K T :=
    congrArg (fun T : Submodule K V => max (finrank K P) (finrank K Q) - finrank K T) h
  intro P hp Q hq ne
  simp only [Finset.coe_insert, Set.mem_insert_iff] at hp hq
  rcases hp with rfl | rfl | hp <;> rcases hq with rfl | rfl | hq
  · exact (ne rfl).elim
  · rw [entry _ _ _ (bot_inf_eq _)]; simp [hdim]; omega
  · rw [entry _ _ _ (bot_inf_eq _)]; simp [dim Q hq]
  · rw [entry _ _ _ (top_inf_eq _)]; simp [hdim]; omega
  · exact (ne rfl).elim
  · rw [entry _ _ _ (top_inf_eq _)]; simp [dim Q hq, hdim]; omega
  · rw [entry _ _ _ (inf_bot_eq _)]; simp [dim P hp]
  · rw [entry _ _ _ (inf_top_eq _)]; simp [dim P hp, hdim]; omega
  · rw [entry _ _ _ (dis hp hq ne).eq_bot]; simp [dim P hp, dim Q hq]

omit [Finite V] in
private theorem construct_spread (d : ℕ) (hd : 0 < d) (hdim : finrank K V = 2 * d) :
    ∃ S : Finset (Submodule K V), IsFullSpread d S := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists K
  let : CharP K p := hp
  let : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let : NeZero d := ⟨hd.ne'⟩
  let E := FiniteField.Extension K p d
  have hf : finrank K E = d := FiniteField.finrank_extension K p d
  let e : (E × E) ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_prod, hf, hdim]; omega)
  let f (L : Submodule E (E × E)) := (L.restrictScalars K).map e.toLinearMap
  have mem (L : Submodule E (E × E)) (v : V) : v ∈ f L ↔ e.symm v ∈ L := by
    change (∃ x ∈ L.restrictScalars K, e x = v) ↔ _
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hx; exact ⟨_, hx, e.apply_symm_apply _⟩
  let := Fintype.ofFinite (Submodule E (E × E))
  let lines := Finset.univ.filter (fun L : Submodule E (E × E) => finrank E L = 1)
  let S := lines.image f
  have dim (L : Submodule E (E × E)) (hL : L ∈ lines) : finrank K (f L) = d := by
    have ht := finrank_mul_finrank K E L
    rw [(mem_filter.mp hL).2, mul_one, hf] at ht
    change finrank K ((L.restrictScalars K).map e.toLinearMap) = d
    exact ((L.restrictScalars K).equivMapOfInjective _ e.injective).finrank_eq.symm.trans ht.symm
  refine ⟨S, ?_, ?_, ?_⟩
  · intro P hp; obtain ⟨L, hL, rfl⟩ := mem_image.mp hp; exact dim L hL
  · intro P hp Q hq ne; obtain ⟨L, hL, rfl⟩ := mem_image.mp hp
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hq
    apply Submodule.disjoint_def.mpr; intro v hv hw; by_contra hn
    have hx : e.symm v ≠ 0 := by simpa using hn
    let A := E ∙ e.symm v
    have h1 : finrank E A = 1 := finrank_span_singleton hx
    have eqn (T : Submodule E (E × E)) (ht : T ∈ lines) (hm : v ∈ f T) : A = T :=
      Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem ..).mpr ((mem T v).mp hm))
        (h1.trans (mem_filter.mp ht).2.symm)
    exact ne (congrArg f ((eqn L hL hv).symm.trans (eqn M hM hw)))
  · intro v hv
    have hx : e.symm v ≠ 0 := by simpa using hv
    let L := E ∙ e.symm v
    refine ⟨f L, mem_image.mpr ⟨L, mem_filter.mpr ⟨mem_univ _, finrank_span_singleton hx⟩, rfl⟩, ?_⟩
    exact (mem L v).mpr (mem_span_singleton_self _)

end InjectionPacking

open InjectionPacking

open scoped Classical in
/-- **Largest subspace codes at half-dimensional injection distance.** Let $V$ have dimension
$2d$ over a field of order $q$, with $d\ge1$. If the injection distance between distinct members
of a family $C$ is at least $d$, then $|C|\le q^d+3$. Equality holds exactly when $C$ consists
of $0$, $V$, and a spread of $d$-dimensional subspaces: their nonzero vectors partition
$V\setminus\{0\}$.

Source: M. Gadouleau and Z. Yan, *Packing and Covering Properties of Subspace Codes for Error
Control in Random Linear Network Coding*, IEEE Trans. Inf. Theory 56 (2010), no. 5, 2097–2108,
[DOI](https://doi.org/10.1109/TIT.2010.2043780), read in
[arXiv:0811.4163v4](https://arxiv.org/pdf/0811.4163v4#page=7),
Proposition 12, p. 7. For $d\ge2$ their dimension reduction bounds the number of exceptional
members by two and allows the zero and whole spaces to be added to a middle-dimensional code.
The value $q^d+3$, the characterization of every equality case and the inclusion of $d=1$
are derived here. -/
public theorem card_injectionPacking_le_iff_spread [Finite K] {d : ℕ} (hd : 0 < d)
    (hdim : finrank K V = 2 * d) (C : Finset (Submodule K V))
    (h : (C : Set (Submodule K V)).Pairwise (fun P Q => d ≤ injectionDistance P Q)) :
    C.card ≤ Nat.card K ^ d + 3 ∧ (C.card = Nat.card K ^ d + 3 ↔
      ∃ S, IsFullSpread d S ∧ C = insert ⊥ (insert ⊤ S)) := by
  classical
  have : Finite V := Module.finite_of_finite K
  obtain ⟨hb, he⟩ := characterize hd hdim C h
  exact ⟨hb, he, fun ⟨S, hs, e⟩ => e ▸ (augmented hd hdim hs).2⟩

open scoped Classical in
/-- **A spread gives a maximum-size injection packing.** If $d\ge1$ and $S$ is a spread of
$d$-planes in a $2d$-dimensional space over the field of $q$ elements, adjoining the zero and
whole subspaces gives $q^d+3$ members at pairwise injection distance at least $d$.

Source: M. Gadouleau and Z. Yan, *Packing and Covering Properties of Subspace Codes for Error
Control in Random Linear Network Coding*, IEEE Trans. Inf. Theory 56 (2010), no. 5, 2097–2108,
[DOI](https://doi.org/10.1109/TIT.2010.2043780), read in
[arXiv:0811.4163v4](https://arxiv.org/pdf/0811.4163v4#page=7), proof of Proposition 12, p. 7,
adjoin the two endpoints for $d\ge2$. The size formula for a spread and $d=1$ are derived here. -/
public theorem IsFullSpread.injectionPacking [Finite K] {d : ℕ} (hd : 0 < d)
    (hdim : finrank K V = 2 * d) {S : Finset (Submodule K V)} (hs : IsFullSpread d S) :
    let C := insert ⊥ (insert ⊤ S)
    (C : Set (Submodule K V)).Pairwise (fun P Q => d ≤ injectionDistance P Q) ∧
      C.card = Nat.card K ^ d + 3 := by
  have : Finite V := Module.finite_of_finite K
  exact augmented hd hdim hs

/-- **Attainment of the half-dimension injection bound.** In every $2d$-dimensional vector
space over a field of order $q$, for $d\ge1$, there exists a family of $q^d+3$ subspaces with
all pairwise injection distances at least $d$. -/
public theorem exists_injectionPacking_card [Finite K] {d : ℕ} (hd : 0 < d)
    (hdim : finrank K V = 2 * d) : ∃ C : Finset (Submodule K V),
    (C : Set (Submodule K V)).Pairwise (fun P Q => d ≤ injectionDistance P Q) ∧
      C.card = Nat.card K ^ d + 3 := by
  classical
  have : Finite V := Module.finite_of_finite K
  obtain ⟨S, hs⟩ := construct_spread d hd hdim
  exact ⟨_, augmented hd hdim hs⟩

end Submodule
