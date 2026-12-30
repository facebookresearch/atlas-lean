/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic

/-!
# Stable submonoids of a free monoid

A submonoid of a free monoid is free if and only if it is stable under overlapping
factorizations. Its basis then consists exactly of its nonidentity indecomposables.
See A. Saarela, *Hardness Results for Constant-Free Pattern Languages and Word Equations*,
ICALP 2020, [§2, Theorem 2](https://doi.org/10.4230/LIPIcs.ICALP.2020.140).
-/

@[expose] public section

namespace FreeMonoid

variable {α : Type*}

/-- A stable submonoid contains the middle word `v` whenever it contains all four words
`u`, `v * w`, `u * v`, and `w`. -/
def IsStableSubmonoid (M : Submonoid (FreeMonoid α)) : Prop :=
  ∀ ⦃u v w : FreeMonoid α⦄, u ∈ M → v * w ∈ M → u * v ∈ M → w ∈ M → v ∈ M

/-- Evaluate a list of basis words by concatenating them, in list order. -/
def basisProduct {B : Set (FreeMonoid α)} (xs : List B) : FreeMonoid α :=
  (xs.map Subtype.val).prod

/-- A basis is a set of members of the submonoid whose finite lists represent every
member of the submonoid exactly once. Unique representation forces every basis word to be
nonidentity (`IsSubmonoidBasis.one_not_mem`). -/
structure IsSubmonoidBasis (M : Submonoid (FreeMonoid α)) (B : Set (FreeMonoid α)) : Prop where
  /-- Every basis word belongs to the submonoid. -/
  subset : B ⊆ (M : Set (FreeMonoid α))
  /-- Two lists of basis words with the same product are equal. -/
  injective : Function.Injective (@basisProduct α B)
  /-- Every word in the submonoid is a product of basis words. -/
  factors : ∀ w ∈ M, ∃ xs : List B, basisProduct xs = w

/-- The empty word is not a basis word: otherwise `[1]` and `[]` would be two different
lists of basis words with the same product. -/
theorem IsSubmonoidBasis.one_not_mem {M : Submonoid (FreeMonoid α)} {B : Set (FreeMonoid α)}
    (hB : IsSubmonoidBasis M B) : (1 : FreeMonoid α) ∉ B := fun h =>
  List.cons_ne_nil _ _ (hB.injective (a₁ := [⟨1, h⟩]) (a₂ := [])
    (by simp [basisProduct]))

/-- A submonoid of words is free if it has a basis for concatenation. -/
def IsFreeSubmonoid (M : Submonoid (FreeMonoid α)) : Prop := ∃ B, IsSubmonoidBasis M B

/-- The canonical basis candidate consists of the nonempty words in `M` that cannot be
written as a product of two nonempty words in `M`. -/
def submonoidAtoms (M : Submonoid (FreeMonoid α)) : Set (FreeMonoid α) :=
  {w | w ∈ M ∧ w ≠ 1 ∧ ∀ u v, u ∈ M → v ∈ M → u ≠ 1 → v ≠ 1 → u * v ≠ w}

private theorem basisProduct_append {B : Set (FreeMonoid α)} (xs ys : List B) :
    basisProduct (xs ++ ys) = basisProduct xs * basisProduct ys := by
  simp [basisProduct, List.prod_append]

private theorem basisProduct_cons {B : Set (FreeMonoid α)} (x : B) (xs : List B) :
    basisProduct (x :: xs) = x.val * basisProduct xs := rfl

private theorem basisProduct_singleton {B : Set (FreeMonoid α)} (x : B) :
    basisProduct [x] = x.val := by rw [basisProduct_cons]; exact mul_one _

private theorem basisProduct_mem {M : Submonoid (FreeMonoid α)} {B : Set (FreeMonoid α)}
    (hB : B ⊆ (M : Set (FreeMonoid α))) (xs : List B) : basisProduct xs ∈ M := by
  induction xs with
  | nil => exact M.one_mem
  | cons x xs ih => exact M.mul_mem (hB x.property) ih

private theorem wordLength_pos {u : FreeMonoid α} (hu : u ≠ 1) : 0 < u.toList.length := by
  apply List.length_pos_iff.mpr
  intro h
  exact hu (toListEquiv.injective h)

private theorem left_eq_one_of_product_eq_one {u v : FreeMonoid α} (h : u * v = 1) : u = 1 := by
  have e := congrArg (fun w : FreeMonoid α => w.toList.length) h
  simp only [toList_mul, List.length_append, toList_one, List.length_nil] at e
  apply toListEquiv.injective
  change u.toList = []
  exact List.length_eq_zero_iff.mp (by omega)

private theorem basisProduct_cons_ne_one {B : Set (FreeMonoid α)} (hB : 1 ∉ B)
    (x : B) (xs : List B) : basisProduct (x :: xs) ≠ 1 := by
  intro h
  have e := left_eq_one_of_product_eq_one (basisProduct_cons x xs ▸ h)
  exact hB (e ▸ x.property)

private theorem nonempty_of_basisProduct_ne_one {B : Set (FreeMonoid α)} {xs : List B}
    (h : basisProduct xs ≠ 1) : xs ≠ [] := by
  rintro rfl
  exact h rfl

private theorem overlap_of_product_eq {a b c d : FreeMonoid α} (h : a * b = c * d) :
    (∃ v, c = a * v ∧ b = v * d) ∨ ∃ v, a = c * v ∧ d = v * b := by
  have h' : a.toList ++ b.toList = c.toList ++ d.toList := congrArg toList h
  rcases List.append_eq_append_iff.mp h' with ⟨v, hc, hb⟩ | ⟨v, ha, hd⟩
  · exact Or.inl ⟨ofList v, by simpa only [ofList_toList, ofList_append] using congrArg ofList hc,
    by simpa only [ofList_toList, ofList_append] using congrArg ofList hb⟩
  · exact Or.inr ⟨ofList v, by simpa only [ofList_toList, ofList_append] using congrArg ofList ha,
    by simpa only [ofList_toList, ofList_append] using congrArg ofList hd⟩

/-- Unique factorization over a basis forces stability under overlapping factorizations. -/
theorem IsSubmonoidBasis.isStableSubmonoid {M : Submonoid (FreeMonoid α)}
    {B : Set (FreeMonoid α)} (hB : IsSubmonoidBasis M B) : IsStableSubmonoid M := by
  intro u v w hu hvw huv hw
  obtain ⟨xs, hx⟩ := hB.factors u hu
  obtain ⟨ys, hy⟩ := hB.factors (v * w) hvw
  obtain ⟨zs, hz⟩ := hB.factors (u * v) huv
  obtain ⟨ts, ht⟩ := hB.factors w hw
  have e : xs ++ ys = zs ++ ts := hB.injective (by
    rw [basisProduct_append, basisProduct_append, hx, hy, hz, ht, mul_assoc])
  rcases List.append_eq_append_iff.mp e with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
  · have he := congrArg basisProduct hs
    rw [basisProduct_append, hx, hz] at he
    rw [mul_left_cancel he]
    exact basisProduct_mem hB.subset s
  · have he := congrArg basisProduct hs
    rw [basisProduct_append, hx, hz] at he
    have hc : v * basisProduct s = 1 := mul_left_cancel (a := u) (by
      simpa only [mul_assoc, mul_one] using he.symm)
    rw [left_eq_one_of_product_eq_one hc]
    exact M.one_mem

private theorem atoms_subset (M : Submonoid (FreeMonoid α)) :
    submonoidAtoms M ⊆ (M : Set (FreeMonoid α)) := fun _ h => h.1

private theorem one_not_mem_atoms (M : Submonoid (FreeMonoid α)) :
    1 ∉ submonoidAtoms M := fun h => h.2.1 rfl

private theorem factor_atoms (M : Submonoid (FreeMonoid α)) (w : FreeMonoid α) (hw : w ∈ M) :
    ∃ xs : List (submonoidAtoms M), basisProduct xs = w := by
  induction w using (measure (fun z : FreeMonoid α => z.toList.length)).wf.induction with
  | h w ih =>
    by_cases h1 : w = 1
    · exact ⟨[], h1.symm⟩
    by_cases hs : ∃ u ∈ M, ∃ v ∈ M, u ≠ 1 ∧ v ≠ 1 ∧ u * v = w
    · obtain ⟨u, hu, v, hv, hnu, hnv, rfl⟩ := hs
      have hpu := wordLength_pos hnu
      have hpv := wordLength_pos hnv
      have hlu : u.toList.length < (u * v).toList.length := by
        rw [toList_mul, List.length_append]
        omega
      have hlv : v.toList.length < (u * v).toList.length := by
        rw [toList_mul, List.length_append]
        omega
      obtain ⟨xs, hx⟩ := ih u hlu hu
      obtain ⟨ys, hy⟩ := ih v hlv hv
      exact ⟨xs ++ ys, by rw [basisProduct_append, hx, hy]⟩
    · have ha : w ∈ submonoidAtoms M := ⟨hw, h1, fun u v hu hv hnu hnv he =>
        hs ⟨u, hu, v, hv, hnu, hnv, he⟩⟩
      exact ⟨[⟨w, ha⟩], basisProduct_singleton _⟩

private theorem atoms_eq_of_overlap {M : Submonoid (FreeMonoid α)}
    (hM : IsStableSubmonoid M) {a b s t : FreeMonoid α}
    (ha : a ∈ submonoidAtoms M) (hb : b ∈ submonoidAtoms M)
    (hs : s ∈ M) (ht : t ∈ M) (e : a * s = b * t) : a = b := by
  rcases overlap_of_product_eq e with ⟨v, hb', hs'⟩ | ⟨v, ha', ht'⟩
  · have hv : v ∈ M := hM (atoms_subset M ha) (hs' ▸ hs) (hb' ▸ atoms_subset M hb) ht
    by_cases h1 : v = 1
    · simpa only [h1, mul_one] using hb'.symm
    exact (hb.2.2 a v ha.1 hv ha.2.1 h1 hb'.symm).elim
  · have hv : v ∈ M := hM hb.1 (ht' ▸ ht) (ha' ▸ ha.1) hs
    by_cases h1 : v = 1
    · simpa only [h1, mul_one] using ha'
    exact (ha.2.2 b v hb.1 hv hb.2.1 h1 ha'.symm).elim

private theorem atoms_injective {M : Submonoid (FreeMonoid α)} (hM : IsStableSubmonoid M) :
    Function.Injective (@basisProduct α (submonoidAtoms M)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys e
    cases ys with
    | nil => rfl
    | cons y ys => exact (basisProduct_cons_ne_one (one_not_mem_atoms M) y ys e.symm).elim
  | cons x xs ih =>
    intro ys e
    cases ys with
    | nil => exact (basisProduct_cons_ne_one (one_not_mem_atoms M) x xs e).elim
    | cons y ys =>
      rw [basisProduct_cons, basisProduct_cons] at e
      have he := atoms_eq_of_overlap hM x.property y.property
        (basisProduct_mem (atoms_subset M) xs) (basisProduct_mem (atoms_subset M) ys) e
      have hxy : x = y := Subtype.ext he
      subst y
      rw [ih (mul_left_cancel e)]

/-- In a stable submonoid, the nonidentity indecomposables are a basis. -/
theorem IsStableSubmonoid.isSubmonoidBasis_atoms {M : Submonoid (FreeMonoid α)}
    (hM : IsStableSubmonoid M) : IsSubmonoidBasis M (submonoidAtoms M) :=
  ⟨atoms_subset M, atoms_injective hM, factor_atoms M⟩

/-- Every basis of a submonoid of words is exactly its set of nonidentity indecomposables. -/
theorem IsSubmonoidBasis.eq_atoms {M : Submonoid (FreeMonoid α)} {B : Set (FreeMonoid α)}
    (hB : IsSubmonoidBasis M B) : B = submonoidAtoms M := by
  ext w
  constructor
  · intro hw
    refine ⟨hB.subset hw, fun e => hB.one_not_mem (e ▸ hw), ?_⟩
    intro u v hu hv hnu hnv he
    obtain ⟨xs, hx⟩ := hB.factors u hu
    obtain ⟨ys, hy⟩ := hB.factors v hv
    have hxs := nonempty_of_basisProduct_ne_one (hx ▸ hnu)
    have hys := nonempty_of_basisProduct_ne_one (hy ▸ hnv)
    have hs : xs ++ ys = [⟨w, hw⟩] := hB.injective (by
      rw [basisProduct_append, hx, hy, basisProduct_singleton, he])
    have e := congrArg List.length hs
    simp only [List.length_append, List.length_cons, List.length_nil] at e
    have px : 0 < xs.length := List.length_pos_iff.mpr hxs
    have py : 0 < ys.length := List.length_pos_iff.mpr hys
    omega
  · intro hw
    obtain ⟨xs, hxs⟩ := hB.factors w hw.1
    cases xs with
    | nil => exact (hw.2.1 hxs.symm).elim
    | cons x xs =>
      cases xs with
      | nil =>
        rw [basisProduct_singleton] at hxs
        exact hxs ▸ x.property
      | cons y ys =>
        have nx : x.val ≠ 1 := fun e => hB.one_not_mem (e ▸ x.property)
        have ny := basisProduct_cons_ne_one hB.one_not_mem y ys
        exact (hw.2.2 x.val (basisProduct (y :: ys)) (hB.subset x.property)
          (basisProduct_mem hB.subset _) nx ny (basisProduct_cons x _ ▸ hxs)).elim

/-- **Stability criterion for free submonoids.** A submonoid of a free monoid has unique
factorization over some basis if and only if it contains the middle of every overlap. -/
theorem isFreeSubmonoid_iff_isStableSubmonoid (M : Submonoid (FreeMonoid α)) :
    IsFreeSubmonoid M ↔ IsStableSubmonoid M :=
  ⟨fun ⟨_, hB⟩ => hB.isStableSubmonoid, fun h => ⟨_, h.isSubmonoidBasis_atoms⟩⟩

/-- A free submonoid has exactly one basis: the nonempty words that do not split into
two nonempty members of the submonoid. -/
theorem existsUnique_submonoidBasis_of_isFreeSubmonoid {M : Submonoid (FreeMonoid α)}
    (h : IsFreeSubmonoid M) : ∃! B, IsSubmonoidBasis M B := by
  have hM := (isFreeSubmonoid_iff_isStableSubmonoid M).mp h
  exact ⟨submonoidAtoms M, hM.isSubmonoidBasis_atoms, fun _ hB => hB.eq_atoms⟩

end FreeMonoid
