/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Order.SuccPred.ENat

/-!
# List decoding from erasures and generalized Hamming weights

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercises 7.14–7.15, pp. 155–156.
-/

public section

namespace Cslib.CodingTheory.LinearCode

open Finset Module

variable {F ι : Type*} [Field F] [Fintype ι]

open scoped Classical in
/-- **Support of a subcode.** A coordinate belongs to the support of $D\le C$ if some word of
$D$ is nonzero at that coordinate.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.15, p. 156, for finite-field codes. -/
@[expose] noncomputable def subcodeSupport {C : LinearCode F ι} (D : Submodule F C) : Finset ι :=
  univ.filter fun i ↦ ∃ x ∈ D, x.val i ≠ 0

/-- **Generalized Hamming weight.** The $r$th weight is the least support size among the
$r$-dimensional subcodes. An empty family has weight $+\infty$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.15, p. 156, for the finite-field definition. The
infinite weight of an empty family is the convention used here. -/
@[expose] noncomputable def generalizedHammingWeight (C : LinearCode F ι) (r : ℕ) : ℕ∞ :=
  ⨅ (D : Submodule F C) (_ : finrank F D = r), ((subcodeSupport D).card : ℕ∞)

/-- **Erasure list bound.** After deleting any set of at most $e$ positions, every possible
assignment to the remaining coordinates has at most $L$ preimages in the code.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercises 7.14–7.15, pp. 155–156, for a finite alphabet and an
erasure budget within the block length. -/
@[expose] noncomputable def IsErasureListDecodable (C : LinearCode F ι) [Finite C]
    (e L : ℕ) : Prop :=
  ∀ (E : Finset ι), E.card ≤ e → ∀ y : {i // i ∉ E} → F,
    let _ := Fintype.ofFinite {x : C // (fun i : {i // i ∉ E} ↦ x.val i.val) = y}
    Fintype.card {x : C // (fun i : {i // i ∉ E} ↦ x.val i.val) = y} ≤ L

private theorem mem_support_iff {C : LinearCode F ι} {D : Submodule F C} {i : ι} :
    i ∈ subcodeSupport D ↔ ∃ x ∈ D, x.val i ≠ 0 := by classical simp [subcodeSupport]

private def readCoords (C : LinearCode F ι) (E : Finset ι) : C →ₗ[F] ({i // i ∉ E} → F) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem support_subset_iff {C : LinearCode F ι} (D : Submodule F C) (E : Finset ι) :
    subcodeSupport D ⊆ E ↔ D ≤ (readCoords C E).ker := by
  constructor
  · intro h x hx
    apply funext
    intro i
    by_contra hn
    exact i.property (h (mem_support_iff.mpr ⟨x, hx, hn⟩))
  · intro h i hi
    obtain ⟨x, hx, hn⟩ := mem_support_iff.mp hi
    by_contra hne
    exact hn (congrFun (LinearMap.mem_ker.mp (h hx)) ⟨i,hne⟩)

omit [Fintype ι] in
private theorem exists_subcode_dim {C : LinearCode F ι} (K : Submodule F C) {r : ℕ}
    (hr : r ≤ finrank F K) : ∃ D : Submodule F C, D ≤ K ∧ finrank F D = r := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hr
  let D := Submodule.span F (Set.range f)
  refine ⟨D.map K.subtype, K.map_subtype_le D, ?_⟩
  rw [Submodule.finrank_map_subtype_eq]
  simpa only [Fintype.card_fin] using finrank_span_eq_card hf

private theorem lt_weight_iff (C : LinearCode F ι) (e r : ℕ) :
    (e : ℕ∞) < generalizedHammingWeight C r ↔
      ∀ D : Submodule F C, finrank F D = r → e < (subcodeSupport D).card := by
  simp only [← ENat.natCast_add_one_le_iff, generalizedHammingWeight, le_iInf_iff]
  exact forall_congr' fun D ↦ forall_congr' fun _ ↦ by exact_mod_cast (Nat.succ_le_iff)

omit [Fintype ι] in
private theorem fiber_card {C : LinearCode F ι} (E : Finset ι) (z : C) :
    Nat.card {x : C // readCoords C E x = readCoords C E z} =
      Nat.card ((readCoords C E).ker) := by
  exact Nat.card_congr ((readCoords C E).toAddMonoidHom.fiberEquivKer z)

omit [Fintype ι] in
private theorem fibers_le_iff [Finite ι] [Fintype F] (C : LinearCode F ι) (E : Finset ι) {L : ℕ}
    (hL : 1 ≤ L) :
    (∀ y, Nat.card {x : C // readCoords C E x = y} ≤ L) ↔
      finrank F ((readCoords C E).ker) ≤ Nat.log (Fintype.card F) L := by
  let R := readCoords C E
  rw [Nat.le_log_iff_pow_le Fintype.one_lt_card (by omega)]
  have hc : Nat.card R.ker = Fintype.card F ^ finrank F R.ker := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
  change (∀ y, Nat.card {x : C // R x = y} ≤ L) ↔ _
  rw [← hc]
  constructor
  · intro h
    simpa only [R, fiber_card] using h (R 0)
  · intro h y
    by_cases hy : ∃ z, R z = y
    · obtain ⟨z, rfl⟩ := hy
      exact (fiber_card E z).le.trans h
    · have : IsEmpty {x : C // R x = y} := ⟨fun x ↦ hy ⟨x.val, x.property⟩⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _

/-- **Erasure list decoding criterion.** Over a field of size $q$, every observation with at
most $e$ erasures has at most $L\ge 1$ completions exactly when
$d_{\lfloor\log_q L\rfloor+1}(C)>e$. This also holds when $e$ exceeds the block length.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.15(2), p. 156, which asks to prove this criterion
for $1\le r\le n$ over $\mathbb F_q$. The version for budgets exceeding the block length, with
infinite weight when the indicated subcode dimension is unavailable, is proved here. -/
theorem isErasureListDecodable_iff_lt_generalizedHammingWeight [Fintype F]
    (C : LinearCode F ι) (e L : ℕ) (hL : 1 ≤ L) :
    IsErasureListDecodable C e L ↔
      (e : ℕ∞) < generalizedHammingWeight C (Nat.log (Fintype.card F) L + 1) := by
  simp only [IsErasureListDecodable, ← Nat.card_eq_fintype_card, lt_weight_iff]
  rw [Nat.card_eq_fintype_card (α := F)]
  constructor
  · intro h D hd
    by_contra! hs
    let E := subcodeSupport D
    have hk := (fibers_le_iff C E hL).mp (h E hs)
    have hle := Submodule.finrank_mono ((support_subset_iff D E).mp (by rfl))
    omega
  · intro h E he
    apply (fibers_le_iff C E hL).mpr
    by_contra! hn
    obtain ⟨D, hDK, hd⟩ := exists_subcode_dim (readCoords C E).ker hn
    exact (h D hd).not_ge ((card_le_card ((support_subset_iff D E).mpr hDK)).trans he)

/-- **First generalized weight.** The first generalized Hamming weight of a linear code is
its minimum Hamming distance.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.15(1), p. 156, which asks the reader to check this
over finite fields. The equality over any field, with infinity on both sides for the zero code,
is proved here. -/
theorem generalizedHammingWeight_one (C : LinearCode F ι) [DecidableEq F] :
    generalizedHammingWeight C 1 = C.minDist := by
  classical
  rw [minDist_eq_minWeight]
  apply le_antisymm
  · apply le_minWeight_iff.mpr
    intro x hx hn
    let c : C := ⟨x,hx⟩
    have hne : c ≠ 0 := fun he ↦ hn (congrArg Subtype.val he)
    let D := Submodule.span F {c}
    have hdim : finrank F D = 1 := finrank_span_singleton hne
    have hcard : (subcodeSupport D).card ≤ hammingNorm x := by
      apply card_le_card
      intro i hi
      obtain ⟨v,hv,hvi⟩ := mem_support_iff.mp hi
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
      apply mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro hxi
      apply hvi
      change a * x i = 0
      rw [hxi, mul_zero]
    exact (iInf_le_of_le D (iInf_le _ hdim)).trans (by exact_mod_cast hcard)
  · apply le_iInf; intro D; apply le_iInf; intro hd
    have hd' : finrank F D = 1 := hd
    have hne : D ≠ ⊥ := fun h ↦ Nat.zero_ne_one ((Submodule.finrank_eq_zero.mpr h).symm.trans hd')
    obtain ⟨c,hc,hc₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hm := minWeight_le c.property (fun h ↦ hc₀ (Subtype.ext h))
    have hs : hammingNorm c.val ≤ (subcodeSupport D).card := by
      apply card_le_card
      intro i hi
      exact mem_support_iff.mpr ⟨c,hc,(mem_filter.mp hi).2⟩
    exact hm.trans (by exact_mod_cast hs)

end Cslib.CodingTheory.LinearCode
