/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode

/-!
# Puncturing at a free or a recoverable coordinate

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §19.6, Exercises 19.1 and 19.3, pp. 387–388, ask for a dual-check
alternative and locality at most the dimension. Here the free-coordinate obstruction is
explicit; the all-coordinate repair result assumes minimum distance at least two.
-/

@[expose] public section

namespace Cslib.CodingTheory.LinearCode

open Module Finset Submodule

variable {F ι : Type*} [Field F]

/-- **Linear puncturing at one coordinate.**
Let $C$ be a linear code on coordinates $\iota$ over a field $F$, and fix $i\in\iota$.
The puncturing map takes a codeword to its restriction to indices other than $i$; its range
is the punctured code.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §19.6, Exercise 19.1, p. 387. -/
def punctureAt (C : LinearCode F ι) (i : ι) : C →ₗ[F] ({j : ι // j ≠ i} → F) :=
  (LinearMap.funLeft F F Subtype.val).comp C.subtype

variable [Fintype ι] [DecidableEq ι]

private lemma free_iff (C : LinearCode F ι) (i : ι) :
    Pi.single i (1 : F) ∈ C ↔ ∀ h ∈ dual C, h i = 0 := by
  conv_lhs => rw [← dual_dual C, mem_dual]
  simp only [single_dotProduct, one_mul]

omit [Fintype ι] in
private lemma short_repair [Finite ι] (C : LinearCode F ι) (i : ι)
    (free : Pi.single i (1 : F) ∉ C) :
    ∃ m ≤ finrank F C, ∃ (j : Fin m ↪ {s : ι // s ≠ i}) (a : Fin m → F),
      ∀ x : C, x.val i = ∑ l, a l * x.val (j l) := by
  classical
  let := Fintype.ofFinite ι
  have hn : ¬∀ h ∈ dual C, h i = 0 := fun h ↦ free ((free_iff C i).mpr h)
  push Not at hn
  obtain ⟨h, hh, hi⟩ := hn
  let ev (s : ι) : Dual F C := (LinearMap.proj (R := F) (φ := fun _ : ι ↦ F) s).comp C.subtype
  let v (s : {j : ι // j ≠ i}) := ev s.val
  have hrel : ∑ s, h s • ev s = 0 := by
    ext x
    exact (LinearMap.sum_apply ..).trans (mem_dual.mp hh x.val x.property)
  have hrest : ∑ s ∈ univ.erase i, h s • ev s = -(h i • ev i) := by
    exact eq_neg_of_add_eq_zero_left ((sum_erase_add univ _ (mem_univ i)).trans hrel)
  have hs : ∑ s ∈ univ.erase i, h s • ev s ∈ span F (Set.range v) := by
    refine Submodule.sum_mem _ fun s hsi ↦ Submodule.smul_mem _ _ (subset_span ?_)
    exact ⟨⟨s, ne_of_mem_erase hsi⟩, rfl⟩
  rw [hrest, Submodule.neg_mem_iff] at hs
  have hv : ev i ∈ span F (Set.range v) := inv_smul_smul₀ hi (ev i) ▸
    (span F (Set.range v)).smul_mem (h i)⁻¹ hs
  obtain ⟨T, j, hj, hspan, hlin⟩ := exists_linearIndependent' F v
  let := Fintype.ofInjective j hj
  rw [← hspan, mem_span_range_iff_exists_fun] at hv
  obtain ⟨a, ha⟩ := hv
  let e := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, hlin.fintype_card_le_finrank.trans_eq Subspace.dual_finrank_eq,
    e.toEmbedding.trans ⟨j, hj⟩, a ∘ e, fun x ↦ ?_⟩
  have he := DFunLike.congr_fun ha x
  rw [LinearMap.sum_apply] at he
  exact he.symm.trans (e.sum_comp (fun b ↦ a b * x.val (j b))).symm

/-- **Free-coordinate dichotomy and bounded linear repair.**
Let $C\subseteq F^\iota$ be a linear code of dimension $k$ over a field on a finite coordinate
set with decidable equality. Fix $i$ and let $e_i$ be its unit vector. Membership $e_i\in C$
is equivalent to vanishing at $i$ of every word of the dual (the dot-product orthogonal code).
In that case any codeword may take any replacement value at $i$ while its other entries remain
fixed. The punctured code has dimension $\max\{k-1,0\}$, and no function of the remaining
entries can determine the deleted value on all codewords. Otherwise puncturing is injective,
preserves dimension, and the deleted symbol is a fixed linear combination of at most $k$
distinct other coordinates. An empty combination is permitted for a coordinate identically zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §19.6, Exercises 19.1 and 19.3, pp. 387–388. The book asks for a
dual-check-or-free alternative and a locality bound. Here the punctured dimensions and exact
repair obstruction are proved over any field; the fixed linear repair applies only to nonfree
coordinates. -/
theorem freeCoordinate_dichotomy (C : LinearCode F ι) (i : ι) :
    let p := punctureAt C i
    let k := finrank F C
    let e := Pi.single i (1 : F)
    (e ∈ C ↔ ∀ h ∈ dual C, h i = 0) ∧
      (e ∈ C → (∀ x ∈ C, ∀ b : F, Function.update x i b ∈ C) ∧ finrank F p.range + 1 = k ∧
        ¬∃ f : ({s : ι // s ≠ i} → F) → F, ∀ x : C, f (p x) = x.val i) ∧
      (e ∉ C → Function.Injective p ∧ finrank F p.range = k ∧
        ∃ m ≤ k, ∃ (j : Fin m ↪ {s : ι // s ≠ i}) (a : Fin m → F),
          ∀ x : C, x.val i = ∑ l, a l * x.val (j l)) := by
  intro p k e
  refine ⟨free_iff C i, fun he ↦ ?_, fun hn ↦ ?_⟩
  · let u : C := ⟨e, he⟩
    have hu : u ≠ 0 := fun h ↦ (one_ne_zero : (1 : F) ≠ 0)
      (by simpa [u, e] using congrFun (congrArg Subtype.val h) i)
    have hpi : p u = 0 := by funext j; exact Pi.single_eq_of_ne j.property 1
    have hker : p.ker = F ∙ u := by
      ext x
      constructor
      · intro hx
        refine mem_span_singleton.mpr ⟨x.val i, Subtype.ext (funext fun j ↦ ?_)⟩
        by_cases hj : j = i
        · subst j; simp [u, e]
        · have hv := congrFun (LinearMap.mem_ker.mp hx) ⟨j, hj⟩
          change x.val i * e j = x.val j
          rw [show e j = 0 from Pi.single_eq_of_ne hj 1, mul_zero]; exact hv.symm
      · rintro hx
        obtain ⟨b, rfl⟩ := mem_span_singleton.mp hx
        exact LinearMap.mem_ker.mpr (by rw [map_smul, hpi, smul_zero])
    refine ⟨fun x hx b ↦ ?_, ?_, ?_⟩
    · have h := C.add_mem hx (C.smul_mem (b - x i) he)
      convert h using 1
      funext j
      by_cases hj : j = i <;> simp [hj, e]
    · have hd := p.finrank_range_add_finrank_ker
      rw [hker, finrank_span_singleton hu] at hd
      exact hd
    · rintro ⟨f, hf⟩
      have h := hf u
      rw [hpi, ← p.map_zero, hf 0] at h
      simp [u, e] at h
  · obtain ⟨m, hm, j, a, h⟩ := short_repair C i hn
    have hp : Function.Injective p := by
      intro x y hxy
      apply Subtype.ext; funext b
      by_cases hb : b = i
      · subst b
        rw [h x, h y]
        exact sum_congr rfl fun l _ ↦ congrArg (a l * ·) (congrFun hxy (j l))
      · exact congrFun hxy ⟨b, hb⟩
    exact ⟨hp, LinearMap.finrank_range_of_inj hp, m, hm, j, a, h⟩

omit [DecidableEq ι] in
/-- **Locality at most dimension for distance at least two.**
Let $C$ be a linear code of dimension $k$ over a field with decidable equality, on a finite
coordinate set. If its minimum Hamming distance is at least two, then
at every index $i$ the symbol of each codeword can be reconstructed by one linear combination
of $m\le k$ distinct coordinates different from $i$. The queried indices and coefficients
are fixed independently of the word. The zero code, whose minimum distance is infinite, is included.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §19.6, Exercise 19.3, p. 388 (distance-at-least-two case). -/
theorem locality_le_finrank_of_two_le_minDist [DecidableEq F] (C : LinearCode F ι)
    (hD : 2 ≤ C.minDist) (i : ι) :
    ∃ m ≤ finrank F C, ∃ (j : Fin m ↪ {s : ι // s ≠ i}) (a : Fin m → F),
      ∀ x : C, x.val i = ∑ l, a l * x.val (j l) := by
  classical
  apply short_repair
  intro he
  have hn : (Pi.single i 1 : ι → F) ≠ 0 := fun h ↦ (one_ne_zero : (1 : F) ≠ 0)
    (by simpa using congrFun h i)
  have h := hD.trans (minDist_le he C.zero_mem hn)
  have hw : hammingDist (Pi.single i 1 : ι → F) 0 = 1 := by
    simp [hammingDist, Pi.single_apply, ← Fintype.card_subtype]
  rw [hw] at h
  norm_num at h

end Cslib.CodingTheory.LinearCode
