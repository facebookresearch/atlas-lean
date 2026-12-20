/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon

/-!
# Polynomial recovery from overlapping query and sample sets

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §21.3, Lemma 21.3.1, pp. 410–411.
-/

@[expose] public section

namespace Cslib.CodingTheory.ReedSolomon

open Finset Polynomial

variable {F : Type*} [Field F] [DecidableEq F] {t : ℕ} {Q : Finset F}

/-- **Decode a partial evaluation table.** Work over a field $F$ with decidable equality. On a
finite set $T$, store one value per node. Enumerate the $t$ distinct query nodes $Q$ by $q$.
Read the table on $Q\cap T$ and use the supplied fill elsewhere. Run the Berlekamp–Welch decoder
with degree bound $k$ and error budget $\lfloor\max(t-k,0)/2\rfloor$. The result is an optional
polynomial. The key solver is the existing choice-based solver, with no runtime claim.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §21.3, Lemma 21.3.1, pp. 410–411. The lemma concerns
recovery in a finite-field fuzzy vault using errors-and-erasures decoding. This definition accepts
an arbitrary finite table over a field with decidable equality and fills missing query coordinates
before errors-only decoding. -/
noncomputable def decodeOverlap (q : Fin t ≃ Q) (k : ℕ) (T : Finset F) (value : T → F)
    (fill : F → F) : Option F[X] :=
  let α (j : Fin t) : F := q j
  decode (KeySolver.ofChoice α k ((t - k) / 2)) fun j ↦
    if h : α j ∈ T then value ⟨α j, h⟩ else fill (α j)

/-- **Recovery at the overlap threshold.** Over a field with decidable equality, let the
polynomial $P$ have degree below $k\le t$. On a set $T$ of distinct keys, suppose the stored
values equal $P(a)$ for every member of a designated $t$-element subset $A$. Enumerate another
set $Q$ of $t$ nodes in any order. If $|A\setminus Q|\le\lfloor\max\{t-k,0\}/2\rfloor$, the
decoder returns $P$. Stored values elsewhere and fills for missing queries may be arbitrary.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §21.3, Lemma 21.3.1, pp. 410–411. The lemma recovers the
coefficient vector in a finite-field fuzzy vault using errors-and-erasures decoding. This theorem
instead recovers the polynomial over any field with decidable equality, admits zero parameters, and
allows arbitrary off-sample values and fills; it asserts no running-time bound. -/
theorem decodeOverlap_eq_some (q : Fin t ≃ Q) {k : ℕ} (hkt : k ≤ t) (T A : Finset F)
    (hA : A.card = t) (hAT : A ⊆ T) (value : T → F) (fill : F → F) (P : F[X])
    (hP : P.degree < k) (hval : ∀ a : A, value ⟨a.val, hAT a.property⟩ = P.eval a.val)
    (hoverlap : (A \ Q).card ≤ (t - k) / 2) : decodeOverlap q k T value fill = some P := by
  let α (j : Fin t) : F := q j
  let y (j : Fin t) := if h : α j ∈ T then value ⟨α j, h⟩ else fill (α j)
  have hinj : Function.Injective α := Subtype.val_injective.comp q.injective
  apply (decode_eq_some_iff hinj (show 2 * ((t - k) / 2) + k ≤ t by omega)
    (KeySolver.ofChoice α k ((t - k) / 2))).mpr
  refine ⟨hP, ?_⟩
  change (univ.filter fun j ↦ y j ≠ encode α P j).card ≤ _
  have hQ : Q.card = t := by simpa using (Fintype.card_congr q).symm
  rw [card_sdiff_comm (hA.trans hQ.symm)] at hoverlap
  refine (card_le_card_of_injOn α ?_ hinj.injOn).trans hoverlap
  intro j hj
  refine mem_sdiff.mpr ⟨(q j).property, fun ha ↦ (mem_filter.mp hj).2 ?_⟩
  simpa only [y, dite_eq_left (hAT ha), encode] using hval ⟨α j, ha⟩

end Cslib.CodingTheory.ReedSolomon
