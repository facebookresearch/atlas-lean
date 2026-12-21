/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Affine solutions to multiplicatively folded root equations

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.2, Claim 17.3.5 and Corollary 17.3.6, pp. 358–361. The book bounds the dimension in the
folded Reed–Solomon setting. The local triangular parametrization checks residual consistency
rather than interpreting every zero diagonal as a free parameter of an unrestricted full solution.
No runtime is claimed.
-/

namespace MathlibExt.Coding.FoldedRootParametrization

open Polynomial Finset Module

variable {F : Type*} [Field F] [DecidableEq F] {s k : ℕ}

/-- **Folded coefficient matrix.** For field multiplier $γ$ and polynomial multipliers $A_i$
indexed from zero up to $s-1$, this is the contribution of coefficient $l$ to equation $j$
in $\sum_i A_i(X)f(γ^i X)=b(X)$. Entries above the diagonal vanish; $j-l$ is used only for
$l≤j$. The right-hand side $b$ corresponds to the negative of the source's constant term.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.2, Claim 17.3.5 and (17.15), pp. 358–360. The book expands the folded equation
coefficientwise; here the matrix also covers rows above the degree cutoff. -/
@[expose] public def entry (γ : F) (A : Fin s → F[X]) (j l : ℕ) : F :=
  if l ≤ j then ∑ i, (A i).coeff (j-l) * (γ^l)^i.val else 0

/-- **Exceptional positions.** For degree cutoff $k$, field multiplier $γ$ and polynomial
multipliers $A_i$, take exactly those $j<k$ where row $j$ has zero diagonal entry.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.2, Claim 17.3.5, p. 358. The book uses roots of (17.9) at powers of $γ$; here these indices
serve as parameters for forward substitution. -/
@[expose] public def slots (γ : F) (A : Fin s → F[X]) (k : ℕ) : Finset (Fin k) :=
  univ.filter fun j ↦ entry γ A j.val j.val = 0

private abbrev Assign (γ : F) (A : Fin s → F[X]) (k : ℕ) := (slots γ A k → F)

/-- **Forward substitution with specified exceptional coordinates.** For $k$ coefficients,
field multiplier $γ$, multipliers $A_i$, right-side coefficient vector $b$ and parameter tuple
$u$ indexed by the zero pivots, solve each nonzero pivot after the previous coefficients are
known. At a zero pivot copy the supplied parameter. The map is jointly linear in $(b,u)$,
hence affine in $u$ for fixed $b$. It need not satisfy all equations.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.2, (17.15)–(17.16), p. 360, and Corollary 17.3.6, p. 361. The book gives a containing
affine space; here the triangular map is defined recursively. -/
@[expose] public def fill (γ : F) (A : Fin s → F[X]) (k : ℕ) (j : Fin k) :
    ((Fin k → F) × (slots γ A k → F)) →ₗ[F] F :=
  if hj : j ∈ slots γ A k then (LinearMap.proj ⟨j,hj⟩).comp (LinearMap.snd F _ _) else
    (entry γ A j j)⁻¹ • ((LinearMap.proj j).comp (LinearMap.fst F _ _) -
      ∑ l : Fin k, if _h : l.val < j.val then entry γ A j l • fill γ A k l else 0)
termination_by j.val

private def vec (γ : F) (A : Fin s → F[X]) (k : ℕ) := LinearMap.pi (fill γ A k)
private def data (b : F[X]) (k : ℕ) (j : Fin k) := b.coeff j.val
private def rowVal (γ : F) (A : Fin s → F[X]) (c : Fin k → F) (j : ℕ) :=
  ∑ l : Fin k, entry γ A j l * c l
private def cap (A : Fin s → F[X]) (b : F[X]) (k : ℕ) :=
  max b.natDegree ((univ.sup fun i ↦ (A i).natDegree) + k) + 1

/-- **Polynomial represented by a coefficient vector.** For a field $F$ and $k$ coefficients,
use the polynomial with these low coefficients and all higher coefficients zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.2, pp. 359–361, uses degree-below-$k$ coefficient vectors; here the representation is
Mathlib's bounded-degree equivalence. -/
public noncomputable def polynomial (c : Fin k → F) : F[X] := ((degreeLTEquiv F k).symm c).val

omit [DecidableEq F] in
/-- **Recover the polynomial as a finite sum.**
Over a field $F$, a length-$k$ vector $c$ represents the polynomial with terms $c_j X^j$ for
$0≤j<k$ and no higher terms.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.3, Algorithm 17.3.2, p. 361, reconstructs the polynomial from coefficients; here the sum
identifies the bounded-degree representation. -/
public theorem polynomial_sum (c : Fin k → F) : polynomial c = ∑ j, C (c j) * X ^ j.val := by
  simp only [C_mul_X_pow_eq_monomial]; rfl

private noncomputable def folded (γ : F) (A : Fin s → F[X]) : (Fin k → F) →ₗ[F] F[X] :=
  ∑ i, ((Algebra.lmul F F[X] (A i)).comp (aeval (C (γ^i.val) * X)).toLinearMap).comp
    ((degreeLT F k).subtype.comp (degreeLTEquiv F k).symm.toLinearMap)

omit [DecidableEq F] in
private lemma folded_apply (γ : F) (A : Fin s → F[X]) (c : Fin k → F) :
    folded γ A c = ∑ i, A i * (polynomial c).comp (C (γ ^ i.val) * X) := by
  simp only [folded, LinearMap.sum_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    ← comp_eq_aeval]; rfl

omit [DecidableEq F] in
private lemma folded_coeff (γ : F) (A : Fin s → F[X]) (c : Fin k → F) (j : ℕ) :
    (folded γ A c).coeff j = rowVal γ A c j := by
  rw [folded_apply, polynomial_sum]
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← map_pow,
    ← mul_assoc,
    ← map_mul, mul_sum, finsetSum_coeff]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  by_cases hl : l.val ≤ j
  · simp only [coeff_mul_X_pow', ite_eq_left hl, mul_comm (A _) (C _),
      coeff_C_mul, entry, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← pow_mul, ← pow_mul, Nat.mul_comm i.val]; ring
  · simp [entry, hl, ← mul_assoc, coeff_mul_X_pow']

omit [DecidableEq F] in
private lemma solves_iff (γ : F) (A : Fin s → F[X]) (b : F[X]) (c : Fin k → F) :
    folded γ A c = b ↔ ∀ j : Fin (cap A b k), rowVal γ A c j = b.coeff j := by
  constructor
  · intro h j; rw [← folded_coeff, h]
  · intro h; ext j
    rw [folded_coeff]
    by_cases hj : j < cap A b k
    · exact h ⟨j,hj⟩
    · dsimp [cap] at hj
      rw [coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < j)]
      apply sum_eq_zero; intro l _
      have h0 : entry γ A j l = 0 := by
        unfold entry; split
        · apply sum_eq_zero; intro i _
          have hd := le_sup (f := fun i ↦ (A i).natDegree) (mem_univ i)
          have := l.isLt
          rw [coeff_eq_zero_of_natDegree_lt (by omega : (A i).natDegree < j-l.val), zero_mul]
        · rfl
      rw [h0, zero_mul]

private lemma recover_coeff (γ : F) (A : Fin s → F[X]) (b : F[X]) (c : Fin k → F)
    (hc : folded γ A c = b) (j : Fin k) :
    fill γ A k j (data b k, fun a ↦ c a.val) = c j := by
  rw [fill]; split <;> rename_i hj
  · rfl
  · have hn : entry γ A j j ≠ 0 := fun h ↦ hj (mem_filter.mpr ⟨mem_univ j, h⟩)
    have hrow : rowVal γ A c j = b.coeff j := by rw [← folded_coeff, hc]
    simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.fst_apply, LinearMap.sum_apply]
    have hp (l : Fin k) : (if _h : l.val < j.val then entry γ A j l •
        fill γ A k l else 0) (data b k, fun a ↦ c a.val) =
        if l.val < j.val then entry γ A j l * c l else 0 := by
      split <;> rename_i h
      · change entry γ A j l * fill γ A k l _ = _
        rw [recover_coeff γ A b c hc l]
      · rfl
    simp_rw [hp]
    have hparts : rowVal γ A c j = (∑ l : Fin k, if l.val < j.val then entry γ A j l * c l else 0) +
        entry γ A j j * c j := by
      rw [← Fintype.sum_ite_eq' j (fun l : Fin k ↦ entry γ A j l * c l), ← sum_add_distrib]
      apply sum_congr rfl; intro l _
      rcases lt_trichotomy l j with h | h | h
      · simp [h.ne, show l.val < j.val from h]
      · subst l; simp
      · simp [h.ne', show ¬l.val < j.val from h.not_gt, entry, show ¬l.val ≤ j.val from h.not_ge]
    change (entry γ A j j)⁻¹ * (b.coeff j - _) = c j
    rw [← hrow, hparts, add_sub_cancel_left]; field_simp
termination_by j.val

variable [Fintype F]

/-- **Exact finite search on the exceptional parameters.**
Over a field $F$, given the folded multipliers, a right-hand polynomial $b$, and a cutoff $k$,
enumerate assignments only to zero-pivot indices. Reconstruct the other coefficients by forward
substitution, then keep just the vectors for which every coefficient equation holds, including
exceptional and high rows.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.2, Corollary 17.3.6 and §17.3.3, Algorithm 17.3.2, p. 361. The book filters a containing
affine space; here the test uses a finite coefficient horizon. -/
public def solutions (γ : F) (A : Fin s → F[X]) (b : F[X]) (k : ℕ) : Finset (Fin k → F) :=
  (univ.image fun u : Assign γ A k ↦ vec γ A k (data b k, u)).filter
    (fun c ↦ ∀ j : Fin (cap A b k), rowVal γ A c j = b.coeff j)

private lemma mem_sol (γ : F) (A : Fin s → F[X]) (b : F[X]) (c : Fin k → F) :
    c ∈ solutions γ A b k ↔ folded γ A c = b := by
  constructor
  · intro hc; exact (solves_iff ..).mpr (mem_filter.mp hc).2
  · intro hc
    exact mem_filter.mpr ⟨mem_image.mpr ⟨fun a ↦ c a.val, mem_univ _,
      funext (recover_coeff γ A b c hc)⟩, (solves_iff ..).mp hc⟩

/-- **The parametrized search solves the polynomial identity exactly.** Over a finite field,
for any multiplier $γ$, coefficient polynomials $A_i$ and right side $b$, the returned
vectors of length $k$ are precisely those satisfying the full folded equation. In particular,
a zero pivot need not extend to a solution even if its own coefficient is absent in that row.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.2, Claim 17.3.5, pp. 358–360, and §17.3.3, Algorithm 17.3.2, p. 361. The claim describes
pivot freedom row by row; here the full consistency test is proved. -/
public theorem solutions_spec (γ : F) (A : Fin s → F[X]) (b : F[X]) (c : Fin k → F) :
    c ∈ solutions γ A b k ↔ (∑ i, A i * (polynomial c).comp (C (γ ^ i.val) * X)) = b := by
  rw [mem_sol, folded_apply]

/-- **Recover a solution from its exceptional coordinates.** For a finite field, any $γ,A_i$
and target $b$, each returned length-$k$ solution is reconstructed by forward substitution
from its own entries at the zero pivots. This does not say every parameter tuple is feasible.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.2, Claim 17.3.5, pp. 358–360; here the recursion is inverted on fully consistent solutions.
-/
public theorem reconstruct {γ : F} {A : Fin s → F[X]} {b : F[X]} {c : Fin k → F}
    (hc : c ∈ solutions γ A b k) (j : Fin k) :
    fill γ A k j (fun l ↦ b.coeff l.val, fun a ↦ c a.val) = c j :=
  recover_coeff γ A b c ((mem_sol ..).mp hc) j

omit [Fintype F] in
private lemma slots_bound {γ : F} {A : Fin s → F[X]} (hA : ∃ i, (A i).coeff 0 ≠ 0)
    (hγ : Function.Injective (fun i : Fin k ↦ γ ^ i.val)) : (slots γ A k).card ≤ s-1 := by
  let B := (degreeLTEquiv F s).symm (fun i ↦ (A i).coeff 0)
  have hB : B.val ≠ 0 := by
    obtain ⟨i, hi⟩ := hA
    intro hz
    have h0 : B = 0 := Subtype.ext hz
    exact hi ((congrFun ((degreeLTEquiv F s).symm.map_eq_zero_iff.mp h0) i))
  have hb (j : Fin k) : B.val.eval (γ ^ j.val) = entry γ A j j := by
    have h := eval_eq_sum_degreeLTEquiv B.property (γ ^ j.val)
    change B.val.eval _ = ∑ i, (degreeLTEquiv F s B) i * _ at h
    simpa only [B, LinearEquiv.apply_symm_apply, entry, le_refl, ite_true, Nat.sub_self] using h
  have h := card_le_card_of_injOn (t := B.val.roots.toFinset) (fun j : Fin k ↦ γ ^ j.val)
    (s := slots γ A k) (fun j hj ↦ Multiset.mem_toFinset.mpr ((mem_roots hB).mpr (hb j |>.trans
      (mem_filter.mp hj).2))) hγ.injOn
  have hd := (natDegree_lt_iff_degree_lt hB).mpr (mem_degreeLT.mp B.property)
  exact (h.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))).trans
    (Nat.le_sub_one_of_lt hd)

private def sums (D : Finset (Fin k → F)) : Finset (Fin k → F) :=
  univ.image fun u : D → F ↦ ∑ i, u i • i.val

private lemma mem_sums (D : Finset (Fin k → F)) (x : Fin k → F) :
    x ∈ sums D ↔ x ∈ Submodule.span F (D : Set (Fin k → F)) := by
  rw [← Subtype.range_coe (s := (D : Set (Fin k → F))), Submodule.mem_span_range_iff_exists_fun]
  simp [sums]

/-- **Finite basis selection for the consistent directions.** For finite $F$, enumerate
subsets of the homogeneous solution vectors at the given $γ,A,k$. Keep a subset precisely
when its linear combinations exhaust the homogeneous solutions and its only zero combination
has all coefficients zero. These are finite field operations and equality tests; no efficiency
is claimed for this exhaustive basis selection.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.2, Corollary 17.3.6, p. 361, gives affine containment; here bases of the exact homogeneous
direction space are selected after consistency checking. -/
public def bases (γ : F) (A : Fin s → F[X]) (k : ℕ) : Finset (Finset (Fin k → F)) :=
  let D := solutions γ A (⟨0⟩ : F[X]) k
  D.powerset.filter fun B ↦ sums B = D ∧ ∀ u : B → F, (∑ i, u i • i.val) = 0 → ∀ i, u i = 0

private lemma bases_nonempty (γ : F) (A : Fin s → F[X]) (k : ℕ) : (bases γ A k).Nonempty := by
  classical
  let D := solutions γ A 0 k
  have hD : (D : Set (Fin k → F)) = (folded γ A (k := k)).ker := Set.ext fun x ↦ mem_sol ..
  obtain ⟨t, ht, hspan, hli⟩ := exists_linearIndependent F (D : Set (Fin k → F))
  let B := t.toFinite.toFinset
  have hB : (B : Set (Fin k → F)) = t := Set.Finite.coe_toFinset _
  have hI : LinearIndepOn F id (B : Set (Fin k → F)) := hB ▸ hli
  have hbsub : B ⊆ D := by intro x hx; exact ht (a := x) (by simpa [B] using hx)
  refine ⟨B, mem_filter.mpr ⟨mem_powerset.mpr hbsub, ?_, Fintype.linearIndependent_iff.mp hI⟩⟩
  ext x
  change x ∈ sums B ↔ x ∈ D
  rw [mem_sums, hB, hspan, hD, Submodule.span_eq]; exact (mem_sol ..).symm

/-- **Empty set or exact translate with a bounded basis.** Over a finite field assume some
folded multiplier has nonzero constant term and $1,γ,\ldots,γ^{k-1}$ are distinct for the
$k$ indices. The solution search is empty or supplies a particular solution. There is always
a computed homogeneous basis; for any returned origin and basis, a coefficient vector solves
the equation exactly when its difference from the origin is in that basis's span. The basis
is independent and has at most $s-1$ members ($s>0$ follows from the constant-term premise).

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.2, Claim 17.3.5 and Corollary 17.3.6, pp. 358–361. The source bounds a containing affine
space; here finite enumeration selects full solutions and bases of their exact directions,
without the source's runtime claim. -/
public theorem exact_affine (γ : F) (A : Fin s → F[X]) (b : F[X]) (k : ℕ)
    (hA : ∃ i, (A i).coeff 0 ≠ 0) (hγ : Function.Injective (fun i : Fin k ↦ γ ^ i.val)) :
    (bases γ A k).Nonempty ∧ ∀ B ∈ bases γ A k,
      LinearIndependent F (Subtype.val : B → Fin k → F) ∧ B.card ≤ s-1 ∧
      ∀ z ∈ solutions γ A b k, ∀ c : Fin k → F,
        ((∑ i, A i * (polynomial c).comp (C (γ ^ i.val) * X)) = b ↔
          c - z ∈ Submodule.span F (B : Set (Fin k → F))) := by
  refine ⟨bases_nonempty .., fun B hB ↦ ?_⟩
  obtain ⟨hsub, he, hind⟩ := mem_filter.mp hB
  have hi := Fintype.linearIndependent_iff.mpr hind
  let W := (folded γ A (k := k)).ker
  let r : W →ₗ[F] Assign γ A k := LinearMap.pi fun j ↦ (LinearMap.proj j.val).comp W.subtype
  have hr : Function.Injective r := by
    intro x y h; apply Subtype.ext; funext j
    rw [← recover_coeff γ A 0 x.val x.property j, ← recover_coeff γ A 0 y.val y.property j]
    change fill γ A k j (_, r x) = fill γ A k j (_, r y); rw [h]
  let lift (i : B) : W := ⟨i.val, (mem_sol ..).mp (mem_powerset.mp hsub i.property)⟩
  have hl : LinearIndependent F lift := LinearIndependent.of_comp W.subtype hi
  have hdim := hl.fintype_card_le_finrank.trans (LinearMap.finrank_le_finrank_of_injective hr)
  rw [finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at hdim
  refine ⟨hi, hdim.trans (slots_bound hA hγ), fun z hz c ↦ ?_⟩
  rw [← folded_apply, ← mem_sums, he, mem_sol, map_sub, (mem_sol ..).mp hz]
  exact sub_eq_zero.symm

/-- **Choose a particular solution and a basis, or report inconsistency.** Given an enumeration
of the finite field, coefficient cutoff $k$, multiplier $γ$, polynomials $A_i$ and right side
$b$, select an origin from the fully checked candidate vectors and an independent spanning
set from the computed homogeneous bases. The field enumeration breaks ties only. An empty
solution set gives no answer. The basis is selected by exhaustive finite search.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.2, Corollary 17.3.6, and §17.3.3, Algorithm 17.3.2, p. 361. The source filters the affine
candidates; here a successful answer represents the exact fiber. -/
public def solve {q : ℕ} (num : F ≃ Fin q) (γ : F) (A : Fin s → F[X]) (b : F[X]) (k : ℕ) :
    Option (↥(solutions γ A b k) × ↥(bases γ A k)) := by
  let e := ((Equiv.refl (Fin k)).arrowCongr num).trans finFunctionFinEquiv
  let := LinearOrder.lift' e e.injective
  let order (B : Finset (Fin k → F)) := B.sort (· ≤ ·)
  let := LinearOrder.lift' order (by
    intro a b he; simpa only [order, Finset.sort_toFinset] using congrArg List.toFinset he)
  exact if h : (solutions γ A b k).Nonempty then some
    (⟨_, min'_mem _ h⟩, ⟨_, min'_mem _ (bases_nonempty γ A k)⟩) else none

/-- **Failure detects an empty folded fiber.** With a finite field enumeration and the given
$γ,A_i,b,k$, the solver reports none exactly when no length-$k$ coefficient vector satisfies
the polynomial identity. On success, membership certificates in the return type identify the
origin and basis to which the affine characterization applies.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.3.3, Algorithm 17.3.2, p. 361, tests the full equation; here no passing assignment is
represented explicitly by the empty option. -/
public theorem solve_none {q : ℕ} (num : F ≃ Fin q) (γ : F) (A : Fin s → F[X]) (b : F[X]) (k : ℕ) :
    solve num γ A b k = none ↔ ¬∃ c : Fin k → F,
      (∑ i, A i * (polynomial c).comp (C (γ ^ i.val) * X)) = b := by
  simp only [← solutions_spec γ A b]
  change solve num γ A b k = none ↔ ¬(solutions γ A b k).Nonempty
  by_cases h : (solutions γ A b k).Nonempty <;> simp [solve, h]

end MathlibExt.Coding.FoldedRootParametrization
