/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Toolkit

/-!
# Permanents of block-diagonal matrices
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]

/-- **A principal submatrix along an injection.** Let $p$ be a decidable predicate on $\iota$ and
$e : \alpha \to \iota$ an injective map from a finite type whose values are exactly the $x$ with
$p(x)$. Then for every square matrix $M$ indexed by $\iota$, the principal submatrix of $M$ on
$\{x \mid p(x)\}$ and the matrix $(M_{e(a), e(b)})_{a, b \in \alpha}$ have the same permanent. -/
theorem pm_submatrix_subtype_eq_of_injective {α : Type*} [Fintype α] [DecidableEq α]
    (p : ι → Prop) [DecidablePred p] (e : α → ι) (he : Function.Injective e)
    (hr : ∀ x, p x ↔ ∃ a, e a = x) (M : Matrix ι ι R) :
    pm (M.submatrix (Subtype.val : {x // p x} → ι) Subtype.val) = pm (M.submatrix e e) := by
  let E : α ≃ {x // p x} := Equiv.ofBijective (fun a => ⟨e a, (hr _).2 ⟨a, rfl⟩⟩)
    ⟨fun a b hab => he (congrArg Subtype.val hab), fun x => by
      obtain ⟨a, ha⟩ := (hr x).1 x.2
      exact ⟨a, Subtype.ext ha⟩⟩
  exact (pm_reindex E _).symm

/-- **Block-diagonal matrices, over a finite set of fibres.** Let $\beta : \iota \to B$ and let
$M$ be a square matrix indexed by $\iota$ with $M_{xy} = 0$ whenever $\beta(x) \ne \beta(y)$.
Then for every finite set $S \subseteq B$, the permanent of the principal submatrix of $M$ on
$\{x \mid \beta(x) \in S\}$ is $\prod_{b \in S} \operatorname{per}(M_b)$, where $M_b$ is the
principal submatrix of $M$ on $\{x \mid \beta(x) = b\}$. -/
theorem pm_submatrix_fibers_finset {B : Type*} [DecidableEq B] (β : ι → B)
    (M : Matrix ι ι R) (h : ∀ x y, β x ≠ β y → M x y = 0) (S : Finset B) :
    pm (M.submatrix (Subtype.val : {x // β x ∈ S} → ι) Subtype.val) =
      ∏ b ∈ S, pm (M.submatrix (Subtype.val : {x // β x = b} → ι) Subtype.val) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    convert pm_one (R := R) (ι := {x // β x ∈ (∅ : Finset B)})
    ext a
    exact absurd a.2 (by simp)
  | insert b S hb ih =>
    rw [Finset.prod_insert hb, ← ih,
      pm_split (fun y : {x // β x ∈ insert b S} => β y.val = b)
        (M.submatrix (Subtype.val : {x // β x ∈ insert b S} → ι) Subtype.val)
        (fun i j hi hj => h _ _ fun hij => hj (hij.symm.trans hi))]
    congr 1
    · refine (pm_submatrix_subtype_eq_of_injective (fun x => β x = b)
        (fun y : {y : {x // β x ∈ insert b S} // β y.val = b} => y.val.val)
        (fun y z hyz => Subtype.ext (Subtype.ext hyz)) (fun x => ⟨fun hx => ?_, ?_⟩) M).symm
      · exact ⟨⟨⟨x, by simp [hx]⟩, hx⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact y.2
    · refine (pm_submatrix_subtype_eq_of_injective (fun x => β x ∈ S)
        (fun y : {y : {x // β x ∈ insert b S} // ¬ β y.val = b} => y.val.val)
        (fun y z hyz => Subtype.ext (Subtype.ext hyz)) (fun x => ⟨fun hx => ?_, ?_⟩) M).symm
      · refine ⟨⟨⟨x, Finset.mem_insert_of_mem hx⟩, fun hxb => hb ?_⟩, rfl⟩
        rw [← hxb]
        exact hx
      · rintro ⟨y, rfl⟩
        rcases Finset.mem_insert.1 y.val.2 with hyb | hyS
        · exact absurd hyb y.2
        · exact hyS

/-- **Block-diagonal matrices.** Let $B$ be a finite type, $\beta : \iota \to B$, and $M$ a square
matrix indexed by $\iota$ with $M_{xy} = 0$ whenever $\beta(x) \ne \beta(y)$. Then
$\operatorname{per}(M) = \prod_{b \in B} \operatorname{per}(M_b)$, where $M_b$ is the principal
submatrix of $M$ on $\{x \mid \beta(x) = b\}$. -/
theorem pm_eq_prod_fibers {B : Type*} [Fintype B] [DecidableEq B] (β : ι → B)
    (M : Matrix ι ι R) (h : ∀ x y, β x ≠ β y → M x y = 0) :
    pm M = ∏ b, pm (M.submatrix (Subtype.val : {x // β x = b} → ι) Subtype.val) := by
  rw [← pm_submatrix_fibers_finset β M h Finset.univ]
  exact (pm_reindex (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ (β x))) M).symm

/-- **A principal submatrix along an embedding.** Let $p$ be a decidable predicate on $\iota$ and
$e : \kappa \to \iota$ an injective map whose values are exactly the $x$ with $p(x)$. Then for
every square matrix $M$ indexed by $\iota$, the principal submatrix of $M$ on $\{x \mid p(x)\}$
and the matrix $(M_{e(a), e(b)})_{a, b \in \kappa}$ have the same permanent. -/
theorem pm_submatrix_subtype_eq (p : ι → Prop) [DecidablePred p] (e : κ → ι)
    (he : Function.Injective e) (hr : ∀ x, p x ↔ ∃ a, e a = x) (M : Matrix ι ι R) :
    pm (M.submatrix (Subtype.val : {x // p x} → ι) Subtype.val) = pm (M.submatrix e e) :=
  pm_submatrix_subtype_eq_of_injective p e he hr M

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
