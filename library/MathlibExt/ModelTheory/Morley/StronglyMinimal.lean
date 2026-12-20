/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.Morley.Basic
import Mathlib.Basic.Finite.Sum
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Strongly minimal sets: exchange, bases and generic types

Let $\varphi(x, a)$ be a strongly minimal formula in `M` (in the uniform sense of
`FirstOrder.Language.IsStronglyMinimalFormula`) and $D = \varphi(M, a)$. This file develops the
pregeometry of $D$ under the algebraic closure relative to $D$,
$\mathrm{acl}_D(B) = \mathrm{acl}(B \cup a) \cap D$, and proves that strongly minimal sets of the
same uncountable cardinality are related by partial elementary bijections. The parameters `a` of
$D$ are always added to the closure, as in Marker, §6.1; Ramsey's $\mathrm{acl}_D(B)$ (§6) is the
closure over $B$ alone, which agrees with ours when $D$ is defined without parameters.

## Main definitions

* `FirstOrder.Language.aclIn φ a B`: the algebraic closure
  $\mathrm{acl}_D(B) = \mathrm{acl}(B \cup a) \cap D$ relative to $D = \varphi(M, a)$.
* `FirstOrder.Language.IndependentIn φ a B`: `B` is independent over the parameters `a`
  (Ramsey, Def. 6.3, independence over $C$ with $C$ the parameters; Ramsey states it for
  $C \subseteq D$).
* `FirstOrder.Language.IsBasisIn φ a B`: `B` is a basis of $D$ over the parameters
  (Ramsey, Def. 6.4).

## Main results

* `IsStronglyMinimalFormula.mem_aclIn_insert_of_mem_aclIn_insert`: the exchange principle
  (Ramsey, §6; Marker, §6.1).
* `IsStronglyMinimalFormula.exists_superset_isBasisIn`, `IsStronglyMinimalFormula.exists_isBasisIn`:
  independent sets extend to bases (Marker, §6.1); `IsBasisIn.mk_eq`: for a countable language, a
  basis of an uncountable $D$ has the cardinality of $D$.
* `IsStronglyMinimalFormula.of_isPartialElementary`: strong minimality transfers along partial
  elementary maps on the parameters.
* `IsStronglyMinimalFormula.exists_isPartialElementary_of_independentIn`: generic types
  (Ramsey, Lemma 6.5, stated there over a set inside a common elementary submodel): any
  bijection between independent sets is partial elementary over the parameters.
* `IsStronglyMinimalFormula.exists_isPartialElementary_bijOn_of_isBasisIn`: Ramsey, Thm. 6.6:
  a bijection between bases extends to a partial elementary bijection
  $\varphi(M, a) \to \varphi(N, g a)$.
* `IsStronglyMinimalFormula.exists_isPartialElementary_bijOn_of_lift_mk_eq`: the form used for
  Morley's theorem: uncountable strongly minimal sets of equal cardinality, for a countable
  language.

## Implementation notes

Partial maps are handled as elementary relations $R \subseteq M \times N$
(`FirstOrder.Language.IsElementaryRel`), which makes one-point extensions, unions of chains and
inverses symmetric; the results are stated with `FirstOrder.Language.IsPartialElementary`.

## References

* N. Ramsey, *Morley's Categoricity Theorem*, UChicago VIGRE REU 2010, §6.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217, Springer, 2002,
  §6.1.
-/

@[expose] public section

universe u v w w'

open Cardinal Set

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]

section Helpers

private theorem realize_cardGe_iff {β : Type*} (k : ℕ) (ψ : L.Formula (Unit ⊕ β))
    (b : β → M) : (ψ.cardGe k).Realize b ↔ (k : ℕ∞) ≤ (defSet ψ b).encard :=
  Formula.realize_cardGe

private theorem defSet_relabel {β γ : Type*} (ψ : L.Formula (Unit ⊕ β)) (g : β → γ)
    (c : γ → M) : defSet (ψ.relabel (Sum.map id g)) c = defSet ψ (c ∘ g) := by
  ext x
  simp only [mem_defSet, Formula.realize_relabel, Sum.elim_comp_map]
  rfl

private theorem defSet_inf_not {β γ : Type*} (ψ : L.Formula (Unit ⊕ β))
    (χ : L.Formula (Unit ⊕ γ)) (c : β → M) (c' : γ → M) :
    defSet (ψ.relabel (Sum.map id Sum.inl) ⊓ ∼(χ.relabel (Sum.map id Sum.inr))) (Sum.elim c c') =
      defSet ψ c \ defSet χ c' := by
  rw [defSet_inf, defSet_not, defSet_relabel, defSet_relabel, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  rfl

private theorem defSet_inf_inf {β γ : Type*} (ψ : L.Formula (Unit ⊕ β))
    (χ : L.Formula (Unit ⊕ γ)) (c : β → M) (c' : γ → M) :
    defSet (ψ.relabel (Sum.map id Sum.inl) ⊓ χ.relabel (Sum.map id Sum.inr)) (Sum.elim c c') =
      defSet ψ c ∩ defSet χ c' := by
  rw [defSet_inf, defSet_relabel, defSet_relabel, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- A point lying in a finite set defined with parameters from `A` is algebraic over `A`. -/
private theorem mem_acl_of_mem_defSet {A : Set M} {β : Type} [Finite β]
    {ψ : L.Formula (Unit ⊕ β)} {c : β → M} (hc : ∀ i, c i ∈ A) {x : M} (hx : x ∈ defSet ψ c)
    (hfin : (defSet ψ c).Finite) : x ∈ L.acl A :=
  mem_acl_iff_exists_finite_index.2 ⟨β, inferInstance, ψ, fun i => ⟨c i, hc i⟩, hx, hfin⟩

private theorem exists_of_mem_acl {A : Set M} {x : M} (hx : x ∈ L.acl A) :
    ∃ (m : ℕ) (ψ : L.Formula (Unit ⊕ Fin m)) (c : Fin m → M), (∀ i, c i ∈ A) ∧
      x ∈ defSet ψ c ∧ (defSet ψ c).Finite := by
  obtain ⟨m, ψ, c, h1, h2⟩ := hx
  exact ⟨m, ψ, Subtype.val ∘ c, fun i => (c i).2, h1, h2⟩

variable {n : ℕ} {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → M}

/-- Strong minimality, for parameter tuples indexed by an arbitrary finite type. -/
private theorem IsStronglyMinimalFormula.finite_or_finite (hφ : IsStronglyMinimalFormula φ a)
    {β : Type*} [Finite β] (ψ : L.Formula (Unit ⊕ β)) (c : β → M) :
    (defSet φ a ∩ defSet ψ c).Finite ∨ (defSet φ a \ defSet ψ c).Finite := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  have h : defSet (ψ.relabel (Sum.map id e)) (fun j => c (e.symm j)) = defSet ψ c := by
    rw [defSet_relabel]; congr 1; funext i; simp
  obtain ⟨k, hk⟩ := hφ.2 m (ψ.relabel (Sum.map id e))
  rcases hk (fun j => c (e.symm j)) with h' | h'
  · exact Or.inl (h ▸ h'.1)
  · exact Or.inr (h ▸ h'.1)

/-- A point of `φ(M, a)` lying in a finite set `φ(M, a) ∩ ψ(M, c)` with parameters from `A ⊇ a`
is algebraic over `A`. -/
private theorem mem_acl_of_mem_defSet_inter {A : Set M} {β : Type} [Finite β]
    {ψ : L.Formula (Unit ⊕ β)} {c : β → M} {y : M}
    (hfin : (defSet φ a ∩ defSet ψ c).Finite) (hy : y ∈ defSet φ a ∩ defSet ψ c)
    (hc : ∀ i, c i ∈ A) (ha : ∀ i, a i ∈ A) : y ∈ L.acl A := by
  rw [← defSet_inf_inf] at hfin hy
  refine mem_acl_of_mem_defSet ?_ hy hfin
  rintro (i | i)
  exacts [ha i, hc i]

end Helpers

section Exchange

variable {n : ℕ}

/-- The algebraic closure relative to the set $D = \varphi(M, a)$:
$\mathrm{acl}_D(B) = \mathrm{acl}(B \cup a) \cap D$, the points of $D$ algebraic over $B$
together with the parameters `a` of $D$. This follows the convention of Marker, §6.1; Ramsey's
$\mathrm{acl}_D(B)$ (§6) omits the parameters; they are added here. -/
def aclIn (φ : L.Formula (Unit ⊕ Fin n)) (a : Fin n → M) (B : Set M) : Set M :=
  L.acl (B ∪ Set.range a) ∩ defSet φ a

variable {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → M}

/-- A set algebraic over `A ∪ {y}` is `ρ(M, y, d)` for a formula `ρ(x, w, z̄)` and parameters `d`
from `A`. -/
private theorem exists_formula_of_mem_acl_insert {A : Set M} {x y : M}
    (hx : x ∈ L.acl (insert y A)) :
    ∃ (γ : Type) (_ : Finite γ) (ρ : L.Formula (Unit ⊕ (Unit ⊕ γ))) (d : γ → M),
      (∀ i, d i ∈ A) ∧ x ∈ defSet ρ (Sum.elim (fun _ => y) d) ∧
        (defSet ρ (Sum.elim (fun _ => y) d)).Finite := by
  classical
  obtain ⟨m, ψ, c, hc, hxX, hXfin⟩ := exists_of_mem_acl hx
  let g : Fin m → Unit ⊕ {i : Fin m // c i ∈ A} := fun i =>
    if h : c i ∈ A then Sum.inr ⟨i, h⟩ else Sum.inl ()
  have hcg : Sum.elim (fun _ => y) (fun i : {i // c i ∈ A} => c i.1) ∘ g = c := by
    funext i
    simp only [Function.comp_apply, g]
    split_ifs with h
    · rfl
    · exact ((hc i).resolve_right h).symm
  refine ⟨{i // c i ∈ A}, inferInstance, ψ.relabel (Sum.map id g), fun i => c i.1,
    fun i => i.2, ?_⟩
  rw [defSet_relabel, hcg]
  exact ⟨hxX, hXfin⟩

/-- The counting step of the exchange principle: if `D` is infinite, then no `k + 1` points
`u` can each lie in `X w` for all but finitely many `w ∈ D` with `X w` of size at most `k`. -/
private theorem false_of_forall_finite_sdiff {D U : Set M} {X : M → Set M} {k : ℕ}
    (hD : D.Infinite) (hU : ((k + 1 : ℕ) : ℕ∞) ≤ U.encard)
    (h : ∀ u ∈ U, (D \ {w | u ∈ X w ∧ ¬ ((k + 1 : ℕ) : ℕ∞) ≤ (X w).encard}).Finite) : False := by
  obtain ⟨f, hfU, hf⟩ := (Set.le_encard_iff_exists_fin_injective U (k + 1)).1 hU
  obtain ⟨w, hwD, hwU⟩ := (hD.sdiff (Set.finite_iUnion fun j => h _ (hfU j))).nonempty
  have hw : ∀ j, f j ∈ X w ∧ ¬ ((k + 1 : ℕ) : ℕ∞) ≤ (X w).encard := fun j => by
    by_contra hw
    exact hwU (Set.mem_iUnion.2 ⟨j, hwD, hw⟩)
  exact (hw 0).2 ((Set.le_encard_iff_exists_fin_injective _ _).2 ⟨f, fun j => (hw j).1, hf⟩)

/-- **Exchange** for a strongly minimal set (Ramsey, §6; Marker, §6.1): if
$x, y \in D = \varphi(M, a)$ and $x \in \mathrm{acl}_D(B \cup \{y\}) \setminus \mathrm{acl}_D(B)$,
then $y \in \mathrm{acl}_D(B \cup \{x\})$. -/
theorem IsStronglyMinimalFormula.mem_aclIn_insert_of_mem_aclIn_insert
    (hφ : IsStronglyMinimalFormula φ a) {B : Set M} {x y : M} (hx : x ∈ defSet φ a)
    (hy : y ∈ defSet φ a) (hxy : x ∈ aclIn φ a (insert y B)) (hxB : x ∉ aclIn φ a B) :
    y ∈ aclIn φ a (insert x B) := by
  -- Write the finite set containing `x` as `X y = ρ(M, y, d)` with `|X y| = k`. If
  -- `y ∉ acl_D(B ∪ {x})`, the set `Θ x = {w | x ∈ X w, |X w| ≤ k}` is cofinite in `D`, of some
  -- size `|D \ Θ x| = l`; as `x ∉ acl_D(B)`, infinitely many `u ∈ D` have `|D \ Θ u| ≤ l`, and
  -- `k + 1` of them contradict `|X w| ≤ k` at a common `w`.
  rw [aclIn, Set.insert_union] at hxy ⊢
  obtain ⟨γ, _, ρ, d, hdA, hxX, hXfin⟩ := exists_formula_of_mem_acl_insert hxy.1
  let X : M → Set M := fun w => defSet ρ (Sum.elim (fun _ => w) d)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (X y).encard = k := ⟨_, hXfin.cast_ncard_eq.symm⟩
  -- `θ(w; u, d)`: `u ∈ X w` and `X w` has at most `k` elements
  let sw : Unit ⊕ (Unit ⊕ γ) → Unit ⊕ (Unit ⊕ γ) :=
    Sum.elim (fun _ => Sum.inr (Sum.inl ())) (Sum.elim (fun _ => Sum.inl ()) (Sum.inr ∘ Sum.inr))
  let θ : L.Formula (Unit ⊕ (Unit ⊕ γ)) :=
    ρ.relabel sw ⊓ ∼((ρ.cardGe (k + 1)).relabel (Sum.map id Sum.inr))
  let Θ : M → Set M := fun u => {w | u ∈ X w ∧ ¬ ((k + 1 : ℕ) : ℕ∞) ≤ (X w).encard}
  have hΘ : ∀ u, defSet θ (Sum.elim (fun _ => u) d) = Θ u := by
    intro u
    ext w
    rw [defSet_inf, defSet_not, defSet_relabel, Sum.elim_comp_inr, Set.mem_inter_iff,
      Set.mem_compl_iff]
    change _ ↔ u ∈ X w ∧ _
    refine and_congr ?_ (not_congr (realize_cardGe_iff _ _ _))
    rw [mem_defSet, Formula.realize_relabel]
    exact iff_of_eq (congrArg _ (funext fun s => by rcases s with s | s | s <;> rfl))
  have hyΘ : y ∈ Θ x := ⟨hxX, by rw [hk, Nat.cast_le]; omega⟩
  have ha : ∀ i, a i ∈ insert x (B ∪ Set.range a) :=
    fun i => Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)
  rcases hφ.finite_or_finite θ (Sum.elim (fun _ => x) d) with h | h
  · refine ⟨mem_acl_of_mem_defSet_inter h ⟨hy, (hΘ x).symm ▸ hyΘ⟩ ?_ ha, hy⟩
    rintro (i | i)
    exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (hdA i)]
  exfalso
  rw [hΘ] at h
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (defSet φ a \ Θ x).encard = l := ⟨_, h.cast_ncard_eq.symm⟩
  -- `σ(u; d, a)`: `D \ Θ u` has at most `l` elements
  let ι : L.Formula (Unit ⊕ ((Unit ⊕ γ) ⊕ Fin n)) :=
    φ.relabel (Sum.map id Sum.inr) ⊓ ∼(θ.relabel (Sum.map id Sum.inl))
  let σ : L.Formula (Unit ⊕ (γ ⊕ Fin n)) :=
    ∼((ι.cardGe (l + 1)).relabel (Equiv.sumAssoc Unit γ (Fin n)))
  have hσ : defSet σ (Sum.elim d a) =
      {u | ¬ ((l + 1 : ℕ) : ℕ∞) ≤ (defSet φ a \ Θ u).encard} := by
    ext u
    have hι : defSet ι (Sum.elim (Sum.elim (fun _ => u) d) a) = defSet φ a \ Θ u := by
      rw [defSet_inf, defSet_not, defSet_relabel, defSet_relabel, Sum.elim_comp_inr,
        Sum.elim_comp_inl, hΘ]
      rfl
    rw [mem_defSet, Formula.realize_not, Formula.realize_relabel, Set.mem_ofPred_eq, ← hι,
      ← realize_cardGe_iff]
    exact not_congr (iff_of_eq (congrArg _ (funext fun s => by rcases s with (s | s) | s <;> rfl)))
  have hxσ : x ∈ defSet φ a ∩ defSet σ (Sum.elim d a) := by
    refine ⟨hx, ?_⟩
    rw [hσ, Set.mem_ofPred_eq, hl, Nat.cast_le]
    omega
  have hinf : (defSet φ a ∩ defSet σ (Sum.elim d a)).Infinite := by
    refine fun hfin => hxB ⟨mem_acl_of_mem_defSet_inter hfin hxσ ?_
      (fun i => Or.inr (Set.mem_range_self i)), hx⟩
    rintro (i | i)
    exacts [hdA i, Or.inr (Set.mem_range_self i)]
  refine false_of_forall_finite_sdiff hφ.1 (U := defSet φ a ∩ defSet σ (Sum.elim d a)) (X := X)
    (k := k)
    (by rw [hinf.encard_eq]; exact le_top) fun u hu => ?_
  have := hu.2
  rw [hσ, Set.mem_ofPred_eq, not_le] at this
  exact Set.encard_lt_top_iff.1 (this.trans (WithTop.coe_lt_top _))

end Exchange

section Independence

variable {n : ℕ} {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → M}

variable (φ a) in
/-- A set $B \subseteq D = \varphi(M, a)$ is independent over the parameters `a` if no $x \in B$
lies in $\mathrm{acl}_D(B \setminus \{x\}) = \mathrm{acl}((B \setminus \{x\}) \cup a) \cap D$:
Ramsey's Def. 6.3 of "independent over $C$" with $C$ the set of parameters (Ramsey states it for
$C \subseteq D$). -/
def IndependentIn (B : Set M) : Prop :=
  ∀ x ∈ B, x ∉ aclIn φ a (B \ {x})

variable (φ a) in
/-- A basis of $D = \varphi(M, a)$ over the parameters `a`: a subset $B \subseteq D$ independent
over `a` with $D \subseteq \mathrm{acl}_D(B)$ (Ramsey, Def. 6.4, relative to the parameters). -/
def IsBasisIn (B : Set M) : Prop :=
  B ⊆ defSet φ a ∧ IndependentIn φ a B ∧ defSet φ a ⊆ aclIn φ a B

theorem aclIn_mono {B B' : Set M} (h : B ⊆ B') : aclIn φ a B ⊆ aclIn φ a B' :=
  Set.inter_subset_inter_left _ (acl_mono (Set.union_subset_union_left _ h))

theorem inter_defSet_subset_aclIn (B : Set M) : B ∩ defSet φ a ⊆ aclIn φ a B :=
  Set.inter_subset_inter_left _ ((Set.subset_union_left).trans subset_acl)

theorem aclIn_subset_defSet (B : Set M) : aclIn φ a B ⊆ defSet φ a :=
  Set.inter_subset_right

theorem IndependentIn.mono {B B' : Set M} (hB : IndependentIn φ a B) (h : B' ⊆ B) :
    IndependentIn φ a B' :=
  fun x hx hx' => hB x (h hx) (aclIn_mono (Set.sdiff_subset_sdiff_left h) hx')

/-- The points of `D` in an independent set are not parameters. -/
theorem IndependentIn.notMem_range {B : Set M} (hB : IndependentIn φ a B) {x : M}
    (hxB : x ∈ B) (hxD : x ∈ defSet φ a) : x ∉ Set.range a :=
  fun hx => hB x hxB ⟨subset_acl (Or.inr hx), hxD⟩

/-- If $D = \varphi(M, a)$ is strongly minimal, adding to an independent set $B \subseteq D$ a
point of $D$ outside $\mathrm{acl}_D(B)$ keeps it independent. -/
theorem IsStronglyMinimalFormula.independentIn_insert (hφ : IsStronglyMinimalFormula φ a)
    {B : Set M} (hBD : B ⊆ defSet φ a) (hB : IndependentIn φ a B) {x : M}
    (hx : x ∈ defSet φ a) (hxB : x ∉ aclIn φ a B) : IndependentIn φ a (insert x B) := by
  have hxB' : x ∉ B := fun h => hxB (inter_defSet_subset_aclIn B ⟨h, hx⟩)
  rintro y (rfl | hy) hy'
  · exact hxB (aclIn_mono (by simp) hy')
  · have hyx : y ≠ x := fun h => hxB' (h ▸ hy)
    have h1 : insert x B \ {y} = insert x (B \ {y}) :=
      Set.insert_sdiff_of_notMem _ (Ne.symm hyx)
    rw [h1] at hy'
    have h2 := hφ.mem_aclIn_insert_of_mem_aclIn_insert (hBD hy) hx hy' (hB y hy)
    exact hxB (aclIn_mono (by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hy]) h2)

/-- Every independent subset of a strongly minimal set $D$ extends to a basis of $D$
(Marker, §6.1). -/
theorem IsStronglyMinimalFormula.exists_superset_isBasisIn (hφ : IsStronglyMinimalFormula φ a)
    {B₀ : Set M} (hB₀D : B₀ ⊆ defSet φ a) (hB₀ : IndependentIn φ a B₀) :
    ∃ B, B₀ ⊆ B ∧ IsBasisIn φ a B := by
  classical
  let S : Set (Set M) := {B | B₀ ⊆ B ∧ B ⊆ defSet φ a ∧ IndependentIn φ a B}
  obtain ⟨B, hB₀B, hBmax⟩ := zorn_subset_nonempty S (fun c hcS hc hcne => by
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨B, hB⟩ := hcne
      exact (hcS hB).1.trans (Set.subset_sUnion_of_mem hB)
    · exact Set.sUnion_subset fun B hB => (hcS hB).2.1
    · intro x hx hx'
      obtain ⟨A₁, hA₀, hxA₀⟩ := exists_finset_subset_mem_acl hx'.1
      set A₀ : Set M := ↑A₁
      have hF : insert x (A₀ \ Set.range a) ⊆ ⋃₀ c := by
        rintro y (rfl | ⟨hy, hya⟩)
        · exact hx
        · exact ((hA₀ hy).resolve_right hya).1
      obtain ⟨B, hBc, hFB⟩ := hc.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hcne
        (((A₁.finite_toSet).sdiff).insert x) hF
      refine (hcS hBc).2.2 x (hFB (Set.mem_insert x _)) ⟨acl_mono ?_ hxA₀, hx'.2⟩
      intro y hy
      by_cases hya : y ∈ Set.range a
      · exact Or.inr hya
      · exact Or.inl ⟨hFB (Set.mem_insert_of_mem x ⟨hy, hya⟩),
          ((hA₀ hy).resolve_right hya).2⟩) B₀ ⟨subset_rfl, hB₀D, hB₀⟩
  refine ⟨B, hB₀B, hBmax.prop.2.1, hBmax.prop.2.2, fun x hx => ?_⟩
  by_contra hxB
  have hins : insert x B ∈ S := ⟨hBmax.prop.1.trans (Set.subset_insert x B),
    Set.insert_subset hx hBmax.prop.2.1,
    hφ.independentIn_insert hBmax.prop.2.1 hBmax.prop.2.2 hx hxB⟩
  exact hxB (inter_defSet_subset_aclIn B
    ⟨hBmax.eq_of_subset hins (Set.subset_insert x B) ▸ Set.mem_insert x B, hx⟩)

/-- A strongly minimal set has a basis. -/
theorem IsStronglyMinimalFormula.exists_isBasisIn (hφ : IsStronglyMinimalFormula φ a) :
    ∃ B, IsBasisIn φ a B := by
  obtain ⟨B, -, hB⟩ := hφ.exists_superset_isBasisIn (Set.empty_subset _) (fun x hx => hx.elim)
  exact ⟨B, hB⟩

end Independence

section Card

variable {n : ℕ} {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → M}

/-- For a countable language, a strongly minimal set has at most $\aleph_0 + |B|$ elements, for a
basis `B`. -/
theorem IsBasisIn.mk_defSet_le (hL : L.card ≤ ℵ₀) {B : Set M} (hB : IsBasisIn φ a B) :
    #(defSet φ a) ≤ ℵ₀ + #B := by
  calc #(defSet φ a) ≤ #(L.acl (B ∪ Set.range a)) :=
        Cardinal.mk_le_mk_of_subset fun x hx => (hB.2.2 hx).1
    _ ≤ ℵ₀ + #((B ∪ Set.range a : Set M)) := mk_acl_le hL
    _ ≤ ℵ₀ + (#B + ℵ₀) := by
        gcongr
        exact (Cardinal.mk_union_le _ _).trans
          (by gcongr; exact (Set.finite_range a).countable.le_aleph0)
    _ = ℵ₀ + #B := by rw [add_comm #B, ← add_assoc, Cardinal.aleph0_add_aleph0]

/-- For a countable language, a basis of an uncountable strongly minimal set has the cardinality
of the set. -/
theorem IsBasisIn.mk_eq (hL : L.card ≤ ℵ₀) {B : Set M} (hB : IsBasisIn φ a B)
    (hD : ℵ₀ < #(defSet φ a)) :
    #B = #(defSet φ a) := by
  have h1 := hB.mk_defSet_le hL
  have h2 : #B ≤ #(defSet φ a) := Cardinal.mk_le_mk_of_subset hB.1
  rcases le_or_gt #B ℵ₀ with hb | hb
  · exact absurd (h1.trans (Cardinal.add_le_aleph0.2 ⟨le_rfl, hb⟩)) (not_le.2 hD)
  · rw [Cardinal.add_eq_max le_rfl, max_eq_right hb.le] at h1
    exact le_antisymm h2 h1

end Card

section Extension

private theorem defSet_nonempty_iff {β : Type*} (ψ : L.Formula (Unit ⊕ β)) (c : β → M) :
    (ψ.cardGe 1).Realize c ↔ (defSet ψ c).Nonempty := by
  rw [realize_cardGe_iff, Nat.cast_one, Set.one_le_encard_iff_nonempty]

/-- Algebraic extension (Ramsey, proof of Thm. 6.6): an elementary relation extends to any point
algebraic over its domain. Choose a finite set `X ∋ x` of minimal size defined over the domain;
it lies inside every set containing `x` defined over the domain, so any point of its image
realizes the image of the type of `x`. -/
private theorem IsElementaryRel.exists_insert_of_mem_acl {R : Set (M × N)}
    (hR : IsElementaryRel L R) {x : M} (hx : x ∈ L.acl (Prod.fst '' R)) :
    ∃ y, IsElementaryRel L (insert (x, y) R) := by
  classical
  let P : ℕ → Prop := fun k => ∃ (β : Type) (_ : Finite β) (ψ : L.Formula (Unit ⊕ β))
    (t : β → M × N), (∀ i, t i ∈ R) ∧ x ∈ defSet ψ (Prod.fst ∘ t) ∧
      (defSet ψ (Prod.fst ∘ t)).Finite ∧ (defSet ψ (Prod.fst ∘ t)).ncard = k
  have hP : ∃ k, P k := by
    obtain ⟨m, ψ, c, hc, h1, h2⟩ := exists_of_mem_acl hx
    choose p hpR hp using hc
    have hpc : Prod.fst ∘ p = c := funext hp
    exact ⟨_, Fin m, inferInstance, ψ, p, hpR, hpc ▸ h1, hpc ▸ h2, rfl⟩
  obtain ⟨β, _, ψ, t, ht, hxψ, hfin, hk⟩ := Nat.find_spec hP
  obtain ⟨y, hy⟩ : (defSet ψ (Prod.snd ∘ t)).Nonempty := by
    rw [← defSet_nonempty_iff, ← hR.realize_iff _ t ht, defSet_nonempty_iff]
    exact ⟨x, hxψ⟩
  refine ⟨y, IsElementaryRel.insert_of_forall fun m χ t' ht' hχ => ?_⟩
  have hT : ∀ i, Sum.elim t t' i ∈ R := by rintro (i | i); exacts [ht i, ht' i]
  have hsub : defSet ψ (Prod.fst ∘ t) \ defSet χ (Prod.fst ∘ t') = ∅ := by
    by_contra hne
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
    have hssub : defSet ψ (Prod.fst ∘ t) ∩ defSet χ (Prod.fst ∘ t') ⊂ defSet ψ (Prod.fst ∘ t) :=
      Set.ssubset_iff_of_subset Set.inter_subset_left |>.2 ⟨z, hz.1, fun h => hz.2 h.2⟩
    refine Nat.find_min hP (hk ▸ Set.ncard_lt_ncard hssub hfin)
      ⟨β ⊕ Fin m, inferInstance, ψ.relabel (Sum.map id Sum.inl) ⊓ χ.relabel (Sum.map id Sum.inr),
        Sum.elim t t', hT, ?_⟩
    rw [Sum.comp_elim, defSet_inf_inf]
    exact ⟨⟨hxψ, hχ⟩, hfin.subset Set.inter_subset_left, rfl⟩
  have h := hR.realize_iff (Formula.cardGe 1 (ψ.relabel (Sum.map id Sum.inl) ⊓
    ∼(χ.relabel (Sum.map id Sum.inr)))) (Sum.elim t t') hT
  rw [Sum.comp_elim, Sum.comp_elim, defSet_nonempty_iff, defSet_nonempty_iff, defSet_inf_not,
    defSet_inf_not, hsub] at h
  by_contra hyχ
  exact Set.not_nonempty_empty (h.2 ⟨y, hy, hyχ⟩)

end Extension

section Generic

variable {n : ℕ} {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → M}

/-- Generic extension (Ramsey, Lemma 6.5): if `R` relates the parameters `a` of a strongly minimal
`D = φ(M, a)` to `b`, then any `x ∈ D` not algebraic over the domain of `R` and any
`y ∈ φ(N, b)` not algebraic over its range can be added to `R`. A formula `ψ(x, c)` over the
domain defines a cofinite subset of `D`, of some size `|D \ ψ(M, c)| = m`; this transfers to `N`,
and `y` cannot lie in the finite set `φ(N, b) \ ψ(N, c')`. -/
private theorem IsElementaryRel.insert_of_notMem_acl (hφ : IsStronglyMinimalFormula φ a)
    {R : Set (M × N)} (hR : IsElementaryRel L R) {b : Fin n → N} (hab : ∀ i, (a i, b i) ∈ R)
    {x : M} {y : N} (hx : x ∈ defSet φ a) (hxR : x ∉ L.acl (Prod.fst '' R))
    (hy : y ∈ defSet φ b) (hyR : y ∉ L.acl (Prod.snd '' R)) :
    IsElementaryRel L (insert (x, y) R) := by
  refine IsElementaryRel.insert_of_forall fun k ψ t ht hψ => ?_
  by_contra hyψ
  let ab : Fin n → M × N := fun i => (a i, b i)
  have hT : ∀ i, Sum.elim ab t i ∈ R := by rintro (i | i); exacts [hab i, ht i]
  rcases hφ.finite_or_finite ψ (Prod.fst ∘ t) with h | h
  · exact hxR (mem_acl_of_mem_defSet_inter h ⟨hx, hψ⟩ (fun i => ⟨t i, ht i, rfl⟩)
      (fun i => ⟨ab i, hab i, rfl⟩))
  set m := (defSet φ a \ defSet ψ (Prod.fst ∘ t)).ncard with hm
  have hm' : (defSet φ a \ defSet ψ (Prod.fst ∘ t)).encard = m := by
    rw [hm, Set.Finite.cast_ncard_eq h]
  have hM := (hR.realize_iff (∼(Formula.cardGe (m + 1) (φ.relabel (Sum.map id Sum.inl) ⊓
    ∼(ψ.relabel (Sum.map id Sum.inr))))) (Sum.elim ab t) hT).1 (by
      rw [Formula.realize_not, Sum.comp_elim, realize_cardGe_iff, defSet_inf_not]
      change ¬ _ ≤ (defSet φ a \ _).encard
      rw [hm', not_le]
      exact_mod_cast Nat.lt_succ_self m)
  rw [Formula.realize_not, Sum.comp_elim, realize_cardGe_iff, defSet_inf_not,
    not_le] at hM
  have hfin : (defSet φ (Prod.snd ∘ ab) \ defSet ψ (Prod.snd ∘ t)).Finite :=
    Set.encard_lt_top_iff.1 (hM.trans (WithTop.coe_lt_top _))
  rw [← defSet_inf_not] at hfin
  refine hyR (mem_acl_of_mem_defSet ?_ (by rw [defSet_inf_not]; exact ⟨hy, hyψ⟩) hfin)
  rintro (i | i)
  exacts [⟨ab i, hab i, rfl⟩, ⟨t i, ht i, rfl⟩]

end Generic

section Transfer

variable {n : ℕ} {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → M}

/-- Strong minimality of $\varphi(x, a)$ transfers along a partial elementary map defined on the
parameters. -/
theorem IsStronglyMinimalFormula.of_isPartialElementary (hφ : IsStronglyMinimalFormula φ a)
    {g : Set.range a → N} (hg : L.IsPartialElementary (Set.range a) g) :
    IsStronglyMinimalFormula φ (g ∘ Set.rangeFactorization a) := by
  have key : ∀ χ : L.Formula (Fin n), χ.Realize a ↔ χ.Realize (g ∘ Set.rangeFactorization a) :=
    fun χ => hg n χ (Set.rangeFactorization a)
  rw [isStronglyMinimalFormula_iff_encard] at hφ ⊢
  refine ⟨?_, fun m ψ => ?_⟩
  · rw [← Set.encard_eq_top_iff, ← top_le_iff, ← ENat.forall_natCast_le_iff_le]
    intro k _
    have hk := (key (φ.cardGe k)).1 (by
      rw [Formula.realize_cardGe]
      change (k : ℕ∞) ≤ (defSet φ a).encard
      rw [Set.encard_eq_top_iff.2 hφ.1]
      exact le_top)
    rwa [Formula.realize_cardGe] at hk
  · obtain ⟨k, hk⟩ := hφ.2 m ψ
    exact ⟨k, realize_uniformBoundFormula.1 ((key _).1 (realize_uniformBoundFormula.2 hk))⟩

end Transfer

section GenericTypes

variable {n : ℕ} {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → M}

/-- The graph of `g` on the parameters together with a bijection between independent sets is an
elementary relation. -/
private theorem isElementaryRel_graph_union (hφ : IsStronglyMinimalFormula φ a)
    {g : Set.range a → N} (hg : L.IsPartialElementary (Set.range a) g)
    {B : Set M} (hBD : B ⊆ defSet φ a) (hB : IndependentIn φ a B)
    {C : Set N} (hCD : C ⊆ defSet φ (g ∘ Set.rangeFactorization a))
    (hC : IndependentIn φ (g ∘ Set.rangeFactorization a) C) (σ : B ≃ C) :
    IsElementaryRel L ({p | ∃ z : Set.range a, ((z : M), g z) = p} ∪
      {p | ∃ x : B, ((x : M), (σ x : N)) = p}) := by
  set b := g ∘ Set.rangeFactorization a
  let R₀ : Set (M × N) := {p | ∃ z : Set.range a, ((z : M), g z) = p}
  let G : Set M → Set (M × N) := fun s => {p | ∃ x : B, (x : M) ∈ s ∧ ((x : M), (σ x : N)) = p}
  have hR₀ : IsElementaryRel L R₀ := hg.isElementaryRel
  have hab : ∀ i, (a i, b i) ∈ R₀ := fun i => ⟨Set.rangeFactorization a i, rfl⟩
  have hfst : Prod.fst '' R₀ ⊆ Set.range a := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact z.2
  have hsnd : Prod.snd '' R₀ ⊆ Set.range b := by
    rintro _ ⟨_, ⟨⟨_, i, rfl⟩, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  have main : ∀ s : Set M, s.Finite → s ⊆ B → IsElementaryRel L (R₀ ∪ G s) := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      intro _
      refine hR₀.mono (Set.union_subset subset_rfl ?_)
      rintro _ ⟨x, hx, -⟩
      exact hx.elim
    | @insert x s hxs _ ih =>
      intro hsB
      have hxB : x ∈ B := hsB (Set.mem_insert x s)
      have hsB' : s ⊆ B := (Set.subset_insert x s).trans hsB
      let x' : B := ⟨x, hxB⟩
      have hsub : R₀ ∪ G (insert x s) ⊆ insert (x, (σ x' : N)) (R₀ ∪ G s) := by
        rintro p (hp | ⟨z, rfl | hz, rfl⟩)
        · exact Or.inr (Or.inl hp)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨z, hz, rfl⟩)
      refine IsElementaryRel.mono ?_ hsub
      refine (ih hsB').insert_of_notMem_acl hφ (b := b) (fun i => Or.inl (hab i)) (hBD hxB)
        (fun h => hB x hxB ⟨acl_mono ?_ h, hBD hxB⟩) (hCD (σ x').2)
        (fun h => hC _ (σ x').2 ⟨acl_mono ?_ h, hCD (σ x').2⟩)
      · rintro _ ⟨p, hp | ⟨z, hz, rfl⟩, rfl⟩
        · exact Or.inr (hfst ⟨p, hp, rfl⟩)
        · exact Or.inl ⟨z.2, fun h => hxs (by rw [Set.mem_singleton_iff] at h; exact h ▸ hz)⟩
      · rintro _ ⟨p, hp | ⟨z, hz, rfl⟩, rfl⟩
        · exact Or.inr (hsnd ⟨p, hp, rfl⟩)
        · refine Or.inl ⟨(σ z).2, fun h => hxs ?_⟩
          have : z = x' := σ.injective (Subtype.ext (Set.mem_singleton_iff.1 h))
          rw [this] at hz
          exact hz
  intro k ψ t ht
  let S : Set M := Prod.fst '' (Set.range t ∩ {p | ∃ x : B, ((x : M), (σ x : N)) = p})
  have hS : S.Finite := ((Set.finite_range t).inter_of_left _).image _
  have hSB : S ⊆ B := by
    rintro _ ⟨_, ⟨-, ⟨x, rfl⟩⟩, rfl⟩
    exact x.2
  refine main S hS hSB k ψ t fun i => ?_
  rcases ht i with h | ⟨x, hx⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, ⟨t i, ⟨⟨i, rfl⟩, ⟨x, hx⟩⟩, by rw [← hx]⟩, hx⟩

/-- **Generic types** (Ramsey, Lemma 6.5 (the source states it over a set inside a common
elementary submodel of both models); Marker, §6.1). Let $\varphi(x, a)$ be strongly minimal in `M`
and let `g` be a partial elementary map on the parameters `a`. If $B \subseteq \varphi(M, a)$ and
$C \subseteq \varphi(N, g a)$ are independent, then every bijection `σ : B ≃ C` together with `g` is
a partial elementary map on $a \cup B$: all independent tuples realize the same type over the
parameters. -/
theorem IsStronglyMinimalFormula.exists_isPartialElementary_of_independentIn
    (hφ : IsStronglyMinimalFormula φ a) {g : Set.range a → N}
    (hg : L.IsPartialElementary (Set.range a) g)
    {B : Set M} (hBD : B ⊆ defSet φ a) (hB : IndependentIn φ a B)
    {C : Set N} (hCD : C ⊆ defSet φ (g ∘ Set.rangeFactorization a))
    (hC : IndependentIn φ (g ∘ Set.rangeFactorization a) C) (σ : B ≃ C) :
    ∃ f : (Set.range a ∪ B : Set M) → N, L.IsPartialElementary _ f ∧
      (∀ z : Set.range a, f ⟨z, Or.inl z.2⟩ = g z) ∧ ∀ x : B, f ⟨x, Or.inr x.2⟩ = σ x := by
  have hR := isElementaryRel_graph_union hφ hg hBD hB hCD hC σ
  obtain ⟨f, hf, hfR⟩ := hR.exists_isPartialElementary (A := Set.range a ∪ B) (by
    rintro x (⟨i, rfl⟩ | hx)
    · exact ⟨_, Or.inl ⟨Set.rangeFactorization a i, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨⟨x, hx⟩, rfl⟩, rfl⟩)
  refine ⟨f, hf, fun z => ?_, fun x => ?_⟩
  · exact (hR.fst_eq_iff (hfR _) (Or.inl ⟨z, rfl⟩)).1 rfl
  · exact (hR.fst_eq_iff (hfR _) (Or.inr ⟨x, rfl⟩)).1 rfl

end GenericTypes

section Isomorphism

variable {n : ℕ} {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → M}

/-- An elementary relation relating the parameters `a` to `b` relates points of `φ(M, a)` to
points of `φ(N, b)` and conversely. -/
private theorem IsElementaryRel.mem_defSet_iff {R : Set (M × N)} (hR : IsElementaryRel L R)
    {b : Fin n → N} (hab : ∀ i, (a i, b i) ∈ R) {p : M × N} (hp : p ∈ R) :
    p.1 ∈ defSet φ a ↔ p.2 ∈ defSet φ b := by
  have := hR.realize_iff φ (Sum.elim (fun _ => p) fun i => (a i, b i))
    (by rintro (i | i); exacts [hp, hab i])
  rw [Sum.comp_elim, Sum.comp_elim] at this
  exact this

/-- **Partial elementary bijections between strongly minimal sets** (Ramsey, Thm. 6.6; Marker,
§6.1). Let $\varphi(x, a)$ be strongly minimal in `M`, let `g` be a partial elementary map on the
parameters, and let `B`, `C` be bases of $\varphi(M, a)$ and $\varphi(N, g a)$ with a bijection
`σ : B ≃ C`. Then `g` and `σ` extend to a partial elementary map on $\varphi(M, a) \cup a$ mapping
$\varphi(M, a)$ bijectively onto $\varphi(N, g a)$. The proof is a Zorn argument. -/
theorem IsStronglyMinimalFormula.exists_isPartialElementary_bijOn_of_isBasisIn
    (hφ : IsStronglyMinimalFormula φ a) {g : Set.range a → N}
    (hg : L.IsPartialElementary (Set.range a) g) {B : Set M} (hB : IsBasisIn φ a B)
    {C : Set N} (hC : IsBasisIn φ (g ∘ Set.rangeFactorization a) C) (σ : B ≃ C) :
    ∃ f : (defSet φ a ∪ Set.range a : Set M) → N, L.IsPartialElementary _ f ∧
      (∀ z : Set.range a, f ⟨z, Or.inr z.2⟩ = g z) ∧
      (∀ x : B, f ⟨x, Or.inl (hB.1 x.2)⟩ = σ x) ∧
      Set.BijOn f {x | (x : M) ∈ defSet φ a} (defSet φ (g ∘ Set.rangeFactorization a)) := by
  set b := g ∘ Set.rangeFactorization a
  let R₀ : Set (M × N) := {p | ∃ z : Set.range a, ((z : M), g z) = p} ∪
    {p | ∃ x : B, ((x : M), (σ x : N)) = p}
  have hR₀ : IsElementaryRel L R₀ := isElementaryRel_graph_union hφ hg hB.1 hB.2.1 hC.1 hC.2.1 σ
  let S : Set (Set (M × N)) := {R | R₀ ⊆ R ∧ IsElementaryRel L R}
  obtain ⟨R, hR₀R, hmax⟩ := zorn_subset_nonempty S (fun c hcS hc hcne => by
    refine ⟨⋃₀ c, ⟨?_, IsElementaryRel.sUnion hc hcne fun R hR => (hcS hR).2⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    obtain ⟨R, hR⟩ := hcne
    exact (hcS hR).1.trans (Set.subset_sUnion_of_mem hR)) R₀ ⟨subset_rfl, hR₀⟩
  have hR : IsElementaryRel L R := hmax.prop.2
  have hab : ∀ i, (a i, b i) ∈ R := fun i => hR₀R (Or.inl ⟨Set.rangeFactorization a i, rfl⟩)
  have hmem : ∀ {p : M × N}, IsElementaryRel L (insert p R) → p ∈ R := fun {p} h =>
    hmax.eq_of_subset ⟨hR₀R.trans (Set.subset_insert p R), h⟩ (Set.subset_insert p R) ▸
      Set.mem_insert p R
  have hfst : ∀ x ∈ defSet φ a, x ∈ Prod.fst '' R := by
    intro x hx
    refine (hR.exists_insert_of_mem_acl (acl_mono ?_ (hB.2.2 hx).1)).elim
      fun y hy => ⟨_, hmem hy, rfl⟩
    rintro _ (hx | ⟨i, rfl⟩)
    · exact ⟨_, hR₀R (Or.inr ⟨⟨_, hx⟩, rfl⟩), rfl⟩
    · exact ⟨_, hab i, rfl⟩
  have hsnd : ∀ y ∈ defSet φ b, y ∈ Prod.snd '' R := by
    intro y hy
    have hacl : y ∈ L.acl (Prod.fst '' (Prod.swap ⁻¹' R)) := by
      refine acl_mono ?_ (hC.2.2 hy).1
      rintro _ (hy | ⟨i, rfl⟩)
      · obtain ⟨x, hx⟩ := σ.surjective ⟨_, hy⟩
        exact ⟨((σ x : N), (x : M)), hR₀R (Or.inr ⟨x, rfl⟩), by simp [hx]⟩
      · exact ⟨(b i, a i), hab i, rfl⟩
    obtain ⟨x, hx⟩ := hR.swap.exists_insert_of_mem_acl hacl
    have h := hx.swap
    have heq : Prod.swap ⁻¹' insert (y, x) (Prod.swap ⁻¹' R) = insert (x, y) R := by
      ext ⟨p, q⟩; simp [Prod.swap, and_comm]
    rw [heq] at h
    exact ⟨_, hmem h, rfl⟩
  obtain ⟨f, hf, hfR⟩ := hR.exists_isPartialElementary (A := defSet φ a ∪ Set.range a) (by
    rintro x (hx | ⟨i, rfl⟩)
    exacts [hfst x hx, ⟨_, hab i, rfl⟩])
  refine ⟨f, hf, fun z => ?_, fun x => ?_, ⟨fun x hx => ?_, hf.injective.injOn, fun y hy => ?_⟩⟩
  · exact (hR.fst_eq_iff (hfR _) (hR₀R (Or.inl ⟨z, rfl⟩))).1 rfl
  · exact (hR.fst_eq_iff (hfR _) (hR₀R (Or.inr ⟨x, rfl⟩))).1 rfl
  · exact (hR.mem_defSet_iff hab (hfR x)).1 hx
  · obtain ⟨⟨x, y'⟩, hp, rfl⟩ := hsnd y hy
    have hx : x ∈ defSet φ a := (hR.mem_defSet_iff hab hp).2 hy
    exact ⟨⟨x, Or.inl hx⟩, hx, (hR.fst_eq_iff (hfR _) hp).1 rfl⟩

end Isomorphism

section Packaged

variable {n : ℕ} {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → M}

/-- Two uncountable strongly minimal sets of the same cardinality, defined by the same formula
over parameters related by a partial elementary map `g`, are related by a partial elementary
bijection extending `g` (Ramsey, Thm. 6.6, as used in the proof of Morley's theorem, §7). The
language is countable. -/
theorem IsStronglyMinimalFormula.exists_isPartialElementary_bijOn_of_lift_mk_eq
    (hL : L.card ≤ ℵ₀) (hφ : IsStronglyMinimalFormula φ a) {g : Set.range a → N}
    (hg : L.IsPartialElementary (Set.range a) g) (hD : ℵ₀ < #(defSet φ a))
    (hDN : Cardinal.lift.{w} #(defSet φ (g ∘ Set.rangeFactorization a)) =
      Cardinal.lift.{w'} #(defSet φ a)) :
    ∃ f : (defSet φ a ∪ Set.range a : Set M) → N, L.IsPartialElementary _ f ∧
      (∀ z : Set.range a, f ⟨z, Or.inr z.2⟩ = g z) ∧
      Set.BijOn f {x | (x : M) ∈ defSet φ a} (defSet φ (g ∘ Set.rangeFactorization a)) := by
  have hψ := hφ.of_isPartialElementary hg
  obtain ⟨B, hB⟩ := hφ.exists_isBasisIn
  obtain ⟨C, hC⟩ := hψ.exists_isBasisIn
  have hDN' : ℵ₀ < #(defSet φ (g ∘ Set.rangeFactorization a)) := by
    have h := Cardinal.lift_strictMono.{w, w'} hD
    rw [Cardinal.lift_aleph0, ← hDN] at h
    exact Cardinal.lift_lt.1 (by rwa [Cardinal.lift_aleph0])
  have hBC : Cardinal.lift.{w'} #B = Cardinal.lift.{w} #C := by
    rw [hB.mk_eq hL hD, hC.mk_eq hL hDN', hDN]
  obtain ⟨σ⟩ := Cardinal.lift_mk_eq'.1 hBC
  obtain ⟨f, hf, hfg, -, hbij⟩ := hφ.exists_isPartialElementary_bijOn_of_isBasisIn hg hB hC σ
  exact ⟨f, hf, hfg, hbij⟩

/-- `exists_isPartialElementary_bijOn_of_lift_mk_eq` for models in the same universe. -/
theorem IsStronglyMinimalFormula.exists_isPartialElementary_bijOn_of_mk_eq {P : Type w}
    [L.Structure P] (hL : L.card ≤ ℵ₀) (hφ : IsStronglyMinimalFormula φ a)
    {g : Set.range a → P} (hg : L.IsPartialElementary (Set.range a) g)
    (hD : ℵ₀ < #(defSet φ a)) (hDP : #(defSet φ (g ∘ Set.rangeFactorization a)) = #(defSet φ a)) :
    ∃ f : (defSet φ a ∪ Set.range a : Set M) → P, L.IsPartialElementary _ f ∧
      (∀ z : Set.range a, f ⟨z, Or.inr z.2⟩ = g z) ∧
      Set.BijOn f {x | (x : M) ∈ defSet φ a} (defSet φ (g ∘ Set.rangeFactorization a)) :=
  hφ.exists_isPartialElementary_bijOn_of_lift_mk_eq hL hg hD (by rw [hDP])

end Packaged

end Language

end FirstOrder
