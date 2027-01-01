/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Quantified
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Basic.Countable.Small
public import Mathlib.Tactic.DeriveCountable

/-!
# The one-variable first-order modal logics Q¹K and Q¹S5

Formulas of first-order modal logic with one individual variable and unary predicate symbols are
interpreted in constant-domain Kripke models, in which all worlds have the same nonempty domain.
`q1K` is the set of the formulas valid in all these models and `q1S5` the set of those valid when
every world is accessible from every world. Relative to a set `L` of formulas, such as one of
these, the file defines conservative and strong conservative extensions and uniform interpolants,
and the corresponding decision problems as sets of instances.

The logics are defined by models whose worlds and individuals have types in universe `0`. By
`mem_q1K_iff` and `mem_q1S5_iff`, models in any universes give the same sets. By
`satisfies_toQuantified`, truth agrees with that of the quantified modal language of
`CSLibExt.Logics.Modal.Quantified`.

## References

* A. Kurucz, F. Wolter and M. Zakharyaschev, *Deciding the existence of interpolants and
  definitions in first-order modal logic*, Logical Methods in Computer Science 21(4):6, 2025,
  <https://doi.org/10.46298/lmcs-21(4:6)2025>, arXiv:2303.04598v4, Sections 2 and 3
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.Modal.OneVariable

universe u v

/-- The formulas of the one-variable fragment of first-order modal logic, with the single
individual variable `x`: they are built from atoms `p(x)`, for unary predicate symbols `p` indexed
by `ℕ`, with `⊤`, `¬`, `∧`, `∃x` and `◇`. Like `p(x)`, a formula may contain `x` free. -/
inductive Formula : Type
  /-- The atom `p(x)` of the predicate symbol numbered `p`. -/
  | atom (p : ℕ)
  /-- Truth. -/
  | top
  /-- Negation. -/
  | neg (φ : Formula)
  /-- Conjunction. -/
  | conj (φ ψ : Formula)
  /-- The quantifier `∃x`. -/
  | ex (φ : Formula)
  /-- The possibility operator. -/
  | dia (φ : Formula)
  deriving Countable

namespace Formula

/-- The implication `φ → ψ`, an abbreviation of `¬(φ ∧ ¬ψ)`. -/
def imp (φ ψ : Formula) : Formula := neg (conj φ (neg ψ))

/-- The quantifier `∀x φ`, an abbreviation of `¬∃x ¬φ`. -/
def all (φ : Formula) : Formula := neg (ex (neg φ))

/-- The necessity operator `□φ`, an abbreviation of `¬◇¬φ`. -/
def box (φ : Formula) : Formula := neg (dia (neg φ))

/-- The signature of a formula: the finite set of the predicate symbols that occur in it. -/
def sig : Formula → Finset ℕ
  | atom p => {p}
  | top => ∅
  | neg φ | ex φ | dia φ => φ.sig
  | conj φ ψ => φ.sig ∪ ψ.sig

/-- The one-variable formulas as formulas of the quantified modal language `Quantified.Formula 1`,
with at most one free variable. The variable bound by `∃x` replaces the free one, so that the
latter does not occur in its scope. -/
def toQuantified : Formula → Quantified.Formula 1
  | atom p => .atom p (id : Fin 1 → Fin 1)
  | top => .neg .bot
  | neg φ => .neg φ.toQuantified
  | conj φ ψ => .conj φ.toQuantified ψ.toQuantified
  | ex φ => .ex (φ.toQuantified.rename fun _ => 0)
  | dia φ => .dia φ.toQuantified

end Formula

variable {World : Type u} {Individual : Type v}

/-- Truth of a one-variable formula at a world `w` and an individual `d` of a constant-domain model
`(W, R, D, I)`. The model is given as a Kripke model on the worlds `W` with accessibility relation
`R` whose atoms are the pairs `(p, d)` of a predicate symbol and an individual of `D`: such a pair
is true at `w` when `d` belongs to the interpretation of `p` at `w`. All worlds have the same
domain `D`.

* `p(x)` is true at `(w, d)` when `(p, d)` is true at `w`;
* `∃x φ` is true at `(w, d)` when `φ` is true at `(w, e)` for some `e` in `D`;
* `◇φ` is true at `(w, d)` when `φ` is true at `(v, d)` for some `v` with `R w v`;
* `⊤`, `¬` and `∧` have their usual meaning. -/
def Satisfies (M : KripkeModel World (ℕ × Individual)) :
    World → Individual → Formula → Prop
  | w, d, .atom p => M.valuation w (p, d)
  | _, _, .top => True
  | w, d, .neg φ => ¬ Satisfies M w d φ
  | w, d, .conj φ ψ => Satisfies M w d φ ∧ Satisfies M w d ψ
  | w, _, .ex φ => ∃ e, Satisfies M w e φ
  | w, d, .dia φ => ∃ v, M.rel w v ∧ Satisfies M v d φ

variable {M : KripkeModel World (ℕ × Individual)} {w : World} {d : Individual} {φ ψ : Formula}

@[simp] theorem satisfies_imp :
    Satisfies M w d (φ.imp ψ) ↔ (Satisfies M w d φ → Satisfies M w d ψ) := by
  simp [Formula.imp, Satisfies]

@[simp] theorem satisfies_all : Satisfies M w d φ.all ↔ ∀ e, Satisfies M w e φ := by
  simp [Formula.all, Satisfies]

@[simp] theorem satisfies_box :
    Satisfies M w d φ.box ↔ ∀ v, M.rel w v → Satisfies M v d φ := by
  simp [Formula.box, Satisfies]

/-- The predicate Kripke model with the worlds, accessibility relation and interpretations of `M`
in which the domain of every world is the whole type of individuals. Predicate letters of arity
other than one are interpreted as false. -/
def toPredicateModel [Nonempty Individual] (M : KripkeModel World (ℕ × Individual)) :
    Quantified.PredicateModel World Individual where
  frame :=
    { nonempty_world := M.nonempty_world
      rel := M.rel
      domain := fun _ => Set.univ
      nonempty_domain := fun _ => Set.univ_nonempty
      expanding := fun _ _ _ => subset_rfl }
  interp w k p g := ∃ h : k = 1, M.valuation w (p, (g (Fin.cast h.symm 0)).val)

private theorem satisfies_rename (N : Quantified.PredicateModel World Individual) {n m : ℕ}
    (ρ : Fin n → Fin m) (p : Quantified.Formula n) (w : World) (g : Fin m → N.frame.At w) :
    N.Satisfies w (p.rename ρ) g ↔ N.Satisfies w p (g ∘ ρ) := by
  induction p generalizing m w with
  | atom | bot => rfl
  | conj p q ihp ihq => exact and_congr (ihp ρ w g) (ihq ρ w g)
  | neg p ih => exact not_congr (ih ρ w g)
  | box p ih => exact forall₂_congr fun z h => ih ρ z _
  | all p ih =>
    refine forall_congr' fun x => (ih _ w _).trans (iff_of_eq (congrArg _ (funext fun i => ?_)))
    cases i using Fin.cases <;> rfl

/-- Truth of a one-variable formula in a constant-domain model is truth of its image in the
quantified modal language, in the predicate Kripke model with the same worlds, accessibility
relation and interpretations and with the same domain at every world. -/
theorem satisfies_toQuantified [Nonempty Individual] (M : KripkeModel World (ℕ × Individual))
    (φ : Formula) (w : World) (d : Individual) :
    (toPredicateModel M).Satisfies w φ.toQuantified (fun _ => ⟨d, trivial⟩) ↔
      Satisfies M w d φ := by
  induction φ generalizing w d with
  | atom p => exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩
  | top => exact iff_of_true id trivial
  | neg φ ih => exact not_congr (ih w d)
  | conj φ ψ ihφ ihψ => exact and_congr (ihφ w d) (ihψ w d)
  | ex φ ih =>
    have h (x : (toPredicateModel M).frame.At w) :
        (toPredicateModel M).Satisfies w (φ.toQuantified.rename fun _ => (0 : Fin 2))
          (Fin.cases x fun _ => ⟨d, trivial⟩) ↔ Satisfies M w x.val φ := by
      refine (satisfies_rename _ _ _ _ _).trans (Iff.trans (iff_of_eq ?_) (ih w x.val))
      exact congrArg _ (funext fun _ => Fin.cases_zero)
    refine (not_congr (forall_congr' fun x => not_congr (h x))).trans ?_
    simp only [not_forall, not_not]
    exact ⟨fun ⟨x, hx⟩ => ⟨x.val, hx⟩, fun ⟨e, he⟩ => ⟨⟨e, trivial⟩, he⟩⟩
  | dia φ ih =>
    refine (not_congr (forall₂_congr fun v _ => not_congr (ih v d))).trans ?_
    simp only [not_forall, not_not, exists_prop]
    rfl

/-! ### The logics -/

/-- **Q¹K**: the set of the one-variable formulas that are true at every world and every
individual of every constant-domain model, with any accessibility relation and any nonempty
domain. The worlds and the individuals of the models range over all types in universe `0`; other
universes give the same set (`mem_q1K_iff`).

Source: A. Kurucz, F. Wolter and M. Zakharyaschev,
[*Deciding the existence of interpolants and definitions in first-order modal
logic*](https://arxiv.org/abs/2303.04598v4), Logical Methods in Computer Science 21(4):6, 2025,
Section 2 (not read; unverified). -/
def q1K : Set Formula :=
  {φ | ∀ (World Individual : Type) [Nonempty Individual]
    (M : KripkeModel World (ℕ × Individual)) (w : World) (d : Individual), Satisfies M w d φ}

/-- **Q¹S5**: the set of the one-variable formulas that are true at every world and every
individual of every constant-domain model in which every world is accessible from every world. The
worlds and the individuals of the models range over all types in universe `0`; other universes
give the same set (`mem_q1S5_iff`).

Source: A. Kurucz, F. Wolter and M. Zakharyaschev,
[*Deciding the existence of interpolants and definitions in first-order modal
logic*](https://arxiv.org/abs/2303.04598v4), Logical Methods in Computer Science 21(4):6, 2025,
Section 2 (not read; unverified). -/
def q1S5 : Set Formula :=
  {φ | ∀ (World Individual : Type) [Nonempty Individual]
    (M : KripkeModel World (ℕ × Individual)), (∀ w v, M.rel w v) →
      ∀ (w : World) (d : Individual), Satisfies M w d φ}

-- Every countable set lies in a countable set closed under countably many binary operations.
private theorem exists_countable_closed {ι X : Type*} [Countable ι] (F : ι → X → X → X)
    (s : Set X) (hs : s.Countable) :
    ∃ S : Set X, S.Countable ∧ s ⊆ S ∧ ∀ i, ∀ a ∈ S, ∀ b ∈ S, F i a b ∈ S := by
  let T : ℕ → Set X := fun n => n.rec s fun _ A => A ∪ ⋃ i, Set.image2 (F i) A A
  have hT (n : ℕ) : (T n).Countable := by
    induction n with
    | zero => exact hs
    | succ n ih => exact ih.union (Set.countable_iUnion fun i => ih.image2 ih _)
  have hmono : Monotone T := monotone_nat_of_le_succ fun n => Set.subset_union_left
  refine ⟨⋃ n, T n, Set.countable_iUnion hT, Set.subset_iUnion T 0, fun i a ha b hb => ?_⟩
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
  refine Set.mem_iUnion.mpr ⟨max m n + 1, .inr (Set.mem_iUnion.mpr ⟨i, ?_⟩)⟩
  exact Set.mem_image2_of_mem (hmono (le_max_left m n) hm) (hmono (le_max_right m n) hn)

-- Every pair of a world and an individual of a constant-domain model lies in the image of a model
-- on types in universe `0` along maps that preserve the truth values of all formulas.
private theorem exists_small_model (M : KripkeModel World (ℕ × Individual)) (w₀ : World)
    (d₀ : Individual) :
    ∃ (W D : Type) (i : W → World) (j : D → Individual) (w : W) (d : D), i w = w₀ ∧ j d = d₀ ∧
      ∀ (N : KripkeModel W (ℕ × D)), (∀ a b, N.rel a b ↔ M.rel (i a) (i b)) →
        (∀ a p e, N.valuation a (p, e) ↔ M.valuation (i a) (p, j e)) →
          ∀ φ a e, Satisfies N a e φ ↔ Satisfies M (i a) (j e) φ := by
  classical
  -- Witnesses for `∃x` and `◇`, as binary operations on the disjoint union.
  let F : Formula × Bool → World ⊕ Individual → World ⊕ Individual → World ⊕ Individual
    | (φ, false), .inl a, .inr _ => .inr (Classical.epsilon (h := ⟨d₀⟩) fun e => Satisfies M a e φ)
    | (φ, true), .inl a, .inr e =>
      .inl (Classical.epsilon (h := ⟨w₀⟩) fun b => M.rel a b ∧ Satisfies M b e φ)
    | _, x, _ => x
  obtain ⟨S, hS, hs, hF⟩ := exists_countable_closed F {.inl w₀, .inr d₀} (Set.toFinite _).countable
  have hW : Countable {a : World // Sum.inl a ∈ S} :=
    (hS.preimage Sum.inl_injective).to_subtype
  have hD : Countable {e : Individual // Sum.inr e ∈ S} :=
    (hS.preimage Sum.inr_injective).to_subtype
  let i : Shrink.{0} {a : World // Sum.inl a ∈ S} → World := fun a => ((equivShrink _).symm a).val
  let j : Shrink.{0} {e : Individual // Sum.inr e ∈ S} → Individual :=
    fun e => ((equivShrink _).symm e).val
  have hi (a : World) (h : Sum.inl a ∈ S) : i (equivShrink _ ⟨a, h⟩) = a := by simp [i]
  have hj (e : Individual) (h : Sum.inr e ∈ S) : j (equivShrink _ ⟨e, h⟩) = e := by simp [j]
  refine ⟨_, _, i, j, equivShrink _ ⟨w₀, hs (.inl rfl)⟩, equivShrink _ ⟨d₀, hs (.inr rfl)⟩,
    hi _ _, hj _ _, fun N hrel hval φ => ?_⟩
  induction φ with
  | atom p => exact fun a e => hval a p e
  | top => exact fun _ _ => Iff.rfl
  | neg φ ih => exact fun a e => not_congr (ih a e)
  | conj φ ψ ihφ ihψ => exact fun a e => and_congr (ihφ a e) (ihψ a e)
  | ex φ ih =>
    intro a e
    refine ⟨fun ⟨b, hb⟩ => ⟨j b, (ih a b).1 hb⟩, fun h => ?_⟩
    have hmem := hF (φ, false) _ ((equivShrink _).symm a).property _
      ((equivShrink _).symm e).property
    refine ⟨equivShrink _ ⟨_, hmem⟩, (ih a _).2 ?_⟩
    rw [hj]
    exact Classical.epsilon_spec h
  | dia φ ih =>
    intro a e
    refine ⟨fun ⟨b, hab, hb⟩ => ⟨i b, (hrel a b).1 hab, (ih b e).1 hb⟩, fun h => ?_⟩
    have hmem := hF (φ, true) _ ((equivShrink _).symm a).property _
      ((equivShrink _).symm e).property
    have hspec := Classical.epsilon_spec h
    refine ⟨equivShrink _ ⟨_, hmem⟩, (hrel a _).2 ?_, (ih _ e).2 ?_⟩ <;> rw [hi]
    exacts [hspec.1, hspec.2]

-- The model induced on `W` and `D` by maps `i` and `j` to the worlds and individuals of `M`.
private def pullback {W D : Type*} [hW : Nonempty W]
    (M : KripkeModel World (ℕ × Individual)) (i : W → World) (j : D → Individual) :
    KripkeModel W (ℕ × D) where
  nonempty_world := hW
  rel a b := M.rel (i a) (i b)
  valuation a p := M.valuation (i a) (p.1, j p.2)

private theorem satisfies_pullback {W : Type*} {D : Type*} [Nonempty W]
    (M : KripkeModel World (ℕ × Individual)) {i : W → World} {j : D → Individual}
    (hi : i.Surjective) (hj : j.Surjective) (φ : Formula) (a : W) (e : D) :
    Satisfies (pullback M i j) a e φ ↔ Satisfies M (i a) (j e) φ := by
  induction φ generalizing a e with
  | atom | top => rfl
  | neg φ ih => exact not_congr (ih a e)
  | conj φ ψ ihφ ihψ => exact and_congr (ihφ a e) (ihψ a e)
  | ex φ ih =>
    exact (exists_congr fun b => ih a b).trans
      (hj.exists (p := fun b => Satisfies M (i a) b φ)).symm
  | dia φ ih =>
    exact (exists_congr fun b => and_congr_right fun _ => ih b e).trans
      (hi.exists (p := fun b => M.rel (i a) b ∧ Satisfies M b (j e) φ)).symm

/-- A formula belongs to Q¹K exactly when it is true at every world and every individual of every
constant-domain model with worlds in universe `u` and individuals in universe `v`, for any two
universes. -/
theorem mem_q1K_iff : φ ∈ q1K ↔ ∀ (World : Type u) (Individual : Type v) [Nonempty Individual]
    (M : KripkeModel World (ℕ × Individual)) (w : World) (d : Individual), Satisfies M w d φ := by
  constructor
  · intro h World Individual _ M w₀ d₀
    obtain ⟨W, D, i, j, w, d, rfl, rfl, hN⟩ := exists_small_model M w₀ d₀
    have : Nonempty W := ⟨w⟩
    have : Nonempty D := ⟨d⟩
    exact (hN (pullback M i j) (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) φ w d).1 (h W D _ w d)
  · intro h W D _ M w d
    have : Nonempty (ULift.{u} W) := ⟨⟨w⟩⟩
    exact (satisfies_pullback M ULift.down_surjective ULift.down_surjective φ ⟨w⟩ ⟨d⟩).1
      (h (ULift.{u} W) (ULift.{v} D) _ _ _)

/-- A formula belongs to Q¹S5 exactly when it is true at every world and every individual of every
constant-domain model with a universal accessibility relation, worlds in universe `u` and
individuals in universe `v`, for any two universes. -/
theorem mem_q1S5_iff : φ ∈ q1S5 ↔ ∀ (World : Type u) (Individual : Type v) [Nonempty Individual]
    (M : KripkeModel World (ℕ × Individual)), (∀ w v, M.rel w v) →
      ∀ (w : World) (d : Individual), Satisfies M w d φ := by
  constructor
  · intro h World Individual _ M hM w₀ d₀
    obtain ⟨W, D, i, j, w, d, rfl, rfl, hN⟩ := exists_small_model M w₀ d₀
    have : Nonempty W := ⟨w⟩
    have : Nonempty D := ⟨d⟩
    exact (hN (pullback M i j) (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) φ w d).1
      (h W D _ (fun _ _ => hM _ _) w d)
  · intro h W D _ M hM w d
    have : Nonempty (ULift.{u} W) := ⟨⟨w⟩⟩
    exact (satisfies_pullback M ULift.down_surjective ULift.down_surjective φ ⟨w⟩ ⟨d⟩).1
      (h (ULift.{u} W) (ULift.{v} D) _ (fun _ _ => hM _ _) _ _)

/-! ### Conservative extensions and uniform interpolants -/

/-- For a set `L` of one-variable formulas, `φ` is an `L`-*conservative extension* of `ψ` when
`φ → ψ` belongs to `L` and, for every formula `χ` whose predicate symbols all occur in `ψ`, if
`φ → χ` belongs to `L` then so does `ψ → χ`.

Source: A. Kurucz, F. Wolter and M. Zakharyaschev,
[*Deciding the existence of interpolants and definitions in first-order modal
logic*](https://arxiv.org/abs/2303.04598v4), Logical Methods in Computer Science 21(4):6, 2025,
Section 3 (not read; unverified). -/
def IsConservativeExtension (L : Set Formula) (φ ψ : Formula) : Prop :=
  φ.imp ψ ∈ L ∧ ∀ χ : Formula, χ.sig ⊆ ψ.sig → φ.imp χ ∈ L → ψ.imp χ ∈ L

/-- For a set `L` of one-variable formulas, `φ` is a *strong* `L`-conservative extension of `ψ`
when `φ → ψ` belongs to `L` and, for every formula `χ` whose predicate symbols common with `φ` all
occur in `ψ`, if `φ → χ` belongs to `L` then so does `ψ → χ`.

Source: A. Kurucz, F. Wolter and M. Zakharyaschev,
[*Deciding the existence of interpolants and definitions in first-order modal
logic*](https://arxiv.org/abs/2303.04598v4), Logical Methods in Computer Science 21(4):6, 2025,
Section 3 (not read; unverified). -/
def IsStrongConservativeExtension (L : Set Formula) (φ ψ : Formula) : Prop :=
  φ.imp ψ ∈ L ∧ ∀ χ : Formula, χ.sig ∩ φ.sig ⊆ ψ.sig → φ.imp χ ∈ L → ψ.imp χ ∈ L

/-- For a set `L` of one-variable formulas and a signature `σ`, a formula `χ` is a `σ`-*uniform
interpolant* of `φ` in `L` when its signature is exactly `σ` and `φ` is a strong `L`-conservative
extension of `χ`.

Source: A. Kurucz, F. Wolter and M. Zakharyaschev,
[*Deciding the existence of interpolants and definitions in first-order modal
logic*](https://arxiv.org/abs/2303.04598v4), Logical Methods in Computer Science 21(4):6, 2025,
Section 3 (not read; unverified). -/
def IsUniformInterpolant (L : Set Formula) (σ : Finset ℕ) (φ χ : Formula) : Prop :=
  χ.sig = σ ∧ IsStrongConservativeExtension L φ χ

/-- The conservative extension problem for `L`: its yes-instances are the pairs `(φ, ψ)` of
formulas such that `φ` is an `L`-conservative extension of `ψ`. -/
def conservativeExtensionProblem (L : Set Formula) : Set (Formula × Formula) :=
  {p | IsConservativeExtension L p.1 p.2}

/-- The strong conservative extension problem for `L`: its yes-instances are the pairs `(φ, ψ)` of
formulas such that `φ` is a strong `L`-conservative extension of `ψ`. -/
def strongConservativeExtensionProblem (L : Set Formula) : Set (Formula × Formula) :=
  {p | IsStrongConservativeExtension L p.1 p.2}

/-- The uniform interpolant existence problem for `L`: its yes-instances are the pairs `(φ, σ)` of
a formula and a signature such that `φ` has a `σ`-uniform interpolant in `L`. -/
def uniformInterpolantExistenceProblem (L : Set Formula) : Set (Formula × Finset ℕ) :=
  {p | ∃ χ, IsUniformInterpolant L p.2 p.1 χ}

/-- Every strong conservative extension is a conservative extension. -/
theorem IsStrongConservativeExtension.isConservativeExtension {L : Set Formula}
    (h : IsStrongConservativeExtension L φ ψ) : IsConservativeExtension L φ ψ :=
  ⟨h.1, fun χ hχ => h.2 χ (Finset.inter_subset_left.trans hχ)⟩

end Cslib.Modal.OneVariable
