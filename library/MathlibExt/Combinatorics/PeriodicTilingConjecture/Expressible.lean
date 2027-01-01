/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Basic
public import Mathlib.GroupTheory.Finiteness
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Reductions.Tiling
public import Mathlib.Tactic.Abel

/-!
# The language of functional equations

Sections 4 and 5 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling
conjecture*, Ann. of Math. 200 (2024). A functional equation on `α : G → H` asserts that the
translates `α (x + h j) + E j` partition `H` for every `x`. A property of functions `G → H` is
*expressible* if it is the set of solutions of finitely many functional equations, and *weakly
expressible* if it is the projection of an expressible property of pairs `(α, β)` with `β`
valued in an auxiliary finite group. Theorem 4.1 turns an aperiodic weakly expressible property
into an aperiodic system of tiling equations; we also record the closure properties of
Lemma 4.22 and the basic library of Section 5.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture

/-- A functional equation `⊎_{j < J} (α (x + shift j) + E j) = H`, given by its shifts and
sets. -/
structure FunEq (G H : Type*) where
  /-- The number of terms. -/
  J : ℕ
  /-- The shift of each term. -/
  shift : Fin J → G
  /-- The set of each term. -/
  E : Fin J → Set H

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- `α` solves the functional equation `e`: for every `x`, the sets `α (x + e.shift j) + e.E j`
partition `H`, that is, every `y ∈ H` lies in exactly one of them. -/
def FunEq.Holds (e : FunEq G H) (α : G → H) : Prop :=
  ∀ x : G, ∀ y : H, ∃! j : Fin e.J, y - α (x + e.shift j) ∈ e.E j

/-- A property of functions `G → H` is expressible if it is equivalent to a finite system of
functional equations. -/
def Expressible (P : (G → H) → Prop) : Prop :=
  ∃ S : List (FunEq G H), ∀ α, P α ↔ ∀ e ∈ S, e.Holds α

/-- A property of functions `G → H` is weakly expressible if, for some finite abelian group `K`,
it is the existential projection of an expressible property of functions `G → H × K`. -/
def WeaklyExpressible (P : (G → H) → Prop) : Prop :=
  ∃ (K : Type) (_ : AddCommGroup K) (_ : Finite K) (Q : (G → H × K) → Prop),
    Expressible Q ∧ ∀ α, P α ↔ ∃ β : G → K, Q (fun x => (α x, β x))

/-- A function `α : G → H` is periodic if it is invariant under a subgroup of finite index. -/
def IsPeriodicFun (α : G → H) : Prop :=
  ∃ Λ : AddSubgroup G, Λ.FiniteIndex ∧ ∀ x, ∀ h ∈ Λ, α (x + h) = α x

/-- A property is aperiodic if some function has it and every function with it is
non-periodic. -/
def IsAperiodicProperty (P : (G → H) → Prop) : Prop :=
  (∃ α, P α) ∧ ∀ α, P α → ¬ IsPeriodicFun α

/-! ### Reindexing functional equations -/

namespace FunEq

/-- Pull a functional equation on functions `G → H₁` back along `φ : H →+ H₁` by taking
preimages of its sets. -/
def comap {H₁ : Type*} [AddCommGroup H₁] (e : FunEq G H₁) (φ : H →+ H₁) : FunEq G H :=
  ⟨e.J, e.shift, fun j => φ ⁻¹' e.E j⟩

/-- For surjective `φ`, `α` solves `e.comap φ` if and only if `φ ∘ α` solves `e`. -/
theorem holds_comap {H₁ : Type*} [AddCommGroup H₁] (e : FunEq G H₁) (φ : H →+ H₁)
    (hφ : Function.Surjective φ) (α : G → H) :
    (e.comap φ).Holds α ↔ e.Holds (fun x => φ (α x)) := by
  simp only [Holds, comap, Set.mem_preimage, map_sub]
  constructor
  · intro h x y
    obtain ⟨y, rfl⟩ := hφ y
    exact h x y
  · intro h x y
    exact h x (φ y)

/-- Transport a functional equation on functions `G' → H` along `ι : G' →+ G` by mapping its
shifts. -/
def pull {G' : Type*} [AddCommGroup G'] (e : FunEq G' H) (ι : G' →+ G) : FunEq G H :=
  ⟨e.J, fun j => ι (e.shift j), e.E⟩

/-- `α` solves `e.pull ι` if and only if every restriction `x' ↦ α (x₀ + ι x')` solves `e`. -/
theorem holds_pull {G' : Type*} [AddCommGroup G'] (e : FunEq G' H) (ι : G' →+ G) (α : G → H) :
    (e.pull ι).Holds α ↔ ∀ x₀ : G, e.Holds (fun x' => α (x₀ + ι x')) := by
  simp only [Holds, pull]
  constructor
  · intro h x₀ x' y
    simpa only [map_add, add_assoc] using h (x₀ + ι x') y
  · intro h x y
    simpa only [zero_add, map_zero, add_zero] using h x 0 y

/-- The functional equation `(α (x) + H') ⊎ (α (x + t) + (H \ H')) = H`. -/
def pair (t : G) (H' : AddSubgroup H) : FunEq G H :=
  ⟨2, ![0, t], ![(H' : Set H), (H' : Set H)ᶜ]⟩

/-- `α` solves `pair t H'` if and only if `α x - α (x + t) ∈ H'` for every `x`
(the equation in the proof of Proposition 5.3). -/
theorem holds_pair (t : G) (H' : AddSubgroup H) (α : G → H) :
    (pair t H').Holds α ↔ ∀ x, α x - α (x + t) ∈ H' := by
  change (∀ x y, ∃! j : Fin 2, y - α (x + ![0, t] j) ∈ ![(H' : Set H), (H' : Set H)ᶜ] j) ↔ _
  constructor
  · intro h x
    by_contra hx
    obtain ⟨j, -, hj⟩ := h x (α x)
    have h0 := hj 0 (by simp)
    have h1 := hj 1 (by simpa using hx)
    exact absurd (h0.trans h1.symm) (by decide)
  · intro h x y
    have key : y - α x ∈ H' ↔ y - α (x + t) ∈ H' := by
      have : y - α (x + t) = (y - α x) + (α x - α (x + t)) := by abel
      rw [this, H'.add_mem_cancel_right (h x)]
    by_cases hy : y - α x ∈ H'
    · refine ⟨0, by simpa using hy, fun j hj => ?_⟩
      fin_cases j
      · rfl
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          Set.mem_compl_iff, SetLike.mem_coe] at hj
        exact absurd (key.1 hy) hj
    · refine ⟨1, by simpa using fun h' => hy (key.2 h'), fun j hj => ?_⟩
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, SetLike.mem_coe, add_zero] at hj
        exact absurd hj hy
      · rfl

end FunEq

/-- Expressibility is invariant under replacing a property by an equivalent one. -/
theorem Expressible.congr {P Q : (G → H) → Prop} (hP : Expressible P) (h : ∀ α, P α ↔ Q α) :
    Expressible Q := by
  obtain ⟨S, hS⟩ := hP
  exact ⟨S, fun α => (h α).symm.trans (hS α)⟩

/-- Composing an expressible property with a surjective homomorphism `φ : H →+ H₁` gives an
expressible property (the expressible case of Lemma 4.22(i)). -/
theorem Expressible.comp_surjective {H₁ : Type*} [AddCommGroup H₁] {P : (G → H₁) → Prop}
    (hP : Expressible P) (φ : H →+ H₁) (hφ : Function.Surjective φ) :
    Expressible (fun α : G → H => P (fun x => φ (α x))) := by
  obtain ⟨S, hS⟩ := hP
  refine ⟨S.map (fun e => e.comap φ), fun α => ?_⟩
  dsimp only
  rw [hS, List.forall_mem_map]
  exact forall₂_congr fun e _ => (e.holds_comap φ hφ α).symm

/-- **Pullback** of an expressible property along any homomorphism `ι : G' →+ G` (the expressible
case of Lemma 4.22(ii)). -/
theorem Expressible.pullback {G' : Type*} [AddCommGroup G'] {P : (G' → H) → Prop}
    (hP : Expressible P) (ι : G' →+ G) :
    Expressible (fun α : G → H => ∀ x₀ : G, P (fun x' => α (x₀ + ι x'))) := by
  obtain ⟨S, hS⟩ := hP
  refine ⟨S.map (fun e => e.pull ι), fun α => ?_⟩
  rw [List.forall_mem_map]
  simp only [hS, FunEq.holds_pull]
  exact ⟨fun h e he x₀ => h x₀ e he, fun h x₀ e he => h e he x₀⟩

/-! ### Closure properties (Lemma 4.22) -/

/-- An expressible property is weakly expressible (take the auxiliary group trivial). -/
theorem Expressible.weaklyExpressible {P : (G → H) → Prop} (hP : Expressible P) :
    WeaklyExpressible P := by
  refine ⟨PUnit, inferInstance, inferInstance, fun γ => P (fun x => (γ x).1),
    hP.comp_surjective (AddMonoidHom.fst H PUnit) Prod.fst_surjective, fun α => ?_⟩
  exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩

/-- The conjunction of two expressible properties is expressible (Lemma 4.22(iii)). -/
theorem Expressible.and {P Q : (G → H) → Prop} (hP : Expressible P) (hQ : Expressible Q) :
    Expressible (fun α => P α ∧ Q α) := by
  obtain ⟨S, hS⟩ := hP
  obtain ⟨T, hT⟩ := hQ
  refine ⟨S ++ T, fun α => ?_⟩
  dsimp only
  rw [hS, hT, List.forall_mem_append]

/-- The conjunction of two weakly expressible properties is weakly expressible
(Lemma 4.22(iii)). -/
theorem WeaklyExpressible.and {P Q : (G → H) → Prop} (hP : WeaklyExpressible P)
    (hQ : WeaklyExpressible Q) : WeaklyExpressible (fun α => P α ∧ Q α) := by
  obtain ⟨K₁, _, _, Q₁, hQ₁, hP⟩ := hP
  obtain ⟨K₂, _, _, Q₂, hQ₂, hQ⟩ := hQ
  refine ⟨K₁ × K₂, inferInstance, inferInstance,
    fun γ => Q₁ (fun x => ((γ x).1, (γ x).2.1)) ∧ Q₂ (fun x => ((γ x).1, (γ x).2.2)), ?_, ?_⟩
  · exact (hQ₁.comp_surjective ((AddMonoidHom.id H).prodMap (AddMonoidHom.fst K₁ K₂))
      (Function.surjective_id.prodMap Prod.fst_surjective)).and
      (hQ₂.comp_surjective ((AddMonoidHom.id H).prodMap (AddMonoidHom.snd K₁ K₂))
      (Function.surjective_id.prodMap Prod.snd_surjective))
  · intro α
    dsimp only
    rw [hP, hQ]
    constructor
    · rintro ⟨⟨β₁, h₁⟩, ⟨β₂, h₂⟩⟩
      exact ⟨fun x => (β₁ x, β₂ x), h₁, h₂⟩
    · rintro ⟨β, h₁, h₂⟩
      exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩

/-- Weak expressibility is invariant under replacing a property by an equivalent one. -/
theorem WeaklyExpressible.congr {P Q : (G → H) → Prop} (hP : WeaklyExpressible P)
    (h : ∀ α, P α ↔ Q α) : WeaklyExpressible Q := by
  obtain ⟨K, i₁, i₂, R, hR, hP⟩ := hP
  exact ⟨K, i₁, i₂, R, hR, fun α => (h α).symm.trans (hP α)⟩

/-- A single functional equation is expressible. -/
theorem FunEq.expressible (e : FunEq G H) : Expressible e.Holds :=
  ⟨[e], fun α => by simp⟩

/-- The property that always holds is expressible. -/
theorem expressible_true : Expressible (fun _ : G → H => True) :=
  ⟨[], fun α => by simp⟩

/-- **Lift and reindexing** (Lemma 4.22(i)): composing with a surjective homomorphism
`φ : H →+ H₁` preserves weak expressibility. -/
theorem WeaklyExpressible.comp_surjective {H₁ : Type*} [AddCommGroup H₁] {P : (G → H₁) → Prop}
    (hP : WeaklyExpressible P) (φ : H →+ H₁) (hφ : Function.Surjective φ) :
    WeaklyExpressible (fun α : G → H => P (fun x => φ (α x))) := by
  obtain ⟨K, _, _, Q, hQ, hP⟩ := hP
  refine ⟨K, inferInstance, inferInstance, fun γ => Q (fun x => (φ (γ x).1, (γ x).2)),
    hQ.comp_surjective (φ.prodMap (AddMonoidHom.id K)) (hφ.prodMap Function.surjective_id),
    fun α => hP _⟩

/-- **Existential quantification** (Lemma 4.22(iv)): if `P` is a weakly expressible property of
functions `G → H × K` with `K` a finite abelian group, then `α ↦ ∃ β : G → K, P (α, β)` is a
weakly expressible property of functions `G → H`. -/
theorem WeaklyExpressible.exists_snd {K : Type} [AddCommGroup K] [Finite K]
    {P : (G → H × K) → Prop} (hP : WeaklyExpressible P) :
    WeaklyExpressible (fun α : G → H => ∃ β : G → K, P (fun x => (α x, β x))) := by
  obtain ⟨K', _, _, Q, hQ, hP⟩ := hP
  refine ⟨K × K', inferInstance, inferInstance,
    fun γ => Q (fun x => (((γ x).1, (γ x).2.1), (γ x).2.2)),
    hQ.comp_surjective (AddEquiv.prodAssoc (M := H) (N := K) (P := K')).symm.toAddMonoidHom
      (AddEquiv.prodAssoc (M := H) (N := K) (P := K')).symm.surjective, fun α => ?_⟩
  simp only [hP]
  constructor
  · rintro ⟨β, β', h⟩
    exact ⟨fun x => (β x, β' x), h⟩
  · rintro ⟨β, h⟩
    exact ⟨fun x => (β x).1, fun x => (β x).2, h⟩

/-- Functional equations are invariant under horizontal translation (Remark 4.11). -/
theorem FunEq.Holds.translate {e : FunEq G H} {α : G → H} (h : e.Holds α) (t : G) :
    e.Holds (fun x => α (t + x)) := by
  intro x y
  simpa only [add_assoc] using h (t + x) y

/-- Expressible properties are invariant under horizontal translation (Remark 4.11). -/
theorem Expressible.translate {P : (G → H) → Prop} (hP : Expressible P) {α : G → H} (h : P α)
    (t : G) : P (fun x => α (t + x)) := by
  obtain ⟨S, hS⟩ := hP
  exact (hS _).2 fun e he => ((hS α).1 h e he).translate t

/-- **Pullback along an injective homomorphism** (Lemma 4.22(ii), where `G'` is a subgroup of
`G`): if `P` is weakly expressible on `G'` and `ι : G' →+ G` is injective, then the property
"`x' ↦ α (x₀ + ι x')` has `P` for every base point `x₀`" is weakly expressible on `G`. -/
theorem WeaklyExpressible.pullback {G' : Type*} [AddCommGroup G']
    {P : (G' → H) → Prop} (hP : WeaklyExpressible P) (ι : G' →+ G)
    (hι : Function.Injective ι) :
    WeaklyExpressible (fun α : G → H => ∀ x₀ : G, P (fun x' => α (x₀ + ι x'))) := by
  classical
  obtain ⟨K, _, _, Q, hQ, hPQ⟩ := hP
  refine ⟨K, inferInstance, inferInstance, fun γ => ∀ x₀ : G, Q (fun x' => γ (x₀ + ι x')),
    hQ.pullback ι, fun α => ⟨fun h => ?_, fun ⟨β, h⟩ x₀ => (hPQ _).2 ⟨_, h x₀⟩⟩⟩
  -- glue solutions chosen on representatives of the cosets of `ι.range`
  choose β hβ using fun x₀ => (hPQ _).1 (h x₀)
  let rep : G → G := fun x => (QuotientAddGroup.mk x : G ⧸ ι.range).out
  have hrep : ∀ x, -rep x + x ∈ ι.range := fun x =>
    (QuotientAddGroup.eq).1 (QuotientAddGroup.out_eq' (QuotientAddGroup.mk x : G ⧸ ι.range))
  choose d hd using fun x => AddMonoidHom.mem_range.1 (hrep x)
  have hrep' : ∀ x x', rep (x + ι x') = rep x := by
    intro x x'
    change (QuotientAddGroup.mk (x + ι x') : G ⧸ ι.range).out =
      (QuotientAddGroup.mk x : G ⧸ ι.range).out
    congr 1
    refine QuotientAddGroup.eq.2 ?_
    exact ⟨-x', by rw [map_neg]; abel⟩
  refine ⟨fun x => β (rep x) (d x), fun x₀ => ?_⟩
  have hx₀ : x₀ = rep x₀ + ι (d x₀) := by rw [hd]; abel
  have hdx : ∀ x', d (x₀ + ι x') = d x₀ + x' := fun x' => hι (by
    rw [hd, hrep', map_add, hd]; abel)
  have := hQ.translate (hβ (rep x₀)) (d x₀)
  convert this using 2 with x'
  simp only [hrep', hdx, map_add]
  congr 2
  conv_lhs => rw [hx₀]
  abel

/-! ### A library of expressible properties (Section 5) -/

/-- **Constancy modulo a subgroup** (Proposition 5.3): for finitely generated `G`, taking values
in a single coset of `H'` is expressible. -/
theorem expressible_mem_coset [AddGroup.FG G] (H' : AddSubgroup H) :
    Expressible (fun α : G → H => ∃ c : H, ∀ x, α x - c ∈ H') := by
  obtain ⟨-, T, -, hT⟩ := AddGroup.fg_iff'.1 ‹AddGroup.FG G›
  refine ⟨T.toList.map (fun t => FunEq.pair t H'), fun α => ?_⟩
  rw [List.forall_mem_map]
  simp only [Finset.mem_toList, FunEq.holds_pair]
  constructor
  · rintro ⟨c, hc⟩ t - x
    have : α x - α (x + t) = (α x - c) - (α (x + t) - c) := by abel
    rw [this]
    exact H'.sub_mem (hc x) (hc (x + t))
  · intro h
    refine ⟨α 0, fun x => ?_⟩
    let L : AddSubgroup G :=
      { carrier := {g | ∀ y, α (y + g) - α y ∈ H'}
        zero_mem' := fun y => by simp
        add_mem' := fun {g₁ g₂} hg₁ hg₂ y => by
          have := H'.add_mem (hg₂ (y + g₁)) (hg₁ y)
          rwa [sub_add_sub_cancel, add_assoc] at this
        neg_mem' := fun {g} hg y => by
          have := H'.neg_mem (hg (y + -g))
          rwa [neg_add_cancel_right, neg_sub] at this }
    have hL : AddSubgroup.closure (T : Set G) ≤ L := (AddSubgroup.closure_le L).2 fun t ht y => by
      have := H'.neg_mem (h t ht y)
      rwa [neg_sub] at this
    have hx : x ∈ L := hL (hT ▸ AddSubgroup.mem_top x)
    simpa using hx 0

/-- **Periodicity along a vector** (a case of Corollary 5.4): for every `v : G`, invariance
`α (x + v) = α x` for all `x` is an expressible property of functions `α : G → H`. -/
theorem expressible_periodic (v : G) : Expressible (fun α : G → H => ∀ x, α (x + v) = α x) :=
  ((FunEq.pair v (⊥ : AddSubgroup H)).expressible).congr fun α => by
    rw [FunEq.holds_pair]
    simp only [AddSubgroup.mem_bot, sub_eq_zero]
    exact forall_congr' fun x => eq_comm

/-- **Linear constraints up to a constant** (Corollary 5.5, in homomorphism form): for finitely
generated `G` and a homomorphism `φ : H →+ C`, constancy of `φ ∘ α` is expressible. -/
theorem expressible_const_comp [AddGroup.FG G] {C : Type*} [AddCommGroup C] (φ : H →+ C) :
    Expressible (fun α : G → H => ∃ c : C, ∀ x, φ (α x) = c) :=
  (expressible_mem_coset φ.ker).congr fun α => by
    simp only [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact ⟨fun ⟨c, hc⟩ => ⟨φ c, hc⟩, fun ⟨c, hc⟩ => ⟨α 0, fun x => (hc x).trans (hc 0).symm⟩⟩

/-! ### From functional equations to tilings (Theorem 4.1) -/

namespace FunEq

open scoped Pointwise

variable {L : Type*} [AddCommGroup L]

/-- The graph `{(x, γ x)}` of a function `γ : G → L`. -/
def graph (γ : G → L) : Set (G × L) := {p | p.2 = γ p.1}

/-- The tile `⋃_j {-shift j} × E j` of a functional equation (proof of Theorem 4.1). -/
def tile (e : FunEq G L) : Set (G × L) := {p | ∃ j, p.1 = -e.shift j ∧ p.2 ∈ e.E j}

/-- A graph solves the "vertical line test" tiling equation `A ⊕ ({0} × L) = G × L`. -/
theorem isTiling_vertical_graph (γ : G → L) :
    IsTiling ({0} ×ˢ (Set.univ : Set L)) (graph γ) := by
  rw [Reductions.isTiling_iff]
  refine ⟨fun g => ⟨(g.1, γ g.1), rfl, (0, g.2 - γ g.1), ⟨rfl, trivial⟩, ?_⟩, ?_⟩
  · ext <;> simp
  · rintro ⟨a, b⟩ ha ⟨f, u⟩ ⟨hf, -⟩ ⟨a', b'⟩ ha' ⟨f', u'⟩ ⟨hf', -⟩ he
    simp only [graph, Set.mem_singleton_iff] at ha ha' hf hf'
    change b = γ a at ha
    change b' = γ a' at ha'
    subst ha ha' hf hf'
    simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at he
    rw [he.1]

/-- Every solution of the "vertical line test" tiling equation is a graph. -/
theorem exists_eq_graph_of_isTiling_vertical {A : Set (G × L)}
    (h : IsTiling ({0} ×ˢ (Set.univ : Set L)) A) : ∃ γ : G → L, A = graph γ := by
  obtain ⟨hex, huniq⟩ := Reductions.isTiling_iff.1 h
  choose p hp q hq hpq using fun g : G => hex (g, 0)
  have hp1 : ∀ g, (p g).1 = g := fun g => by
    have h1 := congrArg Prod.fst (hpq g)
    have h2 : (q g).1 = 0 := (hq g).1
    simpa [h2] using h1
  refine ⟨fun g => (p g).2, Set.ext fun ⟨a, b⟩ => ⟨fun hab => ?_, fun hab => ?_⟩⟩
  · have := huniq (a, b) hab (0, 0) ⟨rfl, trivial⟩ (p a) (hp a) (0, b - (p a).2) ⟨rfl, trivial⟩
      (Prod.ext (by simp [hp1]) (by simp))
    exact congrArg Prod.snd this
  · change b = (p a).2 at hab
    have : (a, b) = p a := Prod.ext (hp1 a).symm hab
    rw [this]
    exact hp a

/-- The graph of a solution of `e` solves the tiling equation `A ⊕ tile e = G × L`. -/
theorem isTiling_tile_of_holds {e : FunEq G L} {γ : G → L} (h : e.Holds γ) :
    IsTiling (e.tile) (graph γ) := by
  rw [Reductions.isTiling_iff]
  refine ⟨fun ⟨y, z⟩ => ?_, ?_⟩
  · obtain ⟨j, hj, -⟩ := h y z
    exact ⟨(y + e.shift j, γ (y + e.shift j)), rfl, (-e.shift j, z - γ (y + e.shift j)),
      ⟨j, rfl, hj⟩, Prod.ext (by simp) (by simp)⟩
  · rintro ⟨x, b⟩ hb ⟨f, u⟩ ⟨j, hf, hu⟩ ⟨x', b'⟩ hb' ⟨f', u'⟩ ⟨j', hf', hu'⟩ he
    change b = γ x at hb
    change b' = γ x' at hb'
    simp only at hf hu hf' hu'
    subst hb hb' hf hf'
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    obtain ⟨j₀, -, huq⟩ := h (x + -e.shift j) (γ x + u)
    have h1 : j = j₀ := huq j (by beta_reduce; rwa [neg_add_cancel_right, add_sub_cancel_left])
    have h2 : j' = j₀ := huq j' (by
      beta_reduce; rwa [he1, he2, neg_add_cancel_right, add_sub_cancel_left])
    have hx : x = x' := by
      rw [h1, ← h2] at he1
      exact add_right_cancel he1
    subst hx
    rfl

/-- If `e` has some solution `γ₀`, then every graph solving `A ⊕ tile e = G × L` is the graph of a
solution of `e`. (A solution of `e` forces the sets of terms with equal shifts to be disjoint.) -/
theorem holds_of_isTiling_tile {e : FunEq G L} {γ₀ γ : G → L} (h₀ : e.Holds γ₀)
    (h : IsTiling (e.tile) (graph γ)) : e.Holds γ := by
  obtain ⟨hex, huniq⟩ := Reductions.isTiling_iff.1 h
  intro x y
  obtain ⟨⟨a, b⟩, hb, ⟨f, u⟩, ⟨j, hf, hu⟩, he⟩ := hex (x, y)
  change b = γ a at hb
  simp only at hf hu
  subst hb hf
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at he
  obtain ⟨he1, he2⟩ := he
  have ha : a = x + e.shift j := by rw [← he1, neg_add_cancel_right]
  subst ha
  have hu' : u = y - γ (x + e.shift j) := by rw [← he2, add_sub_cancel_left]
  subst hu'
  refine ⟨j, hu, fun j' hj' => ?_⟩
  beta_reduce at hj'
  have hs : e.shift j' = e.shift j := by
    have := huniq (x + e.shift j', γ (x + e.shift j')) rfl
      (-e.shift j', y - γ (x + e.shift j')) ⟨j', rfl, hj'⟩
      (x + e.shift j, γ (x + e.shift j)) rfl
      (-e.shift j, y - γ (x + e.shift j)) ⟨j, rfl, hu⟩
      (Prod.ext (by simp) (by simp))
    exact add_left_cancel (congrArg Prod.fst this)
  rw [hs] at hj'
  obtain ⟨j₀, -, huq⟩ := h₀ x (γ₀ (x + e.shift j) + (y - γ (x + e.shift j)))
  have h1 : j = j₀ := huq j (by beta_reduce; rw [add_sub_cancel_left]; exact hu)
  have h2 : j' = j₀ := huq j' (by beta_reduce; rw [hs, add_sub_cancel_left]; exact hj')
  rw [h1, h2]

end FunEq

/-- **Converting an aperiodic weakly expressible property into an aperiodic system of tiling
equations** (Theorem 4.1 with the reduction of Theorem 3.4 to Theorem 4.16). If `P` is a weakly
expressible aperiodic property of functions `G → H` with `H` finite, then for some finite abelian
group `K` there are `M ≥ 1` finite non-empty sets `F i ⊆ G × K` that form an aperiodic system of
tiling equations. -/
theorem exists_aperiodicTilingSystem_of_weaklyExpressible {G H : Type} [AddCommGroup G]
    [AddCommGroup H] [Finite H] {P : (G → H) → Prop} (hP : WeaklyExpressible P)
    (hap : IsAperiodicProperty P) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Finite K) (M : ℕ) (F : Fin M → Set (G × K)),
      0 < M ∧ (∀ i, (F i).Finite) ∧ (∀ i, (F i).Nonempty) ∧ IsAperiodicTilingSystem F := by
  classical
  obtain ⟨K, _, _, Q, ⟨S, hS⟩, hPQ⟩ := hP
  obtain ⟨⟨α₀, hα₀⟩, hnp⟩ := hap
  obtain ⟨β₀, hQ₀⟩ := (hPQ α₀).1 hα₀
  have hγ₀ : ∀ e ∈ S, e.Holds (fun x => (α₀ x, β₀ x)) := (hS _).1 hQ₀
  let F : Fin (S.length + 1) → Set (G × (H × K)) :=
    Fin.cases ({0} ×ˢ Set.univ) (fun i => (S.get i).tile)
  have hF0 : F 0 = {0} ×ˢ Set.univ := rfl
  have hFs : ∀ i, F i.succ = (S.get i).tile := fun _ => rfl
  refine ⟨H × K, inferInstance, inferInstance, S.length + 1, F, Nat.succ_pos _, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hF0]
      exact (Set.finite_singleton _).prod Set.finite_univ
    · rw [hFs]
      refine (Set.finite_iUnion fun j => (Set.finite_singleton (-(S.get i).shift j)).prod
        (Set.finite_univ (α := H × K))).subset ?_
      rintro ⟨g, z⟩ ⟨j, hg, -⟩
      exact Set.mem_iUnion.2 ⟨j, hg, trivial⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hF0]
      exact ⟨(0, 0), rfl, trivial⟩
    · rw [hFs]
      obtain ⟨j, hj, -⟩ := hγ₀ _ (List.get_mem S i) 0 0
      exact ⟨(-(S.get i).shift j, _), j, rfl, hj⟩
  · refine ⟨⟨FunEq.graph (fun x => (α₀ x, β₀ x)), fun i => ?_⟩, fun A hA hper => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · rw [hF0]
        exact FunEq.isTiling_vertical_graph _
      · rw [hFs]
        exact FunEq.isTiling_tile_of_holds (hγ₀ _ (List.get_mem S i))
    · obtain ⟨γ, rfl⟩ := FunEq.exists_eq_graph_of_isTiling_vertical (hF0 ▸ hA 0)
      have hQγ : Q γ := by
        refine (hS γ).2 fun e he => ?_
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
        exact FunEq.holds_of_isTiling_tile (hγ₀ _ he) (hFs i ▸ hA i.succ)
      refine hnp (fun x => (γ x).1) ((hPQ _).2 ⟨fun x => (γ x).2, hQγ⟩) ?_
      obtain ⟨Λ, hΛ, s, hs⟩ := hper
      refine ⟨Λ.comap (AddMonoidHom.inl G (H × K)), inferInstance, fun x h hh => ?_⟩
      have hx : (x, γ x) ∈ FunEq.graph γ := rfl
      rw [hs] at hx
      obtain ⟨a, ha, l, hl, hal⟩ := hx
      have hmem : (x + h, γ x) ∈ FunEq.graph γ := by
        rw [hs]
        refine ⟨a, ha, l + (h, 0), Λ.add_mem hl hh, ?_⟩
        change a + (l + (h, 0)) = (x + h, γ x)
        change a + l = (x, γ x) at hal
        rw [← add_assoc, hal, Prod.mk_add_mk, add_zero]
      change γ x = γ (x + h) at hmem
      change (γ (x + h)).1 = (γ x).1
      rw [hmem]

end MathlibExt.Combinatorics.PeriodicTiling
