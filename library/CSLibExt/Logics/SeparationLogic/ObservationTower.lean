/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Choose
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Data.Quot
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Order.Defs.Unbundled

/-!
# Completion of ordered families of equivalences

The coherent families of finite-level equivalence classes form a complete OFE. The original
carrier embeds into it, realizes every finite observation, and maps onto it exactly when it
is chain complete. Non-expansive maps into complete OFEs extend uniquely to the tower.
-/

public section

/-- **Ordered families of equivalences.** For an arbitrary carrier `T`, a family of relations
indexed by natural numbers is an OFE exactly when each relation is an equivalence relation,
relatedness at index `n` implies relatedness at every `m ≤ n`, and equality is equivalent to
relatedness at all indices. The discrete OFE uses equality at every index.

Source: R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer,
*Iris from the ground up: a modular foundation for higher-order concurrent separation logic*,
Journal of Functional Programming 28, e20 (2018), §4.2, Figures 7–8,
https://doi.org/10.1017/S0956796818000151. -/
def orderedFamilyOfEquivalences (T : Type*) :
    { ofe : (ℕ → T → T → Prop) → Prop //
      (∀ dist, ofe dist ↔
        (∀ n, IsEquiv T (dist n)) ∧
        (∀ (n m : ℕ), m ≤ n → ∀ (x y : T), dist n x y → dist m x y) ∧
        (∀ x y : T, x = y ↔ ∀ n : ℕ, dist n x y)) ∧
      ofe (fun _ x y => x = y) } := by
  let P (R : ℕ → T → T → Prop) := (∀ n, IsEquiv T (R n)) ∧
    (∀ (n m : ℕ), m ≤ n → ∀ x y, R n x y → R m x y) ∧ (∀ x y, x = y ↔ ∀ n, R n x y)
  refine ⟨P, fun _ => Iff.rfl, fun _ => inferInstance, fun _ _ _ _ _ h => h, ?_⟩
  exact fun _ _ => ⟨fun eq _ => eq, fun h => h 0⟩

namespace Cslib.Logics.OFE

variable {T : Type*} {R : ℕ → T → T → Prop}

/-- **Finite-step observational quotient relation.** At level $n$, the equivalence identifies
precisely the points related for $n$ steps; its quotient forgets all finer distinctions.

Source: Jung et al., [*Iris from the ground up*, §4.2, Fig. 7, p. 26](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=26),
for OFE-EQUIV. The quotient presentation is used here. -/
@[expose] def levelSetoid (h : (orderedFamilyOfEquivalences T).val R) (n : ℕ) : Setoid T where
  r := R n
  iseqv := (equivalence_iff_isEquiv _).mpr
    ((((orderedFamilyOfEquivalences T).property.1 R).mp h).1 n)

/-- **Forget finer information in a quotient.** At a coarser index the class of a point
is determined by its finer class, because the fine equivalence implies the coarse one.

Source: Jung et al., [§4.2, Fig. 7, OFE-MONO](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=26),
for the inclusion of the two relations. -/
@[expose] def restrictClass (h : (orderedFamilyOfEquivalences T).val R) {m n : ℕ} (hmn : m ≤ n) :
    Quotient (levelSetoid h n) → Quotient (levelSetoid h m) :=
  Setoid.map_of_le (s := levelSetoid h n) (t := levelSetoid h m) fun {_ _} hxy =>
    (((orderedFamilyOfEquivalences T).property.1 R).mp h).2.1 n m hmn _ _ hxy

/-- **Coherent observations at all finite levels.** A point of this inverse limit chooses
one class per index, with each chosen class restricting to every chosen coarser class.

Sources:
- Jung et al., [*Iris from the ground up*, §4.2, Fig. 7](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=26), for the OFE definitions.
- Birkedal, Møgelberg, Schwinghammer and Støvring, [*First steps in synthetic guarded domain theory*, §5, Proposition 5.1 and its proof](https://arxiv.org/pdf/1208.3596#page=22), for the level quotients, restriction system and its inverse limit. -/
@[expose] def Tower (h : (orderedFamilyOfEquivalences T).val R) :=
  { q : (n : ℕ) → Quotient (levelSetoid h n) // ∀ m n (p : m ≤ n), restrictClass h p (q n) = q m }

/-- **Observations of a carrier point.** Send a point to its equivalence class at every level.
These classes are compatible because all restriction maps are induced by the identity.

Sources:
- Jung et al., [*Iris from the ground up*, §4.2, Fig. 7](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=26), for the OFE definitions.
- Birkedal, Møgelberg, Schwinghammer and Støvring, [*First steps in synthetic guarded domain theory*, §5, Proposition 5.1 and its proof](https://arxiv.org/pdf/1208.3596#page=22), for the map from a bisected ultrametric space to its limit of level quotients. -/
@[expose] def observe (h : (orderedFamilyOfEquivalences T).val R) (x : T) : Tower h :=
  ⟨fun _ => Quotient.mk _ x, fun _ _ _ => rfl⟩

/-- **Finite observations separate points and every finite observation is realized.**
The canonical map into coherent observations is injective. Given an entire coherent family
and any finite level, a single carrier point realizes it at that level and at all lower ones.
The realizing point may depend on the chosen level.

Sources:
- Jung et al., [*Iris from the ground up*, §4.2, Fig. 7](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=26), for the OFE definitions.
- Birkedal, Møgelberg, Schwinghammer and Støvring, [*First steps in synthetic guarded domain theory*, §5, Proposition 5.1 and its proof](https://arxiv.org/pdf/1208.3596#page=22), for the quotient maps and coherent limits; finite realization here is stated for every prefix. -/
theorem observe_injective_and_finite_realization (h : (orderedFamilyOfEquivalences T).val R) :
    Function.Injective (observe h) ∧
      ∀ (q : Tower h) (n : ℕ), ∃ x : T, ∀ m ≤ n, (observe h x).val m = q.val m := by
  constructor
  · intro x y eq
    apply ((((orderedFamilyOfEquivalences T).property.1 R).mp h).2.2 x y).mpr
    intro n; exact Quotient.exact (congrArg (fun q : Tower h => q.val n) eq)
  · intro q n
    obtain ⟨x, eq⟩ := Quotient.exists_rep (q.val n)
    refine ⟨x, fun m hmn => ?_⟩
    exact (congrArg (restrictClass h hmn) eq).trans (q.property m n hmn)

/-- **Completeness for a chain of step-indexed approximations.** A chain agrees with its
$n$th entry at index $n$ thereafter. Completeness asks for one point agreeing with that
entry at every index $n$. Neither inhabitation nor a level-zero total relation is required.

Source: Jung et al., [§4.2, Fig. 7, OFE-COMPL](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=26). -/
@[expose] def ChainComplete (D : ℕ → T → T → Prop) : Prop :=
  ∀ c : ℕ → T, (∀ n m, n ≤ m → D n (c m) (c n)) → ∃ x, ∀ n, D n (c n) x

/-- **Chain completeness is exactly surjectivity onto coherent quotient observations.**
An OFE has a limit for every chain if and only if every compatible choice of all its level
classes comes from a carrier point. In the complete case the point is unique by separation.

Sources:
- Jung et al., [*Iris from the ground up*, §4.2, Fig. 7](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=26), for the OFE definitions.
- Birkedal, Møgelberg, Schwinghammer and Støvring, [*First steps in synthetic guarded domain theory*, §5, Proposition 5.1 and its proof](https://arxiv.org/pdf/1208.3596#page=22), for the quotient-limit presentation of Cauchy completion. Here the criterion is stated for natural-indexed OFEs and their chains. -/
theorem complete_iff_observe_surjective (h : (orderedFamilyOfEquivalences T).val R) :
    ChainComplete R ↔ Function.Surjective (observe h) := by
  constructor
  · intro complete q
    choose c rep using fun n => Quotient.exists_rep (q.val n)
    have chain (n m) (le : n ≤ m) : R n (c m) (c n) := by
      apply @Quotient.exact _ (levelSetoid h n)
      exact (congrArg (restrictClass h le) (rep m)).trans ((q.property n m le).trans (rep n).symm)
    obtain ⟨x, hx⟩ := complete c chain
    refine ⟨x, Subtype.ext (funext fun n => ?_)⟩
    exact ((@Quotient.sound _ (levelSetoid h n) _ _ (hx n)).symm.trans (rep n))
  · intro onto c chain
    let q : Tower h := ⟨fun n => Quotient.mk _ (c n), fun n m le =>
      @Quotient.sound _ (levelSetoid h n) _ _ (chain n m le)⟩
    obtain ⟨x, eq⟩ := onto q
    exact ⟨x, fun n => Quotient.exact (congrArg (fun p : Tower h => p.val n) eq.symm)⟩

/-- **The coherent tower is always a complete OFE.** At index $n$ two towers agree if their
$n$th observations coincide. Every chain of towers has a limit in this relation,
whether or not the original carrier is complete.

Sources:
- Jung et al., [*Iris from the ground up*, §4.2, Fig. 7](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=26), for the OFE definitions.
- Birkedal, Møgelberg, Schwinghammer and Støvring, [*First steps in synthetic guarded domain theory*, §5, Proposition 5.1 and its proof](https://arxiv.org/pdf/1208.3596#page=22), for the complete space of coherent level quotients; here completeness is stated directly for the indexed equivalences. -/
theorem tower_complete (h : (orderedFamilyOfEquivalences T).val R) :
    let D := fun n (p q : Tower h) => p.val n = q.val n
    (orderedFamilyOfEquivalences (Tower h)).val D ∧ ChainComplete D := by
  intro D
  have mono {n m} (le : m ≤ n) {p q : Tower h} (eq : p.val n = q.val n) : p.val m = q.val m :=
    (p.property m n le).symm.trans ((congrArg (restrictClass h le) eq).trans (q.property m n le))
  constructor
  · apply ((orderedFamilyOfEquivalences _).property.1 D).mpr
    refine ⟨fun n => ?_, fun _ _ le _ _ eq => mono le eq, fun p q => ?_⟩
    · exact IsEquiv.of_equivalence (Setoid.ker (fun p : Tower h => p.val n)).iseqv
    · exact ⟨fun eq n => congrArg (fun a : Tower h => a.val n) eq,
        fun eq => Subtype.ext (funext eq)⟩
  · intro c chain
    refine ⟨⟨fun n => (c n).val n, fun m n le => ?_⟩, fun _ => rfl⟩
    exact ((c n).property m n le).trans (chain m n le)

/-- **A non-expansive map into a complete OFE extends uniquely from finite observations.**
A map preserving
all indexed relations from an OFE to a complete OFE extends along the observation map to
the whole coherent tower. The extension preserves equality of observations at each level
and is the only such map agreeing on carrier points. This includes the empty carrier.

Sources:
- Jung et al., [*Iris from the ground up*, §4.2, Fig. 7](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf#page=26), for the OFE definitions.
- Birkedal, Møgelberg, Schwinghammer and Støvring, [*First steps in synthetic guarded domain theory*, §5, Proposition 5.1 and its proof](https://arxiv.org/pdf/1208.3596#page=22), for the completion adjunction for non-expansive maps of bisected ultrametric spaces. Here non-expansiveness is expressed by the natural-indexed relations. -/
theorem existsUnique_extension {U : Type*} {S : ℕ → U → U → Prop}
    (h : (orderedFamilyOfEquivalences T).val R) (hs : (orderedFamilyOfEquivalences U).val S)
    (complete : ChainComplete S) (f : T → U) (pres : ∀ n x y, R n x y → S n (f x) (f y)) :
    ∃! F : Tower h → U, (∀ x, F (observe h x) = f x) ∧
      ∀ n (p q : Tower h), p.val n = q.val n → S n (F p) (F q) := by
  let map (n) : Quotient (levelSetoid h n) → Quotient (levelSetoid hs n) :=
    Quotient.map f (pres n)
  have comm {m n} (le : m ≤ n) (a : Quotient (levelSetoid h n)) :
      restrictClass hs le (map n a) = map m (restrictClass h le a) := by
    induction a using Quotient.inductionOn with | _ x => rfl
  let lift (p : Tower h) : Tower hs := ⟨fun n => map n (p.val n), fun m n le =>
    (comm le _).trans (congrArg (map m) (p.property m n le))⟩
  have onto := (complete_iff_observe_surjective hs).mp complete
  choose F spec using fun p : Tower h => onto (lift p)
  have coords (p : Tower h) (n : ℕ) : (observe hs (F p)).val n = map n (p.val n) :=
    congrArg (fun q : Tower hs => q.val n) (spec p)
  refine ⟨F, ⟨fun x => (observe_injective_and_finite_realization hs).1 (spec (observe h x)), ?_⟩,
    ?_⟩
  · intro n p q eq
    exact @Quotient.exact _ (levelSetoid hs n) _ _
      ((coords p n).trans ((congrArg (map n) eq).trans (coords q n).symm))
  · rintro G ⟨agrees, nonexp⟩
    funext p
    apply (observe_injective_and_finite_realization hs).1
    apply Subtype.ext; funext n
    obtain ⟨x, hx⟩ := (observe_injective_and_finite_realization h).2 p n
    have matchAt := hx n (Nat.le_refl n)
    have rel := nonexp n p (observe h x) matchAt.symm
    rw [agrees] at rel
    exact (@Quotient.sound _ (levelSetoid hs n) _ _ rel).trans
      ((congrArg (map n) matchAt).trans (coords p n).symm)

end Cslib.Logics.OFE
