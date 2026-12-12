/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PerfectInfoTreeEmbedding
public import MathlibExt.GameTheory.ExtensiveFormGame.Kuhn

/-! # Perfect recall of the singleton-information embedding

The general n-player construction and proofs here are derived from the
pinned Lean definitions and lemmas. The chapter headings give background.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PerfectInfoChanceGame

open Function ExtensiveFormGame

universe u
variable {ι : Type u}

private theorem inr_prefix_injective {n : ℕ} (j : ι)
    (child : Fin (n + 1) → PerfectInfoChanceGame ι) (a : Fin (n + 1)) (i : ι) :
    Function.Injective (fun h : (child a).OwnedInfo i =>
      (Sum.inr ⟨a, h⟩ : (node j child).OwnedInfo i)) := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2

private theorem sigma_prefix_injective {n : ℕ}
    (child : Fin n → PerfectInfoChanceGame ι) (a : Fin n) (i : ι) :
    Function.Injective (fun h : (child a).OwnedInfo i =>
      (⟨a, h⟩ : Σ b, (child b).OwnedInfo i)) := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj h).2

/-- Each information cell in the embedding contains a single decision
occurrence: different branches and the root have different labels.

Derived here using injectivity inside a child and the recorded branch at the parent.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
theorem isPerfectInformation_toOwnedExtensive (t : PerfectInfoChanceGame ι) :
    t.toOwnedExtensive.IsPerfectInformation := by
  induction t with
  | leaf _ => rintro o o' ⟨x, hx, _⟩; cases hx
  | chance law child ih =>
    let f (a : Fin _) (i : ι) (h : (child a).OwnedInfo i) :
        (chance law child).OwnedInfo i := ⟨a, h⟩
    let G (a : Fin _) :=
      (child a).toOwnedExtensive.relabel (A' := (chance law child).OwnedAct) (f a)
    have hp (a : Fin _) : (G a).IsPerfectInformation := (ih a).relabel
      (sigma_prefix_injective child a)
    have htag (a : Fin _) (o : (G a).Occurrence) (x : Σ i, (chance law child).OwnedInfo i)
        (hx : ((G a).subtreeAt o).rootLabel = some x) : x.2.1 = a := by
      obtain ⟨y, _, hy⟩ := Option.map_eq_some_iff.mp
        ((rootLabel_subtreeAt_relabel (A' := (chance law child).OwnedAct)
          (f a) (child a).toOwnedExtensive o).symm.trans hx)
      exact congrArg (fun v => v.2.1) hy.symm
    rintro (_ | ⟨a, o⟩) (_ | ⟨b, o'⟩) ⟨x, hx, hy⟩
    · rfl
    · cases hx
    · cases hy
    · have hab := (htag a o x hx).symm.trans (htag b o' x hy)
      subst b
      rw [hp a o o' ⟨x, hx, hy⟩]
  | node j child ih =>
    let f (a : Fin _) (i : ι) (h : (child a).OwnedInfo i) : (node j child).OwnedInfo i := .inr ⟨a,h⟩
    let G (a : Fin _) := (child a).toOwnedExtensive.relabel (A' := (node j child).OwnedAct) (f a)
    have hp (a : Fin _) : (G a).IsPerfectInformation := (ih a).relabel
      (inr_prefix_injective j child a)
    let tag (x : Σ i, (node j child).OwnedInfo i) : Option (Fin _) :=
      Sum.elim (fun _ => none) (fun v => some v.1) x.2
    have htag (a : Fin _) (o : (G a).Occurrence) (x : Σ i, (node j child).OwnedInfo i)
        (hx : ((G a).subtreeAt o).rootLabel = some x) : tag x = some a := by
      obtain ⟨y, _, hy⟩ := Option.map_eq_some_iff.mp
        ((rootLabel_subtreeAt_relabel (A' := (node j child).OwnedAct)
          (f a) (child a).toOwnedExtensive o).symm.trans hx)
      exact congrArg tag hy.symm
    have hroot (x : Σ i, (node j child).OwnedInfo i)
        (hx : ((node j child).toOwnedExtensive.subtreeAt none).rootLabel = some x) :
        tag x = none := congrArg tag (Option.some.inj hx).symm
    rintro (_ | ⟨a, o⟩) (_ | ⟨b, o'⟩) ⟨x, hx, hy⟩
    · rfl
    · have hc := (hroot x hx).symm.trans (htag b o' x hy)
      cases hc
    · have hc := (hroot x hy).symm.trans (htag a o x hx)
      cases hc
    · have hab := Option.some.inj ((htag a o x hx).symm.trans (htag b o' x hy))
      subst b
      rw [hp a o o' ⟨x, hx, hy⟩]

private def relabeledOcc {I J : ι → Type} {A : ∀ i, J i → Type} (f : ∀ i, I i → J i) :
    (g : ExtensiveFormGame ι I (fun i h => A i (f i h))) → g.Occurrence → (g.relabel f).Occurrence
  | .terminal _, q => q
  | .chance _ _, none => none
  | .chance _ child, some ⟨a, q⟩ => some ⟨a, relabeledOcc f (child a) q⟩
  | .decision _ _ _, none => none
  | .decision _ _ child, some ⟨a, q⟩ => some ⟨a, relabeledOcc f (child a) q⟩

private theorem unrelabel_relabeledOcc {I J : ι → Type} {A : ∀ i, J i → Type}
    (f : ∀ i, I i → J i) :
    ∀ (g : ExtensiveFormGame ι I (fun i h => A i (f i h))) (q : g.Occurrence),
      unrelabelOcc (A' := A) f g (relabeledOcc (A := A) f g q) = q
  | .terminal _, _ => rfl
  | .chance _ _, none => rfl
  | .chance law child, some ⟨a, q⟩ =>
    congrArg (fun r => (some ⟨a, r⟩ : (ExtensiveFormGame.chance law child).Occurrence))
      (unrelabel_relabeledOcc f (child a) q)
  | .decision _ _ _, none => rfl
  | .decision j h child, some ⟨a, q⟩ =>
    congrArg (fun r : (child a).Occurrence =>
      (some ⟨a, r⟩ : Option (Σ b : A j (f j h), (child b).Occurrence)))
      (unrelabel_relabeledOcc (A := A) f (child a) q)

/-- Every information label in the embedding belongs to exactly one
actual decision occurrence, even if the node has zero probability of play.

Derived here by following its recorded branch and retaining singleton uniqueness.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
theorem existsUnique_ownedOccurrence (t : PerfectInfoChanceGame ι) (i : ι) (h : t.OwnedInfo i) :
    ∃! o : t.toOwnedExtensive.Occurrence,
      (t.toOwnedExtensive.subtreeAt o).rootLabel = some ⟨i, h⟩ := by
  have hex : ∃ o : t.toOwnedExtensive.Occurrence,
      (t.toOwnedExtensive.subtreeAt o).rootLabel = some ⟨i, h⟩ := by
    induction t with
    | leaf _ => exact nomatch h
    | chance law child ih =>
      obtain ⟨a, h⟩ := h
      obtain ⟨o, ho⟩ := ih a h
      let f (j : ι) (s : (child a).OwnedInfo j) : (chance law child).OwnedInfo j := ⟨a, s⟩
      let o' := relabeledOcc (A := (chance law child).OwnedAct) f (child a).toOwnedExtensive o
      refine ⟨some ⟨a, o'⟩, ?_⟩
      have hlabel := rootLabel_subtreeAt_relabel (A' := (chance law child).OwnedAct)
        f (child a).toOwnedExtensive o'
      have hx : unrelabelOcc (A' := (chance law child).OwnedAct)
          f (child a).toOwnedExtensive o' = o :=
        unrelabel_relabeledOcc (A := (chance law child).OwnedAct) f (child a).toOwnedExtensive o
      erw [hx, ho] at hlabel
      exact hlabel
    | node j child ih =>
      rcases h with ⟨he⟩ | ⟨a, h⟩
      · rcases he with ⟨he⟩
        subst i
        exact ⟨none, rfl⟩
      · obtain ⟨o, ho⟩ := ih a h
        let f (k : ι) (s : (child a).OwnedInfo k) : (node j child).OwnedInfo k := .inr ⟨a, s⟩
        let o' := relabeledOcc (A := (node j child).OwnedAct) f (child a).toOwnedExtensive o
        refine ⟨some ⟨a, o'⟩, ?_⟩
        have hlabel := rootLabel_subtreeAt_relabel (A' := (node j child).OwnedAct)
          f (child a).toOwnedExtensive o'
        have hx : unrelabelOcc (A' := (node j child).OwnedAct)
            f (child a).toOwnedExtensive o' = o :=
          unrelabel_relabeledOcc (A := (node j child).OwnedAct) f (child a).toOwnedExtensive o
        erw [hx, ho] at hlabel
        exact hlabel
  obtain ⟨o, ho⟩ := hex
  exact ⟨o, ho, fun q hq => t.isPerfectInformation_toOwnedExtensive q o ⟨⟨i, h⟩, hq, ho⟩⟩

/-- The embedding has perfect recall for every player because two histories
entering the same information cell are the very same occurrence.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
theorem perfectRecall_toOwnedExtensive [DecidableEq ι] (t : PerfectInfoChanceGame ι) (i : ι) :
    t.toOwnedExtensive.PerfectRecall i := by
  apply perfectRecall_iff_ownPast_eq.mpr
  intro h o o' hx hy
  rw [t.isPerfectInformation_toOwnedExtensive o o' ⟨⟨i,h⟩, hx, hy⟩]

/-- In the singleton-information embedding, Kuhn's realization equivalence
applies to every player in either direction, against every pure profile
of the other players, with equality of terminal-history distributions.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
theorem kuhn_toOwnedExtensive [Fintype ι] [DecidableEq ι] (t : PerfectInfoChanceGame ι) (i : ι) :
    (∀ μ : MixedStrategy t.OwnedAct i, ∃ β : BehaviorStrategy t.OwnedAct i,
      ∀ π : ∀ j, PureStrategy t.OwnedAct j,
        t.toOwnedExtensive.mixedDistribution (update (fun j => PMF.pure (π j)) i μ) =
          t.toOwnedExtensive.behaviorDistribution (update (pureBehavior π) i β)) ∧
    (∀ β : BehaviorStrategy t.OwnedAct i, ∃ μ : MixedStrategy t.OwnedAct i,
      ∀ π : ∀ j, PureStrategy t.OwnedAct j,
        t.toOwnedExtensive.mixedDistribution (update (fun j => PMF.pure (π j)) i μ) =
          t.toOwnedExtensive.behaviorDistribution (update (pureBehavior π) i β)) :=
  kuhn_realizationEquivalence _ _ (t.perfectRecall_toOwnedExtensive i)

end MathlibExt.GameTheory.PerfectInfoChanceGame
