/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.SetTheory.Cardinal.Finite
public import Domains.Biology.ComputationalBiology.CanonicalArcDiagramReturnsDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Return locations in canonical arc diagrams

This module proves `returnLocationAsymptotics`: if the number `Tₖ,σ(n)` of `k`-noncrossing,
`σ`-canonical diagrams satisfies `Tₖ,σ(n) ~ c * n^(-μ) * α^(-n)`, then the probability of a
return at position `i` in a uniformly sampled diagram of length `i + j` has the stated
asymptotics, and so does the ratio of adjacent return probabilities.

The proof first shows that a return at `i` cuts a diagram into a diagram of length `i` ending
in an arc and an arbitrary diagram of length `j`. This gives the exact count
`(Tₖ,σ(i) - Tₖ,σ(i - 1)) * Tₖ,σ(j)`. The asymptotics then follow because
`Tₖ,σ(n) / Tₖ,σ(n + 1)` tends to `α < 1`, so consecutive differences of the counts are
asymptotic to the differences of the model.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§4, Proposition 2 and the proof's equation (7.7).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures (IsStructure)
open MetaMathlibExt (PartialChordDiagram)
open Filter
open scoped Asymptotics

variable {n : ℕ}

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures
  (IsArcAt HasMinArcLength HasMinStackLength)
open scoped Topology

section Helpers

variable {n m : ℕ}

private theorem partner_partner (D : PartialChordDiagram n) (x : Fin n) :
    D.val (D.val x) = x := by
  rw [← Equiv.Perm.mul_apply, D.property, Equiv.Perm.one_apply]

private theorem return_last_iff (D : PartialChordDiagram (n + 1)) :
    HasReturn D (n + 1) ↔ D.val (Fin.last n) < Fin.last n := by
  constructor
  · rintro ⟨⟨x, hx, hpx⟩, _⟩
    have hx' : x = Fin.last n := Fin.ext (by simpa using Nat.add_right_cancel hx)
    simpa only [hx'] using hpx
  · intro h
    exact ⟨⟨Fin.last n, rfl, h⟩, fun x _ => (D.val x).isLt⟩

private theorem return_last_iff_not_fixed (D : PartialChordDiagram (n + 1)) :
    HasReturn D (n + 1) ↔ D.val (Fin.last n) ≠ Fin.last n := by
  rw [return_last_iff]
  constructor
  · exact ne_of_lt
  · intro h
    have := (D.val (Fin.last n)).isLt
    have hval : (D.val (Fin.last n)).val ≠ n := fun heq => h (Fin.ext heq)
    change (D.val (Fin.last n)).val < n
    omega

private def leftPart (D : PartialChordDiagram (n + m))
    (h : ∀ x : Fin (n + m), x.val < n → (D.val x).val < n) :
    PartialChordDiagram n := by
  let f : Fin n → Fin n := fun x => ⟨(D.val (x.castAdd m)).val, h _ x.isLt⟩
  have hf : Function.Involutive f := by
    intro x
    have hcast : (f x).castAdd m = D.val (x.castAdd m) := Fin.ext rfl
    apply Fin.ext
    change (D.val ((f x).castAdd m)).val = x.val
    rw [hcast, partner_partner]
    rfl
  exact ⟨Function.Involutive.toPerm f hf, Equiv.ext hf⟩

private theorem leftPart_apply (D : PartialChordDiagram (n + m))
    (h : ∀ x : Fin (n + m), x.val < n → (D.val x).val < n) (x : Fin n) :
    ((leftPart D h).val x).castAdd m = D.val (x.castAdd m) := by
  exact Fin.ext rfl

private def rightPart (D : PartialChordDiagram (n + m))
    (h : ∀ x : Fin (n + m), x.val < n → (D.val x).val < n) :
    PartialChordDiagram m := by
  have hright (x : Fin m) : n ≤ (D.val (x.natAdd n)).val := by
    by_contra hx
    have hx' := h (D.val (x.natAdd n)) (by omega)
    rw [partner_partner] at hx'
    simp only [Fin.val_natAdd] at hx'
    omega
  let f : Fin m → Fin m := fun x =>
    ⟨(D.val (x.natAdd n)).val - n, by
      have := (D.val (x.natAdd n)).isLt
      have := hright x
      omega⟩
  have hf : Function.Involutive f := by
    intro x
    have hcast : (f x).natAdd n = D.val (x.natAdd n) := by
      apply Fin.ext
      change n + ((D.val (x.natAdd n)).val - n) = (D.val (x.natAdd n)).val
      have := hright x
      omega
    apply Fin.ext
    change (D.val ((f x).natAdd n)).val - n = x.val
    rw [hcast, partner_partner]
    simp
  exact ⟨Function.Involutive.toPerm f hf, Equiv.ext hf⟩

private theorem rightPart_apply (D : PartialChordDiagram (n + m))
    (h : ∀ x : Fin (n + m), x.val < n → (D.val x).val < n) (x : Fin m) :
    ((rightPart D h).val x).natAdd n = D.val (x.natAdd n) := by
  apply Fin.ext
  change n + ((D.val (x.natAdd n)).val - n) = (D.val (x.natAdd n)).val
  have hright : n ≤ (D.val (x.natAdd n)).val := by
    by_contra hx
    have hx' := h (D.val (x.natAdd n)) (by omega)
    rw [partner_partner] at hx'
    simp only [Fin.val_natAdd] at hx'
    omega
  omega

private def joinParts (D : PartialChordDiagram n) (E : PartialChordDiagram m) :
    PartialChordDiagram (n + m) := by
  let f : Fin (n + m) → Fin (n + m) :=
    Fin.addCases (fun x => (D.val x).castAdd m) (fun x => (E.val x).natAdd n)
  have hf : Function.Involutive f := by
    intro x
    refine Fin.addCases (fun y => ?_) (fun y => ?_) x
    · simp only [f, Fin.addCases_left, partner_partner]
    · simp only [f, Fin.addCases_right, partner_partner]
  exact ⟨Function.Involutive.toPerm f hf, Equiv.ext hf⟩

private theorem joinParts_left (D : PartialChordDiagram n) (E : PartialChordDiagram m)
    (x : Fin n) : (joinParts D E).val (x.castAdd m) = (D.val x).castAdd m := by
  change Fin.addCases (fun y => (D.val y).castAdd m)
    (fun y => (E.val y).natAdd n) (x.castAdd m) = (D.val x).castAdd m
  exact Fin.addCases_left x

private theorem joinParts_right (D : PartialChordDiagram n) (E : PartialChordDiagram m)
    (x : Fin m) : (joinParts D E).val (x.natAdd n) = (E.val x).natAdd n := by
  change Fin.addCases (fun y => (D.val y).castAdd m)
    (fun y => (E.val y).natAdd n) (x.natAdd n) = (E.val x).natAdd n
  exact Fin.addCases_right x

private theorem joinParts_cut (D : PartialChordDiagram n) (E : PartialChordDiagram m) :
    ∀ x : Fin (n + m), x.val < n → ((joinParts D E).val x).val < n := by
  intro x
  refine Fin.addCases (fun y _ => ?_) (fun y hy => ?_) x
  · simpa only [joinParts_left, Fin.val_castAdd] using (D.val y).isLt
  · simp only [Fin.val_natAdd] at hy
    omega

private theorem joinParts_reconstruct (D : PartialChordDiagram (n + m))
    (h : ∀ x : Fin (n + m), x.val < n → (D.val x).val < n) :
    joinParts (leftPart D h) (rightPart D h) = D := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  refine Fin.addCases (fun y => ?_) (fun y => ?_) x
  · rw [joinParts_left, leftPart_apply]
  · rw [joinParts_right, rightPart_apply]

private theorem leftPart_joinParts (D : PartialChordDiagram n) (E : PartialChordDiagram m) :
    leftPart (joinParts D E) (joinParts_cut D E) = D := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  have h := leftPart_apply (joinParts D E) (joinParts_cut D E) x
  rw [joinParts_left] at h
  exact Fin.ext (congrArg (fun z : Fin (n + m) => z.val) h)

private theorem rightPart_joinParts (D : PartialChordDiagram n) (E : PartialChordDiagram m) :
    rightPart (joinParts D E) (joinParts_cut D E) = E := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  have h := rightPart_apply (joinParts D E) (joinParts_cut D E) x
  rw [joinParts_right] at h
  apply Fin.ext
  have hv := congrArg (fun z : Fin (n + m) => z.val) h
  simp only [Fin.val_natAdd] at hv
  omega

private def cutEquiv :
    {D : PartialChordDiagram (n + m) //
      ∀ x : Fin (n + m), x.val < n → (D.val x).val < n} ≃
      PartialChordDiagram n × PartialChordDiagram m where
  toFun D := (leftPart D.val D.property, rightPart D.val D.property)
  invFun DE := ⟨joinParts DE.1 DE.2, joinParts_cut DE.1 DE.2⟩
  left_inv D := Subtype.ext (joinParts_reconstruct D.val D.property)
  right_inv DE := Prod.ext (leftPart_joinParts DE.1 DE.2) (rightPart_joinParts DE.1 DE.2)

private theorem card_cut :
    Nat.card {D : PartialChordDiagram (n + m) //
      ∀ x : Fin (n + m), x.val < n → (D.val x).val < n} =
      Nat.card (PartialChordDiagram n) * Nat.card (PartialChordDiagram m) := by
  rw [Nat.card_congr cutEquiv, Nat.card_prod]

private theorem return_at_cut (D : PartialChordDiagram (n + 1 + m))
    (h : ∀ x : Fin (n + 1 + m), x.val < n + 1 → (D.val x).val < n + 1) :
    HasReturn D (n + 1) ↔ HasReturn (leftPart D h) (n + 1) := by
  rw [return_last_iff]
  have hlast := leftPart_apply D h (Fin.last n)
  constructor
  · rintro ⟨⟨x, hx, hpx⟩, _⟩
    have hx' : x = (Fin.last n).castAdd m := by
      apply Fin.ext
      have := Nat.add_right_cancel hx
      simpa using this
    rw [hx'] at hpx
    have hv := congrArg (fun z : Fin (n + 1 + m) => z.val) hlast
    change ((leftPart D h).val (Fin.last n)).val < n
    change (D.val ((Fin.last n).castAdd m)).val < n at hpx
    simpa only [Fin.val_castAdd] using hv.symm ▸ hpx
  · intro hleft
    refine ⟨⟨(Fin.last n).castAdd m, rfl, ?_⟩, h⟩
    rw [← hlast]
    exact hleft

private theorem return_joinParts (D : PartialChordDiagram (n + 1))
    (E : PartialChordDiagram m) :
    HasReturn (joinParts D E) (n + 1) ↔ HasReturn D (n + 1) := by
  rw [return_at_cut _ (joinParts_cut D E), leftPart_joinParts]

private def returnCutEquiv :
    {D : PartialChordDiagram (n + 1 + m) // HasReturn D (n + 1)} ≃
      {D : PartialChordDiagram (n + 1) // HasReturn D (n + 1)} ×
        PartialChordDiagram m where
  toFun D := (⟨leftPart D.val D.property.2,
    (return_at_cut D.val D.property.2).mp D.property⟩, rightPart D.val D.property.2)
  invFun DE := ⟨joinParts DE.1.val DE.2, (return_joinParts DE.1.val DE.2).mpr DE.1.property⟩
  left_inv D := Subtype.ext (joinParts_reconstruct D.val D.property.2)
  right_inv DE := Prod.ext (Subtype.ext (leftPart_joinParts DE.1.val DE.2))
    (rightPart_joinParts DE.1.val DE.2)

private theorem card_return_cut :
    Nat.card {D : PartialChordDiagram (n + 1 + m) // HasReturn D (n + 1)} =
      Nat.card {D : PartialChordDiagram (n + 1) // HasReturn D (n + 1)} *
        Nat.card (PartialChordDiagram m) := by
  rw [Nat.card_congr returnCutEquiv, Nat.card_prod]

private theorem crossing_leftPart (D : PartialChordDiagram (n + m))
    (h : ∀ x : Fin (n + m), x.val < n → (D.val x).val < n) {k : ℕ}
    (hc : HasCrossing (leftPart D h) k) : HasCrossing D k := by
  obtain ⟨l, r, hl, hr, hlr, hp⟩ := hc
  refine ⟨fun t => (l t).castAdd m, fun t => (r t).castAdd m,
    fun _ _ hab => hl hab, fun _ _ hab => hr hab, hlr, ?_⟩
  intro t
  rw [← leftPart_apply D h, hp]

private theorem crossing_rightPart (D : PartialChordDiagram (n + m))
    (h : ∀ x : Fin (n + m), x.val < n → (D.val x).val < n) {k : ℕ}
    (hc : HasCrossing (rightPart D h) k) : HasCrossing D k := by
  obtain ⟨l, r, hl, hr, hlr, hp⟩ := hc
  refine ⟨fun t => (l t).natAdd n, fun t => (r t).natAdd n, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have := hl hab
    change n + (l a).val < n + (l b).val
    omega
  · intro a b hab
    have := hr hab
    change n + (r a).val < n + (r b).val
    omega
  · intro a b
    have := hlr a b
    change n + (l a).val < n + (r b).val
    omega
  · intro t
    rw [← rightPart_apply D h, hp]

private theorem minimumArc_leftPart (D : PartialChordDiagram (n + m))
    (h : ∀ x : Fin (n + m), x.val < n → (D.val x).val < n) {lam : ℕ}
    (hD : Domains.Biology.ComputationalBiology.TopologicalRNAStructures.HasMinArcLength lam D) :
    Domains.Biology.ComputationalBiology.TopologicalRNAStructures.HasMinArcLength lam
      (leftPart D h) := by
  intro x hx
  have hbig : x.castAdd m < D.val (x.castAdd m) := by
    rw [← leftPart_apply D h]
    exact hx
  have hlen := hD (x.castAdd m) hbig
  rw [← leftPart_apply D h] at hlen
  exact hlen

private theorem minimumArc_rightPart (D : PartialChordDiagram (n + m))
    (h : ∀ x : Fin (n + m), x.val < n → (D.val x).val < n) {lam : ℕ}
    (hD : Domains.Biology.ComputationalBiology.TopologicalRNAStructures.HasMinArcLength lam D) :
    Domains.Biology.ComputationalBiology.TopologicalRNAStructures.HasMinArcLength lam
      (rightPart D h) := by
  intro x hx
  have hbig : x.natAdd n < D.val (x.natAdd n) := by
    rw [← rightPart_apply D h]
    change n + x.val < n + ((rightPart D h).val x).val
    have : x.val < ((rightPart D h).val x).val := hx
    omega
  have hlen := hD (x.natAdd n) hbig
  rw [← rightPart_apply D h] at hlen
  change lam ≤ (n + ((rightPart D h).val x).val) - (n + x.val) at hlen
  change lam ≤ ((rightPart D h).val x).val - x.val
  omega

private theorem arc_leftPart_iff (D : PartialChordDiagram (n + m))
    (h : ∀ x : Fin (n + m), x.val < n → (D.val x).val < n) {i j : ℕ} (hi : i < n) :
    IsArcAt D i j ↔ IsArcAt (leftPart D h) i j := by
  constructor
  · rintro ⟨hi', hj', hij, hp⟩
    have hj : j < n := by
      have hc := h ⟨i, hi'⟩ hi
      rwa [hp] at hc
    refine ⟨hi, hj, hij, ?_⟩
    apply Fin.ext
    have he := leftPart_apply D h ⟨i, hi⟩
    have he' : D.val ((⟨i, hi⟩ : Fin n).castAdd m) = ⟨j, hj'⟩ := hp
    rw [he'] at he
    exact congrArg (fun x : Fin (n + m) => x.val) he
  · rintro ⟨hi', hj', hij, hp⟩
    refine ⟨by omega, by omega, hij, ?_⟩
    have he := leftPart_apply D h ⟨i, hi'⟩
    rw [hp] at he
    exact he.symm

private theorem arc_rightPart_iff (D : PartialChordDiagram (n + m))
    (h : ∀ x : Fin (n + m), x.val < n → (D.val x).val < n) {i j : ℕ} (hi : n ≤ i) :
    IsArcAt D i j ↔ IsArcAt (rightPart D h) (i - n) (j - n) := by
  constructor
  · rintro ⟨hi', hj', hij, hp⟩
    have him : i - n < m := by omega
    have hjm : j - n < m := by omega
    refine ⟨him, hjm, by omega, ?_⟩
    apply Fin.ext
    have he := rightPart_apply D h ⟨i - n, him⟩
    have he' : D.val ((⟨i - n, him⟩ : Fin m).natAdd n) = ⟨j, hj'⟩ := by
      have hidx : ((⟨i - n, him⟩ : Fin m).natAdd n) = (⟨i, hi'⟩ : Fin (n + m)) := by
        apply Fin.ext
        change n + (i - n) = i
        omega
      rwa [hidx]
    rw [he'] at he
    have hv := congrArg (fun x : Fin (n + m) => x.val) he
    change n + ((rightPart D h).val ⟨i - n, him⟩).val = j at hv
    change ((rightPart D h).val ⟨i - n, him⟩).val = j - n
    omega
  · rintro ⟨hi', hj', hij, hp⟩
    have hj : n ≤ j := by omega
    have hin : i < n + m := by omega
    have hjn : j < n + m := by omega
    refine ⟨hin, hjn, by omega, ?_⟩
    have he := rightPart_apply D h ⟨i - n, hi'⟩
    rw [hp] at he
    have hii : ((⟨i - n, hi'⟩ : Fin m).natAdd n) = (⟨i, hin⟩ : Fin (n + m)) := by
      apply Fin.ext
      change n + (i - n) = i
      omega
    have hjj : ((⟨j - n, hj'⟩ : Fin m).natAdd n) = (⟨j, hjn⟩ : Fin (n + m)) := by
      apply Fin.ext
      change n + (j - n) = j
      omega
    rw [hii, hjj] at he
    exact he.symm

private theorem minimumStack_leftPart (D : PartialChordDiagram (n + m))
    (h : ∀ x : Fin (n + m), x.val < n → (D.val x).val < n) {σ : ℕ}
    (hD : HasMinStackLength σ D) : HasMinStackLength σ (leftPart D h) := by
  intro x hx houter t ht
  have hbig : x.castAdd m < D.val (x.castAdd m) := by
    rw [← leftPart_apply D h]
    exact hx
  have hbigouter : ¬ (1 ≤ (x.castAdd m).val ∧
      IsArcAt D ((x.castAdd m).val - 1) ((D.val (x.castAdd m)).val + 1)) := by
    rintro ⟨hx1, hp⟩
    apply houter
    refine ⟨hx1, ?_⟩
    rw [← leftPart_apply D h] at hp
    exact (arc_leftPart_iff D h (by have := x.isLt; omega)).mp hp
  have hs := hD (x.castAdd m) hbig hbigouter t ht
  rw [← leftPart_apply D h] at hs
  have hleft : x.val + t < n := by
    obtain ⟨_, _, hlt, _⟩ := hs
    have := ((leftPart D h).val x).isLt
    change x.val + t < ((leftPart D h).val x).val - t at hlt
    omega
  exact (arc_leftPart_iff D h hleft).mp hs

private theorem minimumStack_rightPart (D : PartialChordDiagram (n + m))
    (h : ∀ x : Fin (n + m), x.val < n → (D.val x).val < n) {σ : ℕ}
    (hD : HasMinStackLength σ D) : HasMinStackLength σ (rightPart D h) := by
  intro x hx houter t ht
  have hbig : x.natAdd n < D.val (x.natAdd n) := by
    rw [← rightPart_apply D h]
    change n + x.val < n + ((rightPart D h).val x).val
    have : x.val < ((rightPart D h).val x).val := hx
    omega
  have hbigouter : ¬ (1 ≤ (x.natAdd n).val ∧
      IsArcAt D ((x.natAdd n).val - 1) ((D.val (x.natAdd n)).val + 1)) := by
    rintro ⟨hx1, hp⟩
    rw [← rightPart_apply D h] at hp
    by_cases hx0 : x.val = 0
    · obtain ⟨hi, hj, _, he⟩ := hp
      have hsmall : (x.natAdd n).val - 1 < n := by
        change 1 ≤ n + x.val at hx1
        change n + x.val - 1 < n
        omega
      have hc := h ⟨(x.natAdd n).val - 1, hi⟩ hsmall
      rw [he] at hc
      change n + ((rightPart D h).val x).val + 1 < n at hc
      omega
    · apply houter
      refine ⟨by omega, ?_⟩
      have hs := (arc_rightPart_iff D h (by
        change n ≤ n + x.val - 1
        omega)).mp hp
      have hi : (x.natAdd n).val - 1 - n = x.val - 1 := by
        change n + x.val - 1 - n = x.val - 1
        omega
      have hj : (((rightPart D h).val x).natAdd n).val + 1 - n =
          ((rightPart D h).val x).val + 1 := by
        change n + ((rightPart D h).val x).val + 1 - n =
          ((rightPart D h).val x).val + 1
        omega
      rwa [hi, hj] at hs
  have hs := hD (x.natAdd n) hbig hbigouter t ht
  rw [← rightPart_apply D h] at hs
  have hs' := (arc_rightPart_iff D h (by
    change n ≤ n + x.val + t
    omega)).mp hs
  have hi : (x.natAdd n).val + t - n = x.val + t := by
    change n + x.val + t - n = x.val + t
    omega
  have hj : (((rightPart D h).val x).natAdd n).val - t - n =
      ((rightPart D h).val x).val - t := by
    change n + ((rightPart D h).val x).val - t - n =
      ((rightPart D h).val x).val - t
    omega
  rwa [hi, hj] at hs'

private theorem canonical_leftPart (D : PartialChordDiagram (n + m))
    (h : ∀ x : Fin (n + m), x.val < n → (D.val x).val < n) {k σ : ℕ}
    (hD : IsCanonical D k σ) : IsCanonical (leftPart D h) k σ :=
  ⟨fun hc => hD.1 (crossing_leftPart D h hc),
    minimumArc_leftPart D h hD.2.1, minimumStack_leftPart D h hD.2.2⟩

private theorem canonical_rightPart (D : PartialChordDiagram (n + m))
    (h : ∀ x : Fin (n + m), x.val < n → (D.val x).val < n) {k σ : ℕ}
    (hD : IsCanonical D k σ) : IsCanonical (rightPart D h) k σ :=
  ⟨fun hc => hD.1 (crossing_rightPart D h hc),
    minimumArc_rightPart D h hD.2.1, minimumStack_rightPart D h hD.2.2⟩

private theorem noncrossing_joinParts (D : PartialChordDiagram n) (E : PartialChordDiagram m)
    {k : ℕ} (hk : 0 < k) (hD : ¬ HasCrossing D k) (hE : ¬ HasCrossing E k) :
    ¬ HasCrossing (joinParts D E) k := by
  rintro ⟨l, r, hl, hr, hlr, hp⟩
  let z : Fin k := ⟨0, hk⟩
  by_cases hz : (l z).val < n
  · have hrz : (r z).val < n := by
      rw [← hp z]
      exact joinParts_cut D E (l z) hz
    have hln (t : Fin k) : (l t).val < n := by
      have := hlr t z
      omega
    have hrn (t : Fin k) : (r t).val < n := by
      rw [← hp t]
      exact joinParts_cut D E (l t) (hln t)
    let l' : Fin k → Fin n := fun t => ⟨(l t).val, hln t⟩
    let r' : Fin k → Fin n := fun t => ⟨(r t).val, hrn t⟩
    apply hD
    refine ⟨l', r', fun _ _ hab => hl hab, fun _ _ hab => hr hab, hlr, ?_⟩
    intro t
    have hli : (l' t).castAdd m = l t := Fin.ext rfl
    have he := joinParts_left D E (l' t)
    rw [hli, hp t] at he
    exact Fin.ext (congrArg (fun x : Fin (n + m) => x.val) he.symm)
  · have hln (t : Fin k) : n ≤ (l t).val := by
      have hzt : z ≤ t := Nat.zero_le t.val
      have := hl.monotone hzt
      omega
    have hrn (t : Fin k) : n ≤ (r t).val := by
      have := hlr z t
      omega
    let l' : Fin k → Fin m := fun t => ⟨(l t).val - n, by have := (l t).isLt; omega⟩
    let r' : Fin k → Fin m := fun t => ⟨(r t).val - n, by have := (r t).isLt; omega⟩
    apply hE
    refine ⟨l', r', ?_, ?_, ?_, ?_⟩
    · intro a b hab
      have := hl hab
      have := hln a
      have := hln b
      change (l a).val - n < (l b).val - n
      omega
    · intro a b hab
      have := hr hab
      have := hrn a
      have := hrn b
      change (r a).val - n < (r b).val - n
      omega
    · intro a b
      have := hlr a b
      have := hln a
      have := hrn b
      change (l a).val - n < (r b).val - n
      omega
    · intro t
      have hli : (l' t).natAdd n = l t := by
        apply Fin.ext
        change n + ((l t).val - n) = (l t).val
        have := hln t
        omega
      have he := joinParts_right D E (l' t)
      rw [hli, hp t] at he
      apply Fin.ext
      have hv := congrArg (fun x : Fin (n + m) => x.val) he
      change (r t).val = n + (E.val (l' t)).val at hv
      change (E.val (l' t)).val = (r t).val - n
      omega

private theorem structure_joinParts (D : PartialChordDiagram n) (E : PartialChordDiagram m)
    {lam σ : ℕ} (hD : IsStructure lam σ D) (hE : IsStructure lam σ E) :
    IsStructure lam σ (joinParts D E) := by
  constructor
  · intro x
    refine Fin.addCases (fun y hy => ?_) (fun y hy => ?_) x
    · rw [joinParts_left] at hy ⊢
      exact hD.1 y hy
    · rw [joinParts_right] at hy ⊢
      have hyE : y < E.val y := by
        change n + y.val < n + (E.val y).val at hy
        change y.val < (E.val y).val
        omega
      have hlen := hE.1 y hyE
      change lam ≤ (n + (E.val y).val) - (n + y.val)
      omega
  · intro x
    refine Fin.addCases (fun y hy houter t ht => ?_) (fun y hy houter t ht => ?_) x
    · rw [joinParts_left] at hy houter ⊢
      have houterD : ¬ (1 ≤ y.val ∧ IsArcAt D (y.val - 1) ((D.val y).val + 1)) := by
        rintro ⟨hy1, hp⟩
        apply houter
        refine ⟨hy1, ?_⟩
        apply (arc_leftPart_iff (joinParts D E) (joinParts_cut D E)
          (by change y.val - 1 < n; have := y.isLt; omega)).mpr
        rwa [leftPart_joinParts]
      have hs := hD.2 y hy houterD t ht
      have hi : y.val + t < n := by
        obtain ⟨hi, _, _, _⟩ := hs
        exact hi
      apply (arc_leftPart_iff (joinParts D E) (joinParts_cut D E) hi).mpr
      rwa [leftPart_joinParts]
    · rw [joinParts_right] at hy houter ⊢
      have hyE : y < E.val y := by
        change n + y.val < n + (E.val y).val at hy
        change y.val < (E.val y).val
        omega
      have houterE : ¬ (1 ≤ y.val ∧ IsArcAt E (y.val - 1) ((E.val y).val + 1)) := by
        rintro ⟨hy1, hp⟩
        apply houter
        refine ⟨by change 1 ≤ n + y.val; omega, ?_⟩
        apply (arc_rightPart_iff (joinParts D E) (joinParts_cut D E)
          (by change n ≤ n + y.val - 1; omega)).mpr
        rw [rightPart_joinParts]
        have hi : (y.natAdd n).val - 1 - n = y.val - 1 := by
          change n + y.val - 1 - n = y.val - 1
          omega
        have hj : ((E.val y).natAdd n).val + 1 - n = (E.val y).val + 1 := by
          change n + (E.val y).val + 1 - n = (E.val y).val + 1
          omega
        rwa [hi, hj]
      have hs := hE.2 y hyE houterE t ht
      apply (arc_rightPart_iff (joinParts D E) (joinParts_cut D E)
        (by change n ≤ n + y.val + t; omega)).mpr
      rw [rightPart_joinParts]
      have hi : (y.natAdd n).val + t - n = y.val + t := by
        change n + y.val + t - n = y.val + t
        omega
      have hj : ((E.val y).natAdd n).val - t - n = (E.val y).val - t := by
        change n + (E.val y).val - t - n = (E.val y).val - t
        omega
      rwa [hi, hj]

private theorem canonical_joinParts (D : PartialChordDiagram n) (E : PartialChordDiagram m)
    {k σ : ℕ} (hk : 0 < k) (hD : IsCanonical D k σ) (hE : IsCanonical E k σ) :
    IsCanonical (joinParts D E) k σ :=
  ⟨noncrossing_joinParts D E hk hD.1 hE.1, structure_joinParts D E hD.2 hE.2⟩

private def canonicalReturnCutEquiv (k σ : ℕ) (hk : 0 < k) :
    {D : PartialChordDiagram (n + 1 + m) // IsCanonical D k σ ∧ HasReturn D (n + 1)} ≃
      {D : PartialChordDiagram (n + 1) // IsCanonical D k σ ∧ HasReturn D (n + 1)} ×
        {E : PartialChordDiagram m // IsCanonical E k σ} where
  toFun D :=
    (⟨leftPart D.val D.property.2.2,
      canonical_leftPart D.val D.property.2.2 D.property.1,
      (return_at_cut D.val D.property.2.2).mp D.property.2⟩,
    ⟨rightPart D.val D.property.2.2,
      canonical_rightPart D.val D.property.2.2 D.property.1⟩)
  invFun DE := ⟨joinParts DE.1.val DE.2.val,
    canonical_joinParts DE.1.val DE.2.val hk DE.1.property.1 DE.2.property,
    (return_joinParts DE.1.val DE.2.val).mpr DE.1.property.2⟩
  left_inv D := Subtype.ext (joinParts_reconstruct D.val D.property.2.2)
  right_inv DE := Prod.ext (Subtype.ext (leftPart_joinParts DE.1.val DE.2.val))
    (Subtype.ext (rightPart_joinParts DE.1.val DE.2.val))

private theorem returnCount_factorization (k σ : ℕ) (hk : 0 < k) :
    returnCount k σ (n + 1 + m) (n + 1) =
      returnCount k σ (n + 1) (n + 1) * diagramCount k σ m := by
  unfold returnCount diagramCount
  rw [Nat.card_congr (canonicalReturnCutEquiv k σ hk), Nat.card_prod]

private def emptyDiagram (a : ℕ) : PartialChordDiagram a := ⟨1, by simp⟩

private theorem emptyDiagram_canonical (a k σ : ℕ) (hk : 0 < k) :
    IsCanonical (emptyDiagram a) k σ := by
  constructor
  · rintro ⟨l, r, _, _, hlr, hp⟩
    let z : Fin k := ⟨0, hk⟩
    have he : l z = r z := hp z
    have hlt := hlr z z
    rw [he] at hlt
    exact lt_irrefl _ hlt
  · constructor <;> simp [HasMinArcLength, HasMinStackLength, emptyDiagram]

private theorem fixed_last_cut (D : PartialChordDiagram (n + 1))
    (hfixed : D.val (Fin.last n) = Fin.last n) :
    ∀ x : Fin (n + 1), x.val < n → (D.val x).val < n := by
  intro x hx
  by_contra hdx
  have hlast : D.val x = Fin.last n := by
    apply Fin.ext
    have := (D.val x).isLt
    change (D.val x).val = n
    omega
  have hpx := partner_partner D x
  rw [hlast, hfixed] at hpx
  have hv := congrArg (fun x : Fin (n + 1) => x.val) hpx
  change n = x.val at hv
  omega

private def fixedLastEquiv (k σ : ℕ) (hk : 0 < k) :
    {D : {D : PartialChordDiagram (n + 1) // IsCanonical D k σ} //
      D.val.val (Fin.last n) = Fin.last n} ≃
      {D : PartialChordDiagram n // IsCanonical D k σ} where
  toFun D := ⟨leftPart D.val.val (fixed_last_cut D.val.val D.property),
    canonical_leftPart D.val.val (fixed_last_cut D.val.val D.property) D.val.property⟩
  invFun D := ⟨⟨joinParts D.val (emptyDiagram 1),
    canonical_joinParts D.val (emptyDiagram 1) hk D.property
      (emptyDiagram_canonical 1 k σ hk)⟩, by
    have hi : (Fin.last n : Fin (n + 1)) = (0 : Fin 1).natAdd n := Fin.ext rfl
    rw [hi, joinParts_right]
    rfl⟩
  left_inv D := by
    apply Subtype.ext
    apply Subtype.ext
    change joinParts (leftPart D.val.val (fixed_last_cut D.val.val D.property))
      (emptyDiagram 1) = D.val.val
    calc
      _ = joinParts (leftPart D.val.val (fixed_last_cut D.val.val D.property))
          (rightPart D.val.val (fixed_last_cut D.val.val D.property)) := by
        congr 1
        exact Subsingleton.elim _ _
      _ = _ := joinParts_reconstruct D.val.val (fixed_last_cut D.val.val D.property)
  right_inv D := Subtype.ext (leftPart_joinParts D.val (emptyDiagram 1))

private def notFixedLastEquiv (k σ : ℕ) :
    {D : {D : PartialChordDiagram (n + 1) // IsCanonical D k σ} //
      ¬ D.val.val (Fin.last n) = Fin.last n} ≃
      {D : PartialChordDiagram (n + 1) // IsCanonical D k σ ∧ HasReturn D (n + 1)} where
  toFun D := ⟨D.val.val, D.val.property, (return_last_iff_not_fixed D.val.val).mpr D.property⟩
  invFun D := ⟨⟨D.val, D.property.1⟩, (return_last_iff_not_fixed D.val).mp D.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem diagramCount_succ (k σ : ℕ) (hk : 0 < k) :
    diagramCount k σ (n + 1) = diagramCount k σ n + returnCount k σ (n + 1) (n + 1) := by
  classical
  have hc := Nat.card_congr (Equiv.sumCompl
    (fun D : {D : PartialChordDiagram (n + 1) // IsCanonical D k σ} =>
      D.val.val (Fin.last n) = Fin.last n))
  rw [Nat.card_sum, Nat.card_congr (fixedLastEquiv k σ hk),
    Nat.card_congr (notFixedLastEquiv k σ)] at hc
  exact hc.symm

private theorem returnCount_last (k σ : ℕ) (hk : 0 < k) :
    returnCount k σ (n + 1) (n + 1) = diagramCount k σ (n + 1) - diagramCount k σ n := by
  have hc := diagramCount_succ (n := n) k σ hk
  omega

private theorem returnCount_add_eq_sub_mul (k σ i j : ℕ) (hk : 0 < k) (hi : 0 < i) :
    returnCount k σ (i + j) i =
      (diagramCount k σ i - diagramCount k σ (i - 1)) * diagramCount k σ j := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  rw [returnCount_factorization k σ hk, returnCount_last k σ hk]
  simp

private theorem probability_eq_counts (k σ i j : ℕ) (hk : 0 < k) (hi : 0 < i) :
    returnProbability k σ (i + j) i =
      ((diagramCount k σ i : ℝ) - (diagramCount k σ (i - 1) : ℝ)) *
        (diagramCount k σ j : ℝ) / (diagramCount k σ (i + j) : ℝ) := by
  have hs := diagramCount_succ (n := i - 1) k σ hk
  have he : i - 1 + 1 = i := by omega
  rw [he] at hs
  have hle : diagramCount k σ (i - 1) ≤ diagramCount k σ i := by omega
  unfold returnProbability
  rw [returnCount_add_eq_sub_mul k σ i j hk hi, Nat.cast_mul, Nat.cast_sub hle]

/-- The asymptotic model `c * n^(-μ) * α^(-n)` for the diagram counts. -/
private noncomputable def model (c μ α : ℝ) (m : ℕ) : ℝ := c * (m : ℝ) ^ (-μ) * α ^ (-(m : ℝ))

variable {c μ α : ℝ}

private theorem model_eq (hα : 0 < α) (m : ℕ) :
    model c μ α m = c * (m : ℝ) ^ (-μ) / α ^ m := by
  unfold model
  rw [Real.rpow_neg hα.le, Real.rpow_natCast]
  ring

private theorem model_pos (hc : 0 < c) (hα : 0 < α) {m : ℕ} (hm : 0 < m) :
    0 < model c μ α m := by
  rw [model_eq hα]
  exact div_pos (mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _)) (pow_pos hα _)

private theorem model_ratio (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun m : ℕ => model c μ α m / model c μ α (m + 1)) atTop (𝓝 α) := by
  have hlim : Tendsto (fun m : ℕ => ((m : ℝ) / (m + 1)) ^ (-μ) * α) atTop (𝓝 α) := by
    have h := ((tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const
      (Or.inl one_ne_zero) (p := -μ)).mul_const α
    simpa only [Real.one_rpow, one_mul] using h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : (m : ℝ) ^ (-μ) ≠ 0 := (Real.rpow_pos_of_pos hm0 _).ne'
  have h2 : ((m : ℝ) + 1) ^ (-μ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [model_eq hα, model_eq hα, Real.div_rpow hm0.le (by positivity)]
  push_cast
  field_simp
  ring

variable {T : ℕ → ℝ}

private theorem eventually_pos (hc : 0 < c) (hα : 0 < α) (hT : T ~[atTop] model c μ α) :
    ∀ᶠ m in atTop, 0 < T m := by
  have hne : ∀ᶠ m in atTop, model c μ α m ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (model_pos hc hα hm).ne'
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hT
  filter_upwards [h.eventually (lt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with m hm h1
  have hp := model_pos (μ := μ) hc hα h1
  have hm' : 0 < T m / model c μ α m := hm
  exact (div_pos_iff_of_pos_right hp).mp hm'

private theorem ratio_tendsto (hc : 0 < c) (hα : 0 < α) (hT : T ~[atTop] model c μ α) :
    Tendsto (fun m => T m / T (m + 1)) atTop (𝓝 α) := by
  have h1 : (fun m => T (m + 1)) ~[atTop] fun m => model c μ α (m + 1) :=
    hT.comp_tendsto (tendsto_add_atTop_nat 1)
  exact (hT.div h1).symm.tendsto_nhds (model_ratio hc hα)

private theorem diff_equiv_aux (hc : 0 < c) (hα : 0 < α) (hα1 : α < 1)
    (hT : T ~[atTop] model c μ α) :
    (fun m => T (m + 1) - T m) ~[atTop] fun m => model c μ α (m + 1) * (1 - α) := by
  have h1 : (fun m => T (m + 1)) ~[atTop] fun m => model c μ α (m + 1) :=
    hT.comp_tendsto (tendsto_add_atTop_nat 1)
  have h2 : (fun m => 1 - T m / T (m + 1)) ~[atTop] Function.const ℕ (1 - α) :=
    (Asymptotics.isEquivalent_const_iff_tendsto (sub_ne_zero.mpr hα1.ne')).mpr
      (tendsto_const_nhds.sub (ratio_tendsto hc hα hT))
  refine (h1.mul h2).congr_left ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_pos hc hα hT)] with m hm
  have hm' : T (m + 1) ≠ 0 := hm.ne'
  simp only [Pi.mul_apply]
  field_simp

private theorem diff_equiv (hc : 0 < c) (hα : 0 < α) (hα1 : α < 1)
    (hT : T ~[atTop] model c μ α) :
    (fun m => T (m + 1) - T m) ~[atTop] fun m => model c μ α (m + 1) - model c μ α m :=
  (diff_equiv_aux hc hα hα1 hT).trans
    (diff_equiv_aux hc hα hα1 (Asymptotics.IsEquivalent.refl)).symm

private theorem diff_ratio (hc : 0 < c) (hα : 0 < α) (hα1 : α < 1)
    (hT : T ~[atTop] model c μ α) :
    Tendsto (fun m => (T (m + 2) - T (m + 1)) / (T (m + 1) - T m)) atTop (𝓝 α⁻¹) := by
  have h0 := diff_equiv_aux hc hα hα1 hT
  have h1 : (fun m => T (m + 1 + 1) - T (m + 1)) ~[atTop]
      fun m => model c μ α (m + 1 + 1) * (1 - α) :=
    h0.comp_tendsto (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun m => (model c μ α (m + 1) / model c μ α (m + 1 + 1))⁻¹) atTop
      (𝓝 α⁻¹) :=
    ((model_ratio hc hα).comp (tendsto_add_atTop_nat 1)).inv₀ hα.ne'
  have hlim' : Tendsto (fun m => model c μ α (m + 1 + 1) * (1 - α) /
      (model c μ α (m + 1) * (1 - α))) atTop (𝓝 α⁻¹) := by
    refine hlim.congr' (Eventually.of_forall fun m => ?_)
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
    simp only [mul_div_mul_right _ _ h1α, inv_div]
  exact (h1.div h0).symm.tendsto_nhds hlim'

private theorem part_one_algebra (hc : 0 < c) (hα : 0 < α) (a j : ℕ) (hj : 0 < j) :
    (model c μ α (a + 1) - model c μ α a) * model c μ α j / model c μ α (a + 1 + j) =
      c * (1 - ((a + 1 : ℕ) : ℝ) / ((a + 1 + j : ℕ) : ℝ)) ^ (-μ) *
        (((a + 1 : ℕ) : ℝ) ^ (-μ) - (a : ℝ) ^ (-μ) * α) := by
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hn0 : (0 : ℝ) < (a : ℝ) + 1 + j := by positivity
  have hsub : 1 - ((a + 1 : ℕ) : ℝ) / ((a + 1 + j : ℕ) : ℝ) = (j : ℝ) / ((a : ℝ) + 1 + j) := by
    push_cast
    field_simp
    ring
  have h1 : ((a : ℝ) + 1 + j) ^ (-μ) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
  have h2 : (j : ℝ) ^ (-μ) ≠ 0 := (Real.rpow_pos_of_pos hj0 _).ne'
  rw [hsub, Real.div_rpow hj0.le hn0.le, model_eq hα, model_eq hα, model_eq hα, model_eq hα]
  push_cast
  field_simp
  ring

end Helpers

/-- Return-location asymptotics for a uniform sample. For `2 ≤ k` and `1 ≤ σ`, assume
`0 < c`, `0 < α < 1`, and `Tₖ,σ(n) ~ c * n^(-μ) * α^(-n)`, where `μ = exponent k`.

Let `Pₙ(i)` be the probability of a return at one-based position `i` and let `j = n - i`.
As `i` and `j` tend to infinity componentwise, `Pₙ(i)` is asymptotic to
`c * (1 - i/n)^(-μ) * (i^(-μ) - α * (i - 1)^(-μ))`, and the ratio
`Pₙ(i + 1) / Pₙ(i)` is asymptotic to `(j / (j - 1))^μ`.

Source: E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784,
§4, Proposition 2 and the proof's equation (7.7). The source's display omits the prefactor
`c`: the present statement normalizes the same return count by `Tₖ,σ(n)` to give the
uniform probability, rather than by the sum of counts over return positions. This does not
state the largest-component distribution or stack-length rescaling. -/
public theorem returnLocationAsymptotics (k σ : ℕ) (c α : ℝ) :
    2 ≤ k → 1 ≤ σ → 0 < c → 0 < α → α < 1 →
    ((fun n : ℕ => (diagramCount k σ n : ℝ)) ~[atTop]
      fun n => c * (n : ℝ) ^ (-exponent k) * α ^ (-(n : ℝ))) →
    ((fun ij : ℕ × ℕ => returnProbability k σ (ij.1 + ij.2) ij.1) ~[atTop]
      fun ij => c * (1 - (ij.1 : ℝ) / ((ij.1 + ij.2 : ℕ) : ℝ)) ^ (-exponent k) *
        ((ij.1 : ℝ) ^ (-exponent k) - ((ij.1 - 1 : ℕ) : ℝ) ^ (-exponent k) * α)) ∧
    ((fun ij : ℕ × ℕ => returnProbability k σ (ij.1 + ij.2) (ij.1 + 1) /
        returnProbability k σ (ij.1 + ij.2) ij.1) ~[atTop]
      fun ij => ((ij.2 : ℝ) / ((ij.2 - 1 : ℕ) : ℝ)) ^ exponent k)
    := by
  intro hk hσ hc hα hα1 hT
  have hk0 : 0 < k := by omega
  set T : ℕ → ℝ := fun m => (diagramCount k σ m : ℝ) with hTdef
  have hT' : T ~[atTop] model c (exponent k) α := hT
  have hfst : Tendsto (fun ij : ℕ × ℕ => ij.1) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hsnd : Tendsto (fun ij : ℕ × ℕ => ij.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hsum : Tendsto (fun ij : ℕ × ℕ => ij.1 + ij.2) atTop atTop :=
    tendsto_atTop_mono (fun ij => Nat.le_add_right _ _) hfst
  have hfst' : Tendsto (fun ij : ℕ × ℕ => ij.1 - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hfst
  have hsnd' : Tendsto (fun ij : ℕ × ℕ => ij.2 - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp hsnd
  have hge : ∀ᶠ ij : ℕ × ℕ in atTop, 1 ≤ ij.1 ∧ 2 ≤ ij.2 :=
    eventually_atTop.mpr ⟨(1, 2), fun ij hij => ⟨hij.1, hij.2⟩⟩
  have hpos := hsum.eventually (eventually_pos hc hα hT')
  constructor
  · have E1 : (fun ij : ℕ × ℕ => T (ij.1 - 1 + 1) - T (ij.1 - 1)) ~[atTop]
        fun ij => model c (exponent k) α (ij.1 - 1 + 1) - model c (exponent k) α (ij.1 - 1) :=
      (diff_equiv hc hα hα1 hT').comp_tendsto hfst'
    have E2 : (fun ij : ℕ × ℕ => T ij.2) ~[atTop] fun ij => model c (exponent k) α ij.2 :=
      hT'.comp_tendsto hsnd
    have E3 : (fun ij : ℕ × ℕ => T (ij.1 + ij.2)) ~[atTop]
        fun ij => model c (exponent k) α (ij.1 + ij.2) :=
      hT'.comp_tendsto hsum
    refine ((E1.mul E2).div E3).congr_left ?_ |>.congr_right ?_
    · filter_upwards [hge] with ij hij
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hij.1
      simp only [Pi.div_apply, Pi.mul_apply, hTdef]
      rw [probability_eq_counts k σ ij.1 ij.2 hk0 (by omega), ha, Nat.add_sub_cancel]
    · filter_upwards [hge] with ij hij
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hij.1
      simp only [Pi.div_apply, Pi.mul_apply]
      rw [ha, Nat.add_sub_cancel, part_one_algebra hc hα a ij.2 (by omega)]
  · have F1 : Tendsto (fun ij : ℕ × ℕ =>
        (T (ij.1 - 1 + 2) - T (ij.1 - 1 + 1)) / (T (ij.1 - 1 + 1) - T (ij.1 - 1)))
        atTop (𝓝 α⁻¹) :=
      (diff_ratio hc hα hα1 hT').comp hfst'
    have F2 : Tendsto (fun ij : ℕ × ℕ => T (ij.2 - 1) / T (ij.2 - 1 + 1)) atTop (𝓝 α) :=
      (ratio_tendsto hc hα hT').comp hsnd'
    have hQ : Tendsto (fun ij : ℕ × ℕ => returnProbability k σ (ij.1 + ij.2) (ij.1 + 1) /
        returnProbability k σ (ij.1 + ij.2) ij.1) atTop (𝓝 1) := by
      rw [← inv_mul_cancel₀ hα.ne']
      refine (F1.mul F2).congr' ?_
      filter_upwards [hge, hpos] with ij hij hn
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hij.1
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ij.2 by omega)
      have hP1 := probability_eq_counts k σ (ij.1 + 1) b hk0 (by omega)
      have hP0 := probability_eq_counts k σ ij.1 ij.2 hk0 (by omega)
      rw [show ij.1 + 1 + b = ij.1 + ij.2 by omega] at hP1
      have hn' : T (ij.1 + ij.2) ≠ 0 := hn.ne'
      simp only [hTdef] at hn' ⊢
      rw [hP1, hP0, Nat.add_sub_cancel, ha, Nat.add_sub_cancel, hb, Nat.add_sub_cancel]
      rw [ha, hb] at hn'
      rw [div_div_div_cancel_right₀ hn', mul_div_mul_comm]
    have hR : Tendsto (fun ij : ℕ × ℕ => ((ij.2 : ℝ) / ((ij.2 - 1 : ℕ) : ℝ)) ^ exponent k)
        atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ => ((m : ℝ) / (m + 1))⁻¹) atTop (𝓝 1) := by
        simpa only [inv_one] using (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
      have h1 : Tendsto (fun j : ℕ => (j : ℝ) / ((j - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        refine (h0.comp (tendsto_sub_atTop_nat 1)).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with j hj
        simp only [Function.comp_apply, inv_div]
        congr 1
        push_cast [Nat.cast_sub hj]
        ring
      have h2 : Tendsto (fun ij : ℕ × ℕ => (ij.2 : ℝ) / ((ij.2 - 1 : ℕ) : ℝ)) atTop (𝓝 1) :=
        h1.comp hsnd
      simpa only [Real.one_rpow] using h2.rpow_const (Or.inl one_ne_zero) (p := exponent k)
    exact ((Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mpr hQ).trans
      ((Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mpr hR).symm

end WantedExt.Biology.ComputationalBiology.CanonicalArcDiagramReturnsWanted
