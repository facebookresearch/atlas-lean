/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.SoundOptimalCompleteAbstractions
import Mathlib.Data.Set.NAry
import Mathlib.Order.Closure
import Mathlib.Order.GaloisConnection.Basic

/-!
# Tests for sound, optimal and complete abstractions

* The identity maps of a complete lattice form a Galois connection, through the unit and counit
  characterization.
* For identity Galois connections, the optimal abstraction of `c` is `c` itself, and `c` is a
  sound and a complete abstraction of itself.
* An analysis whose transformer is the semantic one, with identity Galois connection, is sound
  and complete for every program.
-/

@[expose] public section

namespace Cslib.AbstractInterpretation.Tests

variable (L : Type*) [CompleteLattice L]

/-- The five predicates for the identity Galois connections on `L`. -/
abbrev idPredicates :=
  soundOptimalCompleteAbstractions L L L L OrderHom.id OrderHom.id OrderHom.id OrderHom.id

-- The identity maps form a Galois connection, by the unit and counit inequalities.
example : GaloisConnection (OrderHom.id : L →o L) (OrderHom.id : L →o L) :=
  ((idPredicates L).2.1.2 ⟨fun _ => le_rfl, fun _ => le_rfl⟩)

-- For identity Galois connections, `c` is a sound, the optimal, and a complete abstraction of
-- itself.
example (c : L →o L) :
    (idPredicates L).1.sound c c ∧ (idPredicates L).1.optimal c c ∧
      (idPredicates L).1.complete c c := by
  have hgc : GaloisConnection (OrderHom.id : L →o L) (OrderHom.id : L →o L) :=
    GaloisConnection.id
  obtain ⟨hs, ho, hc⟩ := (idPredicates L).2.2.2.1 hgc hgc c c
  exact ⟨hs.2 fun _ => le_rfl, ho.2 rfl, hc.2 fun _ => le_rfl⟩

-- An analysis with the semantic transformer itself is sound and complete for every program.
example (c : L →o L) :
    (idPredicates L).1.programSound c c ∧ (idPredicates L).1.programComplete c c := by
  obtain ⟨hs, hc⟩ := (idPredicates L).2.2.2.2 GaloisConnection.id c c
  exact ⟨hs.2 le_rfl, hc.2 le_rfl⟩

-- The identity connection is an insertion, so the first implication applies.
example (c a : L →o L) (hs : (idPredicates L).val.sound c a)
    (hc : (idPredicates L).val.complete c a) : a = c := by
  have gc : GaloisConnection (OrderHom.id : L →o L) (OrderHom.id : L →o L) := GaloisConnection.id
  exact (sound_complete_optimal gc gc c).1 (gc.toGaloisInsertion fun _ => le_rfl) a hs hc

-- The concrete lattice has one point. The two abstract elements are ∅ and {()}.
-- The abstract identity agrees on the image but differs from the optimal map at the top.
example :
    let α : Unit →o Set Unit := OrderHom.const _ ∅
    let γ : Set Unit →o Unit := OrderHom.const _ ()
    let p := (soundOptimalCompleteAbstractions _ _ _ _ α γ α γ).val
    GaloisConnection α γ ∧ p.sound OrderHom.id OrderHom.id ∧
      p.complete OrderHom.id OrderHom.id ∧ ¬p.optimal OrderHom.id OrderHom.id := by
  intro α γ p
  refine ⟨fun _ _ => iff_of_true bot_le le_rfl, fun _ => le_rfl, fun _ => le_rfl, ?_⟩
  intro h
  have he : (OrderHom.id : Set Unit →o Set Unit) = α.comp (OrderHom.id.comp γ) := h
  have : (Set.univ : Set Unit) = ∅ := DFunLike.congr_fun he Set.univ
  exact Set.univ_nonempty.ne_empty this

-- The closed sets are the five possible concretizations: ∅, a sign class, or all integers.
-- See Møller and Schwartzbach, Static Program Analysis (15 October 2026), §12.2, pp. 180–181,
-- and Exercises 12.36 and 12.43, pp. 193 and 196. The witness below is derived here.
example :
    let cl : ClosureOperator (Set ℤ) := ClosureOperator.mk₂
      (fun S => {z | ∀ s : ℤ, (∀ x ∈ S, Int.sign x = s) → Int.sign z = s})
      (fun _ _ hz _ h => h _ hz) (fun _ _ h _ hz s hs => hz s fun _ hx => h hx s hs)
    letI := cl.gi.liftCompleteLattice
    let α : Set ℤ →o cl.Closeds := ⟨cl.toCloseds, cl.gi.gc.monotone_l⟩
    let γ : cl.Closeds →o Set ℤ := ⟨Subtype.val, cl.gi.gc.monotone_u⟩
    let add : Set ℤ × Set ℤ →o Set ℤ :=
      ⟨fun S => Set.image2 (· + ·) S.1 S.2, fun _ _ h => Set.image2_subset h.1 h.2⟩
    let p := (soundOptimalCompleteAbstractions _ _ _ _ (α.prodMap α) (γ.prodMap γ) α γ).val
    let best := α.comp (add.comp (γ.prodMap γ))
    Function.LeftInverse (α.prodMap α) (γ.prodMap γ) ∧ p.optimal add best ∧
      ¬p.complete add best ∧ ¬∃ a, p.sound add a ∧ p.complete add a := by
  intro cl α γ add p best
  let _ := cl.gi.liftCompleteLattice
  have gc : GaloisConnection α γ := cl.gi.gc
  have gc₂ : GaloisConnection (α.prodMap α) (γ.prodMap γ) :=
    fun x y => and_congr (gc x.1 y.1) (gc x.2 y.2)
  -- The singleton inputs can sum only to zero. After taking signs, 2 and -1 are possible.
  have hbad : ¬p.complete add best := by
    intro h
    have hsub : cl (Set.image2 (· + ·) (cl {1}) (cl {-1})) ⊆
        cl (Set.image2 (· + ·) {1} {-1}) := h ({1}, {-1})
    have htwo : (2 : ℤ) ∈ cl {1} := fun s hs => (show Int.sign 2 = Int.sign 1 by decide).trans
      (hs 1 rfl)
    have hone := hsub (cl.le_closure _ (show (1 : ℤ) ∈ Set.image2 (· + ·) (cl {1}) (cl {-1})
      from ⟨2, htwo, -1, cl.le_closure _ rfl, rfl⟩))
    have hz : Int.sign 1 = 0 := hone 0 (by simp)
    exact (by decide : Int.sign 1 ≠ 0) hz
  refine ⟨?_, rfl, hbad, fun h => hbad ((sound_complete_optimal gc₂ gc add).2.mp h).2⟩
  exact fun y => Prod.ext (cl.gi.l_u_eq y.1) (cl.gi.l_u_eq y.2)

end Cslib.AbstractInterpretation.Tests
