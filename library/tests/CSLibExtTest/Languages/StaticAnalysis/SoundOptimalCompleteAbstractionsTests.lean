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

-- Parity abstraction of `Set ℕ` onto `Set (Fin 2)`: a sound and complete non-identity
-- abstraction whose least fixed points are strictly between `⊥` and `⊤`.
example :
    let parity : ℕ → Fin 2 := fun n => ⟨n % 2, Nat.mod_lt n (by decide)⟩
    let α : Set ℕ →o Set (Fin 2) := ⟨Set.image parity, fun _ _ h => Set.image_mono h⟩
    let c : Set ℕ →o Set ℕ :=
      ⟨fun S => insert 0 (S.image (· + 2)),
        fun _ _ h => Set.insert_subset_insert (Set.image_mono h)⟩
    let a : Set (Fin 2) →o Set (Fin 2) :=
      ⟨fun T => insert 0 T, fun _ _ h => Set.insert_subset_insert h⟩
    α (OrderHom.lfp c) = OrderHom.lfp a ∧
      OrderHom.lfp a = ({0} : Set (Fin 2)) ∧
      OrderHom.lfp c ≠ Set.univ := by
  intro parity α c a
  let γ : Set (Fin 2) →o Set ℕ := ⟨Set.preimage parity, fun _ _ h => Set.preimage_mono h⟩
  have gc : GaloisConnection α γ := fun S T => Set.image_subset_iff
  have heq : ∀ S : Set ℕ, α (c S) = a (α S) := by
    intro S
    ext r
    simp only [c, a, α]
    constructor
    · rintro ⟨n, rfl | ⟨m, hm, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨m, hm, ?_⟩
        ext
        simp [parity]
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · refine ⟨m + 2, Or.inr ⟨m, hm, rfl⟩, ?_⟩
        ext
        simp [parity]
  have hsound : (soundOptimalCompleteAbstractions _ _ _ _ α γ α γ).1.sound c a :=
    fun S => (heq S).le
  have hcomp : (soundOptimalCompleteAbstractions _ _ _ _ α γ α γ).1.complete c a :=
    fun S => (heq S).ge
  have hmain : α (OrderHom.lfp c) = OrderHom.lfp a :=
    abs_lfp_eq_of_sound_complete α γ c a gc hsound hcomp
  have hlfp_a : OrderHom.lfp a = ({0} : Set (Fin 2)) := by
    apply le_antisymm
    · exact OrderHom.lfp_le a (by rintro r (rfl | rfl) <;> rfl)
    · intro r hr
      rw [Set.mem_singleton_iff.mp hr, ← a.map_lfp]
      exact Set.mem_insert 0 _
  have hne_univ : OrderHom.lfp c ≠ Set.univ := by
    intro h
    have : (1 : Fin 2) ∈ OrderHom.lfp a := by
      rw [← hmain, h]
      exact ⟨1, Set.mem_univ 1, rfl⟩
    rw [hlfp_a, Set.mem_singleton_iff] at this
    exact (by decide : (1 : Fin 2) ≠ 0) this
  exact ⟨hmain, hlfp_a, hne_univ⟩

-- Non-insertion Galois connection: `α` and `γ` on `Unit` and `Set Unit`.
example :
    let α : Unit →o Set Unit := OrderHom.const _ ∅
    α (OrderHom.lfp (OrderHom.id : Unit →o Unit)) =
      OrderHom.lfp (OrderHom.id : Set Unit →o Set Unit) := by
  intro α
  let γ : Set Unit →o Unit := OrderHom.const _ ()
  exact abs_lfp_eq_of_sound_complete α γ OrderHom.id OrderHom.id
    (fun _ _ => iff_of_true bot_le le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)

-- Boundary case: constant top transformer satisfies `abs_lfp_eq_of_sound_complete` on a
-- Galois insertion where `α ⊤ = ⊤` and `lfp c = ⊤`.
example :
    let parity : ℕ → Fin 2 := fun n => ⟨n % 2, Nat.mod_lt n (by decide)⟩
    let α : Set ℕ →o Set (Fin 2) := ⟨Set.image parity, fun _ _ h => Set.image_mono h⟩
    α (OrderHom.lfp (OrderHom.const _ (Set.univ : Set ℕ))) =
      OrderHom.lfp (OrderHom.const _ (Set.univ : Set (Fin 2))) := by
  intro parity α
  let γ : Set (Fin 2) →o Set ℕ := ⟨Set.preimage parity, fun _ _ h => Set.preimage_mono h⟩
  have htop : α Set.univ = Set.univ := by
    ext r
    constructor
    · intro _; trivial
    · intro _; exact ⟨r.val, Set.mem_univ _, Fin.ext (Nat.mod_eq_of_lt r.isLt)⟩
  exact abs_lfp_eq_of_sound_complete α γ (OrderHom.const _ Set.univ) (OrderHom.const _ Set.univ)
    (fun _ _ => Set.image_subset_iff) (fun _ => htop.le) (fun _ => htop.ge)

-- Sharpness: soundness alone does not imply equality (even with the identity Galois connection).
example :
    let c : Set Unit →o Set Unit := OrderHom.const _ ∅
    let a : Set Unit →o Set Unit := OrderHom.const _ Set.univ
    let p := (idPredicates (Set Unit)).1
    p.sound c a ∧ ¬p.complete c a ∧ OrderHom.lfp c ≠ OrderHom.lfp a := by
  intro c a p
  refine ⟨fun _ => Set.empty_subset _, ?_, ?_⟩
  · intro hc
    have hmem : () ∈ (∅ : Set Unit) := hc ∅ (Set.mem_univ ())
    exact Set.notMem_empty () hmem
  · have hc : OrderHom.lfp c = ∅ := by rw [← c.map_lfp]; rfl
    have ha : OrderHom.lfp a = Set.univ := by rw [← a.map_lfp]; rfl
    rw [hc, ha]
    exact Set.univ_nonempty.ne_empty.symm

-- Sharpness: completeness alone does not imply equality (even with the identity Galois connection).
example :
    let c : Set Unit →o Set Unit := OrderHom.const _ Set.univ
    let a : Set Unit →o Set Unit := OrderHom.const _ ∅
    let p := (idPredicates (Set Unit)).1
    p.complete c a ∧ ¬p.sound c a ∧ OrderHom.lfp c ≠ OrderHom.lfp a := by
  intro c a p
  refine ⟨fun _ => Set.empty_subset _, ?_, ?_⟩
  · intro hs
    have hmem : () ∈ (∅ : Set Unit) := hs ∅ (Set.mem_univ ())
    exact Set.notMem_empty () hmem
  · have hc : OrderHom.lfp c = Set.univ := by rw [← c.map_lfp]; rfl
    have ha : OrderHom.lfp a = ∅ := by rw [← a.map_lfp]; rfl
    rw [hc, ha]
    exact Set.univ_nonempty.ne_empty

end Cslib.AbstractInterpretation.Tests
