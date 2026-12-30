/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.Synchronous.ConstructiveCircuits
public import Cslib.Computability.QueryComplexity.Defs
public import Cslib.Logics.Kleene.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Image

/-!
# Ternary extension of a Boolean function

The information order of Kleene values describes how a Boolean tuple resolves partial
input. The truth order gives the tables of the individual gates. We also compare their
values with the operations on Scott Booleans used for constructive circuits.
-/

@[expose] public section

namespace Cslib.Languages.Synchronous

open Cslib.Logic.Kleene
open Cslib.Logic.Kleene.Value (ofBool)

variable {k : ℕ}

/-- The Boolean resolutions of a ternary tuple agree with each specified bit. At each
unknown coordinate either bit is allowed independently.

Source: [C. Ikenmeyer, B. Komarath and N. Saurabh, *Karchmer-Wigderson Games for Hazard-Free
Computation* (§1, p. 74:2, gate conventions preceding equation (1), equation (1) and footnote
2)][ikenmeyer2023hazardfree] (not read; unverified). -/
abbrev resolutions (x : Fin k → Value) : Set (Fin k → Bool) :=
  {y | ∀ i, (x i).InfoLE (ofBool (y i))}

/-- The ternary or hazard-free extension of a Boolean function of finite arity returns the
common bit if all resolutions give that bit, and the unknown value if both bits occur.
At arity zero we use the unique empty tuple, following the page's convention.

Source: [C. Ikenmeyer, B. Komarath and N. Saurabh, *Karchmer-Wigderson Games for Hazard-Free
Computation* (§1, p. 74:2, gate conventions preceding equation (1), equation (1) and footnote
2)][ikenmeyer2023hazardfree] (not read; unverified). -/
def ternaryExtension (f : (Fin k → Bool) → Bool) (x : Fin k → Value) : Value :=
  if ∀ y ∈ resolutions x, f y = false then .false
  else if ∀ y ∈ resolutions x, f y = true then .true else .unknown

/-- A Boolean tuple resolves a ternary input exactly when it agrees with the partial
assignment obtained by mapping each unknown coordinate to `none`. -/
theorem mem_resolutions_iff_agrees (x : Fin k → Value) (y : Fin k → Bool) :
    y ∈ resolutions x ↔ QueryComplexity.Agrees (fun i => (x i).toOption) y := by
  apply forall_congr'
  intro i
  dsimp only
  cases x i <;> cases y i <;> decide

/-- A Boolean assignment resolves the input precisely when it extends the corresponding
Scott Boolean assignment in the pointwise information order. -/
theorem mem_resolutions_iff (x : Fin k → Value) (y : Fin k → Bool) :
    y ∈ resolutions x ↔ ∀ i, Part.ofOption (x i).toOption ≤ Part.some (y i) := by
  apply forall_congr'
  intro i
  change (x i).InfoLE (ofBool (y i)) ↔
    ∀ b, b ∈ Part.ofOption (x i).toOption → b ∈ Part.some (y i)
  cases x i <;> cases y i <;>
    simp [Value.infoLE_def, Part.mem_some_iff]

/-- Filling the unknown coordinates from any Boolean tuple gives a resolution. -/
theorem fill_mem_resolutions (x : Fin k → Value) (bits : Fin k → Bool) :
    (fun i => (x i).toOption.getD (bits i)) ∈ resolutions x := by
  intro i
  change (x i).InfoLE (ofBool ((x i).toOption.getD (bits i)))
  cases x i <;> cases bits i <;> decide

/-- Every finite ternary tuple has a Boolean resolution, including the empty tuple. -/
theorem resolutions_nonempty (x : Fin k → Value) : (resolutions x).Nonempty :=
  ⟨_, fill_mem_resolutions x (fun _ => false)⟩

/-- The ternary extension returns the bit $b$ exactly when the image of the resolution
set under the Boolean function is the singleton $\{b\}$. -/
theorem ternaryExtension_eq_ofBool_iff (f : (Fin k → Bool) → Bool) (x : Fin k → Value)
    (b : Bool) : ternaryExtension f x = ofBool b ↔ f '' resolutions x = {b} := by
  rw [Set.eq_singleton_iff_nonempty_unique_mem, Set.forall_mem_image,
    and_iff_right ((resolutions_nonempty x).image f)]
  obtain ⟨y, hy⟩ := resolutions_nonempty x
  unfold ternaryExtension
  split
  next h =>
    cases b
    · exact iff_of_true rfl h
    · exact iff_of_false (by decide) fun g => Bool.false_ne_true ((h y hy).symm.trans (g hy))
  next h =>
    cases b <;> split <;> simp_all

/-- The ternary extension returns unknown exactly when the Boolean function takes both
values on the resolution set. -/
theorem ternaryExtension_eq_unknown_iff (f : (Fin k → Bool) → Bool) (x : Fin k → Value) :
    ternaryExtension f x = .unknown ↔ f '' resolutions x = {false, true} := by
  rw [Set.ext_iff, Bool.forall_bool]
  simp [Set.mem_image, ternaryExtension]
  grind

/-- On a fully specified input, the extension agrees with the original Boolean function. -/
theorem ternaryExtension_ofBool (f : (Fin k → Bool) → Bool) (y : Fin k → Bool) :
    ternaryExtension f (fun i => ofBool (y i)) = ofBool (f y) := by
  rw [ternaryExtension_eq_ofBool_iff, Set.eq_singleton_iff_nonempty_unique_mem,
    Set.forall_mem_image]
  refine ⟨(resolutions_nonempty _).image f, fun z hz => congrArg f ?_⟩
  exact funext fun i => Value.ofBool_inj.mp (Value.ofBool_infoLE_iff.mp (hz i))

/-- For arity zero, the ternary extension is constant at the Boolean function's value
on the unique empty tuple, embedded as a definite value. -/
theorem ternaryExtension_zero (f : (Fin 0 → Bool) → Bool) (x : Fin 0 → Value) :
    ternaryExtension f x = ofBool (f Fin.elim0) := by
  rw [ternaryExtension_eq_ofBool_iff, Set.eq_singleton_iff_nonempty_unique_mem,
    Set.forall_mem_image]
  exact ⟨(resolutions_nonempty x).image f, fun y _ => congrArg f (Subsingleton.elim y _)⟩

/-- Ternary disjunction is the maximum in the truth order false, unknown, true.

Source: [T. R. Shiple, *Formal Analysis of Synchronous Circuits* (§2.3.3.1, pp. 33–34,
Figure 2.17)][shiple1996formal] (not read; unverified). -/
theorem ternaryExtension_or (a b : Value) :
    ternaryExtension (fun y : Fin 2 → Bool => y 0 || y 1) ![a, b] = max a b := by
  cases a <;> cases b <;> decide

/-- Ternary conjunction is the minimum in the truth order false, unknown, true.

Source: [T. R. Shiple, *Formal Analysis of Synchronous Circuits* (§2.3.3.1, pp. 33–34,
Figure 2.17)][shiple1996formal] (not read; unverified). -/
theorem ternaryExtension_and (a b : Value) :
    ternaryExtension (fun y : Fin 2 → Bool => y 0 && y 1) ![a, b] = min a b := by
  cases a <;> cases b <;> decide

/-- Ternary negation swaps the bits and fixes the unknown value.

Source: [T. R. Shiple, *Formal Analysis of Synchronous Circuits* (§2.3.3.1, pp. 33–34,
Figure 2.17)][shiple1996formal] (not read; unverified). -/
theorem ternaryExtension_not (a : Value) :
    ternaryExtension (fun y : Fin 1 → Bool => !y 0) ![a] = aᶜ := by
  cases a <;> decide

/-- Translating ternary disjunction to Scott Booleans gives the parallel disjunction
of constructive circuits. -/
theorem ternaryExtension_or_eq_scottOr (a b : Value) :
    Part.ofOption (ternaryExtension (fun y : Fin 2 → Bool => y 0 || y 1) ![a, b]).toOption =
      scottOr (Part.ofOption a.toOption) (Part.ofOption b.toOption) := by
  rw [ternaryExtension_or]
  cases a <;> cases b <;> simp [Value.le_def, Part.ofOption]

/-- Translating ternary conjunction to Scott Booleans gives the negation of the parallel
disjunction of the two negated inputs. -/
theorem ternaryExtension_and_eq_scottNot_scottOr (a b : Value) :
    Part.ofOption (ternaryExtension (fun y : Fin 2 → Bool => y 0 && y 1) ![a, b]).toOption =
      scottNot (scottOr (scottNot (Part.ofOption a.toOption))
        (scottNot (Part.ofOption b.toOption))) := by
  rw [ternaryExtension_and]
  cases a <;> cases b <;> simp [Value.le_def, Part.ofOption]

/-- Translating ternary negation to Scott Booleans gives constructive circuit negation. -/
theorem ternaryExtension_not_eq_scottNot (a : Value) :
    Part.ofOption (ternaryExtension (fun y : Fin 1 → Bool => !y 0) ![a]).toOption =
      scottNot (Part.ofOption a.toOption) := by
  rw [ternaryExtension_not]
  cases a <;> simp [Part.ofOption]

end Cslib.Languages.Synchronous
