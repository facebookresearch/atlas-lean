/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Crypto.Protocols.DolevYao.Saturation

/-!
# Dolev-Yao saturation tests

Checks for the saturation procedure: a secret first reached in the fourth round, through a
composed key; the same knowledge with one key atom never learned, which grows for two rounds and
then stops short of the secret; a public key that does not decrypt; a composed goal outside the
knowledge set; the empty knowledge set; the bound on the number of rounds; one rule application
on small sets; and axiom reports for the main theorems.
-/

set_option autoImplicit false

namespace Cslib.Crypto.Protocols.DolevYao.SaturationTests

/-- Knowledge whose secret `s` is first reached in the fourth round: project `k1` and
`senc k2 k1`, decrypt `k2`, compose the key `⟨k1, k2⟩`, then decrypt `s`. -/
def chainKnowledge : Finset (Msg String) :=
  {Msg.pair (Msg.atom "k1") (Msg.senc (Msg.atom "k2") (Msg.atom "k1")),
    Msg.senc (Msg.atom "s") (Msg.pair (Msg.atom "k1") (Msg.atom "k2"))}

/-- The same knowledge with the key `⟨k1, k3⟩`, whose atom `k3` is never learned. -/
def lockedKnowledge : Finset (Msg String) :=
  {Msg.pair (Msg.atom "k1") (Msg.senc (Msg.atom "k2") (Msg.atom "k1")),
    Msg.senc (Msg.atom "s") (Msg.pair (Msg.atom "k1") (Msg.atom "k3"))}

/-! ### A positive instance that needs four rounds -/

example : isDeducible chainKnowledge (Msg.atom "s") = true := by
  decide +kernel

example : Deducible (↑chainKnowledge : Set (Msg String)) (Msg.atom "s") :=
  deducible_of_isDeducible (by decide +kernel)

example : Msg.atom "s" ∉
    (saturationRound (subtermSet (insert (Msg.atom "s") chainKnowledge)))^[3]
      chainKnowledge := by
  decide +kernel

example : Msg.atom "s" ∈
    (saturationRound (subtermSet (insert (Msg.atom "s") chainKnowledge)))^[4]
      chainKnowledge := by
  decide +kernel

/-! ### A negative instance beyond one round -/

example : isDeducible lockedKnowledge (Msg.atom "s") = false := by
  decide +kernel

/-- The saturation learns `k1`, `senc k2 k1` and `k2`, and nothing else. -/
example : saturation lockedKnowledge (Msg.atom "s") =
    insert (Msg.atom "k2") (insert (Msg.atom "k1")
      (insert (Msg.senc (Msg.atom "k2") (Msg.atom "k1")) lockedKnowledge)) := by
  decide +kernel

/-- After one round the saturation is not complete yet: `k2` needs a second round. -/
example : (saturationRound (subtermSet (insert (Msg.atom "s") lockedKnowledge)))^[1]
    lockedKnowledge ≠ saturation lockedKnowledge (Msg.atom "s") := by
  decide +kernel

example : (saturationRound (subtermSet (insert (Msg.atom "s") lockedKnowledge)))^[2]
    lockedKnowledge = saturation lockedKnowledge (Msg.atom "s") := by
  decide +kernel

/-! ### Asymmetric encryption and composed goals -/

/-- A public key does not decrypt. -/
example : isDeducible {Msg.aenc (Msg.atom "s") (Msg.pk (Msg.atom "k")), Msg.pk (Msg.atom "k")}
    (Msg.atom "s") = false := by
  decide +kernel

/-- The private key does. -/
example : isDeducible {Msg.aenc (Msg.atom "s") (Msg.pk (Msg.atom "k")), Msg.atom "k"}
    (Msg.atom "s") = true := by
  decide +kernel

/-- A composed goal outside the knowledge set: its subterms are candidates too. -/
example : isDeducible {Msg.aenc (Msg.atom "s") (Msg.pk (Msg.atom "k")), Msg.atom "k"}
    (Msg.pair (Msg.atom "s") (Msg.atom "k")) = true := by
  decide +kernel

/-- No rule builds a public key from its private key. -/
example : isDeducible {Msg.atom "k"} (Msg.pk (Msg.atom "k")) = false := by
  decide +kernel

/-! ### Boundaries -/

example : isDeducible ∅ (Msg.atom "a") = false := by
  decide +kernel

example : isDeducible {Msg.atom "a"} (Msg.atom "a") = true := by
  decide +kernel

example : isDeducible {Msg.atom "a"} (Msg.atom "b") = false := by
  decide +kernel

/-- Nothing is reached from the empty knowledge set. -/
theorem saturation_empty {A : Type} [DecidableEq A] (t : Msg A) : saturation ∅ t = ∅ := by
  have hempty : ∀ x : Msg A, ¬ OneStep (∅ : Finset (Msg A)) x := by
    intro x h
    simp [OneStep] at h
  have hfix : ∀ n, (saturationRound (subtermSet (insert t (∅ : Finset (Msg A)))))^[n]
      (∅ : Finset (Msg A)) = ∅ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, saturationRound,
        Finset.filter_false_of_mem (fun x _ => hempty x), Finset.empty_union]
  simp only [saturation]
  exact hfix _

/-- The procedure rejects every goal from the empty knowledge set. -/
theorem isDeducible_empty {A : Type} [DecidableEq A] (t : Msg A) : isDeducible ∅ t = false := by
  simp [isDeducible, saturation_empty]

/-- The procedure accepts every goal in the knowledge set. -/
theorem isDeducible_of_mem {A : Type} [DecidableEq A] {S : Finset (Msg A)} {t : Msg A}
    (h : t ∈ S) : isDeducible S t = true := by
  have hsub : ∀ n, S ⊆ (saturationRound (subtermSet (insert t S)))^[n] S := by
    intro n
    induction n with
    | zero => exact Finset.Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  have hmem : t ∈ saturation S t := by
    simp only [saturation]
    exact hsub _ h
  simp [isDeducible, hmem]

/-! ### The bound on the number of rounds -/

/-- The chained knowledge has 7 candidates and runs 7 rounds; the bound allows 11. -/
example : (subtermSet (insert (Msg.atom "s") chainKnowledge)).card ≤
    (Msg.atom "s").size + ∑ s ∈ chainKnowledge, s.size :=
  card_subtermSet_insert_le chainKnowledge (Msg.atom "s")

example : (subtermSet (insert (Msg.atom "s") chainKnowledge)).card = 7 := by
  decide

example : ∑ s ∈ insert (Msg.atom "s") chainKnowledge, s.size = 11 := by
  decide

/-- The bound is attained when all subterms are distinct. -/
example :
    (subtermSet {Msg.pair (Msg.atom "a") (Msg.senc (Msg.atom "b") (Msg.atom "c"))}).card =
      (Msg.pair (Msg.atom "a") (Msg.senc (Msg.atom "b") (Msg.atom "c"))).size := by
  decide

/-- Shared subterms are counted once. -/
example : (subtermSet {Msg.pair (Msg.atom "a") (Msg.atom "a")}).card = 2 ∧
    (Msg.pair (Msg.atom "a") (Msg.atom "a")).size = 3 := by
  decide

/-! ### One rule application -/

example : OneStep {Msg.pair (Msg.atom "a") (Msg.atom "b")} (Msg.atom "b") := by
  decide

example : OneStep {Msg.atom "a", Msg.atom "b"} (Msg.senc (Msg.atom "a") (Msg.atom "b")) := by
  decide

example : ¬ OneStep {Msg.senc (Msg.atom "s") (Msg.atom "k")} (Msg.atom "s") := by
  decide

example : OneStep {Msg.senc (Msg.atom "s") (Msg.atom "k"), Msg.atom "k"} (Msg.atom "s") := by
  decide

example : ¬ OneStep {Msg.aenc (Msg.atom "s") (Msg.pk (Msg.atom "k")), Msg.pk (Msg.atom "k")}
    (Msg.atom "s") := by
  decide

/-- Nothing follows in one step from the empty set. -/
theorem not_oneStep_empty {A : Type} [DecidableEq A] (u : Msg A) : ¬ OneStep ∅ u := by
  intro h
  simp [OneStep] at h

#print axioms oneStep_iff
#print axioms subset_saturation
#print axioms saturation_subset_subtermSet
#print axioms saturationRound_saturation
#print axioms deducible_of_mem_saturation
#print axioms deducible_of_isDeducible
#print axioms card_subtermSet_le
#print axioms card_subtermSet_insert_le

end Cslib.Crypto.Protocols.DolevYao.SaturationTests
