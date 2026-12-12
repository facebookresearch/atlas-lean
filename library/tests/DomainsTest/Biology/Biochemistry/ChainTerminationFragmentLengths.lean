/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biochemistry.ChainTerminationFragmentLengths

/-!
# Tests for chain-termination fragment lengths

A two-base primer precedes four sequenced bases, containing each DNA base. The examples apply
`WantedExt.Biology.ChainTerminationFragmentLengthsWanted.fragment_lengths_determine_template`
to check the product count, ladder contents, indexed lengths, terminal labels, deoxy prefixes,
and failed extension with both sugar kinds.
`DomainsTest.Biology.Biochemistry.ChainTerminationFragmentLengths.terminal_labels` checks all four
labels.
-/

public section

namespace DomainsTest.Biology.Biochemistry.ChainTerminationFragmentLengths

open Domains.Biology.ComputationalBiology.ArrayDNASynthesis (Base)
open WantedExt.Biology.ChainTerminationFragmentLengthsWanted

private abbrev template : List Base := [.G, .A, .C, .G, .T, .A]

example : (chainTerminationProducts template 2).card = 4 ∧
    (gelLadder template 2).toFinset = chainTerminationProducts template 2 ∧
    (gelLadder template 2).length = 4 := by
  have h := fragment_lengths_determine_template template 2 (by decide)
  exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

example (i : Fin 4) :
    ((gelLadder template 2)[i.val]'(by
      have h := (fragment_lengths_determine_template template 2 (by decide)).2.2.2.2.2.1
      simp [h, template])).length = 2 + i.val + 1 ∧
    template[2 + i.val]? = some (terminalComplement
      ((gelLadder template 2)[i.val]'(by
        have h := (fragment_lengths_determine_template template 2 (by decide)).2.2.2.2.2.1
        simp [h, template]))) := by
  have h := fragment_lengths_determine_template template 2 (by decide)
  have hi : i.val < (gelLadder template 2).length := by
    simp [h.2.2.2.2.2.1, template]
  exact ⟨h.2.2.2.2.2.2.1 i.val hi, h.2.2.2.2.2.2.2.1 i.val hi⟩

/-- The terminal labels recover the four bases beyond the two-base primer. -/
theorem terminal_labels :
    (gelLadder [.G, .A, .C, .G, .T, .A] 2).map terminalComplement = [.C, .G, .T, .A] := by
  exact (fragment_lengths_determine_template template 2 (by decide)).2.2.2.2.2.2.2.2

example : ∀ frag ∈ chainTerminationProducts template 2,
    Extendable frag = false ∧ Extendable frag.dropLast = true ∧
    (∀ nt ∈ frag.dropLast, nt.sugar = SugarKind.deoxy) ∧
    extendFrag frag Base.A SugarKind.deoxy = none ∧
    extendFrag frag Base.A SugarKind.dideoxy = none := by
  intro frag hf
  have h := fragment_lengths_determine_template template 2 (by decide)
  have hn := h.2.2.1 frag hf
  have hp := h.2.2.2.1 frag hf
  exact ⟨hn.1, hp.2, hp.1, hn.2 _ _, hn.2 _ _⟩

example : (terminatedCopy template 2 4).length = 5 ∧
    (terminatedCopy template 2 4).getLast? =
      some { base := Base.A, sugar := SugarKind.dideoxy } := by
  have hm : terminatedCopy template 2 4 ∈ chainTerminationProducts template 2 := by decide
  obtain ⟨j, _, hj, he, hl, ht⟩ :=
    (fragment_lengths_determine_template template 2 (by decide)).2.1 _ hm
  have hlen : (terminatedCopy template 2 4).length = 5 := by decide
  have hj4 : j = 4 := by omega
  subst j
  exact ⟨hlen, ht⟩

example : Extendable (primerNts template 2) = true ∧
    extendFrag (primerNts template 2) Base.C SugarKind.deoxy =
      some (primerNts template 2 ++ [{ base := Base.G, sugar := SugarKind.deoxy }]) ∧
    extendFrag (primerNts template 2) Base.C SugarKind.dideoxy =
      some (primerNts template 2 ++ [{ base := Base.G, sugar := SugarKind.dideoxy }]) := by
  decide

example : chainTerminationProducts template 6 = ∅ := by decide

end DomainsTest.Biology.Biochemistry.ChainTerminationFragmentLengths
