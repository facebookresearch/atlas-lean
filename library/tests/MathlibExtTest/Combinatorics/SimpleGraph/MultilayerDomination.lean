/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.MultilayerDomination

open SimpleGraph

private def singletons (b : Bool) : Layer Bool := ⟨{b}, ⊥⟩

-- A label absent from every layer cannot be added, even to a dominating set.
example : ¬ IsMultilayerDominating (fun _ : Unit => singletons true) Finset.univ := by
  intro h
  obtain ⟨_, hf⟩ := h.1 false (Finset.mem_univ _)
  simp [singletons] at hf

-- The two disjoint singleton layers require both labels, not just one.
example : multilayerDominationNumber singletons = 2 := by
  have h : IsMultilayerDominating singletons Finset.univ := by
    constructor
    · exact fun b _ => ⟨b, by simp [singletons]⟩
    · exact fun _ v => Or.inl (show v.val ∈ (Finset.univ : Finset Bool) from Finset.mem_univ _)
  have h₂ : 2 ∈ {k : ℕ | ∃ U : Finset Bool, U.card = k ∧ IsMultilayerDominating singletons U} :=
    ⟨Finset.univ, by decide, h⟩
  unfold multilayerDominationNumber
  obtain ⟨U, hU, hdom⟩ := Nat.sInf_mem ⟨2, h₂⟩
  have hu : U = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro b
    rcases hdom.2 b ⟨b, by simp [singletons]⟩ with hb | ⟨u, _, hu⟩
    · exact hb
    · exact False.elim hu
  rw [← hU, hu]
  decide

-- Each isolated vertex could be a star on its own, but two stars are not allowed.
example : ¬ (⊥ : SimpleGraph Bool).IsCyclesAndAtMostOneStar := by
  rintro ⟨S, hs, _, hdeg⟩
  have all (x : Bool) : x ∈ S := by
    by_contra hx
    simpa using hdeg x hx
  rcases hs with rfl | ⟨c, hc⟩
  · exact all true
  · let y : S := ⟨!c.val, all _⟩
    have hne : c ≠ y := by
      intro h
      have he : c.val = !c.val := congrArg Subtype.val h
      cases c.val <;> simp_all
    have hadj := starGraph_center_adj hne
    rw [← hc] at hadj
    exact hadj
