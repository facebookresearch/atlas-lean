/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Height

@[expose] public section

/-- For a commutative ring, the Krull dimension is both the supremum of the heights of its
prime ideals and the supremum of the heights of its maximal ideals. Both suprema are taken in
`WithBot ℕ∞`, so they are `⊥` for the zero ring, whose Krull dimension is `⊥`.

Source: [The Stacks Project authors, *The Stacks Project* (Lemma 10.60.4, tag 00KG)][stacks-project]
(not read; unverified) for the maximal-ideal formula. -/
theorem ringKrullDim_eq_iSup_prime_and_maximal_height (R : Type*) [CommRing R] :
    ringKrullDim R = (⨆ p : {p : Ideal R // p.IsPrime}, (p.1.height : WithBot ℕ∞)) ∧
      ringKrullDim R = (⨆ m : {m : Ideal R // m.IsMaximal}, (m.1.height : WithBot ℕ∞)) := by
  have hPrime : ringKrullDim R = (⨆ p : {p : Ideal R // p.IsPrime}, (p.1.height : WithBot ℕ∞)) := by
    refine le_antisymm ((ringKrullDim_le_iff_height_le _).2 fun p hp ↦ ?_) ?_
    · exact le_iSup (fun q : {q : Ideal R // q.IsPrime} ↦ (q.1.height : WithBot ℕ∞)) ⟨p, hp⟩
    · refine iSup_le fun ⟨p, hp⟩ ↦ ?_
      let _ : p.IsPrime := hp
      rw [← IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]
      let e := (PrimeSpectrum.equivSubtype (Localization.AtPrime p)).trans
        (IsLocalization.orderIsoOfPrime p.primeCompl (Localization.AtPrime p))
      exact Order.krullDim_le_of_strictMono (fun q ↦ ⟨(e q).1, (e q).2.1⟩)
        (fun _ _ h ↦ e.strictMono h)
  refine ⟨hPrime, hPrime.trans (le_antisymm ?_ ?_)⟩
  · refine iSup_le fun p ↦ ?_
    let S := {I : Ideal R // p.1 ≤ I ∧ I ≠ ⊤}
    obtain ⟨m, hm⟩ : ∃ m : S, IsMax m := zorn_le fun c hc ↦ by
      by_cases h : c.Nonempty
      · let d : Set (Ideal R) := Subtype.val '' c
        have hdir : DirectedOn (· ≤ ·) d :=
          (hc.image_of_map_rel (· ≤ ·) (· ≤ ·) Subtype.val (fun _ _ h ↦ h)).directedOn
        obtain ⟨x, hx⟩ := h
        refine ⟨⟨sSup d, x.2.1.trans (le_sSup (s := d) ⟨x, hx, rfl⟩), ?_⟩, ?_⟩
        · exact (Ideal.isCompactElement_top.directed_sSup_lt_of_lt (s := d)
            ⟨x.1, x, hx, rfl⟩ hdir (by rintro _ ⟨j, -, rfl⟩; exact lt_top_iff_ne_top.mpr j.2.2)).ne
        · exact fun _ hj ↦ le_sSup (s := d) ⟨_, hj, rfl⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp h]
        exact ⟨⟨p.1, le_rfl, p.2.ne_top⟩, by simp⟩
    have hmax : m.1.IsMaximal := ⟨m.2.2, fun j hj ↦ by
      by_contra hproper
      exact hm.not_lt (show m < (⟨j, m.2.1.trans hj.le, hproper⟩ : S) from hj)⟩
    exact le_iSup_of_le ⟨m.1, hmax⟩ (WithBot.coe_le_coe.mpr (Ideal.height_mono m.2.1))
  · exact iSup_le fun m ↦ le_iSup_of_le ⟨m.1, m.2.isPrime⟩ le_rfl
