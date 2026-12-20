/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.Arrow

/-!
# Arrow's theorem with unanimity on identical ballots

Nisan, *Algorithmic Game Theory* (2007), §9.2.3, Definition 9.2 and Theorem 9.3,
uses equality on unanimous profiles and equality to the dictator's entire ballot.
For strict total orders these give the pairwise formulation of Arrow's theorem:
IIA transports unanimous individual comparisons to a constant profile.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ArrowWanted

private theorem strictOrder_eq_of_imp {X : Type*} {r s : MathlibExt.Order.StrictTotalOrder X}
    (h : ∀ a b, r.lt a b → s.lt a b) : r = s := by
  apply MathlibExt.Order.StrictTotalOrder.ext
  funext a b
  apply propext
  refine ⟨h a b, fun hs => ?_⟩
  have hab : a ≠ b := fun e => s.irrefl _ (e ▸ hs)
  exact (r.total hab).resolve_right fun hr => s.irrefl _ (s.trans hs (h b a hr))

/-- **Unanimity on constant profiles and pairwise Pareto.** With a nonempty electorate, suppose
that a social welfare function on unrestricted strict total orders satisfies IIA. It returns each
unanimously submitted ballot precisely when it respects every unanimous pairwise comparison.
Source: Nisan (2007), §9.2.3, Definition 9.2. -/
theorem isPareto_iff_unanimous_of_isIIA {X V : Type*} [Nonempty V]
    (F : SocialWelfareFunction X V) (hIIA : IsIIA F) :
    IsPareto F ↔ ∀ r, F (fun _ => r) = r := by
  constructor
  · intro h r
    exact (strictOrder_eq_of_imp fun a b hab => h (fun _ => r) a b fun _ => hab).symm
  · intro h p a b hp
    obtain ⟨v⟩ := ‹Nonempty V›
    have hr : (F (fun _ => p v)).lt a b := by rw [h]; exact hp v
    exact (hIIA p (fun _ => p v) a b (fun i => iff_of_true (hp i) (hp v))).mpr hr

/-- **Dictatorship as equality of rankings.** Suppose every input ballot and the social output
are strict total orders. Following a fixed voter on every strict comparison at every profile is
equivalent to returning that voter's whole ballot at every profile.
Source: Nisan (2007), §9.2.3, Definition 9.2. -/
theorem isDictator_iff_eq_ballot {X V : Type*} (F : SocialWelfareFunction X V) (v : V) :
    IsDictator F v ↔ ∀ p, F p = p v := by
  constructor
  · intro h p
    exact (strictOrder_eq_of_imp (h p)).symm
  · intro h p a b hab
    rwa [h]

/-- **Finite-alternative case of Arrow's theorem.** On a finite set of at least three alternatives
and a finite nonempty electorate, IIA and unanimity on identical ballots force the social
ranking to equal one fixed voter's ballot at every unrestricted strict-order profile.
Source: Nisan (2007), §9.2.3, Theorem 9.3. -/
theorem exists_eq_ballot_of_unanimous_of_isIIA {X V : Type*} [Finite X] [Finite V] [Nonempty V]
    (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c) (F : SocialWelfareFunction X V)
    (hU : ∀ r, F (fun _ => r) = r) (hI : IsIIA F) : ∃ v, ∀ p, F p = p v := by
  have hP := (isPareto_iff_unanimous_of_isIIA F hI).2 hU
  obtain ⟨v, hv⟩ := arrow_impossibility_general hX F hP hI
  exact ⟨v, (isDictator_iff_eq_ballot F v).1 hv⟩

end MathlibExt.GameTheory.SocialChoice.ArrowWanted
