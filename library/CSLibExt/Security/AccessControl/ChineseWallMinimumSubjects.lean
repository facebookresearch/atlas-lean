/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.AccessControl.ChineseWallOneDataset
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Minimum number of subjects that can access a conflict class

In the basic Chinese Wall model `Cslib.Security.AccessControl.ChineseWall.model`, whose labels put
the objects of one company dataset in one conflict-of-interest class, let a conflict-of-interest
class contain finitely many, $X_y$, company datasets. Then $X_y$ is the least number of subjects
for which some assignment of the objects of the class to the subjects lets every finite list of
requests, each object requested by its assigned subject, be granted in turn from the all-false
history (`isLeast_card_subjects_accessing_conflictClass`). If the class also has finitely many
objects, $X_y$ is the least number of subjects for which some reachable history has every object
of the class accessed by at least one subject
(`isLeast_card_subjects_accessing_conflictClass_of_finite`).

## Conventions

* The number of subjects is the size `n` of the subject type `Fin n`, and the minimum is an
  `IsLeast` statement about the set of such `n`. The number $X_y$ of company datasets of the
  class `X` is `(company '' {c | coi c = X}).ncard`.
* An assignment is a map `σ : {c // coi c = X} → Fin n`; the requests of a list `L` of objects of
  `X` are granted in turn when the model has a run along the labels `(σ c, c, true)`, `c ∈ L`.

## References

* [D. F. C. Brewer and M. J. Nash, *The Chinese Wall security
  policy*][brewer1989chinesewallproceedings] (not read; unverified)
-/

public section

namespace Cslib.Security.AccessControl.ChineseWall

variable {Object ConflictClass Dataset : Type*}

/-- Along a run whose requests are all granted, every requested cell ends up true, and every cell
that was true stays true. -/
private theorem mtr_granted {Subject : Type*} {coi : Object → ConflictClass}
    {company : Object → Dataset} {sameClass : coi.FactorsThrough company}
    {N N' : Subject → Object → Bool} {μs : List (Subject × Object × Bool)}
    (h : (model Subject coi company sameClass).2.MTr N μs N') (hμ : ∀ μ ∈ μs, μ.2.2 = true) :
    (∀ v c, N v c = true → N' v c = true) ∧ ∀ μ ∈ μs, N' μ.1 μ.2.1 = true := by
  classical
  induction h with
  | refl => exact ⟨fun _ _ h => h, fun μ hμ' => absurd hμ' List.not_mem_nil⟩
  | @stepL N₁ μ N₂ μs N₃ htr _ ih =>
    obtain ⟨u, r, g⟩ := μ
    obtain ⟨hmono, hset⟩ := ih fun ν hν => hμ ν (List.mem_cons_of_mem _ hν)
    have hg : g = true := hμ (u, r, g) List.mem_cons_self
    subst hg
    obtain ⟨-, hur, hrest⟩ := htr
    have hkeep : ∀ v c, N₁ v c = true → N₂ v c = true := by
      intro v c hc
      by_cases hvc : (v, c) = (u, r)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hvc
        exact hur
      · rw [hrest v c hvc]
        exact hc
    refine ⟨fun v c hc => hmono v c (hkeep v c hc), fun ν hν => ?_⟩
    rcases List.mem_cons.mp hν with rfl | hν'
    · exact hmono u r hur
    · exact hset ν hν'

/-- **Minimum number of subjects that can access a conflict class.** Label the objects by
conflict-of-interest classes and by company datasets so that objects of the same company dataset
lie in the same class. In the Chinese Wall model with $n$ subjects, a history records which
subjects have accessed which objects; a request by a subject for an object is granted exactly when
every object the subject has accessed lies in another class or in the requested object's dataset,
and a grant records the access. Let $X$ be a conflict-of-interest class in which finitely many
company datasets are represented, say $X_y$ of them; $X$ and each of these datasets may have
infinitely many objects. Say that $n$ subjects suffice for $X$ when one assignment of the objects
of $X$ to the $n$ subjects works for every finite request list: for every finite list of objects
of $X$, starting from the history with no access, the model grants in turn the request of each
listed object by the subject assigned to it. Then $X_y$ is the least $n$ such that $n$ subjects
suffice for $X$. When $X$ has no objects, $X_y = 0$.

Brewer and Nash's Theorem 3 states: if a conflict-of-interest class $X$ contains $X_y$ company
datasets, then the minimum number of subjects that allows every object of $X$ to be accessed by at
least one subject is $X_y$ (not read; unverified).

The result proved here is the finite-request-list formulation above, in which finitely many
datasets are represented in $X$ and one assignment of the objects of $X$ to the subjects works for
every finite request list.

Source: [D. F. C. Brewer and M. J. Nash, *The Chinese Wall security policy* (Annex A, Theorem 3
and its proof, pp. 212–213)][brewer1989chinesewallproceedings] (not read; unverified). -/
theorem isLeast_card_subjects_accessing_conflictClass {coi : Object → ConflictClass}
    {company : Object → Dataset} (sameClass : coi.FactorsThrough company) (X : ConflictClass)
    (hX : (company '' {c | coi c = X}).Finite) :
    IsLeast {n : ℕ | ∃ σ : {c // coi c = X} → Fin n, ∀ L : List {c // coi c = X},
        ∃ N, (model (Fin n) coi company sameClass).2.MTr (model (Fin n) coi company sameClass).1
          (L.map fun c => (σ c, c.1, true)) N}
      (company '' {c | coi c = X}).ncard := by
  classical
  refine ⟨?_, ?_⟩
  · -- Enough subjects: one for each company dataset of `X`.
    have : Finite (company '' {c | coi c = X}) := hX.to_subtype
    let e : company '' {c | coi c = X} ≃ Fin (company '' {c | coi c = X}).ncard :=
      Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
    let σ : {c // coi c = X} → Fin (company '' {c | coi c = X}).ncard :=
      fun c => e ⟨company c, c, c.2, rfl⟩
    let M := model (Fin (company '' {c | coi c = X}).ncard) coi company sameClass
    -- A run of such requests exists from every history whose true cells follow the assignment.
    have key : ∀ (L : List {c // coi c = X}) (N : Fin _ → Object → Bool),
        (∀ v d, N v d = true → ∃ h : coi d = X, σ ⟨d, h⟩ = v) →
        ∃ N', M.2.MTr N (L.map fun c => (σ c, c.1, true)) N' := by
      intro L
      induction L with
      | nil => exact fun N _ => ⟨N, LTS.MTr.refl⟩
      | cons c L ih =>
        intro N hinv
        let N1 : Fin (company '' {c | coi c = X}).ncard → Object → Bool :=
          fun v d => if (v, d) = (σ c, c.1) then true else N v d
        have htr : M.2.Tr N (σ c, c.1, true) N1 := by
          refine ⟨⟨fun _ d hd => Or.inr ?_, fun _ => rfl⟩, ite_eq_left rfl,
            fun v d hne => ite_eq_right hne⟩
          obtain ⟨hdX, hdu⟩ := hinv (σ c) d hd
          exact congrArg Subtype.val (e.injective hdu)
        have hinv1 : ∀ v d, N1 v d = true → ∃ h : coi d = X, σ ⟨d, h⟩ = v := by
          intro v d hd
          by_cases hvd : (v, d) = (σ c, c.1)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hvd
            exact ⟨c.2, rfl⟩
          · have hN1vd : N1 v d = N v d := ite_eq_right hvd
            exact hinv v d (hN1vd ▸ hd)
        obtain ⟨N', hN'⟩ := ih N1 hinv1
        exact ⟨N', LTS.MTr.stepL htr hN'⟩
    exact ⟨σ, fun L => key L M.1 fun _ _ h => absurd h Bool.false_ne_true⟩
  · -- Not fewer: a subject accesses objects of at most one company dataset of `X` (the page's
    -- Theorem 2, main's `company_eq_of_canReach_of_coi_eq`).
    rintro n ⟨σ, hσ⟩
    have hpick : ∀ d : company '' {c | coi c = X}, ∃ c : {c // coi c = X}, company c = d := by
      rintro ⟨d, c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, rfl⟩
    choose r hr using hpick
    have hinj : Function.Injective fun d => σ (r d) := by
      intro d d' h
      obtain ⟨N, hN⟩ := hσ [r d, r d']
      have hset := (mtr_granted hN (by simp)).2
      apply Subtype.ext
      rw [← hr d, ← hr d']
      refine company_eq_of_canReach_of_coi_eq ⟨_, hN⟩ (hset (σ (r d), (r d).1, true) (by simp)) ?_
        ((r d).2.trans (r d').2.symm)
      rw [show σ (r d) = σ (r d') from h]
      exact hset (σ (r d'), (r d').1, true) (by simp)
    have hle := Nat.card_le_card_of_injective _ hinj
    rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hle

/-- **Minimum number of subjects that can access a finite conflict class.** Label the objects by
conflict-of-interest classes and by company datasets so that objects of the same company dataset
lie in the same class, and let $X$ be a conflict-of-interest class with finitely many objects,
which lie in exactly $X_y$ company datasets. In the Chinese Wall model with $n$ subjects, a
history records which subjects have accessed which objects; starting from the history with no
access, a request by a subject for an object is granted exactly when every object the subject has
accessed lies in another class or in the requested object's dataset, and a grant records the
access. Then $X_y$ is the least natural number $n$ such that some history reachable by such
requests has every object of $X$ accessed by at least one subject. When $X$ has no objects,
$X_y = 0$.

Source: derived here. -/
theorem isLeast_card_subjects_accessing_conflictClass_of_finite {coi : Object → ConflictClass}
    {company : Object → Dataset} (sameClass : coi.FactorsThrough company) (X : ConflictClass)
    (hX : {c | coi c = X}.Finite) :
    IsLeast {n : ℕ | ∃ N, (model (Fin n) coi company sameClass).2.CanReach
        (model (Fin n) coi company sameClass).1 N ∧ ∀ c, coi c = X → ∃ u, N u c = true}
      (company '' {c | coi c = X}).ncard := by
  classical
  refine ⟨?_, ?_⟩
  · -- Enough subjects: run the requests of all objects of `X` under the page theorem's assignment.
    obtain ⟨σ, hσ⟩ := (isLeast_card_subjects_accessing_conflictClass sameClass X
      (hX.image company)).1
    have : Finite {c // coi c = X} := hX.to_subtype
    have := Fintype.ofFinite {c // coi c = X}
    obtain ⟨N, hN⟩ := hσ Finset.univ.toList
    have hset := (mtr_granted hN (by simp)).2
    exact ⟨N, ⟨_, hN⟩, fun c hc => ⟨σ ⟨c, hc⟩, hset _ (List.mem_map.2 ⟨⟨c, hc⟩, by simp, rfl⟩)⟩⟩
  · -- Not fewer: a subject accesses objects of at most one company dataset of `X` (the page's
    -- Theorem 2, main's `company_eq_of_canReach_of_coi_eq`).
    rintro n ⟨N, hN, hcov⟩
    have hpick : ∀ d : company '' {c | coi c = X},
        ∃ c u, coi c = X ∧ company c = d ∧ N u c = true := by
      rintro ⟨d, c, hc, rfl⟩
      obtain ⟨u, hu⟩ := hcov c hc
      exact ⟨c, u, hc, rfl, hu⟩
    choose c u hcX hcd hcu using hpick
    have hinj : Function.Injective u := by
      intro d d' h
      apply Subtype.ext
      rw [← hcd d, ← hcd d']
      exact company_eq_of_canReach_of_coi_eq hN (hcu d) (by rw [h]; exact hcu d')
        ((hcX d).trans (hcX d').symm)
    have hle := Nat.card_le_card_of_injective u hinj
    rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hle

end Cslib.Security.AccessControl.ChineseWall
