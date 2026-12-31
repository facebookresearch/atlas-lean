/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.MistakeTrees
public import Cslib.MachineLearning.PACLearning.VersionSpace
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Littlestone's theorem for arbitrary label sets

In the realizable mistake-bound model, a deterministic online learner $A$ for a class $C$ of
functions $X \to Y$, with $Y$ nonempty of any cardinality, predicts the label of each instance from
the earlier examples, and a sequence of examples is realizable when some $c \in C$ labels all of
them. The optimal worst-case number of mistakes $\mathrm{opt}(C)$, the infimum over learners of the
supremum over realizable sequences of the number of mistakes, is the multiclass Littlestone
dimension, both possibly infinite:

$$\mathrm{opt}(C) = \mathrm{Ldim}(C).$$

The standard optimal algorithm, which predicts a label whose restriction of the version space is
nonempty and has maximal Littlestone dimension, attains it. Because the learner is deterministic,
its predictions are functions of the earlier examples, so an adaptive adversary, which chooses each
example after seeing the earlier predictions, produces a single sequence against it: the supremum
over fixed sequences covers adaptive adversaries, as `AdaptiveAdversary` proves.

**Setting.** A learner maps the list of earlier examples and the current instance to a label, as
in `OnlineClassification`, whose mistake count is the case of Boolean labels; the version space
after a list of examples is the set of functions of the class consistent with all of them, and a
sequence is realizable when its version space is nonempty. When no restriction has maximal
dimension, the standard optimal algorithm predicts an arbitrary label; for a nonempty version space
this happens only when it has infinite dimension.

* `mistakes`, `versionSpace`, `optimalMistakeBound`: mistakes, version spaces and the optimal
  mistake bound; `versionSpace_eq_sampleVersionSpace`: for the sample given by the entries of the
  list, the version space is the one of the PAC-learning model.
* `IsMaximalLabel`, `IsStandardOptimal`, `standardOptimal`, `isStandardOptimal_standardOptimal`:
  labels whose restriction is nonempty of maximal dimension, the property of predicting such a label
  whenever there is one, and the standard optimal algorithm, which has the property.
* `exists_isMaximalLabel`: such a label exists when the version space is nonempty of finite
  dimension; `exists_standardOptimal_label` gives the choice of the algorithm.
* `exists_mistakes_eq`: for a realized mistake tree of depth $k$, every learner makes $k$ mistakes
  on some realizable sequence of length $k$.
* `mistakes_le_of_isStandardOptimal`: a standard optimal learner makes at most
  $\mathrm{Ldim}(C)$ mistakes on every realizable sequence.
* `optimalMistakeBound_eq`, `iSup_mistakes_standardOptimal`: the theorem, and the attainment.

## References

* N. Littlestone, *Learning Quickly When Irrelevant Attributes Abound: A New Linear-Threshold
  Algorithm*, Machine Learning 2(4) (1988), in substance.
* A. Daniely, S. Sabato, S. Ben-David and S. Shalev-Shwartz, *Multiclass Learnability and the ERM
  Principle*, Journal of Machine Learning Research (2015), in substance.
-/

@[expose] public section

namespace Cslib.MachineLearning.Littlestone

open PACLearning

variable {X Y : Type*}

/-- **The number of mistakes of a deterministic online learner on a sequence of examples.** For a
learner $A$ that maps the earlier examples and the current instance to a label in $Y$, its number of
mistakes on the sequence $(x_1, y_1), \dots, (x_T, y_T)$ is the number of rounds $t$ in which its
prediction $A((x_1, y_1), \dots, (x_{t-1}, y_{t-1}); x_t)$ differs from $y_t$.

Source: N. Littlestone, *Learning Quickly When Irrelevant Attributes Abound: A New
Linear-Threshold Algorithm*, Machine Learning 2(4) (1988), in substance. Introduced here, as
notation: this definition. -/
def mistakes [DecidableEq Y] (A : List (X × Y) → X → Y) (S : List (X × Y)) : ℕ :=
  ∑ t : Fin S.length, if A (S.take t) S[t].1 = S[t].2 then 0 else 1

/-- **A learner makes no mistake on the empty sequence.**

Source: derived here. -/
theorem mistakes_nil [DecidableEq Y] (A : List (X × Y) → X → Y) : mistakes A [] = 0 := by
  simp [mistakes]

/-- **After the first round, a learner goes on as the learner that is given the first example before
the others.**

Source: derived here. -/
theorem mistakes_cons [DecidableEq Y] (A : List (X × Y) → X → Y) (e : X × Y) (S : List (X × Y)) :
    mistakes A (e :: S) = (if A [] e.1 = e.2 then 0 else 1) + mistakes (fun s => A (e :: s)) S := by
  unfold mistakes
  exact Fin.sum_univ_succ (fun t : Fin (S.length + 1) =>
    if A ((e :: S).take t) (e :: S)[t].1 = (e :: S)[t].2 then 0 else 1)

/-- **The version space of a class after a list of examples.** The functions of the class that agree
with every example of a list.

Source: A. Daniely, S. Sabato, S. Ben-David and S. Shalev-Shwartz, *Multiclass Learnability and
the ERM Principle*, Journal of Machine Learning Research (2015), in substance. Introduced here,
as notation: this definition. -/
def versionSpace (C : ConceptClass X Y) (S : List (X × Y)) : ConceptClass X Y :=
  {c ∈ C | ∀ e ∈ S, c e.1 = e.2}

/-- **The version space after a list of examples is the version space of the PAC-learning model for
the sample whose entries are the entries of the list.**

Source: derived here. -/
theorem versionSpace_eq_sampleVersionSpace (C : ConceptClass X Y) (S : List (X × Y)) :
    versionSpace C S = PACLearning.VersionSpace C fun i : Fin S.length => S[i] := by
  ext c
  simp only [versionSpace, PACLearning.VersionSpace, Set.mem_ofPred_eq,
    List.forall_mem_iff_getElem, Fin.forall_iff, Fin.getElem_fin]

/-- **The optimal mistake bound of a class of functions $X \to Y$.** The infimum over deterministic
learners of the supremum, over the sequences realized by some function of the class, of the number
of mistakes, in the natural numbers extended by $\infty$.

Source: N. Littlestone, *Learning Quickly When Irrelevant Attributes Abound: A New
Linear-Threshold Algorithm*, Machine Learning 2(4) (1988), in substance; A. Daniely, S. Sabato,
S. Ben-David and S. Shalev-Shwartz, *Multiclass Learnability and the ERM Principle*, Journal of
Machine Learning Research (2015), in substance. Introduced here, as notation: this definition. -/
noncomputable def optimalMistakeBound [DecidableEq Y] (C : ConceptClass X Y) : ℕ∞ :=
  ⨅ A : List (X × Y) → X → Y,
    ⨆ (S : List (X × Y)) (_ : (versionSpace C S).Nonempty), (mistakes A S : ℕ∞)

/-- **A label of maximal dimension.** After the examples $S$, a label $y$ is of maximal dimension at
the instance $x$ when its restriction of the version space, the functions of the version space that
take the value $y$ at $x$, is nonempty and its multiclass Littlestone dimension is at least that of
every nonempty restriction. Such a label may fail to exist when the version space has infinite
dimension or is empty.

Source: A. Daniely, S. Sabato, S. Ben-David and S. Shalev-Shwartz, *Multiclass Learnability and
the ERM Principle*, Journal of Machine Learning Research (2015), in substance. Introduced here,
as notation: this definition. -/
def IsMaximalLabel (C : ConceptClass X Y) (S : List (X × Y)) (x : X) (y : Y) : Prop :=
  {c ∈ versionSpace C S | c x = y}.Nonempty ∧
    ∀ y', {c ∈ versionSpace C S | c x = y'}.Nonempty →
      multiclassLittlestoneDimension {c ∈ versionSpace C S | c x = y'} ≤
        multiclassLittlestoneDimension {c ∈ versionSpace C S | c x = y}

/-- **A learner of the standard optimal kind.** Whenever some label is of maximal dimension at the
current instance after the earlier examples, the learner predicts such a label.

Source: A. Daniely, S. Sabato, S. Ben-David and S. Shalev-Shwartz, *Multiclass Learnability and
the ERM Principle*, Journal of Machine Learning Research (2015), in substance. Introduced here,
as notation: this definition. -/
def IsStandardOptimal (C : ConceptClass X Y) (A : List (X × Y) → X → Y) : Prop :=
  ∀ S x, (∃ y, IsMaximalLabel C S x y) → IsMaximalLabel C S x (A S x)

variable {C : ConceptClass X Y}

-- The version space after `e :: S` is that of the concepts consistent with `e`, after `S`.
private theorem versionSpace_cons (e : X × Y) (S : List (X × Y)) :
    versionSpace C (e :: S) = versionSpace {c ∈ C | c e.1 = e.2} S := by
  ext c
  simp only [versionSpace, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
  tauto

-- The version space after no example is the class.
private theorem versionSpace_nil : versionSpace C [] = C := by
  ext c
  simp [versionSpace]

/-- **If a class realizes a mistake tree of depth $k$, every deterministic learner makes $k$
mistakes on some sequence of length $k$ realized by the class.**

Source: N. Littlestone, *Learning Quickly When Irrelevant Attributes Abound: A New
Linear-Threshold Algorithm*, Machine Learning 2(4) (1988), in substance; A. Daniely, S. Sabato,
S. Ben-David and S. Shalev-Shwartz, *Multiclass Learnability and the ERM Principle*, Journal of
Machine Learning Research (2015), in substance. Derived here: this statement. -/
theorem exists_mistakes_eq [DecidableEq Y] : ∀ (k : ℕ) {C : ConceptClass X Y}, HasMistakeTree C k →
    ∀ A : List (X × Y) → X → Y, ∃ S : List (X × Y), S.length = k ∧
      (versionSpace C S).Nonempty ∧ mistakes A S = k
  | 0, C, h, A => by
    obtain ⟨c, hc⟩ := hasMistakeTree_zero_iff.1 h
    exact ⟨[], rfl, ⟨c, hc, by simp⟩, mistakes_nil A⟩
  | k + 1, C, h, A => by
    obtain ⟨r, y₀, y₁, hne, h₀, h₁⟩ := hasMistakeTree_succ_iff.1 h
    obtain ⟨b, hb, hbA⟩ : ∃ b, HasMistakeTree {c ∈ C | c r = b} k ∧ A [] r ≠ b := by
      by_cases h0 : A [] r = y₀
      · exact ⟨y₁, h₁, fun h1 => hne (h0.symm.trans h1)⟩
      · exact ⟨y₀, h₀, h0⟩
    obtain ⟨S, hlen, ⟨c, hc, hcS⟩, hm⟩ := exists_mistakes_eq k hb fun s => A ((r, b) :: s)
    refine ⟨(r, b) :: S, by simp [hlen], ⟨c, ?_⟩, ?_⟩
    · rw [versionSpace_cons]
      exact ⟨hc, hcS⟩
    · rw [mistakes_cons, hm, ite_eq_right hbA]
      omega

-- A class of finite dimension has a restriction of maximal dimension among the nonempty ones.
private theorem exists_max_restriction {V : ConceptClass X Y} (hV : V.Nonempty)
    (hfin : multiclassLittlestoneDimension V < ⊤) (x : X) :
    ∃ y, {c ∈ V | c x = y}.Nonempty ∧ ∀ y', {c ∈ V | c x = y'}.Nonempty →
      multiclassLittlestoneDimension {c ∈ V | c x = y'} ≤
        multiclassLittlestoneDimension {c ∈ V | c x = y} := by
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hfin.ne
  have hle : ∀ y, multiclassLittlestoneDimension {c ∈ V | c x = y} ≤ N := fun y =>
    hN ▸ multiclassLittlestoneDimension_mono fun c hc => hc.1
  have hval : ∀ y, ∃ m : ℕ, multiclassLittlestoneDimension {c ∈ V | c x = y} = m := fun y =>
    ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top N) (hle y)) |>.imp
      fun _ h => h.symm
  let T : Set ℕ := {m | ∃ y, {c ∈ V | c x = y}.Nonempty ∧
    multiclassLittlestoneDimension {c ∈ V | c x = y} = m}
  have hT : T.Nonempty := by
    obtain ⟨c, hc⟩ := hV
    obtain ⟨m, hm⟩ := hval (c x)
    exact ⟨m, c x, ⟨c, hc, rfl⟩, hm⟩
  have hbdd : BddAbove T := ⟨N, fun m ⟨y, _, hm⟩ => by
    have := hle y
    rw [hm] at this
    exact_mod_cast this⟩
  obtain ⟨y, hy, hym⟩ := Nat.sSup_mem hT hbdd
  refine ⟨y, hy, fun y' hy' => ?_⟩
  obtain ⟨m, hm⟩ := hval y'
  rw [hm, hym]
  exact_mod_cast le_csSup hbdd ⟨y', hy', hm⟩

/-- **When the version space after a list of examples is nonempty and has finite multiclass
Littlestone dimension, at every instance some label is of maximal dimension: its restriction of the
version space is nonempty, and no nonempty restriction has a larger dimension.**

Source: derived here. -/
theorem exists_isMaximalLabel {S : List (X × Y)} (hS : (versionSpace C S).Nonempty)
    (hfin : multiclassLittlestoneDimension (versionSpace C S) < ⊤) (x : X) :
    ∃ y, IsMaximalLabel C S x y :=
  exists_max_restriction hS hfin x

/-- **For a nonempty label set, at every instance there is a label that is of maximal dimension
whenever some label is.**

Source: derived here. -/
theorem exists_standardOptimal_label [Nonempty Y] (C : ConceptClass X Y)
    (S : List (X × Y)) (x : X) :
    ∃ y, (∃ z, IsMaximalLabel C S x z) → IsMaximalLabel C S x y := by
  by_cases h : ∃ z, IsMaximalLabel C S x z
  · exact h.imp fun _ hz _ => hz
  · exact ⟨Nonempty.some inferInstance, fun h' => absurd h' h⟩

/-- **The standard optimal algorithm.** Predict a label whose restriction of the version space is
nonempty and has maximal multiclass Littlestone dimension among the nonempty restrictions, whenever
there is one, and an arbitrary label when there is none.

Source: N. Littlestone, *Learning Quickly When Irrelevant Attributes Abound: A New
Linear-Threshold Algorithm*, Machine Learning 2(4) (1988), in substance; A. Daniely, S. Sabato,
S. Ben-David and S. Shalev-Shwartz, *Multiclass Learnability and the ERM Principle*, Journal of
Machine Learning Research (2015), in substance. Introduced here, as notation: this definition. -/
noncomputable def standardOptimal [Nonempty Y] (C : ConceptClass X Y) :
    List (X × Y) → X → Y := fun S x =>
  (exists_standardOptimal_label C S x).choose

/-- **The standard optimal algorithm is of the standard optimal kind.**

Source: derived here. -/
theorem isStandardOptimal_standardOptimal [Nonempty Y] (C : ConceptClass X Y) :
    IsStandardOptimal C (standardOptimal C) := by
  intro S x h
  exact (exists_standardOptimal_label C S x).choose_spec h

-- A standard optimal learner stays one after its first example, for the concepts consistent with
-- that example.
private theorem IsStandardOptimal.cons {A : List (X × Y) → X → Y}
    (hA : IsStandardOptimal C A) (e : X × Y) :
    IsStandardOptimal {c ∈ C | c e.1 = e.2} (fun s => A (e :: s)) := by
  intro S x
  have h := hA (e :: S) x
  simp only [IsMaximalLabel, versionSpace_cons] at h ⊢
  exact h

-- A mistake of a standard optimal learner on a consistent label lowers the dimension.
private theorem add_one_le_of_ne {A : List (X × Y) → X → Y} (hA : IsStandardOptimal C A)
    (hfin : multiclassLittlestoneDimension C < ⊤) {x : X} {y : Y}
    (hy : {c ∈ C | c x = y}.Nonempty) (hpred : A [] x ≠ y) :
    multiclassLittlestoneDimension {c ∈ C | c x = y} + 1 ≤ multiclassLittlestoneDimension C := by
  have hC : (versionSpace C []).Nonempty := by
    obtain ⟨c, hc⟩ := hy
    exact ⟨c, by rw [versionSpace_nil]; exact hc.1⟩
  obtain ⟨hpne, hmax⟩ := hA [] x (exists_isMaximalLabel hC (by rwa [versionSpace_nil]) x)
  simp only [versionSpace_nil] at hpne hmax
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hfin.ne
  rw [← hn]
  have hyle : multiclassLittlestoneDimension {c ∈ C | c x = y} ≤ n :=
    hn ▸ multiclassLittlestoneDimension_mono fun c hc => hc.1
  rcases lt_or_eq_of_le hyle with hlt | heq
  · exact Order.add_one_le_of_lt hlt
  · exfalso
    have hp : (n : ℕ∞) ≤ multiclassLittlestoneDimension {c ∈ C | c x = A [] x} :=
      heq ▸ hmax y hy
    have hty := hasMistakeTree_of_le_multiclassLittlestoneDimension hy heq.ge
    have htp := hasMistakeTree_of_le_multiclassLittlestoneDimension hpne hp
    have := le_multiclassLittlestoneDimension
      (hasMistakeTree_succ_iff.2 ⟨x, A [] x, y, hpred, htp, hty⟩)
    rw [← hn] at this
    norm_cast at this
    omega

/-- **A learner of the standard optimal kind makes at most $\mathrm{Ldim}(C)$ mistakes on every
sequence realized by the class, when the dimension is finite.**

Source: N. Littlestone, *Learning Quickly When Irrelevant Attributes Abound: A New
Linear-Threshold Algorithm*, Machine Learning 2(4) (1988), in substance; A. Daniely, S. Sabato,
S. Ben-David and S. Shalev-Shwartz, *Multiclass Learnability and the ERM Principle*, Journal of
Machine Learning Research (2015), in substance. Derived here: this statement. -/
theorem mistakes_le_of_isStandardOptimal [DecidableEq Y] : ∀ (S : List (X × Y))
    {C : ConceptClass X Y} {A : List (X × Y) → X → Y}, IsStandardOptimal C A →
      (versionSpace C S).Nonempty → multiclassLittlestoneDimension C < ⊤ →
        (mistakes A S : ℕ∞) ≤ multiclassLittlestoneDimension C
  | [], _, A, _, _, _ => by simp [mistakes_nil]
  | e :: S, C, A, hA, hS, hfin => by
    have hle : multiclassLittlestoneDimension {c ∈ C | c e.1 = e.2} ≤
        multiclassLittlestoneDimension C :=
      multiclassLittlestoneDimension_mono fun c hc => hc.1
    rw [versionSpace_cons] at hS
    have ih := mistakes_le_of_isStandardOptimal S (hA.cons e) hS (lt_of_le_of_lt hle hfin)
    rw [mistakes_cons]
    by_cases hp : A [] e.1 = e.2
    · rw [ite_eq_left hp, zero_add]
      exact ih.trans hle
    · rw [ite_eq_right hp]
      have hne : {c ∈ C | c e.1 = e.2}.Nonempty := by
        obtain ⟨c, hc, -⟩ := hS
        exact ⟨c, hc⟩
      have key := add_one_le_of_ne hA hfin hne hp
      push_cast
      rw [add_comm]
      exact (add_le_add_left ih 1).trans key

/-- **Littlestone's theorem for arbitrary label sets: for a class $C$ of functions $X \to Y$ with
$Y$ nonempty, the optimal mistake bound of deterministic learners on the sequences realized by $C$
is the multiclass Littlestone dimension of $C$, both possibly infinite:**

$$\mathrm{opt}(C) = \mathrm{Ldim}(C).$$

Source: N. Littlestone, *Learning Quickly When Irrelevant Attributes Abound: A New
Linear-Threshold Algorithm*, Machine Learning 2(4) (1988), in substance; A. Daniely, S. Sabato,
S. Ben-David and S. Shalev-Shwartz, *Multiclass Learnability and the ERM Principle*, Journal of
Machine Learning Research (2015), in substance. -/
theorem optimalMistakeBound_eq [DecidableEq Y] [Nonempty Y] (C : ConceptClass X Y) :
    optimalMistakeBound C = multiclassLittlestoneDimension C := by
  apply le_antisymm
  · rcases eq_or_lt_of_le (le_top : multiclassLittlestoneDimension C ≤ ⊤) with htop | hfin
    · rw [htop]
      exact le_top
    · exact iInf_le_of_le (standardOptimal C) (iSup₂_le fun S hS =>
        mistakes_le_of_isStandardOptimal S (isStandardOptimal_standardOptimal C) hS hfin)
  · refine le_iInf fun A => iSup₂_le fun n hn => ?_
    obtain ⟨S, -, hS, hm⟩ := exists_mistakes_eq n hn A
    exact le_iSup₂_of_le S hS (by rw [hm])


/-- **For a nonempty label set, the standard optimal algorithm attains the optimal mistake bound:
the supremum over the sequences realized by the class of its number of mistakes is the optimal
mistake bound.**

Source: N. Littlestone, *Learning Quickly When Irrelevant Attributes Abound: A New
Linear-Threshold Algorithm*, Machine Learning 2(4) (1988), in substance; A. Daniely, S. Sabato,
S. Ben-David and S. Shalev-Shwartz, *Multiclass Learnability and the ERM Principle*, Journal of
Machine Learning Research (2015), in substance. Derived here: this statement. -/
theorem iSup_mistakes_standardOptimal [DecidableEq Y] [Nonempty Y] (C : ConceptClass X Y) :
    ⨆ (S : List (X × Y)) (_ : (versionSpace C S).Nonempty), (mistakes (standardOptimal C) S : ℕ∞) =
      optimalMistakeBound C := by
  apply le_antisymm
  · rw [optimalMistakeBound_eq]
    rcases eq_or_lt_of_le (le_top : multiclassLittlestoneDimension C ≤ ⊤) with htop | hfin
    · rw [htop]
      exact le_top
    · exact iSup₂_le fun S hS =>
        mistakes_le_of_isStandardOptimal S (isStandardOptimal_standardOptimal C) hS hfin
  · exact iInf_le _ (standardOptimal C)

end Cslib.MachineLearning.Littlestone
