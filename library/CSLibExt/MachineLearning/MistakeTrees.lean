/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.List.TakeDrop

/-!
# Mistake trees and the multiclass Littlestone dimension

For a class $C$ of functions $X \to Y$, a complete mistake tree of depth $d$ has at each internal
node an instance $x$ and two distinct labels $y_0 \ne y_1$; $C$ realizes it when every one of its
$2^d$ root-to-leaf paths is realized by some $c \in C$, which gives the instance of each node on the
path the label of the branch the path takes there. The multiclass Littlestone dimension
$\mathrm{Ldim}(C) \in \mathbb{N} \cup \{\infty\}$ is the supremum of the depths of the complete
mistake trees realized by $C$, with $\mathrm{Ldim}(\emptyset) = 0$.

**Setting.** As for the Boolean Littlestone trees of `InfiniteLittlestoneTrees`, the nodes are
indexed by the binary words shorter than $d$, a word recording the branches from the root; a
path is a binary word of length at most $d$, the shorter ones being prefixes of root-to-leaf
paths. The label type is arbitrary, of any cardinality.

* `IsMistakeTree`, `HasMistakeTree`, `multiclassLittlestoneDimension`: mistake trees, their
  existence, and the dimension.
* `hasMistakeTree_zero_iff`, `hasMistakeTree_succ_iff`: a tree of depth $0$ exists exactly for a
  nonempty class, and a tree of depth $n + 1$ is a root instance with two distinct labels and
  trees of depth $n$ for the two restrictions of the class.
* `HasMistakeTree.mono`, `HasMistakeTree.of_le`, `multiclassLittlestoneDimension_mono`:
  monotonicity in the class and in the depth.
* `le_multiclassLittlestoneDimension`, `multiclassLittlestoneDimension_le_iff`,
  `hasMistakeTree_of_le_multiclassLittlestoneDimension`, `multiclassLittlestoneDimension_empty`:
  the dimension and the depths of trees.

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

/-- **A complete mistake tree of depth $d$ realized by a class.** For a class $C$ of functions
$X \to Y$, nodes indexed by the binary words of length less than $d$, an instance at each node and
two distinct labels at each node, one for each branch: every binary word of length at most $d$, read
as a path from the root, is realized by some $c \in C$, which gives the instance of each node of the
path the label of the branch taken there.

Source: A. Daniely, S. Sabato, S. Ben-David and S. Shalev-Shwartz, *Multiclass Learnability and
the ERM Principle*, Journal of Machine Learning Research (2015), in substance; N. Littlestone,
*Learning Quickly When Irrelevant Attributes Abound: A New Linear-Threshold Algorithm*, Machine
Learning 2(4) (1988), in substance, for two labels. Introduced here, as notation: this
definition. -/
def IsMistakeTree (C : ConceptClass X Y) (d : ℕ) (x : {u : List Bool // u.length < d} → X)
    (lab : {u : List Bool // u.length < d} → Bool → Y) : Prop :=
  (∀ u, lab u false ≠ lab u true) ∧
    ∀ (y : List Bool) (hy : y.length ≤ d), ∃ c ∈ C, ∀ k : Fin y.length,
      c (x ⟨y.take k, by have := k.isLt; simp only [List.length_take]; omega⟩) =
        lab ⟨y.take k, by have := k.isLt; simp only [List.length_take]; omega⟩ y[k]

/-- **A class of functions $X \to Y$ realizes some complete mistake tree of depth $d$.**

Source: A. Daniely, S. Sabato, S. Ben-David and S. Shalev-Shwartz, *Multiclass Learnability and
the ERM Principle*, Journal of Machine Learning Research (2015), in substance. Introduced here,
as notation: this definition. -/
def HasMistakeTree (C : ConceptClass X Y) (d : ℕ) : Prop :=
  ∃ x lab, IsMistakeTree C d x lab

/-- **The multiclass Littlestone dimension of a class of functions $X \to Y$.** The supremum, in the
natural numbers extended by $\infty$, of the depths of the complete mistake trees realized by the
class; it is $0$ for the empty class.

Source: A. Daniely, S. Sabato, S. Ben-David and S. Shalev-Shwartz, *Multiclass Learnability and
the ERM Principle*, Journal of Machine Learning Research (2015), in substance. Introduced here,
as notation: this definition. -/
noncomputable def multiclassLittlestoneDimension (C : ConceptClass X Y) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : HasMistakeTree C n), (n : ℕ∞)

variable {C C' : ConceptClass X Y}

/-- **A mistake tree realized by a class is realized by every larger class.**

Source: derived here. -/
theorem HasMistakeTree.mono (hCC' : C ⊆ C') {d : ℕ} (h : HasMistakeTree C d) :
    HasMistakeTree C' d := by
  obtain ⟨x, lab, hlab, hx⟩ := h
  exact ⟨x, lab, hlab, fun y hy => (hx y hy).imp fun c hc => ⟨hCC' hc.1, hc.2⟩⟩

/-- **A mistake tree of depth $0$ is realized exactly by a nonempty class.**

Source: derived here. -/
theorem hasMistakeTree_zero_iff : HasMistakeTree C 0 ↔ C.Nonempty := by
  constructor
  · rintro ⟨x, lab, -, hx⟩
    obtain ⟨c, hc, -⟩ := hx [] le_rfl
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun u => absurd u.2 (Nat.not_lt_zero _), fun u => absurd u.2 (Nat.not_lt_zero _),
      fun u => absurd u.2 (Nat.not_lt_zero _), fun y hy => ⟨c, hc, fun k => ?_⟩⟩
    have : y.length = 0 := Nat.le_zero.1 hy
    exact absurd k.isLt (by omega)

/-- **A class realizes a mistake tree of depth $n + 1$ exactly when, for some instance $r$ and two
distinct labels $y_0 \ne y_1$, the functions of the class with value $y_0$ at $r$ and those with
value $y_1$ at $r$ each realize a mistake tree of depth $n$.**

Source: derived here. -/
theorem hasMistakeTree_succ_iff {n : ℕ} :
    HasMistakeTree C (n + 1) ↔ ∃ r : X, ∃ y₀ y₁ : Y, y₀ ≠ y₁ ∧
      HasMistakeTree {c ∈ C | c r = y₀} n ∧ HasMistakeTree {c ∈ C | c r = y₁} n := by
  constructor
  · rintro ⟨x, lab, hlab, hx⟩
    have hc : ∀ (b : Bool) (u : {u : List Bool // u.length < n}), (b :: u.1).length < n + 1 :=
      fun b u => by simp [u.2]
    have hsub : ∀ b : Bool, HasMistakeTree {c ∈ C | c (x ⟨[], by simp⟩) = lab ⟨[], by simp⟩ b} n :=
      fun b => by
        refine ⟨fun u => x ⟨b :: u.1, hc b u⟩, fun u => lab ⟨b :: u.1, hc b u⟩,
          fun u => hlab _, fun y hy => ?_⟩
        obtain ⟨c, hcC, hval⟩ := hx (b :: y) (by simp [hy])
        exact ⟨c, ⟨hcC, hval ⟨0, by simp⟩⟩, fun k => hval ⟨k.val + 1, by simp⟩⟩
    exact ⟨_, _, _, hlab _, hsub false, hsub true⟩
  · rintro ⟨r, y₀, y₁, hne, ⟨x₀, lab₀, hlab₀, hx₀⟩, ⟨x₁, lab₁, hlab₁, hx₁⟩⟩
    have hlen : ∀ u : {u : List Bool // u.length < n + 1}, u.1 ≠ [] → u.1.tail.length < n :=
      fun u hu => by
        have := List.length_pos_iff.2 hu
        have := u.2
        rw [List.length_tail]
        omega
    let x : {u : List Bool // u.length < n + 1} → X := fun u =>
      if hu : u.1 = [] then r else
        cond (u.1.head hu) (x₁ ⟨u.1.tail, hlen u hu⟩) (x₀ ⟨u.1.tail, hlen u hu⟩)
    let lab : {u : List Bool // u.length < n + 1} → Bool → Y := fun u b =>
      if hu : u.1 = [] then cond b y₁ y₀ else
        cond (u.1.head hu) (lab₁ ⟨u.1.tail, hlen u hu⟩ b) (lab₀ ⟨u.1.tail, hlen u hu⟩ b)
    have hcons : ∀ {b : Bool} {v : List Bool}, (b :: v).length < n + 1 → v.length < n :=
      fun {b v} p => by simpa using p
    have hxroot : ∀ p, x ⟨[], p⟩ = r := fun p => dite_eq_left_of_eq_true (eq_self _)
    have hlroot : ∀ p b, lab ⟨[], p⟩ b = cond b y₁ y₀ := fun p b => by simp [lab]
    have hxstep : ∀ (b : Bool) (v : List Bool) p,
        x ⟨b :: v, p⟩ = cond b (x₁ ⟨v, hcons p⟩) (x₀ ⟨v, hcons p⟩) := fun b v p => by
      simp only [x, List.cons_ne_nil, dite_false, List.head_cons, List.tail_cons]
    have hlstep : ∀ (b : Bool) (v : List Bool) p c,
        lab ⟨b :: v, p⟩ c = cond b (lab₁ ⟨v, hcons p⟩ c) (lab₀ ⟨v, hcons p⟩ c) :=
      fun b v p c => by
        simp only [lab, List.cons_ne_nil, dite_false, List.head_cons, List.tail_cons]
    refine ⟨x, lab, fun u => ?_, fun y hy => ?_⟩
    · obtain ⟨u, hu⟩ := u
      cases u with
      | nil => rw [hlroot, hlroot]; exact hne
      | cons b v =>
        rw [hlstep, hlstep]
        cases b
        · exact hlab₀ _
        · exact hlab₁ _
    · cases y with
      | nil =>
        obtain ⟨c, hcC, -⟩ := hx₀ [] (Nat.zero_le _)
        exact ⟨c, hcC.1, fun k => absurd k.isLt (by simp)⟩
      | cons b w =>
        have hw : w.length ≤ n := by simpa using hy
        cases b with
        | false =>
          obtain ⟨c, ⟨hcC, hr⟩, hval⟩ := hx₀ w hw
          refine ⟨c, hcC, fun k => ?_⟩
          rcases k with ⟨_ | j, hj⟩
          · simpa [hxroot, hlroot] using hr
          · have := hval ⟨j, by simpa using hj⟩
            simpa [hxstep, hlstep] using this
        | true =>
          obtain ⟨c, ⟨hcC, hr⟩, hval⟩ := hx₁ w hw
          refine ⟨c, hcC, fun k => ?_⟩
          rcases k with ⟨_ | j, hj⟩
          · simpa [hxroot, hlroot] using hr
          · have := hval ⟨j, by simpa using hj⟩
            simpa [hxstep, hlstep] using this

/-- **A class that realizes a mistake tree of depth $n$ realizes one of every depth at most $n$.**

Source: derived here. -/
theorem HasMistakeTree.of_le : ∀ {m n : ℕ} {C : ConceptClass X Y}, m ≤ n → HasMistakeTree C n →
    HasMistakeTree C m
  | 0, n, C, _, h => by
    obtain ⟨x, lab, -, hx⟩ := h
    obtain ⟨c, hc, -⟩ := hx [] (Nat.zero_le _)
    exact hasMistakeTree_zero_iff.2 ⟨c, hc⟩
  | m + 1, 0, _, hmn, _ => absurd hmn (by omega)
  | m + 1, n + 1, _, hmn, h => by
    obtain ⟨r, y₀, y₁, hne, h₀, h₁⟩ := hasMistakeTree_succ_iff.1 h
    exact hasMistakeTree_succ_iff.2
      ⟨r, y₀, y₁, hne, h₀.of_le (by omega), h₁.of_le (by omega)⟩

/-- **The depth of a realized mistake tree is at most the multiclass Littlestone dimension.**

Source: derived here. -/
theorem le_multiclassLittlestoneDimension {n : ℕ} (h : HasMistakeTree C n) :
    (n : ℕ∞) ≤ multiclassLittlestoneDimension C :=
  le_iSup₂_of_le n h le_rfl

/-- **The multiclass Littlestone dimension is at most $n$ exactly when no mistake tree of depth
$n + 1$ is realized.**

Source: derived here. -/
theorem multiclassLittlestoneDimension_le_iff {n : ℕ} :
    multiclassLittlestoneDimension C ≤ n ↔ ¬ HasMistakeTree C (n + 1) := by
  constructor
  · intro hle htree
    have := (le_multiclassLittlestoneDimension htree).trans hle
    norm_cast at this
    omega
  · intro hno
    refine iSup₂_le fun m hm => ?_
    by_contra hlt
    have : n + 1 ≤ m := by
      have : n < m := by exact_mod_cast not_le.mp hlt
      omega
    exact hno (hm.of_le this)

/-- **A nonempty class realizes a mistake tree of every depth $k$ at most its multiclass Littlestone
dimension.**

Source: derived here. -/
theorem hasMistakeTree_of_le_multiclassLittlestoneDimension (hC : C.Nonempty) {k : ℕ}
    (hk : (k : ℕ∞) ≤ multiclassLittlestoneDimension C) : HasMistakeTree C k := by
  cases k with
  | zero => exact hasMistakeTree_zero_iff.2 hC
  | succ j =>
    by_contra hno
    have := hk.trans (multiclassLittlestoneDimension_le_iff.2 hno)
    norm_cast at this
    omega

/-- **The multiclass Littlestone dimension is monotone in the class.**

Source: derived here. -/
theorem multiclassLittlestoneDimension_mono (hCC' : C ⊆ C') :
    multiclassLittlestoneDimension C ≤ multiclassLittlestoneDimension C' :=
  iSup₂_le fun _ hn => le_multiclassLittlestoneDimension (hn.mono hCC')


/-- **The empty class has multiclass Littlestone dimension $0$.**

Source: derived here. -/
theorem multiclassLittlestoneDimension_empty :
    multiclassLittlestoneDimension (∅ : ConceptClass X Y) = 0 :=
  le_antisymm (iSup₂_le fun n hn => by
    obtain ⟨c, hc⟩ := hasMistakeTree_zero_iff.1 (hn.of_le (Nat.zero_le n))
    exact hc.elim) zero_le

end Cslib.MachineLearning.Littlestone
