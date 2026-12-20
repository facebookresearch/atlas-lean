/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Rel
public import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Representation relations of distributive functions

For a finite set `D`, a function `f : Set D → Set D` that distributes over binary unions is
determined by its values on `∅` and on singletons. `reprRel f` records these values as a relation
on `D` together with a new element `0`, and `interpRel` reads a function on subsets back from any
such relation. For finite `D` and functions that distribute over binary unions, reading back
`reprRel f` gives `f`, reading back a relational composite gives the composite function, and
membership in a composite of several such functions amounts to a path through the chained
relations. Preserving binary intersections instead is not enough; for finite `D`, a function that
preserves them is recovered from the representation relation of its complemented function.

## Implementation notes

The extra element `0` is `none` and an element `x` of `D` is `some x`, so a relation on
`D ∪ {0}` is a `SetRel (Option D) (Option D)`, and relations are composed with Mathlib's
`SetRel.comp` (`○`), which applies its left argument first. Subsets of `D` are `Set D`.
Distributivity is the hypothesis `∀ X Y, f (X ∪ Y) = f X ∪ f Y`, which leaves `f ∅` free.
The proofs go through the identity `f X = f ∅ ∪ ⋃ x ∈ X, f {x}`, obtained by induction on the
finite set `X`.

## References

- [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via Graph
  Reachability*, POPL 1995][reps1995precise].
-/

@[expose] public section

namespace Cslib.StaticAnalysis

open scoped SetRel

variable {D : Type*}

/-- **Representation relation of a function on subsets.** Let $D$ be a set, $0 \notin D$ a new
element and $f$ a function from the subsets of $D$ to the subsets of $D$. Its representation
relation $R_f \subseteq (D \cup \{0\}) \times (D \cup \{0\})$ consists of the pair $(0, 0)$, the
pairs $(0, y)$ with $y \in f(\emptyset)$, and the pairs $(x, y)$ with $x, y \in D$,
$y \in f(\{x\})$ and $y \notin f(\emptyset)$. It is read as a bipartite graph with an edge from
$u$ in one copy of $D \cup \{0\}$ to $v$ in another copy whenever $(u, v) \in R_f$.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via Graph
Reachability*, POPL 1995 (§3.1, Definition 3.1)][reps1995precise]. -/
def reprRel (f : Set D → Set D) : SetRel (Option D) (Option D) :=
  {(none, none)} ∪ {p | ∃ y ∈ f ∅, p = (none, some y)} ∪
    {p | ∃ x y, y ∈ f {x} ∧ y ∉ f ∅ ∧ p = (some x, some y)}

/-- **Interpretation of a relation as a function on subsets.** Let $D$ be a set and $0 \notin D$
a new element. A relation $R \subseteq (D \cup \{0\}) \times (D \cup \{0\})$ is read as the
function $[\![R]\!]$ from the subsets of $D$ to the subsets of $D$ given by
$[\![R]\!](X) = \bigl(\{y \mid (x, y) \in R \text{ for some } x \in X\} \cup
\{y \mid (0, y) \in R\}\bigr) \setminus \{0\}$.

Source: [T. Reps, S. Horwitz and M. Sagiv, *Precise Interprocedural Dataflow Analysis via Graph
Reachability*, POPL 1995 (§3.1, Definition 3.2)][reps1995precise]. -/
def interpRel (R : SetRel (Option D) (Option D)) (X : Set D) : Set D :=
  {y | (∃ x ∈ X, (some x, some y) ∈ R) ∨ (none, some y) ∈ R}

section Membership

variable {f : Set D → Set D} {R : SetRel (Option D) (Option D)} {X : Set D} {x y : D}

@[simp] theorem none_none_mem_reprRel (f : Set D → Set D) : (none, none) ∈ reprRel f :=
  Or.inl (Or.inl rfl)

@[simp] theorem none_some_mem_reprRel : (none, some y) ∈ reprRel f ↔ y ∈ f ∅ := by
  simp [reprRel]

@[simp] theorem some_some_mem_reprRel :
    (some x, some y) ∈ reprRel f ↔ y ∈ f {x} ∧ y ∉ f ∅ := by
  simp [reprRel]

@[simp] theorem some_none_notMem_reprRel : (some x, none) ∉ reprRel f := by
  simp [reprRel]

@[simp] theorem mem_interpRel :
    y ∈ interpRel R X ↔ (∃ x ∈ X, (some x, some y) ∈ R) ∨ (none, some y) ∈ R :=
  Iff.rfl

end Membership

/-- **A distributive function is determined by its values on the empty set and on singletons.**
Let $D$ be a finite set and $f$ a function from the subsets of $D$ to the subsets of $D$ with
$f(X \cup Y) = f(X) \cup f(Y)$ for all $X, Y \subseteq D$. Then
$f(X) = f(\emptyset) \cup \bigcup_{x \in X} f(\{x\})$ for every $X \subseteq D$.

Source: derived here. -/
theorem apply_eq_union_biUnion_singleton [Finite D] {f : Set D → Set D}
    (hf : ∀ X Y, f (X ∪ Y) = f X ∪ f Y) (X : Set D) : f X = f ∅ ∪ ⋃ x ∈ X, f {x} := by
  induction X, X.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert a s _ _ ih =>
    have hins : f (insert a s) = f {a} ∪ f s := by rw [Set.insert_eq, hf]
    rw [hins, ih, Set.biUnion_insert, Set.union_left_comm]

-- For `f` distributive over binary unions on a finite `D`, the image of `X ∪ {0}` under `R_f`
-- is `f X ∪ {0}`: the core of the three theorems below.
theorem image_reprRel [Finite D] {f : Set D → Set D} (hf : ∀ X Y, f (X ∪ Y) = f X ∪ f Y)
    (X : Set D) : (reprRel f).image (insert none (some '' X)) = insert none (some '' f X) := by
  ext (_ | y)
  · simp only [SetRel.mem_image, Set.mem_insert_iff, true_or, iff_true]
    exact ⟨none, Or.inl rfl, none_none_mem_reprRel f⟩
  · rw [apply_eq_union_biUnion_singleton hf X]
    by_cases h : y ∈ f ∅ <;> simp [h]

-- `[[R]] X` is the part in `D` of the image of `X ∪ {0}` under `R`.
theorem interpRel_eq_preimage_image (R : SetRel (Option D) (Option D)) (X : Set D) :
    interpRel R X = some ⁻¹' R.image (insert none (some '' X)) := by
  ext y
  simp [or_comm]

/-- **A distributive function is the interpretation of its representation relation.** Let $D$ be
a finite set, $0 \notin D$ a new element and $f$ a function from the subsets of $D$ to the
subsets of $D$ with $f(X \cup Y) = f(X) \cup f(Y)$ for all $X, Y \subseteq D$. Then
$[\![R_f]\!] = f$. Here $R_f \subseteq (D \cup \{0\}) \times (D \cup \{0\})$ consists of
$(0, 0)$, the pairs $(0, y)$ with $y \in f(\emptyset)$ and the pairs $(x, y)$ with $x, y \in D$,
$y \in f(\{x\})$ and $y \notin f(\emptyset)$, and a relation $R$ on $D \cup \{0\}$ is read as the
function $[\![R]\!](X) = \{y \in D \mid (0, y) \in R \text{ or } (x, y) \in R \text{ for some }
x \in X\}$.

Source: derived here. -/
theorem interpRel_reprRel [Finite D] {f : Set D → Set D} (hf : ∀ X Y, f (X ∪ Y) = f X ∪ f Y) :
    interpRel (reprRel f) = f := by
  funext X
  rw [interpRel_eq_preimage_image, image_reprRel hf]
  ext y
  simp

/-- **Composing representation relations composes the functions.** Let $D$ be a finite set,
$0 \notin D$ a new element and $f, g$ functions from the subsets of $D$ to the subsets of $D$
with $f(X \cup Y) = f(X) \cup f(Y)$ and $g(X \cup Y) = g(X) \cup g(Y)$ for all
$X, Y \subseteq D$. Then $[\![R_f ; R_g]\!] = g \circ f$, where $R_f ; R_g$ is the relational
composite, which contains $(u, w)$ exactly when $(u, v) \in R_f$ and $(v, w) \in R_g$ for some
$v \in D \cup \{0\}$. Here $R_f$ consists of $(0, 0)$, the pairs $(0, y)$ with
$y \in f(\emptyset)$ and the pairs $(x, y)$ with $x, y \in D$, $y \in f(\{x\})$ and
$y \notin f(\emptyset)$, likewise $R_g$, and a relation $R$ on $D \cup \{0\}$ is read as the
function $[\![R]\!](X) = \{y \in D \mid (0, y) \in R \text{ or } (x, y) \in R \text{ for some }
x \in X\}$.

Source: derived here. -/
theorem interpRel_reprRel_comp [Finite D] {f g : Set D → Set D}
    (hf : ∀ X Y, f (X ∪ Y) = f X ∪ f Y) (hg : ∀ X Y, g (X ∪ Y) = g X ∪ g Y) :
    interpRel (reprRel f ○ reprRel g) = g ∘ f := by
  funext X
  rw [interpRel_eq_preimage_image, SetRel.image_comp, image_reprRel hf, image_reprRel hg]
  ext y
  simp

/-- **Composites of distributive functions as paths through representation relations.**
Let $D$ be a finite set, $0 \notin D$ a new element and $f_1, \dots, f_k$ ($k \ge 0$) functions
from the subsets of $D$ to the subsets of $D$ with $f_i(X \cup Y) = f_i(X) \cup f_i(Y)$ for all
$i$ and all $X, Y \subseteq D$, given as the list $[f_1, \dots, f_k]$ and applied from left to
right, so that their composite is $f_k \circ \dots \circ f_1$, the identity when $k = 0$. Chain
the representation relations into layers $0, 1, \dots, k$, each a copy of $D \cup \{0\}$, with an
edge from $u$ in layer $i - 1$ to $v$ in layer $i$ whenever $(u, v) \in R_{f_i}$, where $R_{f_i}$
consists of $(0, 0)$, the pairs $(0, y)$ with $y \in f_i(\emptyset)$ and the pairs $(x, y)$ with
$x, y \in D$, $y \in f_i(\{x\})$ and $y \notin f_i(\emptyset)$. Then for all $X \subseteq D$ and
$y \in D$, $y \in (f_k \circ \dots \circ f_1)(X)$ if and only if there is a path from a node of
$X \cup \{0\}$ in layer $0$ to $y$ in layer $k$, that is, there are
$z_0, \dots, z_k \in D \cup \{0\}$ with $z_0 \in X \cup \{0\}$, $z_k = y$ and
$(z_{i-1}, z_i) \in R_{f_i}$ for $1 \le i \le k$.

Source: derived here. -/
theorem mem_foldl_iff_exists_path [Finite D] {fs : List (Set D → Set D)}
    (hfs : ∀ f ∈ fs, ∀ X Y, f (X ∪ Y) = f X ∪ f Y) (X : Set D) (y : D) :
    y ∈ fs.foldl (fun S f => f S) X ↔
      ∃ z : Fin (fs.length + 1) → Option D, z 0 ∈ insert none (some '' X) ∧
        z (Fin.last fs.length) = some y ∧
        ∀ i : Fin fs.length, (z i.castSucc, z i.succ) ∈ reprRel fs[i] := by
  suffices key : ∀ w : Option D, w ∈ insert none (some '' fs.foldl (fun S f => f S) X) ↔
      ∃ z : Fin (fs.length + 1) → Option D, z 0 ∈ insert none (some '' X) ∧
        z (Fin.last fs.length) = w ∧
        ∀ i : Fin fs.length, (z i.castSucc, z i.succ) ∈ reprRel fs[i] by
    rw [← key]
    simp
  induction fs generalizing X with
  | nil =>
    intro w
    refine ⟨fun hw => ⟨fun _ => w, hw, rfl, fun i => i.elim0⟩, ?_⟩
    rintro ⟨z, hz, rfl, -⟩
    exact hz
  | cons f fs ih =>
    intro w
    have hf := hfs f List.mem_cons_self
    rw [List.foldl_cons, ih (fun g hg => hfs g (List.mem_cons_of_mem f hg)) (f X) w,
      ← image_reprRel hf X]
    constructor
    · rintro ⟨z, ⟨a, ha, haz⟩, hlast, hedge⟩
      refine ⟨Fin.cons a z, ha, ?_, Fin.cases ?_ fun i => ?_⟩
      · simpa [← Fin.succ_last] using hlast
      · simpa using haz
      · simpa [← Fin.succ_castSucc] using hedge i
    · rintro ⟨z, hz, hlast, hedge⟩
      refine ⟨Fin.tail z, ⟨z 0, hz, ?_⟩, ?_, fun i => ?_⟩
      · simpa [Fin.tail] using hedge 0
      · rw [Fin.tail, Fin.succ_last]
        exact hlast
      · exact hedge i.succ

/-- **Size of a representation relation.** Let $D$ be a finite set with $|D|$ elements,
$0 \notin D$ a new element and $f$ any function from the subsets of $D$ to the subsets of $D$.
Its representation relation $R_f \subseteq (D \cup \{0\}) \times (D \cup \{0\})$, which consists
of $(0, 0)$, the pairs $(0, y)$ with $y \in f(\emptyset)$ and the pairs $(x, y)$ with
$x, y \in D$, $y \in f(\{x\})$ and $y \notin f(\emptyset)$, has at most $(|D| + 1)^2$ elements.

Source: derived here. -/
theorem ncard_reprRel_le [Finite D] (f : Set D → Set D) :
    (reprRel f).ncard ≤ (Nat.card D + 1) ^ 2 :=
  calc (reprRel f).ncard ≤ Nat.card (Option D × Option D) := Set.ncard_le_card _
    _ = (Nat.card D + 1) ^ 2 := by rw [Nat.card_prod, Finite.card_option, sq]

/-- **Preserving binary intersections does not suffice.** Let $a \ne b$ be elements of a set
$D$, for instance of $D = \{a, b\}$, and let $f$ be the function from the subsets of $D$ to the
subsets of $D$ with $f(D) = \{a\}$ and $f(X) = \emptyset$ for $X \ne D$. Then
$f(X \cap Y) = f(X) \cap f(Y)$ for all $X, Y \subseteq D$, but $[\![R_f]\!](D) = \emptyset$ and
$[\![R_f]\!] \ne f$. Here $0 \notin D$ is a new element, $R_f$ consists of $(0, 0)$, the pairs
$(0, y)$ with $y \in f(\emptyset)$ and the pairs $(x, y)$ with $x, y \in D$, $y \in f(\{x\})$ and
$y \notin f(\emptyset)$, and a relation $R$ on $D \cup \{0\}$ is read as the function
$[\![R]\!](X) = \{y \in D \mid (0, y) \in R \text{ or } (x, y) \in R \text{ for some }
x \in X\}$.

Source: derived here. -/
theorem inter_preserving_interpRel_reprRel_univ_eq_empty {a b : D} (hab : a ≠ b)
    {f : Set D → Set D} (huniv : f Set.univ = {a}) (hne : ∀ X ≠ Set.univ, f X = ∅) :
    (∀ X Y, f (X ∩ Y) = f X ∩ f Y) ∧ interpRel (reprRel f) Set.univ = ∅ ∧
      interpRel (reprRel f) ≠ f := by
  have : Nonempty D := ⟨a⟩
  have hempty : f ∅ = ∅ := hne ∅ Set.empty_ne_univ
  have hsingle (x : D) : f {x} = ∅ := by
    refine hne {x} fun h => hab ?_
    have ha : a ∈ ({x} : Set D) := h ▸ Set.mem_univ a
    have hb : b ∈ ({x} : Set D) := h ▸ Set.mem_univ b
    rw [Set.mem_singleton_iff] at ha hb
    rw [ha, hb]
  have hinterp : interpRel (reprRel f) Set.univ = ∅ := by
    ext y
    simp [hempty, hsingle]
  refine ⟨fun X Y => ?_, hinterp, fun h => ?_⟩
  · by_cases hX : X = Set.univ
    · by_cases hY : Y = Set.univ
      · simp [hX, hY, huniv]
      · rw [hne Y hY, Set.inter_empty, hne _ fun h => hY (Set.eq_univ_of_univ_subset
          (h ▸ Set.inter_subset_right))]
    · rw [hne X hX, Set.empty_inter, hne _ fun h => hX (Set.eq_univ_of_univ_subset
        (h ▸ Set.inter_subset_left))]
  · have h' := congrFun h Set.univ
    rw [hinterp, huniv] at h'
    exact Set.singleton_ne_empty a h'.symm

/-- **Functions that preserve intersections are represented through complements.** Let $D$ be
a finite set, $0 \notin D$ a new element and $f$ a function from the subsets of $D$ to the
subsets of $D$ with $f(X \cap Y) = f(X) \cap f(Y)$ for all $X, Y \subseteq D$, and let
$f^{c}(Y) = D \setminus f(D \setminus Y)$ be its complemented function. Then
$f(X) = D \setminus [\![R_{f^{c}}]\!](D \setminus X)$ for every $X \subseteq D$. Here
$R_{f^{c}}$ consists of $(0, 0)$, the pairs $(0, y)$ with $y \in f^{c}(\emptyset)$ and the pairs
$(x, y)$ with $x, y \in D$, $y \in f^{c}(\{x\})$ and $y \notin f^{c}(\emptyset)$, and a relation
$R$ on $D \cup \{0\}$ is read as the function
$[\![R]\!](X) = \{y \in D \mid (0, y) \in R \text{ or } (x, y) \in R \text{ for some }
x \in X\}$.

Source: derived here. -/
theorem compl_interpRel_reprRel_compl [Finite D] {f : Set D → Set D}
    (hf : ∀ X Y, f (X ∩ Y) = f X ∩ f Y) (X : Set D) :
    (interpRel (reprRel fun Y => (f Yᶜ)ᶜ) Xᶜ)ᶜ = f X := by
  rw [interpRel_reprRel fun Y Z => by rw [Set.compl_union, hf, Set.compl_inter]]
  simp

end Cslib.StaticAnalysis
