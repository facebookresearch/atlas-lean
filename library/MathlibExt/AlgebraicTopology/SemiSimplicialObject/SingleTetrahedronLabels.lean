/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.SingleTetrahedronFaces
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

/-! # Face labels of the one-tetrahedron three-sphere -/
public noncomputable section

open Function CategoryTheory Set
namespace SingleTetrahedron
local notation "Emb" k:arg => Fin (k + 1) ↪o Fin 4
local notation "skip" j:arg => Fin.succAboveOrderEmb j
private def vertexRep {k : ℕ} (i : Fin (k + 1)) : Fin 1 ↪o Fin (k + 1) :=
  OrderEmbedding.ofStrictMono (fun _ ↦ i) (by intro x y h; omega)

private def edgeRep {k : ℕ} (i j : Fin (k + 1)) (lt : i < j) :
    Fin 2 ↪o Fin (k + 1) :=
  OrderEmbedding.ofStrictMono ![i, j]
    (by
      intro x y h
      fin_cases x <;> fin_cases y <;>
        first
        | exact lt
        | exact False.elim (by simp_all))

/-- **The vertex label $A$.**

`vertexA` is the label in `Cell 0` of the vertex $0$ (equal to that of the vertex $1$).

Source: Derived here for the construction posed as an exercise in A. Hatcher,
*Algebraic Topology*, online edition, §2.1, Exercise 7, printed p. 131. -/
def vertexA : Cell 0 :=
  project (vertexRep 0)

/-- **The vertex label $B$.**

`vertexB` is the label in `Cell 0` of the vertex $2$ (equal to that of the vertex $3$).

Source: Derived here for the construction posed as an exercise in A. Hatcher,
*Algebraic Topology*, online edition, §2.1, Exercise 7, printed p. 131. -/
def vertexB : Cell 0 :=
  project (vertexRep 2)

/-- **The edge label $a$.**

`loopA` is the label in `Cell 1` of the ordered edge $01$.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
*Algebraic Topology*, online edition, §2.1, Exercise 7, printed p. 131. -/
def loopA : Cell 1 :=
  project (edgeRep 0 1 (by decide))

/-- **The edge label $e$.**

`bridge` is the label in `Cell 1` of the ordered edge $02$ (equal to those of $03$, $12$
and $13$).

Source: Derived here for the construction posed as an exercise in A. Hatcher,
*Algebraic Topology*, online edition, §2.1, Exercise 7, printed p. 131. -/
def bridge : Cell 1 :=
  project (edgeRep 0 2 (by decide))

/-- **The edge label $b$.**

`loopB` is the label in `Cell 1` of the ordered edge $23$.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
*Algebraic Topology*, online edition, §2.1, Exercise 7, printed p. 131. -/
def loopB : Cell 1 :=
  project (edgeRep 2 3 (by decide))

/-- **The triangle label $L$.**

`faceA` is the label in `Cell 2` of the ordered face $012$ (equal to that of $013$).

Source: Derived here for the construction posed as an exercise in A. Hatcher,
*Algebraic Topology*, online edition, §2.1, Exercise 7, printed p. 131. -/
def faceA : Cell 2 :=
  project (skip (3 : Fin 4))

/-- **The triangle label $R$.**

`faceB` is the label in `Cell 2` of the ordered face $023$ (equal to that of $123$).

Source: Derived here for the construction posed as an exercise in A. Hatcher,
*Algebraic Topology*, online edition, §2.1, Exercise 7, printed p. 131. -/
def faceB : Cell 2 :=
  project (skip (1 : Fin 4))

private lemma rep_ext {k : ℕ} {e f : Emb k} (eq : ∀ i, e i = f i) : e = f :=
  RelEmbedding.ext eq

private lemma left_glue {k : ℕ} (e : Fin (k + 1) ↪o Fin 3) :
    project (e.trans (skip (0 : Fin 4))) = project (e.trans (skip (1 : Fin 4))) :=
  Quot.sound (Pair.first e)

private lemma right_glue {k : ℕ} (e : Fin (k + 1) ↪o Fin 3) :
    project (e.trans (skip (2 : Fin 4))) = project (e.trans (skip (3 : Fin 4))) :=
  Quot.sound (Pair.last e)

private lemma v1 : project (vertexRep (1 : Fin 4)) = vertexA :=
  left_glue (vertexRep 0)

private lemma v3 : project (vertexRep (3 : Fin 4)) = vertexB :=
  right_glue (vertexRep 2)

private lemma e12 : project (edgeRep (1 : Fin 4) 2 (by decide)) = bridge := by
  have h := left_glue (edgeRep (0 : Fin 3) 1 (by decide))
  convert h using 1 <;> apply congrArg project <;> apply rep_ext <;> intro i <;>
      fin_cases i <;>
    rfl

private lemma e03 : project (edgeRep (0 : Fin 4) 3 (by decide)) = bridge := by
  have h := right_glue (edgeRep (0 : Fin 3) 2 (by decide))
  convert h using 1 <;> apply congrArg project <;> apply rep_ext <;> intro i <;>
      fin_cases i <;>
    rfl

private lemma e13 : project (edgeRep (1 : Fin 4) 3 (by decide)) = bridge := by
  refine Eq.trans ?_ e03; have h := left_glue (edgeRep (0 : Fin 3) 2 (by decide))
  convert h using 1 <;> apply congrArg project <;> apply rep_ext <;> intro i <;>
      fin_cases i <;>
    rfl

private lemma f0 : project (skip (0 : Fin 4)) = faceB :=
  left_glue (.refl _)

private lemma f2 : project (skip (2 : Fin 4)) = faceA :=
  right_glue (.refl _)

private lemma enumEdges :
    ∀ f : Fin 2 → Fin 4,
      f 0 < f 1 →
        f = ![0, 1] ∨
          f = ![0, 2] ∨ f = ![0, 3] ∨ f = ![1, 2] ∨ f = ![1, 3] ∨ f = ![2, 3] :=
  by decide

private lemma enumFaces :
    ∀ f : Fin 3 → Fin 4, f 0 < f 1 → f 1 < f 2 → ∃ i : Fin 4, f = i.succAbove := by
  decide

private lemma enumTop :
    ∀ f : Fin 4 → Fin 4, f 0 < f 1 → f 1 < f 2 → f 2 < f 3 → f = id := by
  intro f a b c; have ub : (f 3).val < 4 := (f 3).isLt; funext i
  fin_cases i <;> apply Fin.ext
  · change (f 0).val = 0; omega
  · change (f 1).val = 1; omega
  · change (f 2).val = 2; omega
  · change (f 3).val = 3; omega

lemma vertices (c : Cell 0) : c = vertexA ∨ c = vertexB := by
  obtain ⟨e, rfl⟩ := project_onto _ c
  have eq : e = vertexRep (e 0) := rep_ext (fun i ↦ by fin_cases i; rfl); rw [eq]
  generalize e 0 = j; fin_cases j
  · exact .inl rfl
  · exact .inl v1
  · exact .inr rfl
  · exact .inr v3

lemma edges (c : Cell 1) : c = loopA ∨ c = bridge ∨ c = loopB := by
  obtain ⟨e, rfl⟩ := project_onto _ c
  rcases enumEdges e (e.strictMono (by decide)) with h | h | h | h | h | h
  · left; apply congrArg project; exact rep_ext (congrFun h)
  · right; left; apply congrArg project; exact rep_ext (congrFun h)
  · right; left
    exact
      (congrArg project (rep_ext (f := edgeRep 0 3 (by decide)) (congrFun h))).trans
        e03
  · right; left
    exact
      (congrArg project (rep_ext (f := edgeRep 1 2 (by decide)) (congrFun h))).trans
        e12
  · right; left
    exact
      (congrArg project (rep_ext (f := edgeRep 1 3 (by decide)) (congrFun h))).trans
        e13
  · right; right; apply congrArg project; exact rep_ext (congrFun h)

lemma triangles (c : Cell 2) : c = faceA ∨ c = faceB := by
  obtain ⟨e, rfl⟩ := project_onto _ c
  obtain ⟨i, h⟩ := enumFaces e (e.strictMono (by decide)) (e.strictMono (by decide))
  rw [rep_ext (f := skip i) (congrFun h)]; fin_cases i
  · exact .inr f0
  · exact .inr rfl
  · exact .inl f2
  · exact .inl rfl

lemma only_top (c : Cell 3) : c = top := by
  obtain ⟨e, rfl⟩ := project_onto _ c
  apply congrArg project
  exact
    rep_ext
      (congrFun
        (enumTop e (e.strictMono (by decide)) (e.strictMono (by decide))
          (e.strictMono (by decide))))

instance high (k : ℕ) : IsEmpty (Cell (k + 4)) :=
  ⟨fun c ↦ by
    obtain ⟨e, _⟩ := project_onto _ c
    have h := Fintype.card_le_of_injective e e.injective; simp at h⟩

-- The two letters remember which of the two opposite generating edges contains the vertex.
private def side (i : Fin 4) : Bool :=
  decide (i.val ≥ 2)

/-- **The vertex word of a label.**

For a label of `project e` in `Cell k`, `word` is the function on $\{0,\dots,k\}$ sending
$i$ to `true` when $e(i) \ge 2$ and to `false` otherwise; it does not depend on the
representative $e$.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
*Algebraic Topology*, online edition, §2.1, Exercise 7, printed p. 131. -/
def word {k : ℕ} (c : Cell k) : Fin (k + 1) → Bool :=
  Quot.lift (fun e : Emb k ↦ side ∘ e)
    (by
      intro e f h
      cases h with
      | first g =>
        funext i
        change side ((skip (0 : Fin 4)) (g i)) = side ((skip (1 : Fin 4)) (g i))
        generalize g i = j; fin_cases j <;> rfl
      | last g =>
        funext i
        change side ((skip (2 : Fin 4)) (g i)) = side ((skip (3 : Fin 4)) (g i))
        generalize g i = j; fin_cases j <;> rfl)
    c

lemma word_project {k : ℕ} (e : Emb k) (i : Fin (k + 1)) :
    word (project e) i = decide (2 ≤ (e i).val) := by unfold word project side; rfl

lemma distinct_vertices : vertexA ≠ vertexB := fun h ↦
  Bool.false_ne_true (congrArg (fun c : Cell 0 ↦ word c 0) h)

lemma distinct_edges : loopA ≠ bridge ∧ loopA ≠ loopB ∧ bridge ≠ loopB :=
  ⟨fun h ↦ Bool.false_ne_true (congrArg (fun c : Cell 1 ↦ word c 1) h), fun h ↦
    Bool.false_ne_true (congrArg (fun c : Cell 1 ↦ word c 0) h), fun h ↦
    Bool.false_ne_true (congrArg (fun c : Cell 1 ↦ word c 0) h)⟩

lemma distinct_faces : faceA ≠ faceB := fun h ↦
  Bool.false_ne_true (congrArg (fun c : Cell 2 ↦ word c 1) h)

lemma word_restrict {k n : ℕ} (c : Cell n) (e : Fin (k + 1) ↪o Fin (n + 1))
    (i : Fin (k + 1)) : word (restrict e c) i = word c (e i) := by
  obtain ⟨f, rfl⟩ := project_onto _ c
  rw [restrict_project, word_project, word_project]; rfl

lemma word_injective (k : ℕ) : Injective (@word k) := by
  intro x y h
  match k with
  | 0 =>
    rcases vertices x with rfl | rfl <;> rcases vertices y with rfl | rfl <;>
      first
      | rfl
      | have e := congrFun h 0; contradiction
  | 1 =>
    rcases edges x with rfl | rfl | rfl <;> rcases edges y with rfl | rfl | rfl <;>
      first
      | rfl
      | (have e := congrFun h 0; contradiction)
  | 2 =>
    rcases triangles x with rfl | rfl <;> rcases triangles y with rfl | rfl <;>
      first
      | rfl
      | have e := congrFun h 1; contradiction
  | 3 => exact (only_top x).trans (only_top y).symm
  | _ + 4 => exact isEmptyElim x

lemma endpoints (i : Fin 2) :
    restrict (skip i) loopA = vertexA ∧
      restrict (skip i) bridge = ![vertexB, vertexA] i ∧
        restrict (skip i) loopB = vertexB := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> apply word_injective <;> funext j <;>
        fin_cases j <;>
      rw [word_restrict] <;>
    rfl

lemma triangle_sides (i : Fin 3) :
    restrict (skip i) faceA = ![bridge, bridge, loopA] i ∧
      restrict (skip i) faceB = ![loopB, bridge, bridge] i := by
  fin_cases i <;> constructor <;> apply word_injective <;> funext j <;>
        fin_cases j <;>
      rw [word_restrict] <;>
    rfl

lemma tetrahedron_faces (i : Fin 4) :
    restrict (skip i) top = ![faceB, faceB, faceA, faceA] i := by
  have h : restrict (skip i) top = project (skip i) := by
    rw [top, restrict_project]
    rfl
  rw [h]
  fin_cases i <;>
    first
    | exact f0
    | exact f2
    | rfl

/-- **The paired tetrahedron has two vertices, three edges, two faces and one top simplex.**

For the ordered face identifications $023\sim123$ and $012\sim013$, the resulting
semisimplicial set has respectively two, three, two and one labels in degrees zero through
three.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 7, printed p. 131. -/
lemma cell_counts :
    Nat.card (Cell 0) = 2 ∧
      Nat.card (Cell 1) = 3 ∧ Nat.card (Cell 2) = 2 ∧ Nat.card (Cell 3) = 1 := by
  have a : (univ : Set (Cell 0)) = { vertexA, vertexB } := by
    ext c
    simp only [mem_univ, mem_insert_iff, mem_singleton_iff, true_iff]
    exact vertices c
  have b : (univ : Set (Cell 1)) = { loopA, bridge, loopB } := by
    ext c
    simp only [mem_univ, mem_insert_iff, mem_singleton_iff, true_iff]; exact edges c
  have f : (univ : Set (Cell 2)) = { faceA, faceB } := by
    ext c
    simp only [mem_univ, mem_insert_iff, mem_singleton_iff, true_iff]
    exact triangles c
  have t : (univ : Set (Cell 3)) = { top } := by ext c; simpa using only_top c
  obtain ⟨u, v, w⟩ := distinct_edges
  rw [← ncard_univ, ← ncard_univ (Cell 1), ← ncard_univ (Cell 2), ←
    ncard_univ (Cell 3), a, b, f, t]
  simp [distinct_vertices, u, v, w, distinct_faces]

end SingleTetrahedron
