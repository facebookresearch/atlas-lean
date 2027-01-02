/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.HypercubeExtremal
public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-!
# Outmaps of unique-sink cube orientations

A vertex and its outgoing-direction pattern are both bit vectors. On a face only the
free coordinates matter. In particular, nothing requires an induced sink to be a sink
in the whole cube, and the orientations considered here need not be acyclic.

`graph_criterion` starts from an orientation of `SimpleGraph.hypercubeGraph`; `criterion`
starts directly from a proposed outmap. `inherited_uso` and `recover` give the two-block
construction. The finite verifier `check` rejects exactly when `violations` is nonempty.
-/
namespace SimpleGraph.CubeOutmap
open Finset Function
variable {I : Type*} [DecidableEq I]

/-- **Outgoing-direction table of a Boolean cube.** At a vertex the output is the bit
vector recording its outgoing labels. An arbitrary table need not define an orientation.

Source: Szabó and Welzl, [§2, p. 3](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=3), for the outmap representation. -/
public abbrev Outmap (I : Type*) := (I → Bool) → I → Bool

/-- **Cube face with specified fixed bits.** Coordinates in `s` vary freely; everywhere
else the vertex agrees with the base point `b`.

Source: Tibor Szabó and Emo Welzl, [*Unique Sink Orientations of Cubes*, §1, p. 1](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=1). -/
@[expose] public def InFace (s : Finset I) (b x : I → Bool) : Prop := ∀ i ∉ s, x i = b i

/-- **Sink in a cube face.** A vertex belongs to the face and has no outgoing edge in any
free direction. Its outgoing edges transverse to the face are unrestricted.

Source: Szabó and Welzl, [§1, pp. 1–2](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=1). -/
@[expose] public def Sink (O : Outmap I) (s : Finset I) (b x : I → Bool) : Prop :=
  InFace s b x ∧ ∀ i ∈ s, O x i = false

/-- **Unique-sink outmap.** Every face with finitely many free coordinates has exactly one
sink. This includes singleton faces and, for finite coordinate types, the whole cube.
The one-dimensional faces force a consistent orientation of each edge (`edge_bits`).

Source: Szabó and Welzl, [§§1–2, pp. 1–4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=3). -/
@[expose] public def USO (O : Outmap I) : Prop := ∀ s b, ∃! x, Sink O s b x

/-- **Szabó–Welzl pair separation.** Some coordinate on which the two input vertices
differ must also distinguish their outgoing-direction bits. Merely being different output
vectors somewhere is a weaker requirement.

Source: Szabó and Welzl, [§2, Lemma 2.3, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4). -/
@[expose] public def Separates (O : Outmap I) : Prop :=
  ∀ x y, x ≠ y → ∃ i, x i ≠ y i ∧ O x i ≠ O y i

/-- **Parallel reversal of cube directions.** Complement the output bits with labels in
`t` at every vertex. This reverses precisely the edges in the chosen directions, not all
edges incident to some chosen set of vertices.

Source: Szabó and Welzl, [§2, Lemma 2.1, p. 3](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=3). -/
@[expose] public def reverseDirs (O : Outmap I) (t : Finset I) (x : I → Bool) (i : I) :=
  if i ∈ t then !(O x i) else O x i

private lemma unique_congr {X : Type*} {P Q : X → Prop} (h : ∃! x, P x) (e : ∀ x, P x ↔ Q x) :
    ∃! x, Q x := by
  obtain ⟨x, p, u⟩ := h; exact ⟨x, (e x).mp p, fun y q => u y ((e y).mpr q)⟩

private lemma tagged {X : Type*} (P : X → Prop) (bit act : X → Bool)
    (facets : ∀ c, ∃! x, P x ∧ bit x = c) (off : ∃! x, P x ∧ act x = false) :
    ∃! x, P x ∧ act x = true := by
  obtain ⟨a, ⟨pa, ba⟩, ua⟩ := facets false
  obtain ⟨b, ⟨pb, bb⟩, ub⟩ := facets true
  have all (x) (p : P x) : x = a ∨ x = b := by
    cases h : bit x with | false => exact Or.inl (ua x ⟨p, h⟩) | true => exact Or.inr (ub x ⟨p, h⟩)
  have ne : a ≠ b := by rintro rfl; simp_all
  cases sa : act a <;> cases sb : act b
  · exact (ne (off.unique ⟨pa, sa⟩ ⟨pb, sb⟩)).elim
  · refine ⟨b, ⟨pb, sb⟩, ?_⟩; rintro x ⟨p, s⟩; rcases all x p with rfl | rfl <;> simp_all
  · refine ⟨a, ⟨pa, sa⟩, ?_⟩; rintro x ⟨p, s⟩; rcases all x p with rfl | rfl <;> simp_all
  · obtain ⟨w, ⟨pw, sw⟩, _⟩ := off; rcases all w pw with rfl | rfl <;> simp_all

private lemma facet {s : Finset I} {i : I} (hi : i ∈ s) (b x : I → Bool) (c : Bool) :
    InFace (s.erase i) (update b i c) x ↔ InFace s b x ∧ x i = c := by
  constructor
  · intro f; refine ⟨fun j out => ?_, by simpa using f i (by simp)⟩
    have ne : j ≠ i := fun e => out (e ▸ hi)
    simpa [update_of_ne ne] using f j (by simp [out])
  · rintro ⟨f, eq⟩ j out; by_cases ne : j = i
    · subst j; simpa using eq
    · simpa [update_of_ne ne] using f j (fun m => out (mem_erase.mpr ⟨ne, m⟩))

private lemma flip_one {O : Outmap I} (h : USO O) (i : I) : USO (reverseDirs O {i}) := by
  intro s b; by_cases hi : i ∈ s
  · let P (x : I → Bool) := InFace s b x ∧ ∀ j ∈ s.erase i, O x j = false
    have side (c : Bool) : ∃! x, P x ∧ x i = c := by
      apply unique_congr (h (s.erase i) (update b i c)); intro x
      unfold Sink P; rw [facet hi]; tauto
    have match' (x : I → Bool) (v : Bool) :
        (P x ∧ O x i = v) ↔ InFace s b x ∧ ∀ j ∈ s, O x j = (if j = i then v else false) := by
      constructor
      · rintro ⟨⟨f, rest⟩, bit⟩; refine ⟨f, fun j mem => ?_⟩; by_cases eq : j = i
        · subst j; simpa using bit
        · simpa [eq] using rest j (mem_erase.mpr ⟨eq, mem⟩)
      · rintro ⟨f, all⟩; refine ⟨⟨f, fun j m => ?_⟩, by simpa using all i hi⟩
        obtain ⟨ne, mem⟩ := mem_erase.mp m; simpa [ne] using all j mem
    have old : ∃! x, P x ∧ O x i = false :=
      unique_congr (h s b) fun x => by simpa [Sink] using (match' x false).symm
    apply unique_congr (tagged P (fun x => x i) (fun x => O x i) side old); intro x
    rw [match']; unfold Sink; apply and_congr_right; intro _; apply forall_congr'; intro j
    apply forall_congr'; intro _; by_cases eq : j = i <;> simp [reverseDirs, eq]
  · apply unique_congr (h s b); intro x; unfold Sink; apply and_congr_right; intro _
    apply forall_congr'; intro j
    apply forall_congr'; intro m; have ne : j ≠ i := fun e => hi (e ▸ m); simp [reverseDirs, ne]

/-- **Reversal invariance.** Reversing all edges in any fixed set of directions preserves
the unique-sink property on every face, including faces transverse to those directions.

Source: Szabó and Welzl, [§2, Lemma 2.1, p. 3](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=3). -/
public theorem reverse_uso {O : Outmap I} (h : USO O) (t : Finset I) : USO (reverseDirs O t) := by
  induction t using Finset.induction_on with
  | empty => have eq : reverseDirs O ∅ = O := by funext x j; simp [reverseDirs]
             exact eq ▸ h
  | @insert i t fresh ih =>
    have eq : reverseDirs O (insert i t) = reverseDirs (reverseDirs O t) {i} := by
      funext x j; by_cases e : j = i <;> simp_all [reverseDirs]
    rw [eq]; exact flip_one ih i

omit [DecidableEq I] in
/-- **Every face realizes every outgoing pattern exactly once.** Prescribing the outgoing
bits on the free coordinates singles out one vertex of the face. Take the all-false pattern
for the sink and the all-true pattern for the source.

Source: Szabó and Welzl, [§2, Lemmas 2.1–2.2, pp. 3–4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4), applied to each face. -/
public theorem unique_pattern {O : Outmap I} (h : USO O) (s : Finset I) (b v : I → Bool) :
    ∃! x, InFace s b x ∧ ∀ i ∈ s, O x i = v i := by
  classical
  let t := s.filter (fun i => v i)
  apply unique_congr (reverse_uso h t s b); intro x; unfold Sink; apply and_congr_right; intro _
  apply forall_congr'; intro i; apply forall_congr'; intro m
  cases eq : v i <;> simp [reverseDirs, t, m, eq]

variable [Fintype I]

omit [DecidableEq I] [Fintype I] in
private lemma separates_of_uso [Finite I] {O : Outmap I} (h : USO O) : Separates O := by
  classical
  let _ := Fintype.ofFinite I
  intro x y ne; by_contra! no
  let s := univ.filter (fun i => x i ≠ y i)
  apply ne; apply (unique_pattern h s x (O x)).unique
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · constructor
    · intro i out; by_contra ne'; exact out (mem_filter.mpr ⟨mem_univ _, Ne.symm ne'⟩)
    · intro i m; exact (no i (mem_filter.mp m).2).symm

private def chart (s : Finset I) (b : I → Bool) (v : (↥s → Bool)) (i : I) :=
  if h : i ∈ s then v ⟨i, h⟩ else b i
omit [Fintype I] in
private lemma chart_in (s : Finset I) (b : I → Bool) (v : ↥s → Bool) :
    InFace s b (chart s b v) := by
  intro j ne; simp [chart, ne]
omit [Fintype I] in
private lemma chart_res (s : Finset I) (b x : I → Bool) (f : InFace s b x) :
    chart s b (fun j => x j) = x := by
  funext j; by_cases m : j ∈ s
  · simp [chart, m]
  · simpa [chart, m] using (f j m).symm
private def localMap (O : Outmap I) (s : Finset I) (b : I → Bool) (v : ↥s → Bool) : ↥s → Bool :=
  fun i => O (chart s b v) i
omit [Fintype I] in
private lemma local_inj {O : Outmap I} (h : Separates O) (s : Finset I) (b : I → Bool) :
    Injective (localMap O s b) := by
  intro u v eq; by_contra ne
  have diff : chart s b u ≠ chart s b v := by
    intro same; apply ne; funext i; simpa [chart, i.prop] using congrFun same i.val
  obtain ⟨i, d, od⟩ := h _ _ diff
  by_cases m : i ∈ s
  · exact od (congrFun eq ⟨i, m⟩)
  · exact d ((chart_in s b u i m).trans (chart_in s b v i m).symm)

omit [DecidableEq I] [Fintype I] in
private lemma uso_of_separates {O : Outmap I} (h : Separates O) : USO O := by
  classical
  intro s b; have inj := local_inj h s b
  obtain ⟨v, pat⟩ := Finite.surjective_of_injective inj (fun _ => false)
  refine ⟨chart s b v, ⟨chart_in s b v, fun i m => congrFun pat ⟨i, m⟩⟩, ?_⟩
  rintro x ⟨face, out⟩; rw [← chart_res s b x face]; congr 1; apply inj
  funext i; change O (chart s b (fun j => x j)) i = O (chart s b v) i
  rw [chart_res s b x face, out i i.prop]; exact (congrFun pat i).symm

omit [DecidableEq I] [Fintype I] in
/-- **Szabó–Welzl characterization of unique-sink orientations.** A proposed outmap on
a finite Boolean cube has exactly one sink in every face if and only if every distinct
vertex pair disagrees in both its input and output in at least one common direction.

Source: Szabó and Welzl, [§2, Lemma 2.3, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4), stated there without proof. -/
public theorem criterion [Finite I] (O : Outmap I) : USO O ↔ Separates O :=
  ⟨separates_of_uso, uso_of_separates⟩

/-- **Face outmap permutation.** Use the free bits as input coordinates of the face,
freeze its other input bits, and restrict the output to the free coordinates. The resulting
endomorphism of the smaller cube is a permutation.

Source: Szabó and Welzl, [§2, Lemma 2.2, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4), applied to a face. -/
public noncomputable def facePerm {O : Outmap I} (h : USO O) (s : Finset I) (b : I → Bool) :
    Equiv.Perm (↥s → Bool) := by
  have inj := local_inj ((criterion O).mp h) s b
  exact Equiv.ofBijective (localMap O s b) ⟨inj, Finite.surjective_of_injective inj⟩

/-- **Evaluation of a face permutation.** Each output bit is the corresponding bit of the
original outmap at the actual completed vertex.

Source: Szabó and Welzl, [§2, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4), for restricting the outmap to a face. -/
public theorem facePerm_apply {O : Outmap I} (h : USO O) (s : Finset I) (b : I → Bool)
    (v : ↥s → Bool) (j : ↥s) :
    facePerm h s b v j = O (fun i => if m : i ∈ s then v ⟨i, m⟩ else b i) j := by
  unfold facePerm; rfl

omit [DecidableEq I] [Fintype I] in
/-- **Global bijectivity of a unique-sink outmap on a finite cube.** Each full output
pattern has a unique
preimage, even when the directed cube contains cycles. Global bijectivity alone is not the
pair separation criterion.

Source: Szabó and Welzl, [§2, Lemma 2.2 and the remark after Lemma 2.3, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4). -/
public theorem bijective [Finite I] {O : Outmap I} (h : USO O) : Bijective O := by
  have inj : Injective O := by
    intro x y eq; by_contra ne; obtain ⟨i, _, bad⟩ := (criterion O).mp h x y ne
    exact bad (congrFun eq i)
  exact ⟨inj, Finite.surjective_of_injective inj⟩

omit [DecidableEq I] [Fintype I] in
/-- **Unique source of every face.** In each face there is exactly one vertex whose edges
in every free direction point outward. On a zero-dimensional face this is also its sink.

Source: Szabó and Welzl, [§2, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4), following Lemma 2.2. -/
public theorem unique_source {O : Outmap I} (h : USO O) (s : Finset I) (b : I → Bool) :
    ∃! x, InFace s b x ∧ ∀ i ∈ s, O x i = true := unique_pattern h s b (fun _ => true)

/-- **Flip one cube coordinate.** Complement the selected bit and leave all other input
coordinates unchanged. This is a move to the neighboring Boolean cube vertex.

Source: Szabó and Welzl, [§1, p. 1](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=1), for cube edges and their labels. -/
@[expose] public def flip (x : I → Bool) (i : I) := update x i (!x i)
omit [Fintype I] in
private lemma changed (x : I → Bool) (i : I) : x i ≠ flip x i i := by simp [flip]
omit [Fintype I] in
private lemma elsewhere (x : I → Bool) {i j : I} (ne : j ≠ i) : flip x i j = x j :=
  update_of_ne ne ..
omit [Fintype I] in
private lemma inv (x : I → Bool) (i : I) : flip (flip x i) i = x := by
  funext j; by_cases e : j = i <;> simp [flip, e, update_of_ne]
omit [Fintype I] in
private lemma index_unique {x : I → Bool} {i j : I} (eq : flip x i = flip x j) : i = j := by
  by_contra ne; have h := congrFun eq i; rw [elsewhere x ne] at h; exact changed x i h.symm

omit [Fintype I] in
/-- **Consistency on every cube edge.** For adjacent endpoints, the bit for their common
edge is outgoing at one endpoint exactly when it is incoming at the other.

Source: Szabó and Welzl, [§§1–2, pp. 1–4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4), specializing Lemma 2.3 to neighboring vertices. -/
public theorem edge_bits [Finite I] {O : Outmap I} (h : USO O) (x : I → Bool) (i : I) :
    O (flip x i) i = !(O x i) := by
  have ne : x ≠ flip x i := fun eq => changed x i (congrFun eq i)
  obtain ⟨j, d, a⟩ := (criterion O).mp h x _ ne
  have eq : j = i := by by_contra other; exact d (elsewhere x other).symm
  subst j; cases old : O x i <;> cases new : O (flip x i) i <;> simp_all

/-- **Arc relation specified by the outmap.** A directed step flips one bit that is
outgoing at the current vertex, not an arbitrary coordinate on which the target differs.

Source: Szabó and Welzl, [§2, p. 3](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=3), for the meaning of the outgoing labels. -/
@[expose] public def Arc (O : Outmap I) (x y : I → Bool) : Prop :=
  ∃ i, O x i = true ∧ flip x i = y

private lemma adj_flip {n : ℕ} (x y : Fin n → Bool) :
    (hypercubeGraph n).Adj x y ↔ ∃ i, flip x i = y := by
  rw [hypercubeGraph_adj]; constructor
  · rintro ⟨i, bit, only⟩; refine ⟨i, ?_⟩; funext j; by_cases eq : j = i
    · subst j; simp only [flip, update_self]; cases a : x i <;> cases b : y i <;> simp_all
    · rw [elsewhere _ eq]; by_contra diff; exact eq (only j diff)
  · rintro ⟨i, rfl⟩; refine ⟨i, changed x i, ?_⟩
    intro j diff; by_contra ne; exact diff (elsewhere x ne).symm

/-- **The outmap orients the actual hypercube graph.** At every dimension, including zero,
the directed steps of a USO form an `IsOrientation` of `hypercubeGraph`: there is exactly
one directed arc over each undirected edge.

Source: Szabó and Welzl, [§§1–2, pp. 1–4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=3). -/
public theorem orientation {n : ℕ} {O : Outmap (Fin n)} (h : USO O) :
    (hypercubeGraph n).IsOrientation (Arc O) := by
  constructor
  · rintro x y ⟨i, _, eq⟩; exact (adj_flip x y).mpr ⟨i, eq⟩
  · intro x y adj; obtain ⟨i, rfl⟩ := (adj_flip _ _).mp adj
    have back : Arc O (flip x i) x ↔ O (flip x i) i = true := by
      constructor
      · rintro ⟨j, out, eq⟩; have ji := index_unique (eq.trans (inv x i).symm); exact ji ▸ out
      · intro out; exact ⟨i, out, inv x i⟩
    have forth : Arc O x (flip x i) ↔ O x i = true := by
      constructor
      · rintro ⟨j, out, eq⟩; exact index_unique eq ▸ out
      · intro out; exact ⟨i, out, rfl⟩
    rw [back, forth, edge_bits h]; cases O x i <;> simp

/-- **Pairwise USO verifier.** Enumerate distinct pairs and check for a common differing
input and output coordinate. This is an exhaustive finite test, not an efficient oracle
algorithm or a complexity-class membership claim.

Source: Szabó and Welzl, [§2, Lemma 2.3, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4). -/
@[expose] public def check (O : Outmap I) : Bool :=
  decide (∀ x y, x ≠ y → ∃ i, x i ≠ y i ∧ O x i ≠ O y i)

/-- **Correctness of the pair verifier.** Acceptance is exactly the mathematical unique
sink property of every face.

Source: Szabó and Welzl, [§2, Lemma 2.3, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4). -/
public theorem check_spec (O : Outmap I) : check O = true ↔ USO O := by
  rw [criterion]; simp [check, Separates]

/-- **Short pair witness for failure.** Return the finite set of ordered distinct pairs on
which input and output disagreement directions are disjoint. Each pair is a witness by itself.

Source: Szabó and Welzl, [§2, Lemma 2.3, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4); this finite witness set is derived here. -/
@[expose] public def violations (O : Outmap I) :=
  univ.filter fun p : (I → Bool) × (I → Bool) => p.1 ≠ p.2 ∧ ∀ i, p.1 i ≠ p.2 i → O p.1 i = O p.2 i

/-- **Failure detection by witnesses.** The finite witness set is empty if and only if
the proposed outmap has the unique-sink property.

Source: Szabó and Welzl, [§2, Lemma 2.3, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4). -/
public theorem violations_empty (O : Outmap I) : violations O = ∅ ↔ USO O := by
  rw [criterion]; unfold Separates violations
  simp only [filter_eq_empty_iff, mem_univ, true_implies]
  constructor
  · intro none x y ne; by_contra! bad; exact @none (x, y) ⟨ne, bad⟩
  · rintro sep ⟨x, y⟩ ⟨ne, no⟩; obtain ⟨i, d, out⟩ := sep x y ne; exact out (no i d)

/-- **Executable face-pattern fiber.** Enumerate the vertices with the prescribed fixed
bits and outgoing pattern on the free directions. Only the requested face is counted;
matching the pattern globally is not required.

Source: Szabó and Welzl, [§2, Lemma 2.2, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4), for the outmap bijection. -/
@[expose] public def fiber (O : Outmap I) (s : Finset I) (b t : I → Bool) :=
  univ.filter fun x : I → Bool => (∀ i ∉ s, x i = b i) ∧ ∀ i ∈ s, O x i = t i

/-- **Singleton pattern fibers.** Every fiber of the finite face outmap on a unique-sink
orientation consists of exactly one vertex.

Source: Szabó and Welzl, [§2, Lemma 2.2, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4). -/
public theorem fiber_one {O : Outmap I} (h : USO O) (s : Finset I) (b t : I → Bool) :
    (fiber O s b t).card = 1 := by
  obtain ⟨x, hx, only⟩ := unique_pattern h s b t; rw [card_eq_one]; refine ⟨x, ?_⟩
  ext y; simp only [fiber, mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨only y, fun eq => eq ▸ hx⟩

/-- **Computing the unique sink of a face.** Return the unique member of the all-zero
pattern fiber. The proof parameter certifies that the returned vertex is well-defined.
This deliberately enumerates the face problem without making an oracle complexity claim.

Source: Szabó and Welzl, [§2, pp. 3–4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4), for the zero outmap criterion. -/
@[expose] public def faceSink {O : Outmap I} (h : USO O) (s : Finset I) (b : I → Bool) : I → Bool :=
  let f := fiber O s b (fun _ => false)
  f.choose (fun _ => True) (by
    obtain ⟨a, eq⟩ := card_eq_one.mp (fiber_one h s b (fun _ => false)); change ∃! v, v ∈ f ∧ True
    change f = {a} at eq; rw [eq]; simp)

/-- **Face sink correctness.** The computed vertex belongs to the requested face, and
every incident free edge points inwards there.

Source: Szabó and Welzl, [§2, p. 3](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=3). -/
public theorem faceSink_spec {O : Outmap I} (h : USO O) (s : Finset I) (b : I → Bool) :
    Sink O s b (faceSink h s b) := by
  have mem : faceSink h s b ∈ fiber O s b (fun _ => false) := choose_mem ..
  exact (mem_filter.mp mem).2

private def delta (x y : I → Bool) := univ.filter (fun i => x i ≠ y i)
private lemma delta_flip {x y : I → Bool} {i : I} (d : x i ≠ y i) :
    delta (flip x i) y = (delta x y).erase i := by
  ext j; by_cases eq : j = i
  · subst j; cases a : x i <;> cases b : y i <;> simp_all [delta, flip]
  · simp only [delta, mem_filter, mem_univ, true_and, mem_erase, elsewhere x eq]
    exact ⟨fun m => ⟨eq, m⟩, And.right⟩

/-- **Directed route with an explicit direction list.** Starting at `x`, follow a list of
outgoing edge labels to reach `y`. A repeated direction is allowed by the definition; the
shortest routes constructed below have no repetitions.

Source: Szabó and Welzl, [§1, pp. 1–3](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=1), for walking along outgoing edges of a cube. -/
public inductive Route (O : Outmap I) : (I → Bool) → List I → (I → Bool) → Prop where
  /-- **Empty cube route.** A vertex reaches itself without using a direction.

Source: Szabó and Welzl, [§1, p. 1](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=1), for the cube graph. -/
  | nil (x : I → Bool) : Route O x [] x
  /-- **Outgoing first step.** A certified outgoing bit can be flipped before following
  the remainder of the directed route.

Source: Szabó and Welzl, [§2, p. 3](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=3), for the outmap convention. -/
  | cons {x y : I → Bool} {i : I} {l : List I} (out : O x i = true)
      (tail : Route O (flip x i) l y) : Route O x (i :: l) y

private lemma routed {O : Outmap I} (h : USO O) {s : Finset I} {b y : I → Bool}
    (sink : Sink O s b y) (x : I → Bool) (face : InFace s b x) :
    ∃ l : List I, Route O x l y ∧ l.Nodup ∧ l.toFinset = delta x y := by
  by_cases eq : x = y
  · subst y; exact ⟨[],.nil _,.nil, by simp [delta]⟩
  obtain ⟨i, d, out⟩ := (criterion O).mp h x y eq
  have live : i ∈ s := by by_contra no; exact d ((face i no).trans (sink.1 i no).symm)
  have go : O x i = true := by rw [sink.2 i live] at out; simpa using out
  have inside : InFace s b (flip x i) := by
    intro j no; have ne : j ≠ i := fun e => no (e ▸ live)
    exact (elsewhere x ne).trans (face j no)
  have mem : i ∈ delta x y := mem_filter.mpr ⟨mem_univ _, d⟩
  have dec : (delta (flip x i) y).card < (delta x y).card := by
    rw [delta_flip d]; exact card_erase_lt_of_mem mem
  obtain ⟨l, tail, nd, ls⟩ := routed h sink (flip x i) inside
  rw [delta_flip d] at ls; refine ⟨i :: l,.cons go tail, List.nodup_cons.mpr ⟨?_, nd⟩, ?_⟩
  · intro m; have m' : i ∈ l.toFinset := List.mem_toFinset.mpr m; rw [ls] at m'; simp at m'
  · simp [ls, insert_erase mem]
termination_by (delta x y).card

/-- **Directed Hamming geodesic to a face sink.** From any vertex of the face, some
outgoing route flips each coordinate differing from the sink exactly once, stays in the
face, and has length equal to the Hamming distance. This does not say that all pivot choices
terminate or that the orientation is acyclic.

Source: Szabó and Welzl, [§2, Lemma 2.3, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4); the geodesic follows by successively correcting a separating coordinate. -/
public theorem route_to_sink {O : Outmap I} (h : USO O) {s : Finset I}
    {b x y : I → Bool} (inX : InFace s b x) (inY : Sink O s b y) :
    ∃ l : List I, Route O x l y ∧ l.Nodup ∧ (∀ i, i ∈ l ↔ x i ≠ y i) ∧
      l.toFinset ⊆ s ∧ l.length = hammingDist x y := by
  obtain ⟨l, path, nd, eq⟩ := routed h inY x inX
  refine ⟨l, path, nd, fun i => ?_, ?_, ?_⟩
  · rw [← List.mem_toFinset, eq]; simp [delta]
  · intro i mem; rw [eq] at mem; by_contra no
    exact (mem_filter.mp mem).2 ((inX i no).trans (inY.1 i no).symm)
  · rw [← List.toFinset_card_of_nodup nd, eq]; rfl

section Inheritance
variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- **Outmap on a parallel face.** Split the directions into a left and a right block,
freeze the right bits at `v`, and retain only the left output directions.

Source: Szabó and Welzl, [§3, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4), for the faces used in inheritance. -/
@[expose] public def inner (O : Outmap (L ⊕ R)) (v : R → Bool) (a : L → Bool) (i : L) :=
  O (Sum.elim a v) (.inl i)

omit [DecidableEq L] [Fintype L] [DecidableEq R] [Fintype R] in
/-- **Parallel faces inherit unique sinks.** Freezing a block of coordinates and
restricting the outmap to the remaining directions again yields a USO.

Source: Szabó and Welzl, [§1 and §3, pp. 1, 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4). -/
public theorem inner_uso [Finite L] [Finite R] {O : Outmap (L ⊕ R)} (h : USO O) (v : R → Bool) :
    USO (inner O v) := by
  let _ := Fintype.ofFinite L; let _ := Fintype.ofFinite R
  apply (criterion _).mpr; intro a b ne
  have diff : Sum.elim a v ≠ Sum.elim b v := fun eq => ne (funext fun i => congrFun eq (.inl i))
  obtain ⟨i, d, out⟩ := (criterion O).mp h _ _ diff
  cases i with
  | inl i => exact ⟨i, d, out⟩
  | inr i => exact (d rfl).elim

/-- **Representative chosen by the inner face sink.** The frozen right bits remain equal
to `v`, while all left outgoing bits vanish at this vertex of the original cube.

Source: Szabó and Welzl, [§3, definition of the inherited outmap, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4). -/
@[expose] public def representative {O : Outmap (L ⊕ R)} (h : USO O) (v : R → Bool) :
    L ⊕ R → Bool :=
  Sum.elim (faceSink (inner_uso h v) univ (fun _ => false)) v

omit [DecidableEq R] in
private lemma rep_in {O : Outmap (L ⊕ R)} (h : USO O) (v : R → Bool) (i : L) :
    O (representative h v) (.inl i) = false :=
  (faceSink_spec (inner_uso h v) univ (fun _ => false)).2 i (mem_univ _)

/-- **Inherited outmap on the complementary directions.** Read the right output bits at
the unique left-face sink in the corresponding fiber. Merely reading a fixed slice can
give a different map and need not locate the original sink.

Source: Szabó and Welzl, [§3, Lemma 3.1, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4). -/
@[expose] public def inherited {O : Outmap (L ⊕ R)} (h : USO O) (v : R → Bool) (j : R) :=
  O (representative h v) (.inr j)

omit [DecidableEq R] in
/-- **Unique-sink property of the inherited orientation.** Pair separation at two
representatives cannot occur in a left output bit, because both representatives are left
sinks. The separating bit therefore certifies the criterion on the complementary cube.

Source: Szabó and Welzl, [§3, Lemma 3.1, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4). -/
public theorem inherited_uso {O : Outmap (L ⊕ R)} (h : USO O) : USO (inherited h) := by
  apply (criterion _).mpr; intro x y ne
  have diff : representative h x ≠ representative h y :=
    fun eq => ne (funext fun j => congrFun eq (.inr j))
  obtain ⟨i, d, out⟩ := (criterion O).mp h _ _ diff; cases i with
  | inl i => exact (out ((rep_in h x i).trans (rep_in h y i).symm)).elim
  | inr i => exact ⟨i, d, out⟩

/-- **Recovery of the full sink from the two blocks.** Solve the inherited right cube and
take the corresponding inner face sink. The resulting full vertex has every outgoing bit
false and is exactly the unique sink of the original cube.

Source: Szabó and Welzl, [§3, product algorithm in the proof of Lemma 3.2, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4); no query bound is asserted here. -/
public theorem recover {O : Outmap (L ⊕ R)} (h : USO O) :
    representative h (faceSink (inherited_uso h) univ (fun _ => false)) =
      faceSink h univ (fun _ => false) := by
  let y := faceSink (inherited_uso h) univ (fun _ => false)
  apply (h univ (fun _ => false)).unique _ (faceSink_spec ..)
  refine ⟨fun _ no => (no (mem_univ _)).elim, ?_⟩; rintro (i | j) _
  · exact rep_in h y i
  · exact (faceSink_spec (inherited_uso h) univ (fun _ => false)).2 j (mem_univ _)

end Inheritance

/-- **Collision witness as a two-sink face after reversal.** A failing pair explicitly
identifies a face and a direction reversal under which both endpoints are sinks. This does
not assert that the same face already had two sinks before its edges were reversed.

Source: Szabó and Welzl, [§2, Lemmas 2.1–2.3, pp. 3–4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4); the localized witness is derived here. -/
public theorem violation_sinks (O : Outmap I) {x y : I → Bool} (bad : (x, y) ∈ violations O) :
    ∃ s t : Finset I, t ⊆ s ∧ (∀ i, i ∈ s ↔ x i ≠ y i) ∧
      x ≠ y ∧ Sink (reverseDirs O t) s x x ∧ Sink (reverseDirs O t) s x y := by
  obtain ⟨ne, out⟩ := (mem_filter.mp bad).2
  let s := delta x y; let t := s.filter (fun i => O x i)
  have bit (i : I) (m : i ∈ s) : reverseDirs O t x i = false := by
    cases eq : O x i <;> simp [reverseDirs, t, m, eq]
  refine ⟨s, t, filter_subset .., fun _ => by simp [s, delta], ne, ⟨fun _ _ => rfl, bit⟩, ?_, ?_⟩
  · intro i no; by_contra diff; exact no (mem_filter.mpr ⟨mem_univ _, Ne.symm diff⟩)
  · intro i m; have same := out i (mem_filter.mp m).2
    simpa only [reverseDirs, ← same] using bit i m

/-- **Outgoing-direction set in a face.** Only the free directions contribute to the
outdegree measured within the face.

Source: Szabó and Welzl, [§2, pp. 3–4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=3), for the set-valued outmap. -/
@[expose] public def signature (O : Outmap I) (s : Finset I) (x : I → Bool) :=
  s.filter (fun i => O x i)

/-- **Binomial outdegree distribution on every face.** In a face with `m` free directions,
exactly `m.choose k` vertices have outdegree `k` inside that face. The count includes the
one sink at `k=0` and one source at `k=m`.

Source: Szabó and Welzl, [§2, Lemma 2.2, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4); this count is derived by grouping the output subsets by size. -/
public theorem degree_count {O : Outmap I} (h : USO O) (s : Finset I) (b : I → Bool) (k : ℕ) :
    (univ.filter (fun x => (∀ i ∉ s, x i = b i) ∧ (signature O s x).card = k)).card =
      s.card.choose k := by
  rw [← card_powersetCard]; apply card_bij (fun x _ => signature O s x)
  · intro x hx; exact mem_powersetCard.mpr ⟨filter_subset .., (mem_filter.mp hx).2.2⟩
  · intro x hx y hy eq; apply (unique_pattern h s b (O x)).unique
    · exact ⟨(mem_filter.mp hx).2.1, fun _ _ => rfl⟩
    · refine ⟨(mem_filter.mp hy).2.1, fun i m => ?_⟩
      have same := Finset.ext_iff.mp eq i; simp only [signature, mem_filter, m, true_and] at same
      cases a : O x i <;> cases b : O y i <;> simp_all
  · intro t ht; obtain ⟨sub, size⟩ := mem_powersetCard.mp ht
    obtain ⟨x, ⟨face, pat⟩, _⟩ := unique_pattern h s b (fun i => decide (i ∈ t))
    have eq : signature O s x = t := by
      ext i; by_cases m : i ∈ s
      · simp [signature, m, pat i m]
      · simp [signature, m, show i ∉ t from fun mem => m (sub mem)]
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, face, eq ▸ size⟩, eq⟩

/-- **Running a proposed sequence of outgoing pivots.** Reject a label as soon as the
current bit of the outmap says the edge is incoming; otherwise return the final vertex.

Source: Szabó and Welzl, [§1, pp. 1–3](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=1), for directed pivot steps; the verifier is derived here. -/
@[expose] public def follow (O : Outmap I) (x : I → Bool) : List I → Option (I → Bool)
  | [] => some x
  | i :: l => if O x i then follow O (flip x i) l else none

omit [Fintype I] in
/-- **Soundness and completeness of directed route checking.** The option-valued verifier
returns a given endpoint exactly when the indicated list is a legal route to it.

Source: Szabó and Welzl, [§1, pp. 1–3](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=1); this induction on pivots is derived here. -/
public theorem follow_spec (O : Outmap I) (x y : I → Bool) (l : List I) :
    follow O x l = some y ↔ Route O x l y := by
  induction l generalizing x with
  | nil => constructor
           · intro h; obtain rfl := Option.some.inj h; exact .nil _
           · intro h; cases h; rfl
  | cons i l ih =>
    constructor
    · intro h; rw [follow] at h; split at h
      · rename_i out; exact .cons out ((ih _).mp h)
      · contradiction
    · intro h; cases h with
      | cons out tail => simpa only [follow, out, ite_true] using (ih _).mpr tail

private lemma flip_hamming {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    hammingDist x (flip x i) = 1 := by
  have eq : delta x (flip x i) = {i} := by
    ext j; by_cases e : j = i
    · subst j; simp [delta, changed]
    · simp only [delta, mem_filter, mem_univ, true_and, elsewhere x e, ne_self_iff_false,
        mem_singleton, e]
  change (delta x (flip x i)).card = 1; rw [eq, card_singleton]

private lemma ham_le {n : ℕ} {x y : Fin n → Bool} (p : (hypercubeGraph n).Walk x y) :
    hammingDist x y ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x z y e p ih =>
    obtain ⟨i, eq⟩ := (adj_flip x z).mp e; have tri := hammingDist_triangle x z y
    rw [← eq, flip_hamming] at tri; rw [Walk.length_cons]; rw [eq] at tri; omega

private lemma walk_route {n : ℕ} {O : Outmap (Fin n)} {x y l} (p : Route O x l y) :
    ∃ q : (hypercubeGraph n).Walk x y, q.length = l.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | cons out _ ih =>
    obtain ⟨q, len⟩ := ih; exact ⟨q.cons ((adj_flip ..).mpr ⟨_, rfl⟩), by simp [len]⟩

/-- **Shortest directed route in the actual cube graph.** A face sink is reachable from
any vertex of the face in exactly the ambient undirected graph distance, with no direction
repeated and no step outside the face. In particular, external shortcuts cannot improve it.

Source: Szabó and Welzl, [§2, Lemma 2.3, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4); this graph-distance consequence is derived here. -/
public theorem shortest {n : ℕ} {O : Outmap (Fin n)} (h : USO O) {s b x y}
    (inX : InFace s b x) (inY : Sink O s b y) : ∃ l : List (Fin n), Route O x l y ∧ l.Nodup ∧
      l.toFinset ⊆ s ∧ l.length = (hypercubeGraph n).dist x y := by
  obtain ⟨l, path, nd, _, stay, len⟩ := route_to_sink h inX inY
  obtain ⟨q, w⟩ := walk_route path; obtain ⟨p, pd⟩ := q.reachable.exists_walk_length_eq_dist
  refine ⟨l, path, nd, stay, le_antisymm ?_ (w ▸ (hypercubeGraph n).dist_le q)⟩
  rw [len, ← pd]; exact ham_le p

/-- **Reading the outmap of a cube orientation.** Query whether the given directed
relation has an arc to the neighbor obtained by flipping the selected bit.

Source: Szabó and Welzl, [§2, p. 3](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=3), definition of the outmap of an orientation. -/
@[expose] public def readOut {n : ℕ} (D : (Fin n → Bool) → (Fin n → Bool) → Prop)
    [DecidableRel D] (x : Fin n → Bool) (i : Fin n) : Bool := decide (D x (flip x i))

/-- **The outmap recovers the directed arcs.** Encoding a hypercube orientation by
its outgoing bits and decoding those bits loses no edges and introduces none.

Source: Szabó and Welzl, [§2, p. 3](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=3), for the equivalence of the outmap and edge descriptions. -/
public theorem read_arc {n : ℕ} (D : (Fin n → Bool) → (Fin n → Bool) → Prop) [DecidableRel D]
    (h : (hypercubeGraph n).IsOrientation D) (x y : Fin n → Bool) :
    Arc (readOut D) x y ↔ D x y := by
  constructor
  · rintro ⟨i, flag, rfl⟩; exact of_decide_eq_true flag
  · intro arc; obtain ⟨i, rfl⟩ := (adj_flip x y).mp (h.1 x y arc)
    exact ⟨i, decide_eq_true arc, rfl⟩

omit [Fintype I] in
private lemma on_flip {s : Finset I} {x b : I → Bool} (f : InFace s b x) (i : I) :
    InFace s b (flip x i) ↔ i ∈ s := by
  constructor
  · intro face; by_contra no; exact changed x i ((f i no).trans (face i no).symm)
  · intro live j no; have ne : j ≠ i := fun e => no (e ▸ live)
    exact (elsewhere x ne).trans (f j no)

omit [Fintype I] in
/-- **Face sinks are precisely the vertices without a directed successor in the face.**
Transverse arcs are irrelevant. This graph formulation identifies the bit test with
terminality of the restricted orientation.

Source: Szabó and Welzl, [§1, p. 1 and §2, p. 3](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=3). -/
public theorem terminal_iff (O : Outmap I) (s : Finset I) (b x : I → Bool) :
    Sink O s b x ↔ InFace s b x ∧ ∀ y, InFace s b y → ¬Arc O x y := by
  constructor
  · rintro ⟨face, zero⟩; refine ⟨face, ?_⟩; rintro _ inside ⟨i, out, rfl⟩
    rw [zero i ((on_flip face i).mp inside)] at out; contradiction
  · rintro ⟨face, stop⟩; refine ⟨face, fun i mem => ?_⟩; cases e : O x i
    · rfl
    · exact (stop _ ((on_flip face i).mpr mem) ⟨i, e, rfl⟩).elim

/-- **Szabó–Welzl criterion for a supplied directed cube graph.** An actual orientation
has a unique terminal vertex on each induced face iff its edge queries satisfy the common
disagreement criterion. This direction starts with the graph, not a promised outmap.

Source: Szabó and Welzl, [§2, Lemma 2.3, p. 4](https://people.inf.ethz.ch/~emo/PublFiles/UniqueSink_FOCS42nd_01.pdf#page=4). -/
public theorem graph_criterion {n : ℕ} (D : (Fin n → Bool) → (Fin n → Bool) → Prop) [DecidableRel D]
    (h : (hypercubeGraph n).IsOrientation D) :
    (∀ s b, ∃! x, InFace s b x ∧ ∀ y, InFace s b y → ¬D x y) ↔ Separates (readOut D) := by
  rw [← criterion]; unfold USO; simp only [terminal_iff, read_arc D h]

end SimpleGraph.CubeOutmap
