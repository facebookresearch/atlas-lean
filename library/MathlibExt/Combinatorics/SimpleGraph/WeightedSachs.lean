/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# The weighted Sachs formula

A cyclic permutation has no distinguished starting point. Pairing it with its inverse
also forgets its direction. A transposition has just one direction in this encoding.
-/
namespace SimpleGraph.Sachs
open Equiv Equiv.Perm Finset Matrix Polynomial
variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- **An unoriented elementary component.** Store a cyclic permutation and its reverse
as a set. For an isolated edge the two coincide; for a simple cycle they are distinct.
Only cyclic permutations are admitted in an elementary figure.

Source: Hameed, Shijin, Soorya, Germina and Zaslavsky, [*Signed Distance in Signed Graphs*, §2, pp. 4–5, Theorem 2.3](https://arxiv.org/pdf/2005.06202v2#page=5), for elementary subgraphs and the cycle factor. -/
@[expose] public def component (c : Perm V) : Finset (Perm V) := {c, c⁻¹}

/-- **Support of an unoriented component.** Take the union of the supports of its
orientations. Reversing a cycle does not change its vertex set.

Source: Hameed et al., [§2, pp. 4–5](https://arxiv.org/pdf/2005.06202v2#page=4), for the order of an elementary subgraph. -/
@[expose] public def vertices (d : Finset (Perm V)) : Finset V := d.biUnion Perm.supportFinset

/-- **Elementary figure in a simple graph.** Each component is one unoriented cyclic
permutation of adjacent vertices. Different components have disjoint vertex sets. Thus
transpositions encode isolated edges, longer cycles encode polygon components, and unused
vertices are absent. The empty figure is allowed.

Source: Hameed et al., [§2, definition before Theorem 2.3, pp. 4–5](https://arxiv.org/pdf/2005.06202v2#page=4). -/
public def Elementary (G : SimpleGraph V) (F : Finset (Finset (Perm V))) : Prop :=
  (∀ d ∈ F, ∃ c : Perm V, d = component c ∧ c.IsCycle ∧ ∀ i ∈ c.supportFinset, G.Adj i (c i)) ∧
  (F : Set (Finset (Perm V))).PairwiseDisjoint vertices

/-- **Unoriented figure of a permutation term.** Take its nontrivial disjoint cycles and
forget their directions. Fixed points are not components.

Source: Hameed et al., [§2, Theorem 2.3, p. 5](https://arxiv.org/pdf/2005.06202v2#page=5), for the elementary subgraphs in the coefficient expansion. -/
@[expose] public def figure (p : Perm V) := p.cycleFactorsFinset.image component

private lemma verts (c : Perm V) : vertices (component c) = c.supportFinset := by
  simp [vertices, component]
private lemma member {p c : Perm V} : p ∈ component c ↔ p = c ∨ p = c⁻¹ := by simp [component]
private lemma flip (c : Perm V) : component c⁻¹ = component c := by
  simp [component, Finset.pair_comm]
private lemma recover {p c : Perm V} (h : p ∈ component c) : component p = component c := by
  rcases member.mp h with rfl | rfl
  · rfl
  · exact flip _
private lemma comp_card {c : Perm V} (h : c.IsCycle) :
    (component c).card = if c.supportFinset.card = 2 then 1 else 2 := by
  classical
  have eq : c = c⁻¹ ↔ c.supportFinset.card = 2 := by
    have low := h.two_le_card_supportFinset
    constructor
    · intro same; have pow : c ^ 2 = 1 := by
        rw [pow_two, show c * c = c * c⁻¹ from congrArg (c*·) same, mul_inv_cancel]
      have dvd := orderOf_dvd_iff_pow_eq_one.mpr pow; rw [h.orderOf] at dvd
      exact le_antisymm (Nat.le_of_dvd (by decide) dvd) low
    · intro two; have pow := pow_orderOf_eq_one c; rw [h.orderOf, two, pow_two] at pow
      exact eq_inv_of_mul_eq_one_left pow
  by_cases same : c = c⁻¹
  · simp [component, (eq.mp same), ← same]
  · simp [component, same, eq.not.mp same]

private abbrev Fits (G : SimpleGraph V) (p : Perm V) := ∀ i ∈ p.supportFinset, G.Adj i (p i)
private lemma fits_inv {G : SimpleGraph V} {p : Perm V} (h : Fits G p) : Fits G p⁻¹ := by
  intro i hi
  have k : p⁻¹ i ∈ p.supportFinset := by
    rw [← supportFinset_inv p]
    exact apply_mem_supportFinset.mpr hi
  simpa using (h _ k).symm
private lemma factors_fit {G : SimpleGraph V} {p c : Perm V} (h : Fits G p)
    (hc : c ∈ p.cycleFactorsFinset) : Fits G c := by
  intro i hi; rw [(mem_cycleFactorsFinset_iff.mp hc).2 _ hi]
  exact h _ (mem_cycleFactorsFinset_supportFinset_le hc hi)
private lemma inj_component (p : Perm V) :
    Set.InjOn component (p.cycleFactorsFinset : Set (Perm V)) := by
  intro c hc d hd eq; by_contra ne
  have dj := (p.cycleFactorsFinset_pairwise_disjoint hc hd ne).disjoint_supportFinset
  have same : c.supportFinset = d.supportFinset := by simpa only [verts] using congrArg vertices eq
  obtain ⟨i, hi⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_supportFinset
  exact Finset.disjoint_left.mp dj hi (same ▸ hi)
private lemma valid {G : SimpleGraph V} {p : Perm V} (h : Fits G p) : Elementary G (figure p) := by
  constructor
  · intro d hd; obtain ⟨c, hc, rfl⟩ := mem_image.mp hd
    exact ⟨c, rfl, (mem_cycleFactorsFinset_iff.mp hc).1, factors_fit h hc⟩
  · intro x hx y hy ne; obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
    change _root_.Disjoint (vertices (component c)) (vertices (component d))
    rw [verts, verts]
    exact (p.cycleFactorsFinset_pairwise_disjoint hc hd
      (fun e => ne (congrArg _ e))).disjoint_supportFinset

private abbrev Choice (F : Finset (Finset (Perm V))) := (d : F) → ↥d.val
private def selected {F : Finset (Finset (Perm V))} (f : Choice F) : Finset (Perm V) :=
  univ.image fun d => (f d).val
private lemma pick_spec {F : Finset (Finset (Perm V))} {G : SimpleGraph V} (h : Elementary G F)
    (f : Choice F) (d : F) : component (f d).val = d.val ∧
      (f d).val.IsCycle ∧ Fits G (f d).val := by
  obtain ⟨c, e, hc, hf⟩ := h.1 _ d.prop
  have k : (f d).val ∈ component c := (congrArg (fun t => (f d).val ∈ t) e).mp (f d).prop
  refine ⟨(recover k).trans e.symm, ?_⟩; rcases member.mp k with k | k <;> rw [k]
  · exact ⟨hc, hf⟩
  · exact ⟨hc.inv, fits_inv hf⟩
private lemma select_disj {F : Finset (Finset (Perm V))} {G : SimpleGraph V} (h : Elementary G F)
    (f : Choice F) : (selected f : Set (Perm V)).Pairwise Perm.Disjoint := by
  rintro _ hx _ hy ne; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  have dj := h.2 i.prop j.prop (fun eq => ne (congrArg (fun d => (f d).val) (Subtype.ext eq)))
  change _root_.Disjoint (vertices i.val) (vertices j.val) at dj
  rw [← (pick_spec h f i).1, ← (pick_spec h f j).1, verts, verts] at dj
  exact disjoint_iff_disjoint_supportFinset.mpr dj
private noncomputable def assemble {F : Finset (Finset (Perm V))} {G : SimpleGraph V}
    (h : Elementary G F) (f : Choice F) : Perm V :=
  (selected f).noncommProd id ((select_disj h f).mono' (fun _ _ hd => hd.commute))
private lemma factors_assemble {F : Finset (Finset (Perm V))} {G : SimpleGraph V}
    (h : Elementary G F)
    (f : Choice F) : (assemble h f).cycleFactorsFinset = selected f := by
  apply cycleFactorsFinset_eq_finset.mpr; refine ⟨?_, select_disj h f, rfl⟩
  rintro c hc; obtain ⟨i, _, rfl⟩ := mem_image.mp hc; exact (pick_spec h f i).2.1
private lemma figure_assemble {F : Finset (Finset (Perm V))} {G : SimpleGraph V}
    (h : Elementary G F)
    (f : Choice F) : figure (assemble h f) = F := by
  unfold figure; rw [factors_assemble]; ext d; constructor
  · intro hd; obtain ⟨c, hc, rfl⟩ := mem_image.mp hd; obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    rw [(pick_spec h f i).1]; exact i.prop
  · intro hd; let i : F := ⟨d, hd⟩
    exact mem_image.mpr ⟨_, mem_image.mpr ⟨i, mem_univ _, rfl⟩, (pick_spec h f i).1⟩
private lemma fits_assemble {F : Finset (Finset (Perm V))} {G : SimpleGraph V} (h : Elementary G F)
    (f : Choice F) : Fits G (assemble h f) := by
  classical
  intro i hi; let p := assemble h f
  have hc : p.cycleOf i ∈ selected f :=
    (factors_assemble h f) ▸ (cycleOf_mem_cycleFactorsFinset_iff.mpr hi)
  obtain ⟨j, _, eq⟩ := mem_image.mp hc; have hf := (pick_spec h f j).2.2
  rw [eq] at hf; have moved : p i ≠ i := Perm.mem_supportFinset_iff.mp hi
  have k : i ∈ (p.cycleOf i).supportFinset :=
    Perm.mem_supportFinset_iff.mpr (by rw [cycleOf_apply_self]; exact moved)
  simpa only [cycleOf_apply_self, p] using hf i k

/-- **Enumeration of elementary subgraphs.** Enumerate supported partial cycle covers as
permutations fixing the unused vertices, then discard the orientations and repetitions.

Source: Hameed et al., [§2, Theorem 2.3, pp. 4–5](https://arxiv.org/pdf/2005.06202v2#page=5), for the indexing set of elementary subgraphs. -/
@[expose] public def figures (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset (Finset (Perm V))) :=
  (univ.filter fun p : Perm V => ∀ i ∈ p.supportFinset, G.Adj i (p i)).image figure
private abbrev allowed (G : SimpleGraph V) [DecidableRel G.Adj] :=
  univ.filter fun p : Perm V => ∀ i ∈ p.supportFinset, G.Adj i (p i)
private lemma mem_allowed {G : SimpleGraph V} [DecidableRel G.Adj] {p : Perm V} :
    p ∈ allowed G ↔ Fits G p := by simp [allowed, Fits]

/-- **Completeness of elementary-figure enumeration.** The figures enumerated from the
adjacency relation are exactly the vertex-disjoint families of supported components.

Source: Hameed et al., [§2, pp. 4–5](https://arxiv.org/pdf/2005.06202v2#page=4), defining elementary subgraphs. -/
public theorem mem_figures (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Finset (Perm V))) :
    F ∈ figures G ↔ Elementary G F := by
  classical
  constructor
  · intro inF; obtain ⟨p, h, rfl⟩ := mem_image.mp inF; exact valid (mem_allowed.mp h)
  · intro h; let f : Choice F := fun d => by
      let c := (h.1 _ d.prop).choose; have k := (h.1 _ d.prop).choose_spec.1
      exact ⟨c, (congrArg (fun z => c ∈ z) k).mpr (member.mpr (Or.inl rfl))⟩
    exact mem_image.mpr ⟨_, mem_allowed.mpr (fits_assemble h f), figure_assemble h f⟩

private noncomputable def readFactors (p : Perm V) {F : Finset (Finset (Perm V))}
    (eq : figure p = F) : Choice F :=
  fun d => by
    have mem := (congrArg (fun z => d.val ∈ z) eq).mpr d.prop
    let c := (mem_image.mp mem).choose
    have e : component c = d.val := (mem_image.mp mem).choose_spec.2
    exact ⟨c, (congrArg (fun z => c ∈ z) e).mp (member.mpr (Or.inl rfl))⟩
private lemma read_spec (p : Perm V) {F} (eq : figure p = F) (d : F) :
    (readFactors p eq d).val ∈ p.cycleFactorsFinset ∧ component (readFactors p eq d).val = d.val :=
  (mem_image.mp ((congrArg (fun z => d.val ∈ z) eq).mpr d.prop)).choose_spec

/-- **Orientation multiplicity.** On an elementary figure the number of supported
permutations that induce it is $2^c$, where $c$ counts components having more than two
vertices. Neither the starting vertex of a cycle nor an orientation of an isolated edge
supplies another factor.

Source: Hameed et al., [§2, Theorem 2.3, p. 5](https://arxiv.org/pdf/2005.06202v2#page=5), for the factor attached to the cycle count. -/
public theorem orientations (G : SimpleGraph V) [DecidableRel G.Adj] {F} (h : Elementary G F) :
    ((univ.filter fun p : Perm V => ∀ i ∈ p.supportFinset, G.Adj i (p i)).filter
      (fun p => figure p = F)).card =
      2 ^ (F.filter fun d => 2 < (vertices d).card).card := by
  classical
  let T := (allowed G).filter fun p => figure p = F
  let build (f : Choice F) : T :=
    ⟨assemble h f, mem_filter.mpr ⟨mem_allowed.mpr (fits_assemble h f), figure_assemble h f⟩⟩
  let read (p : T) := readFactors p.val (mem_filter.mp p.prop).2
  have left (f : Choice F) : read (build f) = f := by
    funext d; apply Subtype.ext; apply inj_component (assemble h f)
    · exact (read_spec _ _ d).1
    · rw [factors_assemble]; exact mem_image.mpr ⟨d, mem_univ _, rfl⟩
    · exact (read_spec _ _ d).2.trans (pick_spec h f d).1.symm
  have right (p : T) : build (read p) = p := by
    apply Subtype.ext; apply cycleFactorsFinset_injective
    change (assemble h (read p)).cycleFactorsFinset = _; rw [factors_assemble]; ext c
    constructor
    · intro hc; obtain ⟨d, _, rfl⟩ := mem_image.mp hc; exact (read_spec _ _ d).1
    · intro hc
      have mem : component c ∈ F := (mem_filter.mp p.prop).2 ▸ mem_image_of_mem component hc
      let d : F := ⟨_, mem⟩; refine mem_image.mpr ⟨d, mem_univ _, ?_⟩
      exact inj_component p.val (read_spec _ _ d).1 hc (read_spec _ _ d).2
  let e : Choice F ≃ T := ⟨build, read, left, right⟩
  change T.card = _; rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_pi]
  simp_rw [Fintype.card_coe]; rw [prod_coe_sort]
  have counts (d) (hd : d ∈ F) : d.card = if 2 < (vertices d).card then 2 else 1 := by
    obtain ⟨c, rfl, hc, _⟩ := h.1 _ hd
    rw [verts, comp_card hc]
    have low := hc.two_le_card_supportFinset
    split_ifs <;> omega
  rw [prod_congr rfl counts, ← prod_filter]; simp

/-- **Weight carried by a component.** Multiply $w(\{i,c(i)\})$ once per moved vertex in
either orientation $c$. On an isolated edge this uses the edge weight twice. On a polygon
the successive unoriented edges each occur once. The default for an empty component code
is one; it is never used on an elementary figure.

Source: Hameed et al., [§2, p. 4 and Theorem 2.3, p. 5](https://arxiv.org/pdf/2005.06202v2#page=5), for the weights of edges versus cycle components. -/
public noncomputable def weight [CommMonoid R] (w : Sym2 V → R) (d : Finset (Perm V)) : R :=
  if h : d.Nonempty then ∏ i ∈ h.choose.supportFinset, w s(i, h.choose i) else 1
private abbrev mass [CommMonoid R] (w : Sym2 V → R) (p : Perm V) :=
  ∏ i ∈ p.supportFinset, w s(i, p i)
private lemma mass_inv [CommMonoid R] (w : Sym2 V → R) (p : Perm V) : mass w p⁻¹ = mass w p := by
  apply prod_equiv p⁻¹
  · intro i; rw [supportFinset_inv]
    simpa only [supportFinset_inv] using (Perm.apply_mem_supportFinset (f := p⁻¹) (x := i)).symm
  · intro i _; simp [Sym2.eq_swap]
private lemma weight_of [CommMonoid R] (w : Sym2 V → R) (p : Perm V) :
    weight w (component p) = mass w p := by
  have ne : (component p).Nonempty := ⟨p, member.mpr (Or.inl rfl)⟩
  unfold weight; rw [dite_eq_left ne]; change mass w ne.choose = _
  rcases member.mp ne.choose_spec with e | e <;> rw [e]; exact mass_inv w p
private lemma occupied (p : Perm V) : (figure p).biUnion vertices = p.supportFinset := by
  classical
  ext i; constructor
  · intro hi; obtain ⟨d, hd, hi⟩ := mem_biUnion.mp hi; obtain ⟨c, hc, rfl⟩ := mem_image.mp hd
    rw [verts] at hi; exact mem_cycleFactorsFinset_supportFinset_le hc hi
  · intro hi; have hc := cycleOf_mem_cycleFactorsFinset_iff.mpr hi
    refine mem_biUnion.mpr ⟨_, mem_image_of_mem component hc, ?_⟩
    rw [verts, Perm.mem_supportFinset_iff, cycleOf_apply_self]
    exact Perm.mem_supportFinset_iff.mp hi
private lemma factor_mass [CommMonoid R] (w : Sym2 V → R) (p : Perm V) :
    ∏ d ∈ figure p, weight w d = mass w p := by
  classical
  have dj :=
    (valid (G := (⊤ : SimpleGraph V)) (p := p)
      (fun i hi => (Perm.mem_supportFinset_iff.mp hi).symm)).2
  unfold mass; rw [← occupied p, prod_biUnion dj]; apply prod_congr rfl
  intro d hd; obtain ⟨c, hc, rfl⟩ := mem_image.mp hd; rw [verts, weight_of]; apply prod_congr rfl
  intro i hi; rw [(mem_cycleFactorsFinset_iff.mp hc).2 i hi]

/-- **Weighted adjacency for the Sachs expansion.** Put the weight of the unordered pair on
each edge and zero elsewhere. The graph is simple, so all diagonal entries vanish. Unit
weights give Mathlib's adjacency matrix.

Source: Hameed et al., [§2, p. 4](https://arxiv.org/pdf/2005.06202v2#page=4). -/
@[expose] public def adjacency [Zero R] (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → R) :
    Matrix V V R :=
  Matrix.of fun i j => if G.Adj i j then w s(i, j) else 0

/-- **Sachs contribution of an elementary figure.** Use one minus sign per component, a
factor of two per component of order greater than two, and the product of the individual
component weights. Empty products are one.

Source: Hameed et al., [Theorem 2.3, p. 5](https://arxiv.org/pdf/2005.06202v2#page=5). -/
public noncomputable def contribution [CommRing R] (w : Sym2 V → R)
    (F : Finset (Finset (Perm V))) : R :=
  2 ^ (F.filter fun d => 2 < (vertices d).card).card * ((-1) ^ F.card * ∏ d ∈ F, weight w d)

private lemma sign_norm [CommRing R] (p : Perm V) :
    ((sign p : ℤ) : R) * (-1) ^ p.supportFinset.card = (-1) ^ (figure p).card := by
  rw [sign_of_cycleType, sum_cycleType]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  have n : p.cycleType.card = (figure p).card := by
    simp [cycleType_def, figure, card_image_of_injOn (inj_component p)]
  rw [n, add_comm, pow_add, mul_assoc, ← mul_pow]; simp
private lemma term [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → R)
    (p : Perm V) :
    (((sign p : ℤ) : R[X]) * ∏ j, (adjacency G w).charmatrix (p j) j) =
      if p ∈ allowed G then C ((-1) ^ (figure p).card * ∏ d ∈ figure p, weight w d) *
        X ^ (Fintype.card V - p.supportFinset.card) else 0 := by
  classical
  let A := adjacency G w
  by_cases ok : p ∈ allowed G
  · rw [ite_eq_left_iff.mpr (by simp [ok]), factor_mass]
    have moved (i) (hi : i ∈ p.supportFinset) : A.charmatrix (p i) i = -C (w s(i, p i)) := by
      rw [charmatrix_apply_ne _ _ _ (Perm.mem_supportFinset_iff.mp hi)]
      simp [A, adjacency, ((mem_allowed.mp ok) i hi).symm, Sym2.eq_swap]
    have fixed (i) (hi : i ∈ p.supportFinsetᶜ) : A.charmatrix (p i) i = X := by
      rw [notMem_supportFinset_iff.mp (mem_compl.mp hi), charmatrix_apply_eq]; simp [A, adjacency]
    change _ * (∏ i, A.charmatrix (p i) i) = _; rw [← prod_mul_prod_compl p.supportFinset,
      prod_congr rfl moved, prod_congr rfl fixed, prod_const, card_compl, prod_neg, ← map_prod]
    have signP := sign_norm (R := R[X]) p
    rw [map_mul, map_pow, map_neg, map_one]; change _ = (-1 : R[X]) ^ _ * C (mass w p) * _
    rw [← signP]; ring
  · rw [ite_eq_right_iff.mpr (fun yes => (ok yes).elim)]
    have bad : ¬Fits G p := fun fits => ok (mem_allowed.mpr fits)
    unfold Fits at bad; push Not at bad
    obtain ⟨i, hi, no⟩ := bad
    have zero : A.charmatrix (p i) i = 0 := by
      rw [charmatrix_apply_ne _ _ _ (Perm.mem_supportFinset_iff.mp hi)]
      simp [A, adjacency, show ¬G.Adj (p i) i from fun e => no e.symm]
    rw [prod_eq_zero (f := fun j => A.charmatrix (p j) j) (mem_univ i) zero, mul_zero]

/-- **Weighted Harary–Sachs polynomial.** For a finite simple graph with weights in a
commutative ring, each elementary figure contributes one term to the characteristic
polynomial of its weighted adjacency matrix. The exponent of $X$ is the number of unused
vertices. Zero weights and zero divisors are allowed.

Source: Hameed, Shijin, Soorya, Germina and Zaslavsky, [*Signed Distance in Signed Graphs*,
§2, Theorem 2.3, pp. 4–5](https://arxiv.org/pdf/2005.06202v2#page=5), for the weight factors;
Sachs, [§II.2, Satz 1′, (2), pp. 121–122](https://publi.math.unideb.hu/paper/2926/download/10_5486_PMD_1964_11_1-4_15.pdf#page=3),
for the indexing by the number of vertices of the figure. -/
public theorem polynomial [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → R) :
    (adjacency G w).charpoly =
      ∑ F ∈ figures G, C (contribution w F) * X ^ (Fintype.card V - (F.biUnion vertices).card) := by
  classical
  let T (F : Finset (Finset (Perm V))) :=
    C ((-1) ^ F.card * ∏ d ∈ F, weight w d) *
      X ^ (Fintype.card V - (F.biUnion vertices).card)
  have t (p : Perm V) : (((sign p : ℤ) : R[X]) * ∏ j, (adjacency G w).charmatrix (p j) j) =
      if p ∈ allowed G then T (figure p) else 0 := by rw [term]; simp only [T, occupied]
  rw [Matrix.charpoly, Matrix.det_apply']; simp_rw [t]; rw [← sum_filter]
  have keep : univ.filter (fun p => p ∈ allowed G) = allowed G := by ext; simp
  rw [keep, ← sum_fiberwise_of_maps_to' (g := figure) (t := figures G)
    (fun _ hp => mem_image_of_mem _ hp) T]
  apply sum_congr rfl; intro F hf
  rw [sum_const, orientations G ((mem_figures G F).mp hf), nsmul_eq_mul]
  simp [contribution, T, mul_assoc, show C (2 : R) = (2 : R[X]) by exact map_ofNat C 2]

/-- **Weighted Harary–Sachs coefficient theorem.** For a finite simple graph with weights
in any commutative ring and $0\le k\le |V|$, the coefficient of $X^{|V|-k}$ is a sum over
elementary subgraphs occupying exactly $k$ vertices. An isolated edge contributes its
squared weight, each cycle of length at least three contributes twice its edge product,
and each component contributes one minus sign.

Source: Hameed et al., [Theorem 2.3, p. 5](https://arxiv.org/pdf/2005.06202v2#page=5),
for $w(B)w(B_2)$ with nonzero field weights; Sachs, [§II.2, Satz 1′, (2), pp. 121–122](https://publi.math.unideb.hu/paper/2926/download/10_5486_PMD_1964_11_1-4_15.pdf#page=3),
for the degree $|V|-k$ in the unweighted expansion. -/
public theorem coefficient [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → R)
    (k : ℕ) (hk : k ≤ Fintype.card V) : (adjacency G w).charpoly.coeff (Fintype.card V - k) =
      ∑ F ∈ (figures G).filter (fun F => (F.biUnion vertices).card = k), contribution w F := by
  classical
  rw [polynomial, finsetSum_coeff, sum_filter]; apply sum_congr rfl; intro F _
  rw [coeff_C_mul_X_pow]; have bound := (F.biUnion vertices).card_le_univ
  split_ifs <;> first | rfl | omega

private def links (p : Perm V) := p.supportFinset.image fun i => s(i, p i)
private lemma inv_links (p : Perm V) : links p⁻¹ = links p := by
  ext e; constructor
  · intro he; obtain ⟨i, hi, rfl⟩ := mem_image.mp he; refine mem_image.mpr ⟨p⁻¹ i, ?_, ?_⟩
    · rw [← supportFinset_inv p]; exact apply_mem_supportFinset.mpr hi
    · simp [Sym2.eq_swap]
  · intro he; obtain ⟨i, hi, rfl⟩ := mem_image.mp he; refine mem_image.mpr ⟨p i, ?_, ?_⟩
    · rw [supportFinset_inv]; exact apply_mem_supportFinset.mpr hi
    · simp [Sym2.eq_swap]

/-- **Undirected edges of an elementary component.** Extract its unordered edges, retaining
each once even for a transposition. Both orientations of the same polygon give the same set.

Source: Hameed et al., [§2, pp. 4–5](https://arxiv.org/pdf/2005.06202v2#page=4), for the edges of an elementary subgraph. -/
@[expose] public def edges (d : Finset (Perm V)) : Finset (Sym2 V) :=
  d.biUnion fun c => c.supportFinset.image fun i => s(i, c i)
private lemma edges_component (p : Perm V) : edges (component p) = links p := by
  change (component p).biUnion links = _; simp [component, inv_links]
private lemma edge_product [CommMonoid R] (w : Sym2 V → R) {p : Perm V} (h : p.IsCycle) :
    mass w p = (∏ e ∈ links p, w e) *
      (if p.supportFinset.card = 2 then ∏ e ∈ links p, w e else 1) := by
  by_cases two : p.supportFinset.card = 2
  · obtain ⟨a, b, ne, rfl⟩ := card_supportFinset_eq_two.mp two
    simp [mass, links, supportFinset_swap ne, ne, Sym2.eq_swap]
  · have inj : Set.InjOn (fun i => s(i, p i)) (p.supportFinset : Set V) := by
      intro i hi j hj eq; rcases Sym2.eq_iff.mp eq with ⟨v, _⟩ | ⟨e, f⟩
      · exact v
      · have ni := Perm.mem_supportFinset_iff.mp hi
        have v := h.eq_swap_of_apply_apply_eq_self ni (by rw [f, e.symm])
        exact (two (v ▸ card_supportFinset_swap ni.symm)).elim
    simp only [two, ↓reduceIte, mul_one, links, prod_image inj]

/-- **The edge-weight convention in the Sachs formula.** The weight of a valid component
is the product over its distinct edges, multiplied by the same product again if the
component has two vertices. Thus an isolated edge contributes $w_e^2$, and a longer cycle
uses each edge once, including with signed or zero weights.

Source: Hameed et al., [§2, Theorem 2.3, p. 5](https://arxiv.org/pdf/2005.06202v2#page=5), the factors $w(B)w(B_2)$. -/
public theorem weight_edges [CommMonoid R] (w : Sym2 V → R) {G : SimpleGraph V} {F}
    (h : Elementary G F)
    {d} (hd : d ∈ F) : weight w d = (∏ e ∈ edges d, w e) *
      if (vertices d).card = 2 then ∏ e ∈ edges d, w e else 1 := by
  obtain ⟨c, rfl, hc, _⟩ := h.1 _ hd; rw [weight_of, verts, edges_component]
  exact edge_product w hc

private lemma moved_iff {p : Perm V} (x : V) : x ∈ p.supportFinset ↔ ∃ y, s(x, y) ∈ links p := by
  constructor
  · exact fun hx => ⟨p x, mem_image_of_mem _ hx⟩
  · rintro ⟨y, he⟩; obtain ⟨j, hj, e⟩ := mem_image.mp he
    rcases Sym2.eq_iff.mp e with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hj
    · exact apply_mem_supportFinset.mpr hj
private lemma successor {p q : Perm V} (same : links p = links q) (i : V)
    (hi : i ∈ p.supportFinset) :
    p i = q i ∨ p i = q⁻¹ i := by
  have he : s(i, p i) ∈ links q := same ▸ mem_image_of_mem _ hi
  obtain ⟨j, _, e⟩ := mem_image.mp he
  rcases Sym2.eq_iff.mp e with ⟨rfl, h⟩ | ⟨h, k⟩
  · exact Or.inl h.symm
  · exact Or.inr (q.injective (by simp [← h, k]))
private lemma propagate {p q : Perm V} (same : links p = links q) {i : V} (hi : i ∈ p.supportFinset)
    (go : p i = q i) : p (p i) = q (p i) := by
  rcases successor same (p i) (apply_mem_supportFinset.mpr hi) with k | k
  · exact k
  have back : p (p i) = i := by rw [k, go]; simp
  have both : ∀ z, s(i, z) ∈ links p → z = p i := by
    intro z he; obtain ⟨j, _, e⟩ := mem_image.mp he
    rcases Sym2.eq_iff.mp e with ⟨ji, jz⟩ | ⟨jz, ji⟩
    · rw [← ji, ← jz]
    · rw [← jz]; exact p.injective (ji.trans back.symm)
  have inQ : i ∈ q.supportFinset :=
    Perm.mem_supportFinset_iff.mpr (go ▸ Perm.mem_supportFinset_iff.mp hi)
  have he : s(i, q⁻¹ i) ∈ links p := by
    rw [same, ← inv_links q]
    exact mem_image_of_mem _ (by simpa only [supportFinset_inv] using inQ)
  have prev := both _ he
  rw [back, ← prev]; simp
private lemma carries {p q c : Perm V} (same : links p = links q) (hc : c ∈ p.cycleFactorsFinset)
    {i} (hi : i ∈ c.supportFinset) (go : p i = q i) : c ∈ q.cycleFactorsFinset := by
  obtain ⟨cyc, val⟩ := mem_cycleFactorsFinset_iff.mp hc
  refine mem_cycleFactorsFinset_iff.mpr ⟨cyc, ?_⟩; intro j hj
  obtain ⟨k, rfl⟩ := cyc.exists_pow_eq
    (Perm.mem_supportFinset_iff.mp hi) (Perm.mem_supportFinset_iff.mp hj)
  clear hj; induction k with
  | zero => simpa using (val i hi).trans go
  | succ k ih =>
    let a := (c ^ k) i; have ha : a ∈ c.supportFinset := pow_apply_mem_supportFinset.mpr hi
    have step : c a = p a := val _ ha
    rw [pow_succ', Perm.mul_apply]; change c (c a) = q (c a)
    exact (val _ (apply_mem_supportFinset.mpr ha)).trans
      (step ▸ propagate same (mem_cycleFactorsFinset_supportFinset_le hc ha) (step.symm.trans ih))
private lemma agrees {p q : Perm V} (cyc : p.IsCycle) (same : links p = links q) {i}
    (hi : i ∈ p.supportFinset) (go : p i = q i) : p = q := by
  apply Equiv.ext; intro j; by_cases hj : j ∈ p.supportFinset
  · have self : p ∈ p.cycleFactorsFinset := mem_cycleFactorsFinset_iff.mpr ⟨cyc, fun _ _ => rfl⟩
    exact (mem_cycleFactorsFinset_iff.mp (carries same self hi go)).2 j hj
  · have hq : j ∉ q.supportFinset := by simpa only [moved_iff, same] using hj
    rw [notMem_supportFinset_iff.mp hj, notMem_supportFinset_iff.mp hq]

/-- **No duplicate undirected components.** If two cyclic permutations give the same set of
unordered edges, they differ at most by reversal. Conversely reversal always leaves the edges
unchanged. This identifies the component codes with ordinary unoriented edge components.

Source: Hameed et al., [§2, pp. 4–5](https://arxiv.org/pdf/2005.06202v2#page=4), for the use of ordinary subgraphs in the weighted Sachs theorem. -/
public theorem component_ext {c d : Perm V} (hc : c.IsCycle) :
    edges (component c) = edges (component d) ↔ component c = component d := by
  refine ⟨?_, congrArg edges⟩; rw [edges_component, edges_component]; intro same
  obtain ⟨i, hi⟩ := hc.nonempty_supportFinset
  rcases successor same i hi with k | k
  · exact congrArg _ (agrees hc same hi k)
  · rw [agrees hc (same.trans (inv_links d).symm) hi k, flip]

private lemma union_edges (p : Perm V) : (figure p).biUnion edges = links p := by
  ext e; constructor
  · intro he; obtain ⟨d, hd, he⟩ := mem_biUnion.mp he; obtain ⟨c, hc, rfl⟩ := mem_image.mp hd
    rw [edges_component] at he; obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    rw [(mem_cycleFactorsFinset_iff.mp hc).2 _ hi]
    exact mem_image_of_mem _ (mem_cycleFactorsFinset_supportFinset_le hc hi)
  · intro he; obtain ⟨i, hi, rfl⟩ := mem_image.mp he; classical
    let c := p.cycleOf i
    have hc : c ∈ p.cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr hi
    refine mem_biUnion.mpr ⟨component c, mem_image_of_mem _ hc, ?_⟩
    rw [edges_component]
    have ci : i ∈ c.supportFinset := by simpa [c, Perm.mem_supportFinset_iff] using hi
    exact mem_image.mpr ⟨i, ci, by simp [c]⟩
private lemma reverse_factor {p c : Perm V} (hf : c ∈ p⁻¹.cycleFactorsFinset) :
    c⁻¹ ∈ p.cycleFactorsFinset := by
  obtain ⟨cyc, val⟩ := mem_cycleFactorsFinset_iff.mp hf
  refine mem_cycleFactorsFinset_iff.mpr ⟨cyc.inv, ?_⟩; intro i hi
  have inside : c⁻¹ i ∈ c.supportFinset := by
    rw [← supportFinset_inv c]
    exact apply_mem_supportFinset.mpr hi
  have eq := val _ inside; apply p⁻¹.injective; simpa [eq_comm] using eq.symm
private lemma figure_subset {p q : Perm V} (same : links p = links q) : figure p ⊆ figure q := by
  intro d hd; obtain ⟨c, hc, rfl⟩ := mem_image.mp hd
  have cyc := (mem_cycleFactorsFinset_iff.mp hc).1
  obtain ⟨i, hi⟩ := cyc.nonempty_supportFinset
  rcases successor same i (mem_cycleFactorsFinset_supportFinset_le hc hi) with go | go
  · exact mem_image_of_mem _ (carries same hc hi go)
  · exact mem_image.mpr ⟨c⁻¹, reverse_factor (carries (same.trans (inv_links q).symm) hc hi go),
      flip c⟩

/-- **Elementary figures are determined by their actual edge sets.** On valid figures the
union of the unordered edge sets is injective: no orientation choices or alternative component
decompositions count the same subgraph twice. That the occupied vertices of an elementary
figure are exactly the endpoints of these edges is `subgraph_edges`.

Source: Hameed et al., [§2, pp. 4–5, Theorem 2.3](https://arxiv.org/pdf/2005.06202v2#page=5), for elementary *subgraphs* as the summation index. -/
public theorem edgeSet_injective (G : SimpleGraph V) [DecidableRel G.Adj] :
    Set.InjOn (fun F => F.biUnion edges) (figures G : Set (Finset (Finset (Perm V)))) := by
  intro F hF H hH eq; obtain ⟨p, _, rfl⟩ := mem_image.mp hF; obtain ⟨q, _, rfl⟩ := mem_image.mp hH
  have same : links p = links q := (union_edges p).symm.trans (eq.trans (union_edges q))
  exact Subset.antisymm (figure_subset same) (figure_subset same.symm)

/-- **Finite Sachs coefficient calculation.** For order $k$ sum over figures with $k$
occupied vertices. Multiply each distinct edge weight once, and include a second copy of
each isolated-edge weight. Each cycle gives a factor of two, each component a minus sign.

Source: Hameed et al., [Theorem 2.3, p. 5](https://arxiv.org/pdf/2005.06202v2#page=5), for the edge and cycle factors used by the calculation. -/
@[expose] public def evaluate [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → R) (k : ℕ) : R :=
  ∑ F ∈ (figures G).filter (fun F => (F.biUnion vertices).card = k),
    2 ^ (F.filter fun d => 2 < (vertices d).card).card * ((-1) ^ F.card * ∏ d ∈ F,
      ((∏ e ∈ edges d, w e) * if (vertices d).card = 2 then ∏ e ∈ edges d, w e else 1))

/-- **Correctness of the Sachs evaluator.** For every $k$ up to the graph order its return
value equals the actual characteristic-polynomial coefficient of degree $|V|-k$, not a bound
or an evaluation of the polynomial at a sample point.

Source: Hameed et al., [Theorem 2.3, p. 5](https://arxiv.org/pdf/2005.06202v2#page=5). -/
public theorem evaluate_eq [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → R) {k : ℕ}
    (hk : k ≤ Fintype.card V) : evaluate G w k =
      (adjacency G w).charpoly.coeff (Fintype.card V - k) := by
  rw [coefficient G w k hk]; apply sum_congr rfl; intro F hF
  unfold contribution; congr 2; apply prod_congr rfl; intro d hd
  exact (weight_edges w ((mem_figures _ _).mp (mem_filter.mp hF).1) hd).symm

/-- **Unit-weight Harary–Sachs coefficients.** For a finite simple graph and
$0\le k\le |V|$, each elementary subgraph on $k$ vertices contributes
$(-1)^{\#\text{components}}2^{\#\text{cycle components}}$
to the coefficient in degree $|V|-k$.

Source: H. Sachs, [*Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem
charakteristischen Polynom*, §II.2, Satz 1′, (2), pp. 121–122](https://publi.math.unideb.hu/paper/2926/download/10_5486_PMD_1964_11_1-4_15.pdf#page=3),
for the unweighted coefficient formula. Sachs credits F. Harary (1962) for the adjacency
determinant (p. 121, footnote 3); see also Clark and Cooper, [Theorem 1, p. 1](https://arxiv.org/pdf/1812.00468v2#page=1). -/
public theorem unweighted [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : k ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - k) =
    ∑ F ∈ (figures G).filter (fun F => (F.biUnion vertices).card = k),
      (-1 : R) ^ F.card * 2 ^ (F.filter fun d => 2 < (vertices d).card).card := by
  change (adjacency G (fun _ => (1 : R))).charpoly.coeff _ = _
  rw [← evaluate_eq G _ hk]; unfold evaluate; apply sum_congr rfl; intro F _
  simp [mul_comm]

private lemma incident_vertices {p : Perm V} {e : Sym2 V} (he : e ∈ links p) {x} (hx : x ∈ e) :
    x ∈ p.supportFinset := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp he
  rcases Sym2.mem_iff.mp hx with eq | eq
  · exact eq ▸ hj
  · exact eq ▸ apply_mem_supportFinset.mpr hj

/-- **Edge sets of elementary figures.** Every extracted unordered edge belongs to the
original graph, and distinct components have disjoint edge sets. The figure has no extra
isolated vertices beyond the endpoints of these edges.

Source: Hameed et al., [§2, pp. 4–5](https://arxiv.org/pdf/2005.06202v2#page=4), for disjoint edge and polygon components. -/
public theorem subgraph_edges {G : SimpleGraph V} {F} (h : Elementary G F) :
    (↑(F.biUnion edges) : Set (Sym2 V)) ⊆ G.edgeSet ∧
      (F : Set (Finset (Perm V))).PairwiseDisjoint edges ∧
      ∀ x, x ∈ F.biUnion vertices ↔ ∃ e ∈ F.biUnion edges, x ∈ e := by
  have part {d} (hd : d ∈ F) {e} (he : e ∈ edges d) {x} (hx : x ∈ e) : x ∈ vertices d := by
    obtain ⟨c, rfl, _, _⟩ := h.1 _ hd; rw [edges_component] at he; rw [verts]
    exact incident_vertices he hx
  refine ⟨?_, ?_, ?_⟩
  · intro e he; obtain ⟨d, hd, he⟩ := mem_biUnion.mp he; obtain ⟨c, rfl, _, fit⟩ := h.1 _ hd
    rw [edges_component] at he; obtain ⟨j, hj, rfl⟩ := mem_image.mp he; exact fit _ hj
  · intro a ha b hb ne; apply Finset.disjoint_left.mpr; intro e ea eb
    obtain ⟨x, hx⟩ : ∃ x, x ∈ e := by
      induction e with
      | mk x y => exact ⟨x, Sym2.mem_mk_left ..⟩
    exact Finset.disjoint_left.mp (h.2 ha hb ne) (part ha ea hx) (part hb eb hx)
  · intro x; constructor
    · intro hx; obtain ⟨d, hd, hx⟩ := mem_biUnion.mp hx; obtain ⟨c, rfl, _, _⟩ := h.1 _ hd
      rw [verts] at hx
      exact ⟨s(x, c x), mem_biUnion.mpr ⟨_, hd, edges_component c ▸ mem_image_of_mem _ hx⟩,
        Sym2.mem_mk_left ..⟩
    · rintro ⟨e, he, hx⟩; obtain ⟨d, hd, he⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨_, hd, part hd he hx⟩

/-- **Classical edge-set form of the Sachs contribution.** The weight factor is the product
over all edges of the figure times the product over its isolated edges. The sign uses the
total number of components, whereas the power of two counts only genuine cycles.

Source: Hameed et al., [§2, Theorem 2.3, p. 5](https://arxiv.org/pdf/2005.06202v2#page=5),
for the contribution $(-1)^{\kappa(B)}2^{c(B)}w(B)w(B_2)$. -/
public theorem contribution_edges [CommRing R] (w : Sym2 V → R) {G : SimpleGraph V} {F}
    (h : Elementary G F) :
    contribution w F = (-1) ^ F.card * 2 ^ (F.filter fun d => 2 < (vertices d).card).card *
      (∏ e ∈ F.biUnion edges, w e) *
      ∏ e ∈ (F.filter fun d => (vertices d).card = 2).biUnion edges, w e := by
  classical
  have dj := (subgraph_edges h).2.1
  have small : (↑(F.filter fun d => (vertices d).card = 2) : Set _).PairwiseDisjoint edges :=
    fun _ ha _ hb ne => dj (mem_filter.mp ha).1 (mem_filter.mp hb).1 ne
  unfold contribution; rw [prod_congr rfl fun d hd => weight_edges w h hd, prod_mul_distrib,
    prod_biUnion dj, prod_biUnion small, prod_filter]; ring

end SimpleGraph.Sachs
