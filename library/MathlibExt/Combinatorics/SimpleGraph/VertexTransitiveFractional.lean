/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.AlgebraicGraphTheory.LPRelaxations.FractionalClique
public import MathlibExt.Combinatorics.SimpleGraph.AlgebraicGraphTheory.LPRelaxations.FractionalColouring
public import MathlibExt.Combinatorics.SimpleGraph.VertexTransitive
public import MathlibExt.Combinatorics.SimpleGraph.Kneser
public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Fractional coloring and independence ratios of vertex-transitive graphs

The family of all maximum independent sets covers every vertex equally often. Counting these
incidences gives the no-homomorphism lemma, including its equality case, and explicit optimal
fractional colorings and cliques without invoking linear-programming strong duality.
-/

namespace SimpleGraph

open Finset MetaMathlibExt

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

open Classical in
private noncomputable abbrev blocks (G : SimpleGraph V) := G.indepSetFinset G.indepNum

private lemma member {s : Finset V} : s ∈ blocks G ↔ G.IsMaximumIndepSet s := by
  classical
  rw [mem_indepSetFinset_iff, isNIndepSet_iff]; constructor
  · rintro ⟨hs, size⟩; exact ⟨hs, fun t ht => ht.card_le_indepNum.trans_eq size.symm⟩
  · exact fun h => ⟨h.isIndepSet, G.maximumIndepSet_card_eq_indepNum _ h⟩

private lemma blocks_pos : 0 < (blocks G).card := by
  obtain ⟨s, hs⟩ := G.maximumIndepSet_exists; exact card_pos.mpr ⟨s, member.mpr hs⟩

omit [Fintype V] [DecidableEq V] in
private lemma map_ind {s : Finset V} (e : G ≃g G) (hs : G.IsIndepSet s) :
    G.IsIndepSet (s.map e.toEquiv.toEmbedding) := by
  intro u hu v hv ne edge
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hu; obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
  exact hs ha hb (fun eq => ne (congrArg e eq)) (e.map_rel_iff.mp edge)

private noncomputable abbrev freq (G : SimpleGraph V) (v : V) := ((blocks G).filter (v ∈ ·)).card

private lemma freq_eq (trans : G.IsVertexTransitive) (u v : V) : freq G u = freq G v := by
  classical
  obtain ⟨e, rfl⟩ := trans u v
  apply card_equiv e.toEquiv.finsetCongr; intro s
  have as_max {e : G ≃g G} {t : Finset V} (ht : t ∈ blocks G) :
      t.map e.toEquiv.toEmbedding ∈ blocks G := by
    have h := mem_indepSetFinset_iff.mp ht
    exact mem_indepSetFinset_iff.mpr ⟨map_ind e h.1, (card_map ..).trans h.2⟩
  have back : (s.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = s := by
    rw [Finset.map_map]
    have eq : e.toEquiv.toEmbedding.trans e.symm.toEquiv.toEmbedding =
         Function.Embedding.refl V := by
      ext x; exact e.toEquiv.symm_apply_apply x
    simp [eq]
  simp only [mem_filter, Equiv.finsetCongr_apply]; constructor
  · rintro ⟨b, hu⟩; exact ⟨as_max b, mem_map.mpr ⟨u, hu, rfl⟩⟩
  · rintro ⟨b, hu⟩; refine ⟨back ▸ as_max (e := e.symm) b, ?_⟩
    obtain ⟨x, hx, eq⟩ := mem_map.mp hu; exact e.injective eq ▸ hx

omit [DecidableEq W] in
private lemma count_pre (f : W → V) :
    (∑ s ∈ blocks G, (univ.filter fun x => f x ∈ s).card) = ∑ x, freq G (f x) := by
  simp only [freq, card_filter]; rw [sum_comm]

private lemma flag_count (trans : G.IsVertexTransitive) (v : V) :
    Fintype.card V * freq G v = (blocks G).card * G.indepNum := by
  have h := count_pre (G := G) (fun x : V => x)
  rw [sum_congr (g := fun _ => freq G v) rfl (fun x _ => freq_eq trans x v)] at h
  simpa [filter_mem_eq_inter, sum_congr rfl (fun s hs =>
    G.maximumIndepSet_card_eq_indepNum s (member.mp hs))] using h.symm

omit [Fintype V] [DecidableEq V] in
private lemma indep_pos [Finite V] [Nonempty V] : 0 < G.indepNum := by
  classical
  let x := Classical.arbitrary V
  have h : G.IsIndepSet ({x} : Finset V) := by simp [isIndepSet_iff]
  have pos : 1 ≤ G.indepNum := by simpa using h.card_le_indepNum
  omega

private lemma freq_pos [Nonempty V] (trans : G.IsVertexTransitive) (v : V) : 0 < freq G v := by
  have := flag_count trans v
  exact Nat.pos_of_ne_zero fun hz => by
    rw [hz, Nat.mul_zero] at this
    exact (Nat.mul_pos (blocks_pos (G := G)) (indep_pos (G := G))).ne' this.symm

omit [Fintype V] [DecidableEq W] in
private lemma pre_ind (f : H →g G) {s : Finset V} (hs : G.IsIndepSet s) :
    H.IsIndepSet (univ.filter fun x => f x ∈ s) := by
  intro x hx y hy _ adj
  have edge := f.map_adj adj
  exact hs (mem_filter.mp hx).2 (mem_filter.mp hy).2 edge.ne edge

omit [DecidableEq W] in
/-- **No-homomorphism lemma with equality.** Suppose a finite graph $H$ maps homomorphically
to a nonempty finite vertex-transitive graph $G$. Then $|H|\alpha(G)\le |G|\alpha(H)$.
Equality holds exactly when the inverse image of every maximum independent set of $G$ is a
maximum independent set of $H$. The source need not be transitive.

Source: H. Zhang, *Primitivity and Independent Sets in Direct Products of Vertex-Transitive
Graphs*, [Lemma 1.1, p. 2](https://arxiv.org/pdf/1007.0655#page=2), for the Albertson–Collins
no-homomorphism lemma and the equality criterion in independence-ratio form. The empty
source case of the denominator-free statement is not stated there and is proved here. -/
public theorem IsVertexTransitive.no_homomorphism [Nonempty V] (trans : G.IsVertexTransitive)
    (f : H →g G) : Fintype.card W * G.indepNum ≤ Fintype.card V * H.indepNum ∧
      (Fintype.card W * G.indepNum = Fintype.card V * H.indepNum ↔
        ∀ s : Finset V, G.IsMaximumIndepSet s →
          H.IsMaximumIndepSet (univ.filter fun x => f x ∈ s)) := by
  classical
  -- Count pairs (source vertex, maximum target set containing its image).
  let k := freq G (Classical.arbitrary V)
  let w (s : Finset V) := (univ.filter fun x => f x ∈ s).card
  have count : ∑ s ∈ blocks G, w s = Fintype.card W * k := by
    rw [show ∑ s ∈ blocks G, w s = _ from count_pre f]
    rw [sum_congr (g := fun _ => k) rfl (fun x _ => freq_eq trans (f x) (Classical.arbitrary V))]
    simp
  have cap (s) (hs : s ∈ blocks G) : w s ≤ H.indepNum :=
    (pre_ind f (member.mp hs).isIndepSet).card_le_indepNum
  have le := sum_le_sum cap
  rw [count, sum_const, nsmul_eq_mul, Nat.cast_id] at le
  have flags : Fintype.card V * k = (blocks G).card * G.indepNum := flag_count trans _
  have pos := blocks_pos (G := G)
  have ident : (blocks G).card * (Fintype.card W * G.indepNum) =
      Fintype.card V * (Fintype.card W * k) := by
    nlinarith only [congrArg (Fintype.card W * ·) flags]
  constructor
  · apply (Nat.mul_le_mul_left_iff pos).mp; rw [ident]
    nlinarith only [Nat.mul_le_mul_left (Fintype.card V) le]
  constructor
  · intro eq s hs
    have same : ∑ s ∈ blocks G, w s = ∑ _s ∈ blocks G, H.indepNum := by
      rw [count, sum_const, nsmul_eq_mul, Nat.cast_id]
      apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := V))
      nlinarith only [ident, congrArg ((blocks G).card * ·) eq]
    have val := (sum_eq_sum_iff_of_le cap).mp same s (member.mpr hs)
    exact ⟨pre_ind f hs.isIndepSet, fun t ht => ht.card_le_indepNum.trans_eq val.symm⟩
  · intro full
    have eq := sum_congr (s₁ := blocks G) rfl (fun s hs =>
      H.maximumIndepSet_card_eq_indepNum _ (full s (member.mp hs)))
    change ∑ s ∈ blocks G, w s = ∑ _s ∈ blocks G, H.indepNum at eq
    rw [count, sum_const, nsmul_eq_mul, Nat.cast_id] at eq
    apply Nat.eq_of_mul_eq_mul_left pos; rw [ident, eq]; ring

private lemma weak (f : FracColouring G) (q : FracClique G) : q.weight ≤ f.weight := by
  classical
  calc
    _ ≤ ∑ v, (∑ s ∈ univ.filter (fun s : Finset V => v ∈ s), f.w s) * q.w v :=
      sum_le_sum fun v _ => by simpa using mul_le_mul_of_nonneg_right (f.cover v) (q.nonneg v)
    _ = ∑ s, f.w s * ∑ v ∈ s, q.w v := by
      simp_rw [sum_mul, sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro s _
      rw [← sum_filter]; simp [mul_sum]
    _ ≤ _ := by
      apply sum_le_sum; intro s _; by_cases zero : f.w s = 0
      · simp [zero]
      · simpa using mul_le_mul_of_nonneg_left (q.indep_le s (f.indep s zero)) (f.nonneg s)

private lemma regular_primal [Nonempty V] (trans : G.IsVertexTransitive) :
    ∃ f : FracColouring G, f.IsRegular ∧ f.weight = Fintype.card V / (G.indepNum : ℝ) ∧
      ∀ s, f.w s ≠ 0 ↔ G.IsMaximumIndepSet s := by
  classical
  let u := Classical.arbitrary V
  let k : ℝ := freq G u
  have pos : 0 < k := by dsimp only [k]; exact_mod_cast freq_pos trans u
  let w (s : Finset V) : ℝ := if s ∈ blocks G then k⁻¹ else 0
  -- Each active block has weight 1/k, and every vertex lies in exactly k active blocks.
  have regular (x : V) : (∑ s ∈ univ.filter (fun s : Finset V => x ∈ s), w s) = 1 := by
    have eq : (univ.filter (fun s : Finset V => x ∈ s)).filter (· ∈ blocks G) =
        (blocks G).filter (x ∈ ·) := by ext; simp [and_comm]
    simp only [w, ← sum_filter, eq, sum_const, nsmul_eq_mul]; change (freq G x : ℝ) * k⁻¹ = _
    rw [freq_eq trans x u]; exact mul_inv_cancel₀ pos.ne'
  let f : FracColouring G := {
    w := w
    nonneg := fun s => by dsimp [w]; split_ifs <;> positivity
    indep := fun s hs => (member.mp (show s ∈ blocks G by
      by_contra no; exact hs (ite_eq_right no))).isIndepSet
    cover := fun v => (regular v).ge }
  refine ⟨f, regular, ?_, ?_⟩
  · change (∑ s, w s) = _
    simp only [w, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    have id : (Fintype.card V : ℝ) * k = (blocks G).card * (G.indepNum : ℝ) := by
      dsimp only [k]; exact_mod_cast flag_count trans u
    have bound : 0 < (G.indepNum : ℝ) := by exact_mod_cast indep_pos (G := G)
    field_simp [pos.ne', bound.ne']; linarith only [id]
  · intro s; change (if s ∈ blocks G then k⁻¹ else 0) ≠ 0 ↔ _
    by_cases yes : s ∈ blocks G <;> simp [yes, ← member, pos.ne']

omit [DecidableEq V] in
private lemma uniform_dual [Nonempty V] : ∃ q : FracClique G,
    (∀ v, q.w v = (G.indepNum : ℝ)⁻¹) ∧ q.weight = Fintype.card V / (G.indepNum : ℝ) := by
  have pos : 0 < (G.indepNum : ℝ) := by exact_mod_cast indep_pos (G := G)
  refine ⟨⟨fun _ => (G.indepNum : ℝ)⁻¹, fun _ => inv_nonneg.mpr pos.le, fun s ind => ?_⟩,
    fun _ => rfl, by simp [FracClique.weight, div_eq_mul_inv]⟩
  simp only [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ pos, one_mul]
  exact_mod_cast ind.card_le_indepNum

/-- **Optimal fractional colorings and cliques of a vertex-transitive graph.** For a finite nonempty
vertex-transitive graph $G$, both the fractional chromatic and fractional clique numbers equal
$|V(G)|/\alpha(G)$. There is a regular optimal coloring whose support is exactly the maximum
independent sets, and the constant vertex weight $1/\alpha(G)$ gives an optimal fractional clique.

Sources:
- D. Roberson, *Häggkvist–Hell graphs: a class of Kneser-colorable graphs*,
  [§8, Theorem 8.2, p. 19](https://arxiv.org/pdf/1008.2199#page=19), for the fractional
  chromatic number of a vertex-transitive graph.
- J. Gimbel, A. Kündgen and M. Molloy, *Fractional cocoloring of graphs*,
  [§2, p. 2](https://arxiv.org/pdf/1906.05504#page=2), before Example 1 for the equality of the
  fractional chromatic number with the maximum weight of a fractional clique, and in the paragraph
  before Proposition 1 for $\chi_f=|V(G)|/\alpha(G)$ for vertex-transitive graphs, and
  [p. 3, proof before Theorem 3](https://arxiv.org/pdf/1906.05504#page=3), for the uniform
  incidence weighting of maximum independent sets in the independent-set case of their
  cocoloring bound. The explicit constant-$1/\alpha(G)$ fractional clique, and the proof of
  optimality by weak duality, are derived here. -/
public theorem IsVertexTransitive.fractional_optima [Nonempty V] (trans : G.IsVertexTransitive) :
    let R := Fintype.card V / (G.indepNum : ℝ)
    G.fracChromaticNumber = R ∧ G.fracCliqueNumber = R ∧
      (∃ f : FracColouring G, f.IsRegular ∧ f.weight = R ∧ ∀ s, f.w s ≠ 0 ↔ G.IsMaximumIndepSet s) ∧
      ∃ q : FracClique G, (∀ v, q.w v = (G.indepNum : ℝ)⁻¹) ∧ q.weight = R := by
  classical
  intro R
  obtain ⟨f, reg, fw, support⟩ := regular_primal trans
  obtain ⟨q, constant, qw⟩ := uniform_dual (G := G)
  change q.weight = R at qw; change f.weight = R at fw
  have low (g : FracColouring G) : R ≤ g.weight := qw ▸ weak g q
  have high (p : FracClique G) : p.weight ≤ R := fw ▸ weak f p
  refine ⟨?_, ?_, ⟨f, reg, fw, support⟩, q, constant, qw⟩
  · unfold fracChromaticNumber; apply le_antisymm
    · exact csInf_le ⟨R, fun _ ⟨g, eq⟩ => eq ▸ low g⟩ ⟨f, fw⟩
    · exact le_csInf ⟨_, f, rfl⟩ fun _ ⟨g, eq⟩ => eq ▸ low g
  · unfold fracCliqueNumber; apply le_antisymm
    · exact csSup_le ⟨_, q, rfl⟩ (fun _ ⟨p, eq⟩ => eq ▸ high p)
    · exact le_csSup ⟨R, fun _ ⟨p, eq⟩ => eq ▸ high p⟩ ⟨q, qw⟩

omit [DecidableEq V] in
/-- **Kneser coloring from translates of an independent set.** Let a finite group act
transitively by automorphisms on a finite nonempty simple graph. A nonempty independent set
$S$ gives a homomorphism into $KG(m,b)$ with $m=|\Gamma|$ and $b=m|S|/|V(G)|$. This is an
exact integer ratio: $b>0$ and $|V(G)|b=m|S|$.

Source: D. Roberson, *Häggkvist–Hell graphs: a class of Kneser-colorable graphs*,
[§8, Theorem 8.4, p. 20](https://arxiv.org/pdf/1008.2199#page=20), for a transitive subgroup
of automorphisms. The possibly nonfaithful version is not stated there and is proved here.
We require $S$ nonempty for the loopless Kneser graph. -/
public theorem exists_kneser_hom_of_transitive_action {Γ : Type*} [Group Γ]
    [Fintype Γ] [MulAction Γ V] (trans : ∀ x y : V, ∃ g : Γ, g • x = y)
    (preserve : ∀ (g : Γ) ⦃x y : V⦄, G.Adj x y → G.Adj (g • x) (g • y))
    {S : Finset V} (non : S.Nonempty) (ind : G.IsIndepSet S) :
    ∃ b : ℕ, 0 < b ∧ Fintype.card V * b = Fintype.card Γ * S.card ∧
      Nonempty (G →g MetaMathlibExt.kneserGraph (Fintype.card Γ) b) := by
  classical
  let colors (v : V) : Finset Γ := univ.filter fun g => g⁻¹ • v ∈ S
  have equal (u v) : (colors u).card = (colors v).card := by
    obtain ⟨h, rfl⟩ := trans u v
    apply card_equiv (Equiv.mulLeft h); intro g
    simp [colors, mul_smul]
  obtain ⟨v, hv⟩ := non
  let b := (colors v).card
  have size (u) : (colors u).card = b := equal u v
  have pos : 0 < b := card_pos.mpr ⟨1, by simp [colors, hv]⟩
  have copies (g : Γ) : (univ.filter (fun x : V => g⁻¹ • x ∈ S)).card = S.card := by
    apply card_equiv (MulAction.toPerm g⁻¹); intro x; simp
  have count : Fintype.card V * b = Fintype.card Γ * S.card := calc
    _ = ∑ x : V, (colors x).card := by simp [size]
    _ = ∑ g : Γ, (univ.filter fun x : V => g⁻¹ • x ∈ S).card := by
      simp only [colors, card_filter]; rw [sum_comm]
    _ = _ := by simp [copies]
  let index := (Fintype.equivFin Γ).toEmbedding
  let palette (x : V) : {t : Finset (Fin (Fintype.card Γ)) // t.card = b} :=
    ⟨(colors x).map index, (card_map ..).trans (size x)⟩
  refine ⟨b, pos, count, ⟨⟨palette, fun {x y} adj => ?_⟩⟩⟩
  have dis : Disjoint (palette x).val (palette y).val := by
    apply Finset.disjoint_left.mpr; intro z hx hy
    obtain ⟨g, hg, rfl⟩ := mem_map.mp hx; obtain ⟨h, hh, eq⟩ := mem_map.mp hy
    have same := index.injective eq; subst h
    exact ind (mem_filter.mp hg).2 (mem_filter.mp hh).2 (preserve g⁻¹ adj).ne (preserve g⁻¹ adj)
  have empty := Finset.disjoint_iff_inter_eq_empty.mp dis
  refine ⟨fun eq => ?_, by simp [empty]⟩
  have self : (palette x).val = ∅ := by simpa [← eq] using empty
  have bad := congrArg card self; rw [(palette x).property, card_empty] at bad; omega

end SimpleGraph
