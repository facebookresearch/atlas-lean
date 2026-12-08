/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Linarith

@[expose] public section

open scoped Matrix BigOperators



section
namespace MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted

/-!
# Perfect graphs
-/

/-- **Perfect graph.** A finite simple graph $G$ is perfect if, for every set $S$ of its
vertices, the induced subgraph $G[S]$ has chromatic number equal to its clique number, the
largest size of a clique in $G[S]$. -/
@[nolint unusedArguments]
def IsPerfect {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (s : Set V), (G.induce s).chromaticNumber = ((G.induce s).cliqueNum : ℕ∞)

/-- **Gasparian's condition (P).** A finite simple graph $G$ satisfies condition (P) if, for
every set $S$ of its vertices, the induced subgraph $G[S]$, with independence number
$\alpha(G[S])$ and clique number $\omega(G[S])$, satisfies
$|S| \le \alpha(G[S]) \cdot \omega(G[S])$. -/
@[nolint unusedArguments]
def PerfIneq {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ s : Finset V, s.card ≤ (G.induce (↑s : Set V)).indepNum * (G.induce (↑s : Set V)).cliqueNum

/-- Read off a separating function on `V` from a coloring of `G[t]`. -/
private lemma fn_of_colorable {V : Type*} (G : SimpleGraph V) (t : Finset V)
    (m : ℕ) (h : (G.induce (↑t : Set V)).Colorable m) :
    ∃ f : V → ℕ, (∀ v ∈ t, f v < m) ∧
      ∀ u ∈ t, ∀ v ∈ t, G.Adj u v → f u ≠ f v := by
  classical
  obtain ⟨C⟩ := h
  refine ⟨fun v => if hmem : v ∈ t then (C ⟨v, hmem⟩).val else 0, ?_, ?_⟩
  · intro v hv
    simp only [hv, dite_true]
    exact (C ⟨v, hv⟩).isLt
  · intro u hu v hv hadj
    simp only [hu, hv, dite_true]
    intro heq
    have hadj' : (G.induce (↑t : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    have hne := C.valid hadj'
    apply hne
    exact Fin.val_injective heq

/-- **Perfect graphs satisfy condition (P).** Every finite perfect graph $G$ satisfies
Gasparian's condition (P): for every set $S$ of its vertices, the induced subgraph $G[S]$,
with independence number $\alpha(G[S])$ and clique number $\omega(G[S])$, satisfies
$|S| \le \alpha(G[S]) \cdot \omega(G[S])$.

Indeed, $G[S]$ has a coloring with $\omega(G[S])$ colors, and each color class is an
independent set, so it has at most $\alpha(G[S])$ vertices. -/
theorem perfect_implies_ineq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : IsPerfect G) : PerfIneq G := by
  classical
  intro s
  obtain ⟨C⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp (hG (↑s : Set V)).le
  have h := Finset.card_le_mul_card_image_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (fun x _ => Finset.mem_univ (C x)) _ fun b _ =>
      SimpleGraph.IsIndepSet.card_le_indepNum (t := Finset.univ.filter (C · = b))
        (by simpa using! C.isIndepSet_colorClass b)
  simpa using h

/-- (P) is symmetric under complement, since alpha and omega swap. -/
private lemma ineq_compl_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) : PerfIneq G ↔ PerfIneq Gᶜ := by
  unfold PerfIneq
  refine forall_congr' fun s => ?_
  have e : Gᶜ.induce (↑s : Set V) = (G.induce (↑s : Set V))ᶜ :=
    (SimpleGraph.Embedding.complEquiv (SimpleGraph.Embedding.induce (G := G) ↑s)).comap_eq
  rw [e, SimpleGraph.cliqueNum_compl, SimpleGraph.indepNum_compl, mul_comm]

/-- Step 2(a): let `G` be a graph on a finite vertex type and `s` a set of vertices such that
`G[s]` is not colorable with `ω(G[s])` colors, while `G[t]` is colorable with `ω(G[t])` colors
for every `t ⊂ s`. Then deleting an independent set `S ⊆ s` preserves `ω`, else the remainder's
coloring extends with one fresh color. -/
private lemma step2a_aux {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (s : Finset V)
    (ih : ∀ t : Finset V, t ⊂ s →
      (G.induce (↑t : Set V)).Colorable (G.induce (↑t : Set V)).cliqueNum)
    (hncol : ¬ (G.induce (↑s : Set V)).Colorable
      (G.induce (↑s : Set V)).cliqueNum)
    (S : Finset V) (hSS : S ⊆ s) (hind : G.IsIndepSet (↑S : Set V)) :
    (G.induce (↑(s \ S) : Set V)).cliqueNum =
      (G.induce (↑s : Set V)).cliqueNum := by
  obtain rfl | hne := S.eq_empty_or_nonempty
  · rw [Finset.sdiff_empty]
  let e := G.induceHomOfLE (Finset.coe_subset.mpr (Finset.sdiff_subset (s := s) (t := S)))
  obtain ⟨K, hK⟩ := (G.induce (↑(s \ S) : Set V)).exists_isNClique_cliqueNum
  have hK' := (hK.map (f := e.toEmbedding)).mono e.toHom.map_le
  refine (hK'.card_eq.symm.trans_le hK'.isClique.card_le_cliqueNum).antisymm ?_
  by_contra! hlt
  obtain ⟨C⟩ := ih (s \ S) (Finset.sdiff_ssubset hSS hne)
  let C' : (G.induce (↑s : Set V)).Coloring (Option (Fin _)) := SimpleGraph.Coloring.mk
    (fun v => if h : v.1 ∈ S then none else some (C ⟨v, Finset.mem_sdiff.mpr ⟨v.2, h⟩⟩)) <| by
      intro u v hadj
      by_cases hu : u.1 ∈ S <;> by_cases hv : v.1 ∈ S
      · exact absurd hadj (hind hu hv (G.ne_of_adj hadj))
      · simp [hu, hv]
      · simp [hu, hv]
      · simpa [hu, hv] using C.valid (v := ⟨u, _⟩) (w := ⟨v, _⟩) hadj
  exact hncol (C'.colorable.mono (by simpa using hlt))

/-- Maximum independent set as a finset of `V`. -/
private lemma exists_maxIndep_finset {V : Type*} (G : SimpleGraph V)
    (u : Finset V) :
    ∃ A0 : Finset V, A0 ⊆ u ∧ A0.card = (G.induce (↑u : Set V)).indepNum ∧
      G.IsIndepSet (↑A0 : Set V) := by
  obtain ⟨s, hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G.induce (↑u : Set V))
  rw [SimpleGraph.induce_eq_coe_induce_top] at hs ⊢
  have h := (G.isNIndepSet_induce (s := s)).mp hs
  exact ⟨_, Finset.coe_subset.mp s.map_subtype_subset, h.card_eq, h.isIndepSet⟩

/-- Maximum clique as a finset of `V`. -/
private lemma exists_maxClique_finset {V : Type*} (G : SimpleGraph V)
    (u : Finset V) :
    ∃ K : Finset V, K ⊆ u ∧ K.card = (G.induce (↑u : Set V)).cliqueNum ∧
      G.IsClique (↑K : Set V) := by
  obtain ⟨s, hs⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := G.induce (↑u : Set V))
  rw [SimpleGraph.isNClique_induce_iff] at hs
  exact ⟨_, Finset.coe_subset.mp s.map_subtype_subset, hs.card_eq, hs.isClique⟩

/-- Step 2(e): the incidence rank argument. If the index type is finite with at least two
elements, every `A j` lies in `u`, and the `A j` meet each `K l` in exactly one vertex off the
diagonal and miss on the diagonal, then there are at most `u.card` indices. -/
private lemma card_le_of_incid {V : Type*} [DecidableEq V]
    (u : Finset V) (J : Type*) [Fintype J]
    (A K : J → Finset V)
    (hAsub : ∀ j, A j ⊆ u)
    (hN : 2 ≤ Fintype.card J)
    (hdiag : ∀ j, (A j ∩ K j).card = 0)
    (hoff : ∀ j l, j ≠ l → (A j ∩ K l).card = 1) :
    Fintype.card J ≤ u.card := by
  classical
  let M (F : J → Finset V) : Matrix J u ℚ := Matrix.of fun j x => if x.1 ∈ F j then 1 else 0
  have hM : M A * (M K)ᵀ = Matrix.of (fun _ _ => 1) - 1 := by
    ext j l
    have hsum : (M A * (M K)ᵀ) j l = (A j ∩ K l).card := calc
      _ = ∑ x : u, if x.1 ∈ A j ∩ K l then (1 : ℚ) else 0 := by
        simp [M, Matrix.mul_apply, ← ite_and, and_comm]
      _ = _ := by
        rw [Finset.sum_coe_sort u fun x => if x ∈ A j ∩ K l then (1 : ℚ) else 0, Finset.sum_boole,
          Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.inter_subset_left.trans (hAsub j))]
    obtain rfl | hjl := eq_or_ne j l
    · simp [hsum, hdiag]
    · simp [hsum, hoff j l hjl, hjl]
  have hN' : (Fintype.card J : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ Fintype.card J := mod_cast hN
    linarith
  have hunit : IsUnit (Matrix.of (fun _ _ => 1) - 1 : Matrix J J ℚ) := by
    refine .of_mul_eq_one (((Fintype.card J : ℚ) - 1)⁻¹ • Matrix.of (fun _ _ => 1) - 1) ?_
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, sub_mul, mul_sub]
    field_simp
    ring
  calc Fintype.card J = (M A * (M K)ᵀ).rank := by rw [hM, Matrix.rank_of_isUnit _ hunit]
    _ ≤ u.card := by simpa using (Matrix.rank_mul_le_left _ _).trans (M A).rank_le_card_width

/-- A clique meets an independent set in at most one vertex. -/
private lemma card_inter_clique_indep_le_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (A K : Finset V)
    (hA : G.IsIndepSet (↑A : Set V)) (hK : G.IsClique (↑K : Set V)) :
    (A ∩ K).card ≤ 1 := by
  by_contra hle
  simp only [not_le] at hle
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hle
  have haA : a ∈ (↑A : Set V) := Finset.mem_coe.mpr (Finset.mem_inter.mp ha).1
  have haK : a ∈ (↑K : Set V) := Finset.mem_coe.mpr (Finset.mem_inter.mp ha).2
  have hbA : b ∈ (↑A : Set V) := Finset.mem_coe.mpr (Finset.mem_inter.mp hb).1
  have hbK : b ∈ (↑K : Set V) := Finset.mem_coe.mpr (Finset.mem_inter.mp hb).2
  exact hA haA hbA hab (hK haK hbK hab)

/-- An injective map from an `ω`-set into `range ω` covers it. -/
private lemma image_eq_range_of_injOn {V : Type*}
    (f : V → ℕ) (K : Finset V) (ω : ℕ) (hKcard : K.card = ω)
    (hb : ∀ v ∈ K, f v < ω) (hinj : Set.InjOn f (↑K : Set V)) :
    K.image f = Finset.range ω := by
  have himg : (K.image f).card = K.card := Finset.card_image_of_injOn hinj
  have hsub : K.image f ⊆ Finset.range ω := by
    intro n hn
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (hb v hv)
  have himg2 : (K.image f).card = (Finset.range ω).card := by
    rw [himg, hKcard, Finset.card_range]
  exact Finset.eq_of_subset_of_card_le hsub himg2.ge

/-- A fiber over a hit value, under an injective map, is a singleton. -/
private lemma filter_fiber_card_eq_one {V : Type*}
    (f : V → ℕ) (K : Finset V) (c : ℕ) (hc : c ∈ K.image f)
    (hinj : Set.InjOn f (↑K : Set V)) :
    (K.filter (fun v => f v = c)).card = 1 := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
  have hfib : K.filter (fun w => f w = f v) = {v} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hwK, hfw⟩
      exact hinj (Finset.mem_coe.mpr hwK) (Finset.mem_coe.mpr hv) hfw
    · rintro rfl
      exact ⟨hv, rfl⟩
  rw [hfib, Finset.card_singleton]

/-- An injective map from an `(ω - 1)`-set into `range ω`, missing `c`,
covers the rest. -/
private lemma image_eq_erase_range_of_injOn {V : Type*}
    (f : V → ℕ) (Kp : Finset V) (ω c : ℕ) (hc : c < ω)
    (hcard : Kp.card = ω - 1) (hb : ∀ v ∈ Kp, f v < ω)
    (hinj : Set.InjOn f (↑Kp : Set V)) (hmiss : c ∉ Kp.image f) :
    Kp.image f = (Finset.range ω).erase c := by
  have himg : (Kp.image f).card = Kp.card := Finset.card_image_of_injOn hinj
  have hsub : Kp.image f ⊆ (Finset.range ω).erase c := by
    intro n hn
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, hb v hv⟩
    intro heq
    apply hmiss
    rw [← heq]
    exact Finset.mem_image_of_mem f hv
  have hcardE : ((Finset.range ω).erase c).card = ω - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hc),
      Finset.card_range]
  have himg2 : (Kp.image f).card = ((Finset.range ω).erase c).card := by
    rw [himg, hcard, hcardE]
  exact Finset.eq_of_subset_of_card_le hsub himg2.ge

/-- If `K ∩ B = Kp`, `f` is injective on `Kp` and `f` takes the value `c` on `Kp`, then
exactly one vertex of `B` with `f`-value `c` lies in `K`. -/
private lemma card_filter_inter_eq_one {V : Type*} [DecidableEq V] (f : V → ℕ)
    (B K Kp : Finset V) (c : ℕ) (hKp : K ∩ B = Kp)
    (hinj : Set.InjOn f (↑Kp : Set V)) (hc : c ∈ Kp.image f) :
    (B.filter (fun v => f v = c) ∩ K).card = 1 := by
  rw [Finset.filter_inter, Finset.inter_comm B K, hKp]
  exact filter_fiber_card_eq_one f Kp c hc hinj

/-- Step 2: a finite graph `G` satisfying (P) is perfect, by strong induction on the vertex set
`u`, using Gasparian's rank argument. Part (a) is `step2a_aux`. Parts (b)–(d) build an incidence
family of `α(G[u]) * ω(G[u]) + 1` independent sets: summing over the color classes, a maximum
clique of `G[u]` meets them `α(G[u]) * ω(G[u])` times in total, so it meets every member but the
one it avoids exactly once. Part (e) is `card_le_of_incid`. -/
private lemma ineq_implies_perfect {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hP : PerfIneq G) : IsPerfect G := by
  classical
  suffices h : ∀ u : Finset V,
      (G.induce (↑u : Set V)).Colorable (G.induce (↑u : Set V)).cliqueNum by
    intro s
    rw [← Set.coe_toFinset s]
    exact (SimpleGraph.chromaticNumber_le_iff_colorable.mpr (h _)).antisymm
      SimpleGraph.cliqueNum_le_chromaticNumber
  intro u
  induction u using Finset.strongInduction with
  | _ u ih =>
    by_contra hcol
    have hω := step2a_aux G u ih hcol
    obtain ⟨A0, hA0sub, hA0card, hA0indep⟩ := exists_maxIndep_finset G u
    have hg : ∀ a : A0, ∃ f : V → ℕ,
        (∀ v ∈ u \ {a.1}, f v < (G.induce (↑u : Set V)).cliqueNum) ∧
        ∀ x ∈ u \ {a.1}, ∀ y ∈ u \ {a.1}, G.Adj x y → f x ≠ f y := fun a => by
      have ha : {a.1} ⊆ u := Finset.singleton_subset_iff.mpr (hA0sub a.2)
      refine fn_of_colorable G _ _ ?_
      rw [← hω {a.1} ha (by simp)]
      exact ih _ (Finset.sdiff_ssubset ha (Finset.singleton_nonempty _))
    choose g hgB hgS using hg
    let A : Option (A0 × Fin (G.induce (↑u : Set V)).cliqueNum) → Finset V := fun j =>
      j.elim A0 fun p => (u \ {p.1.1}).filter fun v => g p.1 v = p.2
    have hA_sub : ∀ j, A j ⊆ u := by
      rintro (_ | p)
      · exact hA0sub
      · exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hA_indep : ∀ j, G.IsIndepSet (↑(A j) : Set V) := by
      rintro (_ | p)
      · exact hA0indep
      · intro x hx y hy _ hadj
        obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
        exact hgS p.1 x hx y hy hadj (hx'.trans hy'.symm)
    have hK := fun j => exists_maxClique_finset G (u \ A j)
    choose K hKsub hKcard hKclique using hK
    have hdiag : ∀ j, (A j ∩ K j).card = 0 := fun j => by
      rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
      exact Finset.disjoint_sdiff.mono_right (hKsub j)
    have hcount : ∀ l, ∑ j, (A j ∩ K l).card =
        A0.card * (G.induce (↑u : Set V)).cliqueNum := by
      intro l
      have hfib : ∀ a : A0, ∑ i, (A (some (a, i)) ∩ K l).card = (K l \ {a.1}).card := by
        intro a
        have hsub := Finset.sdiff_subset_sdiff ((hKsub l).trans Finset.sdiff_subset)
          (Finset.Subset.refl {a.1})
        rw [Finset.card_eq_sum_card_fiberwise (f := g a)
          (t := Finset.range (G.induce (↑u : Set V)).cliqueNum)
          fun v hv => Finset.mem_coe.mpr (Finset.mem_range.mpr (hgB a v (hsub hv))),
          Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ => congrArg Finset.card ?_
        ext v
        have := @hsub v
        simp only [A, Option.elim, Finset.mem_inter, Finset.mem_filter, Finset.mem_sdiff] at this ⊢
        tauto
      rw [Fintype.sum_option, Fintype.sum_prod_type, Finset.sum_congr rfl fun a _ => hfib a,
        Finset.sum_coe_sort A0 fun a => (K l \ {a}).card]
      change (A0 ∩ K l).card + _ = _
      rw [← Finset.filter_mem_eq_inter, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_const_nat fun a _ => ?_
      rw [← hω (A l) (hA_sub l) (hA_indep l), ← hKcard l, Finset.sdiff_singleton_eq_erase]
      split_ifs with ha
      · rw [add_comm, Finset.card_erase_add_one ha]
      · rw [zero_add, Finset.erase_eq_of_notMem ha]
    have hoff : ∀ j l, j ≠ l → (A j ∩ K l).card = 1 := by
      intro j l hjl
      refine (Finset.sum_eq_sum_iff_of_le (s := Finset.univ.erase l) fun j _ =>
        card_inter_clique_indep_le_one G (A j) (K l) (hA_indep j) (hKclique l)).mp ?_ j
          (by simp [hjl])
      rw [Finset.sum_erase (f := fun j => (A j ∩ K l).card) _ (hdiag l), hcount]
      simp [Finset.card_erase_of_mem]
    have hJ : Fintype.card (Option (A0 × Fin (G.induce (↑u : Set V)).cliqueNum)) =
        (G.induce (↑u : Set V)).indepNum * (G.induce (↑u : Set V)).cliqueNum + 1 := by
      simp [hA0card]
    have : Nonempty (↥(↑u : Set V)) :=
      not_isEmpty_iff.mp fun _ => hcol (SimpleGraph.Colorable.of_isEmpty _)
    have hu : 0 < u.card := Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp this)
    have hPu := hP u
    have := card_le_of_incid u _ A K hA_sub (by omega) hdiag hoff
    omega

/--
**Weak perfect graph theorem.** A finite simple graph $G$ is perfect if and only if its
complement $\overline{G}$ is perfect.
-/
theorem lovasz_weak_perfect_graph_general
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) : IsPerfect G ↔ IsPerfect Gᶜ := by
  classical
  constructor
  · intro h
    have hP : PerfIneq G := perfect_implies_ineq G h
    have hPc : PerfIneq Gᶜ := (ineq_compl_iff G).mp hP
    exact ineq_implies_perfect Gᶜ hPc
  · intro h
    have hP : PerfIneq Gᶜ := perfect_implies_ineq Gᶜ h
    have hPc : PerfIneq G := (ineq_compl_iff G).mpr hP
    exact ineq_implies_perfect G hPc

set_option linter.unusedDecidableInType false in
/--
**Lovász's weak perfect graph theorem.** A finite simple graph $G$ is perfect if and only if
its complement $\overline{G}$ is perfect.

Proves `Wanted` entry `lovasz_weak_perfect_graph`.

Source: L. Lovasz, "Normal hypergraphs and the perfect graph conjecture", Discrete Math. 2 (1972),
253-267, DOI 10.1016/0012-365X(72)90006-4.
-/
@[nolint unusedArguments]
theorem lovasz_weak_perfect_graph
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : IsPerfect G ↔ IsPerfect Gᶜ :=
  lovasz_weak_perfect_graph_general G

end MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted
end
