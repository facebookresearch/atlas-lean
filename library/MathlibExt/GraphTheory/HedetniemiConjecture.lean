/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import MathlibExt.Combinatorics.SimpleGraph.GraphProducts.LexProduct
import MathlibExt.Probability.EfronStein
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hedetniemi's conjecture is false

`hedetniemiConjecture_refuted` is Shitov's theorem that the tensor product of two finite simple
graphs can have a smaller chromatic number than both of them.

The first graph is `Γ = G[K_q]`, which replaces every vertex of `G` by a clique on `q` vertices.
Here `G` is `antipodalGraph 251 50`, which joins two points of `{0, 1}^251` when they differ in at
least `201` coordinates. The second graph is the exponential graph `expGraph Γ (Fin c)`, whose
vertices are the maps from the vertices of `Γ` to `Fin c`, for `c = 5 * q`.

* Evaluating a map at a vertex colors the product with `c` colors.
* An independent set of `G` contains less than a fifth of its vertices, by the Efron–Stein
  inequality, so `Γ` is not `c`-colorable.
* Every ball of radius two in `G` is bipartite, and for large `q` this rules out a coloring of the
  exponential graph with `c` colors.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HedetniemiTensorProductOpenGardenProblem806Wanted

/-!
Source: Open Problem Garden, Hedetniemi's Conjecture (node 806; S. T. Hedetniemi),
http://www.openproblemgarden.org/op/hedetniemis_conjecture. UnsolvedMath record UM-00003233
(`OPG-806`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The tensor (direct, categorical) product has vertex set `V(G) × V(H)`, with `(g, h)` adjacent to
`(g', h')` iff `g g' ∈ E(G)` and `h h' ∈ E(H)` (Shitov's definition). Chromatic numbers are
Mathlib's `SimpleGraph.chromaticNumber` (values in `ℕ∞`, finite for finite graphs).
-/

/-- The tensor (direct, categorical) product `G × H`: `(g, h)` and `(g', h')` are adjacent iff
`g ~ g'` in `G` and `h ~ h'` in `H`. -/
def tensorProd {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∧ H.Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- Hedetniemi's conjecture: `χ(G × H) = min (χ(G), χ(H))` for all finite simple graphs `G`, `H`. -/
def hedetniemiConjecture : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    (tensorProd G H).chromaticNumber = min G.chromaticNumber H.chromaticNumber

/-! ### The exponential graph -/

/-- The exponential graph of `G` with colors `K`: distinct maps `f, g : V → K` are adjacent when
`f x ≠ g y` for every edge `x y` of `G`. -/
private def expGraph {V : Type*} (G : SimpleGraph V) (K : Type*) : SimpleGraph (V → K) where
  Adj f g := f ≠ g ∧ ∀ x y, G.Adj x y → f x ≠ g y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun x y hxy => (h.2 y x hxy.symm).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem tensorProd_expGraph_colorable {V : Type} (G : SimpleGraph V) (c : ℕ) :
    (tensorProd G (expGraph G (Fin c))).Colorable c :=
  ⟨.mk (fun p => p.2 p.1) fun h => h.2.2 _ _ h.1⟩

/-- Let `Ψ` choose a value of each map `f : V → K`, and choose different values for `f` and `g`
whenever `f x ≠ g y` for all related `x` and `y`. If `|V| ^ 3 < |K|`, then some vertex `v` and color
`s` are such that every map with chosen value `s` takes this value at a point related to `v`. -/
private theorem exists_dominating_vertex {V K : Type*} [Fintype V] [Fintype K]
    (R : V → V → Prop) (Ψ : (V → K) → K) (hΨ : ∀ f, ∃ x, Ψ f = f x)
    (hne : ∀ f g, (∀ x y, R x y → f x ≠ g y) → Ψ f ≠ Ψ g)
    (hK : Fintype.card V ^ 3 < Fintype.card K) :
    ∃ v s, ∀ f, Ψ f = s → ∃ w, R w v ∧ f w = s := by
  classical
  by_contra! hcon
  choose F hF hF' using hcon
  -- By counting, some map `g` avoids at `w` all values of `F x (g x)`, for all `w ≠ x`.
  obtain ⟨g, hg⟩ : ∃ g : V → K, ∀ x w u, w ≠ x → g w ≠ F x (g x) u := by
    by_contra! hbad
    let bad (t : V × V × V) : Finset (V → K) :=
      Finset.univ.filter fun g => t.2.1 ≠ t.1 ∧ g t.2.1 = F t.1 (g t.1) t.2.2
    have hcard (t : V × V × V) : (bad t).card ≤ Fintype.card K ^ (Fintype.card V - 1) := by
      -- A map in `bad (x, w, u)` is determined by its values away from `w`.
      obtain ⟨x, w, u⟩ := t
      have h : (bad (x, w, u)).card ≤ (Finset.univ : Finset ({y // y ≠ w} → K)).card := by
        refine Finset.card_le_card_of_injOn (fun g y => g y) (fun _ _ => Finset.mem_univ _) ?_
        intro g hg g' hg' heq
        simp only [bad, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
        have h (y : V) (hy : y ≠ w) : g y = g' y := congrFun heq ⟨y, hy⟩
        funext y
        by_cases hy : y = w
        · rw [hy, hg.2, hg'.2, h x hg.1.symm]
        · exact h y hy
      simpa [Fintype.card_subtype_compl] using h
    have hcover : (Finset.univ : Finset (V → K)) ⊆ Finset.univ.biUnion bad := fun g _ => by
      obtain ⟨x, w, u, hw, hg⟩ := hbad g
      exact Finset.mem_biUnion.mpr ⟨(x, w, u), Finset.mem_univ _, by simp [bad, hw, hg]⟩
    have hle := (Finset.card_le_card hcover).trans <| Finset.card_biUnion_le.trans <|
      Finset.sum_le_card_nsmul _ _ _ fun t _ => hcard t
    obtain ⟨a⟩ : Nonempty K := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x, -⟩ := hΨ fun _ => a
    have hpow : Fintype.card K ^ Fintype.card V
        = Fintype.card K * Fintype.card K ^ (Fintype.card V - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨x⟩)]
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, smul_eq_mul, hpow] at hle
    have := Nat.le_of_mul_le_mul_right hle (pow_pos (by omega) _)
    exact hK.not_ge (this.trans_eq (by ring))
  -- The value of `g` at `x` is chosen for both `g` and `F x (g x)`.
  obtain ⟨x, hx⟩ := hΨ g
  refine hne (F x (g x)) g (fun u w huw => ?_) ((hF x (g x)).trans hx.symm)
  by_cases hwx : w = x
  · subst hwx
    exact hF' w (g w) u huw
  · exact (hg x w u hwx).symm

/-! ### The blow-up by cliques -/

private theorem lexProduct_top_adj {V : Type*} {G : SimpleGraph V} {q : ℕ} {p p' : V × Fin q} :
    (G.lexProduct (⊤ : SimpleGraph (Fin q))).Adj p p' ↔
      G.Adj p.1 p'.1 ∨ p.1 = p'.1 ∧ p.2 ≠ p'.2 := by
  rw [SimpleGraph.lexProduct, SimpleGraph.fromRel_adj]
  simp only [SimpleGraph.top_adj]
  refine ⟨fun h => h.2.elim id (Or.imp (fun h => h.symm) fun h => ⟨h.1.symm, h.2.symm⟩),
    fun h => ⟨?_, Or.inl h⟩⟩
  rintro rfl
  exact h.elim (fun h => h.ne rfl) fun h => h.2 rfl

/-- If every independent set of `G` contains less than `1 / k` of the vertices, then `G[K_q]` is not
`k * q`-colorable. -/
private theorem lexProduct_top_not_colorable {V : Type*} [Fintype V] (G : SimpleGraph V) {k q : ℕ}
    (hk : 0 < k) (hq : 0 < q)
    (hG : ∀ A : Finset V, G.IsIndepSet (A : Set V) → k * A.card < Fintype.card V) :
    ¬ (G.lexProduct (⊤ : SimpleGraph (Fin q))).Colorable (k * q) := by
  classical
  rintro ⟨C⟩
  -- A color class projects injectively to an independent set of `G`.
  have hclass (a : Fin (k * q)) :
      k * (Finset.univ.filter fun p => C p = a).card < Fintype.card V := by
    have hinj : Set.InjOn Prod.fst
        ((Finset.univ.filter fun p => C p = a : Finset (V × Fin q)) : Set (V × Fin q)) := by
      rintro ⟨x, i⟩ hi ⟨y, j⟩ hj (rfl : x = y)
      by_contra hne
      have hij : i ≠ j := fun h => hne (by rw [h])
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
      exact C.valid (v := (x, i)) (w := (x, j)) (lexProduct_top_adj.mpr (Or.inr ⟨rfl, hij⟩))
        (hi.trans hj.symm)
    rw [← Finset.card_image_of_injOn hinj]
    refine hG _ fun x hx y hy _ hadj => ?_
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
      Set.mem_ofPred_eq, Prod.exists, exists_and_right, exists_eq_right] at hx hy
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact C.valid (lexProduct_top_adj.mpr (Or.inl hadj)) (hi.trans hj.symm)
  have hsum := Finset.card_eq_sum_card_fiberwise (f := C) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _
  have hlt : ∑ a : Fin (k * q), k * (Finset.univ.filter fun p => C p = a).card
      < ∑ _a : Fin (k * q), Fintype.card V :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.mul_pos hk hq⟩, Finset.mem_univ _⟩ fun a _ => hclass a
  rw [← Finset.mul_sum, ← hsum] at hlt
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Finset.sum_const,
    smul_eq_mul] at hlt
  exact hlt.ne (by ring)

/-- Suppose that every closed ball of radius two in `G` lies in a set `B` on which some
`β : V → Bool` is a proper coloring. If `c` exceeds both `|V| ^ 3` and `4 * q + 1`, and `G[K_q]` is
not `c`-colorable, then its exponential graph with `c` colors is not `c`-colorable either. -/
private theorem expGraph_lexProduct_top_not_colorable {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q c : ℕ}
    (hball : ∀ v, ∃ (B : Set V) (β : V → Bool),
      (∀ x y, x ∈ B → y ∈ B → G.Adj x y → β x ≠ β y) ∧
      ∀ x y, (x = v ∨ G.Adj x v) → (x = y ∨ G.Adj x y) → y ∈ B)
    (hV : Fintype.card V ^ 3 < c) (hc : 4 * q + 1 < c)
    (hG : ¬ (G.lexProduct (⊤ : SimpleGraph (Fin q))).Colorable c) :
    ¬ (expGraph (G.lexProduct (⊤ : SimpleGraph (Fin q))) (Fin c)).Colorable c := by
  classical
  set Γ := G.lexProduct (⊤ : SimpleGraph (Fin q))
  have hΓ {p p'} (h : Γ.Adj p p') : p.1 = p'.1 ∨ G.Adj p.1 p'.1 :=
    (lexProduct_top_adj.mp h).elim Or.inr fun h => Or.inl h.1
  rintro ⟨C⟩
  have hC (f g : V × Fin q → Fin c) (hfg : ∀ p p', Γ.Adj p p' → f p ≠ g p') : C f ≠ C g := by
    refine C.valid ⟨?_, hfg⟩
    rintro rfl
    exact hG ⟨.mk f fun h => hfg _ _ h⟩
  -- Rename the colors so that every constant map is colored by its value. Then every map is
  -- colored by one of its values.
  have hconst : Function.Injective fun a : Fin c => C (Function.const _ a) := fun a b hab => by
    by_contra hne
    exact hC _ _ (fun _ _ _ => hne) hab
  choose Ψ hΨ using fun f => Finite.injective_iff_surjective.mp hconst (C f)
  have hΨim (f) : ∃ p, Ψ f = f p := by
    by_contra! h
    exact hC f (Function.const _ (Ψ f)) (fun p _ _ => (h p).symm) (hΨ f).symm
  have hΨne (f g) (hfg : ∀ p p', Γ.Adj p p' → f p ≠ g p') : Ψ f ≠ Ψ g := by
    intro heq
    refine hC f g hfg ?_
    rw [← hΨ f, ← hΨ g, heq]
  -- Apply the previous lemma to the maps that are constant on every clique.
  obtain ⟨v, s, hvs⟩ := exists_dominating_vertex (fun x y => x = y ∨ G.Adj x y)
    (fun f => Ψ (f ∘ Prod.fst)) (fun f => (hΨim (f ∘ Prod.fst)).imp' Prod.fst fun _ h => h)
    (fun f g hfg => hΨne _ _ fun p p' h => hfg _ _ (hΓ h)) (by simpa using hV)
  obtain ⟨B, β, hβ, hB⟩ := hball v
  -- Color the cliques over `B` properly with a set `S` of `2 * q` colors other than `s`, and give
  -- all other vertices the same color `t`.
  obtain ⟨e⟩ : Nonempty (Bool × Fin q ↪ {a : Fin c // a ≠ s}) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  let μ (t : Fin c) (p : V × Fin q) : Fin c := if p.1 ∈ B then e (β p.1, p.2) else t
  let S : Finset (Fin c) := Finset.univ.image fun z => (e z : Fin c)
  have heS (z) : (e z : Fin c) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ z)
  have hsS : s ∉ S := fun hs => by
    obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hs
    exact (e z).2 hz
  have hS : S.card = 2 * q :=
    (Finset.card_image_of_injective _ (Subtype.val_injective.comp e.injective)).trans (by simp)
  -- The coloring gives `μ t` a color in `S`: the map `f` below has color `t` and is adjacent to it.
  have hμS (t) (ht : t ∈ (insert s S)ᶜ) : Ψ (μ t) ∈ S := by
    simp only [Finset.mem_compl, Finset.mem_insert, not_or] at ht
    obtain ⟨p, hp⟩ := hΨim (μ t)
    by_cases hpB : p.1 ∈ B
    · rw [hp]
      simp only [μ, ite_eq_left hpB]
      exact heS _
    exfalso
    simp only [μ, ite_eq_right hpB] at hp
    let f (x : V) : Fin c := if x = v ∨ G.Adj x v then t else s
    have hf : Ψ (f ∘ Prod.fst) = t := by
      obtain ⟨p', hp'⟩ := hΨim (f ∘ Prod.fst)
      by_cases h : p'.1 = v ∨ G.Adj p'.1 v
      · simpa [f, h] using hp'
      · obtain ⟨w, hw, hws⟩ := hvs f (by simpa [f, h] using hp')
        simp only [f, ite_eq_left hw] at hws
        exact absurd hws ht.1
    refine hΨne (f ∘ Prod.fst) (μ t) (fun p p' h => ?_) (hf.trans hp.symm)
    by_cases hv : p.1 = v ∨ G.Adj p.1 v
    · simp only [Function.comp, f, ite_eq_left hv, μ, ite_eq_left (hB _ _ hv (hΓ h))]
      exact fun h => ht.2 (h ▸ heS _)
    · simp only [Function.comp, f, ite_eq_right hv, μ]
      split_ifs
      · exact fun h => hsS (h ▸ heS _)
      · exact fun h => ht.1 h.symm
  -- The maps `μ t` are pairwise adjacent, so their colors are distinct elements of `S`.
  have hμinj : Set.InjOn (fun t => Ψ (μ t)) ((insert s S)ᶜ : Finset (Fin c)) := by
    intro t ht t' ht' heq
    simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
      not_or] at ht ht'
    by_contra hne
    refine hΨne (μ t) (μ t') (fun p p' h => ?_) heq
    simp only [μ]
    split_ifs with h1 h2 h2
    · intro heq
      have := e.injective (Subtype.ext heq)
      simp only [Prod.mk.injEq] at this
      rcases lexProduct_top_adj.mp h with h | h
      · exact hβ _ _ h1 h2 h this.1
      · exact h.2 this.2
    · exact fun h => ht'.2 (h ▸ heS _)
    · exact fun h => ht.2 (h ▸ heS _)
    · exact hne
  have hle := Finset.card_le_card_of_injOn _ hμS hμinj
  rw [Finset.card_compl, Finset.card_insert_of_notMem hsS, hS, Fintype.card_fin] at hle
  omega

/-! ### Nearly antipodal points of the cube -/

/-- The graph on `{0, 1}^d` that joins two distinct points when they agree in at most `r`
coordinates. -/
private def antipodalGraph (d r : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := x ≠ y ∧ d ≤ hammingDist x y + r
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [hammingDist_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem hammingDist_add_add_le {d : ℕ} (x y z : Fin d → Bool) :
    hammingDist x y + hammingDist y z + hammingDist x z ≤ 2 * d := by
  simp only [hammingDist, Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun i _ => by
      cases x i <;> cases y i <;> cases z i <;> decide
    _ = 2 * d := by simp [mul_comm]

private theorem hammingDist_not_add {d : ℕ} (x y : Fin d → Bool) :
    hammingDist x (fun i => !y i) + hammingDist x y = d := by
  simp only [hammingDist, Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin d, 1 := Finset.sum_congr rfl fun i _ => by
      cases x i <;> cases y i <;> decide
    _ = d := by simp

/-- For `5 * r < d`, a closed ball of radius two in `antipodalGraph d r` lies in the set of points
that are near its center or near the complement of its center, and these two parts contain no
edge. -/
private theorem antipodalGraph_ball {d r : ℕ} (hd : 5 * r < d) (v : Fin d → Bool) :
    ∃ (B : Set (Fin d → Bool)) (β : (Fin d → Bool) → Bool),
      (∀ x y, x ∈ B → y ∈ B → (antipodalGraph d r).Adj x y → β x ≠ β y) ∧
      ∀ x y, (x = v ∨ (antipodalGraph d r).Adj x v) → (x = y ∨ (antipodalGraph d r).Adj x y) →
        y ∈ B := by
  refine ⟨{x | hammingDist x v ≤ 2 * r ∨ d ≤ hammingDist x v + r},
    fun x => decide (hammingDist x v ≤ 2 * r), fun x y hx hy hxy heq => ?_, fun x y hx hy => ?_⟩
  · have h1 := hammingDist_triangle_right x y v
    have h2 := hammingDist_add_add_le x y v
    have h3 := hxy.2
    simp only [Set.mem_ofPred_eq] at hx hy
    rw [decide_eq_decide] at heq
    omega
  · have h2 := hammingDist_add_add_le x y v
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact Or.inl (by simp)
    · exact Or.inr (by simpa only [hammingDist_comm] using hy.2)
    · exact Or.inr hx.2
    · have h3 := hx.2
      have h4 := hy.2
      exact Or.inl (by omega)

/-- An independent set `A` of `antipodalGraph d r` satisfies `|A| * (r + 1) ^ 2 ≤ 2 * d * 2 ^ d`,
so for large `r` it contains only a small part of the cube. -/
private theorem antipodalGraph_indepSet_card {d r : ℕ} (hd : r < d) (A : Finset (Fin d → Bool))
    (hA : (antipodalGraph d r).IsIndepSet (A : Set (Fin d → Bool))) :
    A.card * (r + 1) ^ 2 ≤ 2 * d * 2 ^ d := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  have hlt (x) (hx : x ∈ A) (y) (hy : y ∈ A) : hammingDist x y + r < d := by
    by_cases hxy : x = y
    · simpa [hxy] using hd
    · by_contra h
      exact hA hx hy hxy ⟨hxy, by omega⟩
  -- The distance `f` to `A` vanishes on `A`, is at least `r + 1` on the complements of the points
  -- of `A`, and changes by at most one along an edge of the cube.
  let f (x : Fin d → Bool) : ℕ := A.inf' hne fun a => hammingDist x a
  let bar (x : Fin d → Bool) (i : Fin d) : Bool := !x i
  have hbar : Function.Bijective bar :=
    Function.Involutive.bijective fun x => funext fun i => Bool.not_not (x i)
  have hf0 (x) (hx : x ∈ A) : f x = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.inf'_le _ hx).trans_eq (hammingDist_self x))
  have hf1 (x) (hx : x ∈ A) : r + 1 ≤ f (bar x) := by
    refine Finset.le_inf' _ _ fun a ha => ?_
    have h1 : hammingDist a (bar x) + hammingDist a x = d := hammingDist_not_add a x
    have h2 := hlt a ha x hx
    rw [hammingDist_comm]
    omega
  have hf (x y) : f x ≤ hammingDist x y + f y := by
    obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_inf' hne fun a => hammingDist y a
    exact (Finset.inf'_le _ ha).trans
      ((hammingDist_triangle x y a).trans_eq (congrArg (hammingDist x y + ·) hfa.symm))
  have hupd (x : Fin d → Bool) (i b) : hammingDist x (Function.update x i b) ≤ 1 := by
    refine (Finset.card_le_card fun j hj => ?_).trans_eq (Finset.card_singleton i)
    by_contra hji
    simp_all [Function.update_of_ne]
  have hstep (x : Fin d → Bool) (i b) : ((f x : ℝ) - f (Function.update x i b)) ^ 2 ≤ 1 := by
    have h1 := (hf x (Function.update x i b)).trans (Nat.add_le_add_right (hupd x i b) _)
    have h2 := (hf (Function.update x i b) x).trans
      (Nat.add_le_add_right ((hammingDist_comm _ _).trans_le (hupd x i b)) _)
    have h1' : (f x : ℝ) ≤ 1 + f (Function.update x i b) := by exact_mod_cast h1
    have h2' : (f (Function.update x i b) : ℝ) ≤ 1 + f x := by exact_mod_cast h2
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith
  -- By the Efron–Stein inequality, the variance of `f` is at most `d / 2`.
  have hES := MathlibExt.Probability.EfronStein.efron_stein_finite_iid_general (α := Bool)
    (n := d) (fun _ => 1 / 2) (fun _ => by norm_num) (by simp) fun x => (f x : ℝ)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hES
  set m := ∑ x, (1 / 2 : ℝ) ^ d * (f x : ℝ)
  clear_value f m
  have hd2 : (1 / 2 : ℝ) ^ d * 2 ^ d = 1 := by rw [← mul_pow]; norm_num
  have hupper : (1 / 2 : ℝ) * ∑ i : Fin d, ∑ x : Fin d → Bool, ∑ a : Bool,
      (1 / 2 : ℝ) ^ d * (1 / 2) * ((f x : ℝ) - f (Function.update x i a)) ^ 2 ≤ d / 2 := by
    calc
      _ ≤ (1 / 2 : ℝ) * ∑ _i : Fin d, ∑ _x : Fin d → Bool, ∑ _a : Bool,
          (1 / 2 : ℝ) ^ d * (1 / 2) * 1 := by
        gcongr with i _ x _ a _
        exact hstep x i a
      _ = d / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        linear_combination (d / 2 : ℝ) * hd2
  -- A point of `A` and its complement together contribute at least `(r + 1) ^ 2 / 2`.
  have hlower : (1 / 2 : ℝ) ^ d * (A.card * ((r + 1) ^ 2 / 4)) ≤
      ∑ x, (1 / 2 : ℝ) ^ d * ((f x : ℝ) - m) ^ 2 := by
    have hcompl : ∑ x, ((f (bar x) : ℝ) - m) ^ 2 = ∑ x, ((f x : ℝ) - m) ^ 2 :=
      hbar.sum_comp fun x => ((f x : ℝ) - m) ^ 2
    have hpair : ∑ x ∈ A, ((r + 1 : ℝ) ^ 2 / 2) ≤
        ∑ x, (((f x : ℝ) - m) ^ 2 + ((f (bar x) : ℝ) - m) ^ 2) := by
      refine (Finset.sum_le_sum fun x hx => ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun x => by positivity)
      have h1 : (r + 1 : ℝ) ≤ f (bar x) := by exact_mod_cast hf1 x hx
      have h2 : (r + 1 : ℝ) ^ 2 ≤ (f (bar x) : ℝ) ^ 2 := by gcongr
      rw [hf0 x hx, Nat.cast_zero]
      nlinarith [sq_nonneg (2 * m - (f (bar x) : ℝ))]
    rw [Finset.sum_add_distrib, hcompl, Finset.sum_const, nsmul_eq_mul] at hpair
    rw [← Finset.mul_sum]
    gcongr
    linarith
  have h := (hlower.trans hES).trans hupper
  have h' : (A.card * (r + 1) ^ 2 : ℝ) ≤ 2 * d * 2 ^ d := by
    calc
      _ = 4 * 2 ^ d * ((1 / 2 : ℝ) ^ d * (A.card * ((r + 1) ^ 2 / 4))) := by
        linear_combination -(A.card * (r + 1) ^ 2 : ℝ) * hd2
      _ ≤ 4 * 2 ^ d * (d / 2) := by gcongr
      _ = 2 * d * 2 ^ d := by ring
  exact_mod_cast h'

/-! ### The counterexample -/

/-- In some finite graph, every independent set contains less than a fifth of the vertices, but
every closed ball of radius two is bipartite. -/
private theorem exists_locally_bipartite_graph : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    (∀ A : Finset V, G.IsIndepSet (A : Set V) → 5 * A.card < Fintype.card V) ∧
    ∀ v, ∃ (B : Set V) (β : V → Bool), (∀ x y, x ∈ B → y ∈ B → G.Adj x y → β x ≠ β y) ∧
      ∀ x y, (x = v ∨ G.Adj x v) → (x = y ∨ G.Adj x y) → y ∈ B := by
  refine ⟨Fin 251 → Bool, inferInstance, antipodalGraph 251 50, fun A hA => ?_,
    antipodalGraph_ball (by norm_num)⟩
  have h := antipodalGraph_indepSet_card (by norm_num) A hA
  have hpos : 0 < 2 ^ 251 := by positivity
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  omega

/--
Resolved false: Shitov constructs finite simple graphs `G` and `H` with `χ(G × H) < min (χ(G),
χ(H))`. (The inequality `χ(G × H) ≤ min (χ(G), χ(H))` always holds, so the conjecture asserted the
reverse inequality.) Source: Open Problem Garden, Hedetniemi's Conjecture (node 806; S. T.
Hedetniemi), http://www.openproblemgarden.org/op/hedetniemis_conjecture; resolution: Y. Shitov,
Counterexamples to Hedetniemi's conjecture, Ann. of Math. (2) 190 (2019), 663-667; arXiv:1905.02167,
main result (abstract): the chromatic number of G × H can be less than the minimum of the chromatic
numbers of finite simple graphs G and H, https://doi.org/10.4007/annals.2019.190.2.6.
-/
public theorem hedetniemiConjecture_refuted : ¬ hedetniemiConjecture := by
  classical
  intro h
  obtain ⟨V, _, G, hindep, hball⟩ := exists_locally_bipartite_graph
  let q := Fintype.card V ^ 3 + 2
  have hΓ := lexProduct_top_not_colorable G (by norm_num) (show 0 < q by omega) hindep
  have hE := expGraph_lexProduct_top_not_colorable G hball (c := 5 * q) (by omega) (by omega) hΓ
  have hle := (tensorProd_expGraph_colorable (G.lexProduct (⊤ : SimpleGraph (Fin q)))
    (5 * q)).chromaticNumber_le
  rw [h, min_le_iff, SimpleGraph.chromaticNumber_le_iff_colorable,
    SimpleGraph.chromaticNumber_le_iff_colorable] at hle
  exact hle.elim hΓ hE

end MathlibExt.GraphTheory.HedetniemiTensorProductOpenGardenProblem806Wanted
