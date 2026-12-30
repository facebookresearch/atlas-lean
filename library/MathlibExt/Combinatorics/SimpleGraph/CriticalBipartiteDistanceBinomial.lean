/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.CriticalGraphBipartiteDistanceErdosProblem744
import Mathlib.Order.WellFoundedSet

/-!
# The eventual bipartite distance of critical graphs

For each `k ≥ 4`, the minimum number of edges whose removal makes a `k`-critical graph
on `n` vertices bipartite is `C(k - 1, 2)` for all sufficiently large `n`.

Erdős Problem 744 (Erdős, Hajnal and Szemerédi).

Source: T. F. Bloom, Erdős Problems, Problem #744, https://www.erdosproblems.com/744 (status
DISPROVED). UnsolvedMath record UM-30007006 (`EP-744`), dataset ulamai/UnsolvedMath v1.8.0, CC BY
4.0.
-/

namespace MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744Wanted

/-- Rödl and Tuza: for every `k ≥ 4` and all sufficiently large `n`, `f_k(n) = C(k - 1, 2)`: some
`k`-critical graph on `n` vertices becomes bipartite after deleting `C(k - 1, 2)` edges, and none
after deleting fewer. -/
@[expose] public def criticalBipartiteDistanceEventuallyBinomial : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ᶠ n : ℕ in Filter.atTop,
    (∃ G : SimpleGraph (Fin n), IsCritical G k ∧
      ∃ c : Fin n → Bool, monochromaticPairs G c ≤ 2 * (k - 1).choose 2) ∧
    ∀ G : SimpleGraph (Fin n), IsCritical G k → ∀ c : Fin n → Bool,
      2 * (k - 1).choose 2 ≤ monochromaticPairs G c

open SimpleGraph

namespace BinomialDistance

private theorem count_pairs (C : Type) [Fintype C] :
    (Finset.univ : Finset C).offDiag.card = 2 * (Fintype.card C).choose 2 := by
  rw [Finset.offDiag_card, Finset.card_univ]
  have hp := Nat.descFactorial_eq_factorial_mul_choose (Fintype.card C) 2
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.sub_mul, one_mul, Nat.factorial_two] at hp
  exact hp

private theorem lower {q n : ℕ} (hn : 2 * q.choose 2 ≤ n) (G : SimpleGraph (Fin n))
    (hG : IsCritical G (q + 1)) (c : Fin n → Bool) :
    2 * q.choose 2 ≤ monochromaticPairs G c := by
  classical
  by_contra! h
  let s := Finset.univ.offDiag.filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2 ∧ c p.1 = c p.2
  change s.card < 2 * q.choose 2 at h
  have hq : 0 < q := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at h
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (s.image Prod.fst).card < (Finset.univ : Finset (Fin n)).card by
      simpa using (Finset.card_image_le (f := Prod.fst)).trans_lt (h.trans_le hn))
  let H := (⊤ : G.Subgraph).induce {x | x ≠ v}
  have hH : H ≠ ⊤ := by
    intro he
    have : v ∈ H.verts := he.symm ▸ (show v ∈ (⊤ : G.Subgraph).verts from Set.mem_univ _)
    exact this rfl
  have hlt := hG.2 H hH
  rw [Nat.cast_add_one] at hlt
  obtain ⟨f⟩ := chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one hlt)
  let d (x : Fin n) : Fin q := if hx : x ≠ v then f ⟨x, hx⟩ else ⟨0, hq⟩
  let pair (p : Fin n × Fin n) := (d p.1, d p.2)
  obtain ⟨⟨a, b⟩, hab, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (s.image pair).card < (Finset.univ : Finset (Fin q)).offDiag.card by
      rw [count_pairs, Fintype.card_fin]
      exact Finset.card_image_le.trans_lt h)
  have hne : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
  have internal {x y} (hxy : G.Adj x y) (hc : c x = c y) : x ≠ v ∧ ¬ (d x = a ∧ d y = b) := by
    have hp : (x, y) ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hxy.ne⟩, hxy, hc⟩
    exact ⟨fun e ↦ hv (Finset.mem_image.mpr ⟨_, hp, e⟩), fun e ↦
      hmiss (Finset.mem_image.mpr ⟨_, hp, Prod.ext e.1 e.2⟩)⟩
  -- Give the two missing colours to opposite sides and insert the omitted vertex.
  let g (x : Fin n) := if x = v ∨ d x = a ∨ d x = b then (if c x then a else b) else d x
  have hχ := hG.1
  rw [Nat.cast_add_one] at hχ
  apply (chromaticNumber_eq_iff_colorable_not_colorable.mp hχ).2
  refine ⟨Coloring.mk g ?_⟩
  intro x y hxy
  have hd (hx : x ≠ v) (hy : y ≠ v) : d x ≠ d y := by
    simp only [d, dite_eq_left hx, dite_eq_left hy]
    exact f.valid (show H.Adj x y from ⟨hx, hy, hxy⟩)
  unfold g
  by_cases hc : c x = c y
  · obtain ⟨hx, ha⟩ := internal hxy hc
    obtain ⟨hy, hb⟩ := internal hxy.symm hc.symm
    specialize hd hx hy
    clear * - hx hy ha hb hd hc
    grind only
  · clear * - hc hne hd
    grind only

private theorem critical_subgraph {q n : ℕ} (G : SimpleGraph (Fin n)) (hne : 0 < n)
    (hnot : ¬ G.Colorable q)
    (hcut : ∀ v, ∃ d : Fin n → Fin q, ∀ x y, G.Adj x y → x ≠ v → y ≠ v → d x ≠ d y) :
    ∃ H ≤ G, IsCritical H (q + 1) := by
  classical
  let s : Set (SimpleGraph (Fin n)) := {H | H ≤ G ∧ ¬ H.Colorable q}
  obtain ⟨H, ⟨hHG, hH⟩, hmin⟩ := (Set.isPWO_of_finite (s := s)).exists_minimal
    ⟨G, le_rfl, hnot⟩
  refine ⟨H, hHG, ?_, ?_⟩
  · rw [Nat.cast_add_one, chromaticNumber_eq_iff_colorable_not_colorable]
    let v : Fin n := ⟨0, hne⟩
    obtain ⟨d, hd⟩ := hcut v
    refine ⟨⟨Coloring.mk (fun x ↦ if x = v then Fin.last q else (d x).castSucc) ?_⟩, hH⟩
    intro x y hxy
    split_ifs with hx hy hy
    · exact (hxy.ne (hx.trans hy.symm)).elim
    · exact (Fin.castSucc_lt_last _).ne'
    · exact (Fin.castSucc_lt_last _).ne
    · exact fun e ↦ hd x y (hHG hxy) hx hy (Fin.castSucc_injective _ e)
  · intro S hS
    suffices S.coe.Colorable q by
      exact this.chromaticNumber_le.trans_lt (by exact_mod_cast Nat.lt_succ_self q)
    by_cases hfull : S.verts = Set.univ
    · suffices S.spanningCoe.Colorable q from this.of_hom S.coeEmbeddingSpanningCoe.toHom
      by_contra h
      have hle := S.spanningCoe_le
      have heq := le_antisymm hle (hmin (show S.spanningCoe ∈ s from ⟨hle.trans hHG, h⟩) hle)
      apply hS
      exact Subgraph.ext hfull (Subgraph.spanningCoe_inj.mp
        (show S.spanningCoe = (⊤ : H.Subgraph).spanningCoe from heq))
    · obtain ⟨v, hv⟩ := not_forall.mp (mt Set.eq_univ_of_forall hfull)
      obtain ⟨d, hd⟩ := hcut v
      exact ⟨Coloring.mk (fun x ↦ d x.val) fun {x y} hxy ↦ hd x.val y.val (hHG (S.adj_sub hxy))
        (fun e ↦ hv (e ▸ x.prop)) (fun e ↦ hv (e ▸ y.prop))⟩

-- The two path colours are separated from the other colours D. The four summands
-- below are the clique, the even part of the path, the guards and the odd part.
private abbrev Node (D T : Type) (m : ℕ) := ((Bool ⊕ D) ⊕ Fin m) ⊕ (T ⊕ Fin (m + 1))

section Construction

variable {D T : Type} {m : ℕ}

private abbrev pin (a : Bool ⊕ D) : Node D T m := .inl (.inl a)
private abbrev x (i : Fin m) : Node D T m := .inl (.inr i)
private abbrev guardNode (t : T) : Node D T m := .inr (.inl t)
private abbrev y (j : Fin (m + 1)) : Node D T m := .inr (.inr j)

variable (tag : T → D) (pick : Fin m → D → T)

private inductive Link : Node D T m → Node D T m → Prop
  | clique (a b) (h : a ≠ b) : Link (pin a) (pin b)
  | force (a t) (h : a ≠ .inr (tag t)) : Link (pin a) (guardNode t)
  | restrictY (d j) : Link (pin (.inr d)) (y j)
  | start : Link (pin (.inl true)) (y 0)
  | finish : Link (pin (.inl false)) (y (Fin.last m))
  | restrictX (i d) : Link (x i) (guardNode (pick i d))
  | before (i : Fin m) : Link (x i) (y i.castSucc)
  | after (i : Fin m) : Link (x i) (y i.succ)

private def graph : SimpleGraph (Node D T m) where
  Adj v w := Link tag pick v w ∨ Link tag pick w v
  symm.symm _ _ := Or.symm
  loopless.irrefl v h := by
    have e : Link tag pick v v := h.elim id id
    cases e with
    | clique a _ hne => exact hne rfl

private theorem no_coloring [Finite D] (hTag : ∀ i d, tag (pick i d) = d)
    (f : Node D T m → Bool ⊕ D) (hf : ∀ {v w}, Link tag pick v w → f v ≠ f w) : False := by
  have hinj : Function.Injective (fun a ↦ f (pin a)) := by
    intro a b h
    exact by_contra fun hne ↦ hf (.clique a b hne) h
  have allColors := Finite.surjective_of_injective hinj
  have forced (t : T) : f (guardNode t) = f (pin (.inr (tag t))) := by
    obtain ⟨a, ha⟩ := allColors (f (guardNode t))
    have he : a = .inr (tag t) := by_contra fun h ↦ hf (.force a t h) ha
    subst a
    exact ha.symm
  have two (v) (avoid : ∀ d, f v ≠ f (pin (.inr d))) :
      f v = f (pin (.inl false)) ∨ f v = f (pin (.inl true)) := by
    obtain ⟨(b | d), h⟩ := allColors (f v)
    · cases b
      · exact .inl h.symm
      · exact .inr h.symm
    · exact (avoid d h.symm).elim
  have hy (j) := two (y j) fun d ↦ (hf (.restrictY d j)).symm
  have hx (i) := two (x i) fun d ↦ by
    have h := hf (.restrictX i d)
    rwa [forced, hTag] at h
  have constant (j : Fin (m + 1)) : f (y j) = f (pin (.inl false)) := by
    induction j using Fin.induction with
    | zero => exact (hy 0).resolve_right (hf .start).symm
    | succ i ih =>
      have hi := (hx i).resolve_left (by rw [← ih]; exact hf (.before i))
      exact (hy i.succ).resolve_right (by rw [← hi]; exact (hf (.after i)).symm)
  exact hf .finish (constant (Fin.last m)).symm

private def cut (r : ℕ) (z : Bool ⊕ D) : Node D T m → Bool ⊕ D
  | .inl (.inl a) => a
  | .inl (.inr i) => if i.val = r then z else .inl (decide (i.val < r))
  | .inr (.inl t) => .inr (tag t)
  | .inr (.inr j) => .inl (decide (r < j.val))

-- Switch the alternating colours at r. Only the colour z used at x r, and the
-- final endpoint if the switch is there, need to be checked separately.
private theorem cut_valid (hTag : ∀ i d, tag (pick i d) = d)
    (v : Node D T m) (r : ℕ) (z : Bool ⊕ D) (hz : z ≠ .inl true)
    (hend : y (Fin.last m) ≠ v → r < m)
    (hleft : ∀ i : Fin m, i.val = r → x i ≠ v → y i.castSucc ≠ v → z ≠ .inl false)
    (hguard : ∀ i d, i.val = r → x i ≠ v → guardNode (pick i d) ≠ v → z ≠ .inr d)
    {u w} (h : Link tag pick u w) (hu : u ≠ v) (hw : w ≠ v) :
    cut tag r z u ≠ cut tag r z w := by
  cases h with
  | clique _ _ hne | force _ _ hne => exact hne
  | restrictY _ _ => exact Sum.inr_ne_inl
  | start => simp [cut]
  | finish => simp [cut, hend hw]
  | restrictX i d =>
    simp only [cut, hTag]
    split
    · exact hguard i d ‹_› hu hw
    · exact Sum.inl_ne_inr
  | before i =>
    simp only [cut, Fin.val_castSucc]
    split_ifs with he
    · simpa [he] using hleft i he hu hw
    · simp only [ne_eq, Sum.inl.injEq, decide_eq_decide]
      omega
  | after i =>
    simp only [cut, Fin.val_succ]
    split_ifs with he
    · simpa [he] using hz
    · simp only [ne_eq, Sum.inl.injEq, decide_eq_decide]
      omega

private theorem deletion (hTag : ∀ i d, tag (pick i d) = d)
    (hUsed : ∀ t, ∃ i, pick i (tag t) = t) (v : Node D T m) :
    ∃ f : Node D T m → Bool ⊕ D, ∀ {u w}, Link tag pick u w → u ≠ v → w ≠ v → f u ≠ f w := by
  rcases v with (a | i) | (t | j)
  · obtain ⟨b, hb⟩ : ∃ b : Bool ⊕ D, b ≠ a := by
      by_cases h : a = .inl true
      · exact ⟨.inl false, by simp [h]⟩
      · exact ⟨.inl true, Ne.symm h⟩
    refine ⟨Sum.elim (Sum.elim id (fun _ ↦ b)) (fun _ ↦ a), ?_⟩
    intro u w h hu _
    cases h with
    | clique _ _ hne => exact hne
    | force | restrictY | start | finish => exact fun e ↦ hu (congrArg pin e)
    | restrictX | before | after => exact hb
  · refine ⟨cut tag i.val (.inl false), cut_valid tag pick hTag _ _ _ (by simp)
      (fun _ ↦ i.isLt) ?_ ?_⟩
    · exact fun j he h ↦ (h (congrArg x (Fin.ext he))).elim
    · exact fun _ _ _ _ _ ↦ Sum.inl_ne_inr
  · obtain ⟨i, hi⟩ := hUsed t
    refine ⟨cut tag i.val (.inr (tag t)), cut_valid tag pick hTag _ _ _ Sum.inr_ne_inl
      (fun _ ↦ i.isLt) (fun _ _ _ _ ↦ Sum.inr_ne_inl) ?_⟩
    intro j d he _ hw eq
    have : j = i := Fin.ext he
    subst j
    rw [← Sum.inr.inj eq, hi] at hw
    exact hw rfl
  · refine ⟨cut tag j.val (.inl false), cut_valid tag pick hTag _ _ _ (by simp) ?_ ?_
      (fun _ _ _ _ _ ↦ Sum.inl_ne_inr)⟩
    · intro hw
      exact lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) fun e ↦
        hw (congrArg y (Fin.ext e.symm))
    · exact fun i he _ hw ↦ (hw (congrArg y (Fin.ext he))).elim

private theorem inside {v w : Node D T m} (h : (graph tag pick).Adj v w)
    (hs : v.isLeft = w.isLeft) : ∃ a b, a ≠ b ∧ pin a = v ∧ pin b = w := by
  rcases h with h | h
  · cases h with
    | clique a b hne => exact ⟨a, b, hne, rfl, rfl⟩
    | _ => contradiction
  · cases h with
    | clique a b hne => exact ⟨b, a, hne.symm, rfl, rfl⟩
    | _ => contradiction

private theorem construct [Fintype D] [Fintype T] {q n : ℕ}
    (hTag : ∀ i d, tag (pick i d) = d) (hUsed : ∀ t, ∃ i, pick i (tag t) = t)
    (hq : Fintype.card (Bool ⊕ D) = q) (hn : Fintype.card (Node D T m) = n) :
    ∃ G : SimpleGraph (Fin n), IsCritical G (q + 1) ∧
      ∃ c : Fin n → Bool, monochromaticPairs G c ≤ 2 * q.choose 2 := by
  classical
  let e := Fintype.equivFinOfCardEq hn
  let p := Fintype.equivFinOfCardEq hq
  let G := (graph tag pick).comap e.symm
  have hnot : ¬ G.Colorable q := by
    rintro ⟨f⟩
    refine no_coloring tag pick hTag (fun v ↦ p.symm (f (e v))) ?_
    intro v w h eq
    apply f.valid (v := e v) (w := e w) _ (p.symm.injective eq)
    change (graph tag pick).Adj (e.symm (e v)) (e.symm (e w))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact Or.inl h
  have hcut (v : Fin n) : ∃ d : Fin n → Fin q, ∀ a b, G.Adj a b → a ≠ v → b ≠ v → d a ≠ d b := by
    obtain ⟨f, hf⟩ := deletion tag pick hTag hUsed (e.symm v)
    refine ⟨fun a ↦ p (f (e.symm a)), ?_⟩
    rintro a b (h | h) ha hb eq
    · exact hf h (e.symm.injective.ne ha) (e.symm.injective.ne hb) (p.injective eq)
    · exact hf h (e.symm.injective.ne hb) (e.symm.injective.ne ha) (p.injective eq.symm)
  have hne : 0 < n := (e (pin (.inl true))).pos
  obtain ⟨H, hHG, hH⟩ := critical_subgraph G hne hnot hcut
  refine ⟨H, hH, fun v ↦ (e.symm v).isLeft, ?_⟩
  let pair (u : (Bool ⊕ D) × (Bool ⊕ D)) := (e (pin u.1), e (pin u.2))
  rw [← hq, ← count_pairs]
  apply le_trans _ (Finset.card_image_le (f := pair))
  apply Finset.card_le_card
  intro u hu
  obtain ⟨_, h, hs⟩ := Finset.mem_filter.mp hu
  obtain ⟨a, b, hab, ha, hb⟩ := inside tag pick (hHG h) hs
  exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩, Prod.ext (e.eq_symm_apply.mp ha)
      (e.eq_symm_apply.mp hb)⟩

end Construction

private theorem upper {q n : ℕ} (hq : 3 ≤ q) (hn : 2 * q + 3 ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsCritical G (q + 1) ∧
      ∃ c : Fin n → Bool, monochromaticPairs G c ≤ 2 * q.choose 2 := by
  let D := Fin (q - 2)
  let m := (n + 1 - 2 * q) / 2
  have hm : 2 ≤ m := by unfold m; omega
  have hcard : Fintype.card (Bool ⊕ D) = q := by simp [D]; omega
  by_cases h : n = 2 * q + 2 * m - 1
  · refine construct (id : D → D) (fun (_ : Fin m) d ↦ d) (fun _ _ ↦ rfl)
      (fun _ ↦ ⟨⟨0, by omega⟩, rfl⟩) hcard ?_
    simp [Node, D]
    omega
  · -- For the other parity, split one guard between the first x and the rest.
    let a : D := ⟨0, by omega⟩
    let tag (t : Option D) := t.getD a
    let pick (i : Fin m) (d : D) := if i.val = 0 ∧ d = a then none else some d
    refine construct tag pick ?_ ?_ hcard ?_
    · intro i d
      unfold pick
      split_ifs with he
      · exact he.2.symm
      · rfl
    · rintro (_ | d)
      · exact ⟨⟨0, by omega⟩, by simp [pick, tag]⟩
      · exact ⟨⟨1, by omega⟩, by simp [pick, tag]⟩
    · unfold m at h ⊢
      simp [Node, D]
      omega

end BinomialDistance

/--
Resolved true: Rödl and Tuza proved that for `k ≥ 4` and all sufficiently large `n` there are
`k`-critical graphs on `n` vertices that become bipartite after deleting `C(k - 1, 2)` edges, and
that no `k`-critical graph on `n` vertices becomes bipartite after deleting fewer (as quoted by
Kostochka and Reiniger with `k + 1` for `k`). Source: T. F. Bloom, Erdős Problems, Problem #744,
https://www.erdosproblems.com/744 (status DISPROVED); resolution: V. Rödl and Z. Tuza, On color
critical graphs, J. Combin. Theory Ser. B 38 (1985), 204-213, erdosproblems.com/744: Rödl and Tuza
proved f_k(n) = C(k-1, 2) for all sufficiently large n; A. V. Kostochka and B. M. Reiniger, European
J. Combin. 46 (2015), 89-94, Section 1: Rödl and Tuza showed that for all sufficiently large n there
are n-vertex (k + 1)-critical graphs that are bipartite plus C(k, 2) edges, and that this is best
possible: for n large enough no n-vertex (k + 1)-critical graph is bipartite plus fewer than C(k, 2)
edges, https://doi.org/10.1016/j.ejc.2014.12.002.
-/
public theorem criticalBipartiteDistanceEventuallyBinomial_holds :
    criticalBipartiteDistanceEventuallyBinomial := by
  rintro (_ | q) hq
  · omega
  refine Filter.eventually_atTop.mpr ⟨max (2 * q + 3) (2 * q.choose 2), fun n hn ↦ ?_⟩
  exact ⟨BinomialDistance.upper (by omega) (by omega), BinomialDistance.lower (by omega)⟩

end MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744Wanted
