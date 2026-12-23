/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.SimpleGraph.PerfectGraph
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Positivity

/-!
# Large pure pairs in perfect graphs

For every positive exponent loss, a finite perfect graph with at least two vertices has a
complete or anticomplete pair with both sides of size at least a constant times the corresponding
power of the vertex count.

The density reduction follows Fox and Sudakov, *Induced Ramsey-type theorems*, §2. In the sparse
case, two anticomplete rooted subgraphs cover a common set of vertices. Excluding induced odd
cycles of length at least five forces neighborhood containment along edges between successive blocks of that set.
Expansion across the blocks then contradicts the bound on the size of a single neighborhood.


## Attribution
http://www.openproblemgarden.org/op/complete_bipartite_subgraphs_of_perfect_graphs. UnsolvedMath
record UM-00003153 (`OPG-826`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.PerfectGraphPurePairOpenGardenProblem826Wanted

open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted

private def size {V : Type*} (A : Finset V) : ℝ := A.card

private lemma size_mono {V : Type*} {A B : Finset V} (h : A ⊆ B) : size A ≤ size B := by
  unfold size
  exact_mod_cast Finset.card_le_card h

private lemma size_nonneg {V : Type*} (A : Finset V) : 0 ≤ size A :=
  Nat.cast_nonneg _

section Finsets

variable {V : Type*} [DecidableEq V]

private lemma size_union_le (A B : Finset V) : size (A ∪ B) ≤ size A + size B := by
  unfold size
  exact_mod_cast Finset.card_union_le (s := A) (t := B)

private lemma size_sdiff_add (A B : Finset V) : size A ≤ size (A \ B) + size B := by
  have h := size_mono (show A ⊆ (A \ B) ∪ B from fun x hx => by
    by_cases h : x ∈ B <;> simp [hx, h])
  exact h.trans (size_union_le _ _)

open scoped Classical in
private noncomputable def hood (G : SimpleGraph V) (B A : Finset V) : Finset V :=
  B.filter fun y => ∃ x ∈ A, x = y ∨ G.Adj x y

private lemma mem_hood {G : SimpleGraph V} {A B : Finset V} {y : V} :
    y ∈ hood G B A ↔ y ∈ B ∧ ∃ x ∈ A, x = y ∨ G.Adj x y := by
  classical
  exact Finset.mem_filter

private lemma hood_subset (G : SimpleGraph V) (B A : Finset V) : hood G B A ⊆ B :=
  fun _ h => (mem_hood.mp h).1

private lemma hood_mono {G : SimpleGraph V} {B A A' : Finset V} (h : A ⊆ A') :
    hood G B A ⊆ hood G B A' := by
  intro y hy
  obtain ⟨hy, x, hx, he⟩ := mem_hood.mp hy
  exact mem_hood.mpr ⟨hy, x, h hx, he⟩

private lemma hood_union (G : SimpleGraph V) (B A A' : Finset V) :
    hood G B (A ∪ A') = hood G B A ∪ hood G B A' := by
  ext y
  simp only [mem_hood, Finset.mem_union]
  aesop

private lemma hood_empty (G : SimpleGraph V) (B : Finset V) : hood G B ∅ = ∅ := by
  ext y
  simp [mem_hood]

private lemma hood_insert_le {G : SimpleGraph V} {B A : Finset V} {x : V} :
    size (hood G B (insert x A)) ≤ size (hood G B A) + size (hood G B {x}) := by
  rw [← Finset.singleton_union, hood_union, add_comm]
  exact size_union_le _ _

private def Coherent (G : SimpleGraph V) (U : Finset V) (t : ℝ) : Prop :=
  ∀ ⦃A B : Finset V⦄, A ⊆ U → B ⊆ U → t ≤ size A → t ≤ size B →
    ∃ b ∈ B, b ∈ hood G B A

private lemma uncovered_lt {G : SimpleGraph V} {U A B : Finset V} {t : ℝ}
    (h : Coherent G U t) (hA : A ⊆ U) (hB : B ⊆ U) (ht : t ≤ size A) :
    size (B \ hood G B A) < t := by
  by_contra! hlarge
  obtain ⟨b, hb, hb'⟩ := h hA (Finset.sdiff_subset.trans hB) ht hlarge
  obtain ⟨_, x, hx, hadj⟩ := mem_hood.mp hb'
  exact (Finset.mem_sdiff.mp hb).2
    (mem_hood.mpr ⟨(Finset.mem_sdiff.mp hb).1, x, hx, hadj⟩)

private lemma prune {G : SimpleGraph V} {U A B : Finset V} {r t b : ℝ}
    (h : Coherent G U t) (hA : A ⊆ U) (hB : B ⊆ U)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hlarge : b + r * t + t ≤ size B) :
    ∃ Z ⊆ A, size Z ≤ t ∧ ∀ X ⊆ A \ Z,
      min b (r * size X) ≤ size (hood G (B \ Z) X) := by
  classical
  let eligible := A.powerset.filter fun Z =>
    size Z ≤ t ∧ size (hood G B Z) ≤ r * size Z
  have hne : eligible.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    simp [hood_empty, size, ht]
  obtain ⟨Z, hZ, hmax⟩ := Finset.exists_max_image eligible Finset.card hne
  have hz := Finset.mem_filter.mp hZ
  have hzA := Finset.mem_powerset.mp hz.1
  refine ⟨Z, hzA, hz.2.1, ?_⟩
  intro X hX
  by_contra! hfail
  have hdisj : Disjoint Z X := Finset.disjoint_left.mpr fun x hx hx' =>
    (Finset.mem_sdiff.mp (hX hx')).2 hx
  have hcard : size (Z ∪ X) = size Z + size X := by
    unfold size
    rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have hsubset : Z ∪ X ⊆ A := Finset.union_subset hzA (hX.trans Finset.sdiff_subset)
  have hcover : hood G B (Z ∪ X) ⊆ hood G B Z ∪ hood G (B \ Z) X := by
    intro y hy
    obtain ⟨hy, x, hx, hxy⟩ := mem_hood.mp hy
    by_cases hyZ : y ∈ Z
    · exact Finset.mem_union_left _ (mem_hood.mpr ⟨hy, y, hyZ, Or.inl rfl⟩)
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (mem_hood.mpr ⟨hy, x, hx, hxy⟩)
      · exact Finset.mem_union_right _ (mem_hood.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hy, hyZ⟩, x, hx, hxy⟩)
  have hbound := (size_mono hcover).trans (size_union_le _ _)
  have hl := lt_min_iff.mp hfail
  have hxne : X.Nonempty := by
    by_contra! hempty
    rw [hempty] at hl
    simp [size, hood_empty] at hl
  have hlt : size Z < size (Z ∪ X) := by
    have hc := Finset.card_pos.mpr hxne
    rw [hcard]
    unfold size
    exact lt_add_of_pos_right _ (by exact_mod_cast hc)
  have hbig : t < size (Z ∪ X) := by
    by_contra! hsmall
    have hmem : Z ∪ X ∈ eligible := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubset, hsmall, ?_⟩
      rw [hcard, mul_add]
      linarith [hz.2.2]
    have hh := hmax _ hmem
    unfold size at hlt
    exact (not_lt_of_ge (by exact_mod_cast hh)) hlt
  have hu := uncovered_lt h (hsubset.trans hA) hB hbig.le
  have hdecomp := size_sdiff_add B (hood G B (Z ∪ X))
  linarith [mul_le_mul_of_nonneg_left hz.2.1 hr, hz.2.2]

private lemma choose_cover {G : SimpleGraph V} {U P H : Finset V} {b d : ℝ}
    (hdeg : ∀ x ∈ P, size (hood G U {x}) ≤ d)
    (hstart : size (hood G U H) < b) (hend : b ≤ size (hood G U (H ∪ P))) :
    ∃ P' ⊆ P, b ≤ size (hood G U (H ∪ P')) ∧
      size (hood G U (H ∪ P')) ≤ b + d := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hsmall : ∃ Q ⊂ P, b ≤ size (hood G U (H ∪ Q))
    · obtain ⟨Q, hQP, hQ⟩ := hsmall
      obtain ⟨R, hRQ, hR, hR'⟩ := ih Q hQP (fun x hx => hdeg x (hQP.le hx)) hQ
      exact ⟨R, hRQ.trans hQP.le, hR, hR'⟩
    · have hp : P.Nonempty := by
        by_contra! hempty
        rw [hempty, Finset.union_empty] at hend
        linarith
      obtain ⟨x, hx⟩ := hp
      have hxsmall : size (hood G U (H ∪ P.erase x)) < b :=
        lt_of_not_ge fun hh => hsmall ⟨P.erase x, Finset.erase_ssubset hx, hh⟩
      have heq : H ∪ P = insert x (H ∪ P.erase x) := by
        rw [← Finset.union_insert, Finset.insert_erase hx]
      refine ⟨P, Finset.Subset.rfl, hend, ?_⟩
      rw [heq]
      linarith [hood_insert_le (G := G) (B := U) (A := H ∪ P.erase x) (x := x), hdeg x hx]


private lemma min_mul_min {b r a : ℝ} (hr : 1 ≤ r) (hb : 0 ≤ b) :
    min b (r * min b a) = min b (r * a) := by
  by_cases h : a ≤ b
  · rw [min_eq_right h]
  · have hb' : b ≤ r * b := by nlinarith
    have ha' : b ≤ r * a := hb'.trans (mul_le_mul_of_nonneg_left (le_of_not_ge h) (by linarith))
    rw [min_eq_left (le_of_not_ge h), min_eq_left hb', min_eq_left ha']

omit [DecidableEq V] in
private lemma size_singleton (x : V) : size ({x} : Finset V) = 1 := by simp [size]

private noncomputable def ball (G : SimpleGraph V) (U : Finset V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | k + 1 => hood G U (ball G U x k)

private lemma ball_subset {G : SimpleGraph V} {U : Finset V} {x : V} (hx : x ∈ U)
    (k : ℕ) : ball G U x k ⊆ U := by
  cases k with
  | zero => exact Finset.singleton_subset_iff.mpr hx
  | succ _ => exact hood_subset _ _ _

private lemma ball_grows {G : SimpleGraph V} {U : Finset V} {x : V} (hx : x ∈ U) (k : ℕ) :
    ball G U x k ⊆ ball G U x (k + 1) := fun v hv =>
  mem_hood.mpr ⟨ball_subset hx k hv, v, hv, Or.inl rfl⟩

private lemma exists_large_ball {G : SimpleGraph V} {U A : Finset V} {r t : ℝ} {k : ℕ}
    (h : Coherent G U t) (hA : A ⊆ U) (hr : 1 ≤ r) (ht : 0 < t) (hk : t ≤ r ^ k)
    (hlarge : t + r * t + t ≤ size A) :
    ∃ W ⊆ A, ∃ x ∈ W, t ≤ size (ball G W x k) := by
  obtain ⟨Z, _, hz, hg⟩ := prune h hA hA ht.le (show 0 ≤ r by linarith) hlarge
  let W := A \ Z
  have hW : 0 < size W := by
    have hh := size_sdiff_add A Z
    change size A ≤ size W + size Z at hh
    nlinarith
  have hne : W.Nonempty := by
    by_contra! he
    simp [he, size] at hW
  obtain ⟨x, hx⟩ := hne
  refine ⟨W, Finset.sdiff_subset, x, hx, ?_⟩
  have hgrow (j : ℕ) : min t (r ^ j) ≤ size (ball G W x j) := by
    induction j with
    | zero => simp only [pow_zero, ball, size_singleton, min_le_right]
    | succ j ih =>
      rw [pow_succ', ← min_mul_min hr ht.le]
      exact (min_le_min_left _ (mul_le_mul_of_nonneg_left ih (by linarith))).trans
        (hg _ (ball_subset hx j))
  simpa [min_eq_left hk] using hgrow k

private lemma graded_blocks {G : SimpleGraph V} {U B P : Finset V} {m d : ℝ}
    (hBU : B ⊆ U) (hdeg : ∀ x ∈ P, size (hood G U {x}) ≤ d)
    (hcover : hood G B P = B) (hm : 0 < m) (hd : 0 ≤ d) :
    ∀ k : ℕ, (k + 1 : ℝ) * (m + d) ≤ size B →
      ∃ F : ℕ → Finset V, (∀ j ≤ k, F j ⊆ B ∧ m ≤ size (F j)) ∧
        ∀ j < k, Disjoint (F j) (F (j + 1)) ∧
          ∀ x ∈ F j, ∀ y ∈ F (j + 1), ∃ p ∈ P, (p = x ∨ G.Adj p x) ∧ ¬G.Adj p y := by
  intro k
  induction k generalizing B with
  | zero =>
    intro h
    exact ⟨fun _ => B, fun _ _ => ⟨Finset.Subset.rfl, by norm_num at h; linarith⟩,
      by omega⟩
  | succ k ih =>
    intro h
    have hmass : m ≤ size B := by
      have hk : (1 : ℝ) ≤ (k.succ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k.succ]
      nlinarith
    obtain ⟨Q, hQP, hQ, hQ'⟩ := choose_cover (G := G) (U := B) (P := P) (H := ∅)
      (fun p hp => (size_mono (fun v hv => mem_hood.mpr
        ⟨hBU (mem_hood.mp hv).1, (mem_hood.mp hv).2⟩)).trans (hdeg p hp))
      (by simpa [hood_empty, size] using hm)
      (by simpa [hcover] using hmass)
    simp only [Finset.empty_union] at hQ hQ'
    let C := hood G B Q
    let R := B \ C
    have hR : R ⊆ B := Finset.sdiff_subset
    have hRcover : hood G R P = R := by
      apply Finset.Subset.antisymm (hood_subset _ _ _)
      intro v hv
      have hv' : v ∈ hood G B P := by rw [hcover]; exact hR hv
      exact mem_hood.mpr ⟨hv, (mem_hood.mp hv').2⟩
    have hRsize : (k + 1 : ℝ) * (m + d) ≤ size R := by
      have hh := size_sdiff_add B C
      change size B ≤ size R + size C at hh
      push_cast at h
      linarith
    obtain ⟨F, hF, hstep⟩ := ih (hR.trans hBU) hRcover hRsize
    refine ⟨fun j => Nat.casesOn j C F, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact ⟨hood_subset _ _ _, hQ⟩
      | succ j =>
        have hh := hF j (by omega)
        exact ⟨hh.1.trans hR, hh.2⟩
    · intro j hj
      cases j with
      | zero =>
        change Disjoint C (F 0) ∧ _
        have hf := (hF 0 (Nat.zero_le _)).1
        refine ⟨Finset.disjoint_left.mpr fun v hv hv' =>
          (Finset.mem_sdiff.mp (hf hv')).2 hv, ?_⟩
        intro x hx y hy
        obtain ⟨_, p, hp, hadj⟩ := mem_hood.mp hx
        obtain ⟨hyB, hyC⟩ := Finset.mem_sdiff.mp (hf hy)
        exact ⟨p, hQP hp, hadj, fun ha => hyC (mem_hood.mpr ⟨hyB, p, hp, Or.inr ha⟩)⟩
      | succ j => exact hstep j (by omega)

private lemma propagate {G : SimpleGraph V} {U P : Finset V} {d b m r t : ℝ}
    (h : Coherent G U t) (ht : 0 ≤ t) (hr : 1 ≤ r) (hb : 0 ≤ b)
    (hlarge : b + r * t + t ≤ m - t)
    (hdeg : ∀ q ∈ P, size (hood G U {q}) ≤ d)
    (F : ℕ → Finset V)
    (hF : ∀ j, F j ⊆ U ∧ m ≤ size (F j))
    (k : ℕ)
    (hstep : ∀ j < k, Disjoint (F j) (F (j + 1)) ∧
      ∀ x ∈ F j, ∀ y ∈ F (j + 1), ∀ q ∈ P, G.Adj x y → G.Adj q y → G.Adj q x) :
    ∃ D ⊆ F k, size (F k) - t ≤ size D ∧
      ∀ X ⊆ D, ∀ q ∈ P, (∀ x ∈ X, G.Adj q x) → min b (r ^ k * size X) ≤ d := by
  induction k with
  | zero =>
    refine ⟨F 0, Finset.Subset.rfl, by linarith, ?_⟩
    intro X hX q hq hXq
    have hs : X ⊆ hood G U {q} := fun x hx =>
      mem_hood.mpr ⟨(hF 0).1 (hX hx), q, Finset.mem_singleton_self _, Or.inr (hXq x hx)⟩
    simpa only [pow_zero, one_mul] using
      (min_le_right b (size X)).trans ((size_mono hs).trans (hdeg q hq))
  | succ k ih =>
    obtain ⟨D, hD, hDsize, hDprop⟩ := ih (fun j hj => hstep j (by omega))
    obtain ⟨Z, _, hZsize, hZprop⟩ := prune h (hF (k + 1)).1 (hD.trans (hF k).1)
      ht (show 0 ≤ r by linarith) (show b + r * t + t ≤ size D by linarith [(hF k).2])
    refine ⟨F (k + 1) \ Z, Finset.sdiff_subset, ?_, ?_⟩
    · linarith [size_sdiff_add (F (k + 1)) Z]
    · intro X hX q hq hXq
      have hmono (x) (hx : x ∈ hood G (D \ Z) X) : G.Adj q x := by
        obtain ⟨hx', y, hy, hyx⟩ := mem_hood.mp hx
        have hxF := hD (Finset.mem_sdiff.mp hx').1
        have hyF := Finset.sdiff_subset (hX hy)
        rcases hyx with rfl | hyx
        · exact False.elim (Finset.disjoint_left.mp (hstep k (by omega)).1 hxF hyF)
        · exact (hstep k (by omega)).2 x hxF y hyF q hq hyx.symm (hXq y hy)
      have hl := hDprop (hood G (D \ Z) X) ((hood_subset _ _ _).trans Finset.sdiff_subset)
        q hq hmono
      have hz := hZprop X hX
      rw [pow_succ, mul_assoc, ← min_mul_min (one_le_pow₀ hr) hb]
      exact (min_le_min_left _ (mul_le_mul_of_nonneg_left hz (pow_nonneg (by linarith) _))).trans hl

end Finsets


private lemma two_colors {k : ℕ} (c : ℕ → Fin 2)
    (h : ∀ i < 2 * k, c i ≠ c (i + 1)) : c 0 = c (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 := ih (fun i hi => h i (by omega))
    have h1 := h (2 * k) (by omega)
    have h2 := h (2 * k + 1) (by omega)
    have he : c (2 * k) = c (2 * k + 1 + 1) := by
      generalize c (2 * k) = a at h1 ⊢
      generalize c (2 * k + 1) = b at h1 h2
      generalize c (2 * k + 1 + 1) = d at h2 ⊢
      revert a b d
      decide
    simpa [Nat.mul_succ, ← Nat.add_assoc] using h0.trans he

private lemma no_odd_cycle {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsPerfect G)
    {k : ℕ} (hk : 4 ≤ k) (he : Even k) (f : ℕ → V)
    (hs : ∀ i < k, G.Adj (f i) (f (i + 1))) (hc : G.Adj (f 0) (f k))
    (hchord : ∀ i ≤ k, ∀ j ≤ k, G.Adj (f i) (f j) →
      i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j = k) ∨ (j = 0 ∧ i = k)) : False := by
  classical
  let S : Set V := {v | ∃ i ≤ k, f i = v}
  let H := G.induce S
  have hcf : H.CliqueFree 3 := by
    intro t ht
    have ht' := ht.card_eq
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht'
    have ⟨i, hi, hei⟩ := x.property
    have ⟨j, hj, hej⟩ := y.property
    have ⟨l, hl, hel⟩ := z.property
    have getAdj (x' y' : S) (hx' : x' ∈ ({x, y, z} : Finset S))
        (hy' : y' ∈ ({x, y, z} : Finset S)) (hne : x' ≠ y') : G.Adj x'.1 y'.1 :=
      ht.isClique hx' hy' hne
    have h₁ := hchord i hi j hj (hei ▸ hej ▸ getAdj x y (by simp) (by simp) hxy)
    have h₂ := hchord i hi l hl (hei ▸ hel ▸ getAdj x z (by simp) (by simp) hxz)
    have h₃ := hchord j hj l hl (hej ▸ hel ▸ getAdj y z (by simp) (by simp) hyz)
    omega
  have hω : H.cliqueNum ≤ 2 := by
    by_contra! hbig
    obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
    obtain ⟨u, hu, hu'⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ s.card by rw [hs.card_eq]; omega)
    exact hcf u ⟨hs.isClique.subset (Finset.coe_subset.mpr hu), hu'⟩
  obtain ⟨C⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp (show H.chromaticNumber ≤ 2 by
    rw [hG S]
    exact_mod_cast hω)
  let c : ℕ → Fin 2 := fun i => if h : i ≤ k then C ⟨f i, i, h, rfl⟩ else 0
  have hcol (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) (ha : G.Adj (f i) (f j)) :
      c i ≠ c j := by
    simpa only [c, hi, hj, dite_true] using
      (C.valid (show H.Adj ⟨f i, i, hi, rfl⟩ ⟨f j, j, hj, rfl⟩ from ha))
  apply hcol 0 k (Nat.zero_le _) le_rfl hc
  obtain ⟨l, hl⟩ := he
  have hk' : k = 2 * l := by omega
  rw [hk']
  exact two_colors c fun i hi => hcol i (i + 1) (by omega) (by omega) (hs i (by omega))

private lemma no_odd_join {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsPerfect G)
    {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (hst : 4 ≤ s + t) (he : Even (s + t))
    (p q : ℕ → V) (hroot : p 0 = q 0)
    (hp : ∀ i < s, G.Adj (p i) (p (i + 1)))
    (hq : ∀ i < t, G.Adj (q i) (q (i + 1)))
    (hp' : ∀ i ≤ s, ∀ j ≤ s, G.Adj (p i) (p j) → i + 1 = j ∨ j + 1 = i)
    (hq' : ∀ i ≤ t, ∀ j ≤ t, G.Adj (q i) (q j) → i + 1 = j ∨ j + 1 = i)
    (hc : G.Adj (p s) (q t))
    (hcross : ∀ i ≤ s, ∀ j ≤ t, 0 < i → 0 < j →
      G.Adj (p i) (q j) → i = s ∧ j = t) : False := by
  let f : ℕ → V := fun i => if i ≤ s then p (s - i) else q (i - s)
  have hleft (i : ℕ) (hi : i ≤ s) : f i = p (s - i) := ite_eq_left hi
  have hright (i : ℕ) (hi : s ≤ i) : f i = q (i - s) := by
    rcases hi.eq_or_lt with rfl | hi
    · simp [f, hroot]
    · exact ite_eq_right (by omega)
  refine no_odd_cycle hG hst he f ?_ ?_ ?_
  · intro i hi
    by_cases hh : i < s
    · rw [hleft i (by omega), hleft (i + 1) (by omega),
        show s - i = (s - (i + 1)) + 1 by omega]
      exact (hp _ (by omega)).symm
    · rw [hright i (by omega), hright (i + 1) (by omega),
        show i + 1 - s = (i - s) + 1 by omega]
      exact hq _ (by omega)
  · simpa [hleft 0 (Nat.zero_le _), hright (s + t) (by omega)] using hc
  · intro i hi j hj ha
    by_cases hli : i ≤ s
    · by_cases hlj : j ≤ s
      · rw [hleft i hli, hleft j hlj] at ha
        have := hp' _ (by omega) _ (by omega) ha
        omega
      · by_cases hi' : i = s
        · rw [hright i (by omega), hright j (by omega)] at ha
          have := hq' _ (by omega) _ (by omega) ha
          omega
        · rw [hleft i hli, hright j (by omega)] at ha
          have := hcross _ (by omega) _ (by omega) (by omega) (by omega) ha
          omega
    · by_cases hlj : s ≤ j
      · rw [hright i (by omega), hright j hlj] at ha
        have := hq' _ (by omega) _ (by omega) ha
        omega
      · rw [hright i (by omega), hleft j (by omega)] at ha
        have := hcross _ (by omega) _ (by omega) (by omega) (by omega) ha.symm
        omega


section Walks

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

private def Rooted (G : SimpleGraph V) (H : Finset V) (a : V) (k : ℕ) : Prop :=
  a ∈ H ∧ ∀ v ∈ H, ∃ w : G.Walk a v, w.length ≤ k ∧ ∀ u ∈ w.support, u ∈ H

private lemma ball_rooted {U : Finset V} {a : V} (ha : a ∈ U) (k : ℕ) :
    Rooted G (ball G U a k) a k := by
  induction k with
  | zero =>
    refine ⟨Finset.mem_singleton_self _, ?_⟩
    intro v hv
    have he : v = a := Finset.mem_singleton.mp hv
    subst v
    exact ⟨.nil, by simp, by simp [ball]⟩
  | succ k ih =>
    refine ⟨ball_grows ha k ih.1, ?_⟩
    intro v hv
    obtain ⟨_, x, hx, he | he⟩ := mem_hood.mp hv
    · subst v
      obtain ⟨w, hw, hw'⟩ := ih.2 x hx
      exact ⟨w, Nat.le_succ_of_le hw, fun y hy => ball_grows ha k (hw' y hy)⟩
    · obtain ⟨w, hw, hw'⟩ := ih.2 x hx
      refine ⟨w.concat he, by simpa using hw, ?_⟩
      intro y hy
      simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact ball_grows ha k (hw' y hy)
      · exact hv

private lemma trimmed_heart {U W : Finset V} {a : V} {k : ℕ} {b d : ℝ}
    (hW : W ⊆ U) (ha : a ∈ W) (hd : d < b)
    (hdeg : ∀ x ∈ U, size (hood G U {x}) ≤ d)
    (hreach : b ≤ size (hood G U (ball G W a k))) :
    ∃ H ⊆ W, Rooted G H a k ∧ b ≤ size (hood G U H) ∧ size (hood G U H) ≤ b + d := by
  let Q : ℕ → Prop := fun i => b ≤ size (hood G U (ball G W a i))
  have hQ : ∃ i, Q i := ⟨k, hreach⟩
  let i := Nat.find hQ
  have hi : i ≤ k := Nat.find_min' hQ hreach
  have hi' : Q i := Nat.find_spec hQ
  have hine : i ≠ 0 := by
    intro h0
    have hh := hdeg a (hW ha)
    change b ≤ size (hood G U (ball G W a i)) at hi'
    rw [h0, ball] at hi'
    linarith
  let F := ball G W a (i - 1)
  let P := ball G W a i \ F
  have hF : size (hood G U F) < b := lt_of_not_ge (Nat.find_min hQ (by omega : i - 1 < i))
  have he : F ∪ P = ball G W a i := by
    dsimp [P]
    rw [Finset.union_sdiff_of_subset]
    conv_rhs => rw [show i = (i - 1) + 1 by omega]
    exact ball_grows ha _
  obtain ⟨P', hp, hp₁, hp₂⟩ := choose_cover
    (fun x hx => hdeg x (hW (ball_subset ha i (Finset.sdiff_subset hx))))
    hF (by rw [he]; exact hi')
  have hsub : F ∪ P' ⊆ ball G W a i := by
    rw [← he]
    exact Finset.union_subset_union Finset.Subset.rfl hp
  refine ⟨F ∪ P', hsub.trans (ball_subset ha i), ?_, hp₁, hp₂⟩
  obtain ⟨hroot, hpaths⟩ := ball_rooted (G := G) ha (i - 1)
  refine ⟨Finset.mem_union_left _ hroot, ?_⟩
  intro x hx
  rcases Finset.mem_union.mp hx with hxF | hxP
  · obtain ⟨w, hw, hw'⟩ := hpaths x hxF
    exact ⟨w, by omega, fun y hy => Finset.mem_union_left _ (hw' y hy)⟩
  · have hx' := Finset.mem_sdiff.mp (hp hxP)
    have hxball : x ∈ ball G W a ((i - 1) + 1) := by
      rw [show i - 1 + 1 = i by omega]
      exact hx'.1
    obtain ⟨_, y, hy, he | he⟩ := mem_hood.mp hxball
    · exact False.elim (hx'.2 (he ▸ hy))
    · obtain ⟨w, hw, hw'⟩ := hpaths y hy
      refine ⟨w.concat he, by simp only [SimpleGraph.Walk.length_concat]; omega, ?_⟩
      intro z hz
      simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact Finset.mem_union_left _ (hw' z hz)
      · exact hx

private lemma reroot {H : Finset V} {a b : V} {k : ℕ} (h : Rooted G H a k)
    {p : V} (hp : p ∈ H) (hab : G.Adj b p) : Rooted G (insert b H) b (2 * k + 1) := by
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact ⟨.nil, by simp, by simp⟩
  · obtain ⟨wp, hwp, hwp'⟩ := h.2 p hp
    obtain ⟨wv, hwv, hwv'⟩ := h.2 v hv
    refine ⟨.cons hab (wp.reverse.append wv), by simp; omega, ?_⟩
    intro u hu
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact Finset.mem_insert_self _ _
    · have hu' : u ∈ wp.support ∨ u ∈ wv.support := by
        simpa only [SimpleGraph.Walk.mem_support_append_iff,
          SimpleGraph.Walk.support_reverse, List.mem_reverse] using hu
      exact Finset.mem_insert_of_mem (hu'.elim (hwp' u) (hwv' u))

private lemma shortest_indices {W : Type*} {K : SimpleGraph W} {a p : W}
    (w : K.Walk a p) (hw : w.length = K.dist a p) {i : ℕ} (hi : i ≤ w.length) :
    K.dist a (w.getVert i) = i := by
  have hsub : (w.take i).IsSubwalk w := ⟨.nil, w.drop i, by simp⟩
  rw [← K.length_eq_dist_of_subwalk hw hsub, SimpleGraph.Walk.take_length, min_eq_left hi]

private structure Arm (G : SimpleGraph V) (a : V) (H B : Finset V) (s : ℕ) where
  parents : Finset V
  parent_subset : parents ⊆ H
  covered : ∀ x ∈ B, ∃ p ∈ parents, G.Adj p x
  path : ∀ p ∈ parents, ∃ f : ℕ → V, f 0 = a ∧ f s = p ∧
    (∀ i, 0 < i → i ≤ s → f i ∈ H) ∧
    (∀ i < s, G.Adj (f i) (f (i + 1))) ∧
    (∀ i ≤ s, ∀ j ≤ s, G.Adj (f i) (f j) → i + 1 = j ∨ j + 1 = i) ∧
    ∀ i < s, ∀ y ∈ B, ¬ G.Adj (f i) y

private lemma select_arm {a : V} {H B : Finset V} {k : ℕ}
    (h : Rooted G (insert a H) a k)
    (ha : a ∉ H) (hB : ∀ x ∈ B, ∃ p ∈ H, G.Adj p x)
    (hBa : ∀ x ∈ B, ¬ G.Adj a x) :
    ∃ B' ⊆ B, size B ≤ (k + 1 : ℝ) * size B' ∧ ∃ s, 0 < s ∧ Nonempty (Arm G a H B' s) := by
  classical
  let S : Set V := ↑(insert a H)
  let K := G.induce S
  let a' : S := ⟨a, Finset.mem_insert_self _ _⟩
  have hr (v : S) : K.Reachable a' v ∧ K.dist a' v ≤ k := by
    obtain ⟨w, hw, hw'⟩ := h.2 v v.property
    have hwS : ∀ u ∈ w.support, u ∈ S := hw'
    let wi := w.induce S hwS
    have hil : wi.length = w.length := by
      have hm := SimpleGraph.Walk.length_map (SimpleGraph.Embedding.induce S).toHom wi
      simp [wi] at hm ⊢
    exact ⟨wi.reachable, (K.dist_le wi).trans (hil ▸ hw)⟩
  let d : V → ℕ := fun v => if hv : v ∈ S then K.dist a' ⟨v, hv⟩ else 0
  have hdist (v : S) : d v = K.dist a' v := dite_eq_left v.property
  let Eligible (x : V) (i : ℕ) := ∃ p ∈ H, G.Adj p x ∧ d p = i
  have hex (x : V) (hx : x ∈ B) : ∃ i, Eligible x i := by
    obtain ⟨p, hp, hpx⟩ := hB x hx
    exact ⟨d p, p, hp, hpx, rfl⟩
  let lev (x : V) := if hx : x ∈ B then Nat.find (hex x hx) else 0
  have hlev (x : V) (hx : x ∈ B) : Eligible x (lev x) := by
    rw [show lev x = Nat.find (hex x hx) from dite_eq_left hx]
    exact Nat.find_spec (hex x hx)
  have hmin (x : V) (hx : x ∈ B) (p : V) (hp : p ∈ H) (hpx : G.Adj p x) :
      lev x ≤ d p := by
    rw [show lev x = Nat.find (hex x hx) from dite_eq_left hx]
    exact Nat.find_min' (hex x hx) ⟨p, hp, hpx, rfl⟩
  have dpos (p : V) (hp : p ∈ H) : 0 < d p := by
    let p' : S := ⟨p, Finset.mem_insert_of_mem hp⟩
    rw [hdist p']
    exact (hr p').1.pos_dist_of_ne (fun hh => by
      apply ha
      have he : a = p := Subtype.ext_iff.mp hh
      simpa [he] using hp)
  have hbound (x : V) (hx : x ∈ B) : lev x ≤ k := by
    obtain ⟨p, hp, -, he⟩ := hlev x hx
    let p' : S := ⟨p, Finset.mem_insert_of_mem hp⟩
    rw [← he, hdist p']
    exact (hr p').2
  by_cases hb : B.Nonempty
  · let C (i : ℕ) := B.filter (fun x => lev x = i)
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image B (fun x => (C (lev x)).card) hb
    let s := lev x
    refine ⟨C s, Finset.filter_subset _ _, ?_, s, ?_, ?_⟩
    · have hu : B ⊆ (Finset.range (k + 1)).biUnion C := by
        intro y hy
        exact Finset.mem_biUnion.mpr
          ⟨lev y, Finset.mem_range.mpr (by have := hbound y hy; omega),
            Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
      have hc (i : ℕ) : (C i).card ≤ (C s).card := by
        by_cases h : (C i).Nonempty
        · obtain ⟨y, hy⟩ := h
          obtain ⟨hyB, hye⟩ := Finset.mem_filter.mp hy
          have := hmax y hyB
          simpa only [hye] using this
        · simp [Finset.not_nonempty_iff_eq_empty.mp h]
      unfold size
      exact_mod_cast calc
        B.card ≤ ((Finset.range (k + 1)).biUnion C).card := Finset.card_le_card hu
        _ ≤ ∑ i ∈ Finset.range (k + 1), (C i).card := Finset.card_biUnion_le
        _ ≤ (k + 1) * (C s).card := by
          simpa using (Finset.sum_le_sum (s := Finset.range (k + 1)) (fun i _ => hc i))
    · obtain ⟨p, hp, -, hh⟩ := hlev x hx
      change 0 < lev x
      rw [← hh]
      exact dpos p hp
    · refine ⟨⟨H.filter (fun p => d p = s), Finset.filter_subset _ _, ?_, ?_⟩⟩
      · intro y hy
        obtain ⟨hyB, hys⟩ := Finset.mem_filter.mp hy
        obtain ⟨p, hp, hpy, he⟩ := hlev y hyB
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, he.trans hys⟩, hpy⟩
      · intro p hp
        obtain ⟨hpH, hps⟩ := Finset.mem_filter.mp hp
        let p' : S := ⟨p, Finset.mem_insert_of_mem hpH⟩
        obtain ⟨w, hw⟩ := (hr p').1.exists_walk_length_eq_dist
        have hw' : w.length = s := hw.trans ((hdist p').symm.trans hps)
        have hd (i : ℕ) (hi : i ≤ s) : K.dist a' (w.getVert i) = i :=
          shortest_indices w hw (by omega)
        have hm (i : ℕ) (hi : 0 < i) (his : i ≤ s) : (w.getVert i).val ∈ H := by
          rcases Finset.mem_insert.mp (w.getVert i).property with hh | hh
          · have he : w.getVert i = a' := Subtype.ext hh
            have := hd i his
            simp [he] at this
            omega
          · exact hh
        refine ⟨fun i => (w.getVert i).val, by simp [a'], ?_, hm, ?_, ?_, ?_⟩
        · change (w.getVert s).val = p
          rw [← hw', SimpleGraph.Walk.getVert_length]
        · intro i hi
          exact w.adj_getVert_succ (by omega)
        · intro i hi j hj hji
          have ha' : K.Adj (w.getVert i) (w.getVert j) := hji
          have hh := ha'.diff_dist_adj (u := a')
          rw [hd i hi, hd j hj] at hh
          rcases hh with hh | hh | hh
          · subst j
            exact False.elim (K.irrefl ha')
          · exact Or.inl hh.symm
          · have hn : i ≠ j := fun he => K.irrefl (he ▸ ha')
            omega
        · intro i hi y hy hadj
          obtain ⟨hyB, hys⟩ := Finset.mem_filter.mp hy
          by_cases hz : i = 0
          · subst i
            exact hBa y hyB (by simpa [a'] using hadj)
          · have hlim := hmin y hyB _ (hm i (by omega) hi.le) hadj
            rw [hdist (w.getVert i), hd i hi.le, hys] at hlim
            omega
  · have he := Finset.not_nonempty_iff_eq_empty.mp hb
    refine ⟨∅, Finset.empty_subset _, by simp [he, size], 1, by omega, ?_⟩
    exact ⟨⟨∅, Finset.empty_subset _, by simp, by simp⟩⟩


private def extendPath (f : ℕ → V) (s : ℕ) (x : V) (i : ℕ) : V :=
  if i ≤ s then f i else x

omit [DecidableEq V] in
private lemma extendPath_edges {f : ℕ → V} {s : ℕ} {x : V}
    (h : ∀ i < s, G.Adj (f i) (f (i + 1))) (hx : G.Adj (f s) x) :
    ∀ i < s + 1, G.Adj (extendPath f s x i) (extendPath f s x (i + 1)) := by
  intro i hi
  by_cases h' : i < s
  · simpa [extendPath, h'.le, show i + 1 ≤ s by omega] using h i h'
  · have he : i = s := by omega
    subst i
    simpa [extendPath] using hx

omit [DecidableEq V] in
private lemma extendPath_chords {f : ℕ → V} {s : ℕ} {x : V}
    (h : ∀ i ≤ s, ∀ j ≤ s, G.Adj (f i) (f j) → i + 1 = j ∨ j + 1 = i)
    (hx : ∀ i < s, ¬G.Adj (f i) x) :
    ∀ i ≤ s + 1, ∀ j ≤ s + 1,
      G.Adj (extendPath f s x i) (extendPath f s x j) → i + 1 = j ∨ j + 1 = i := by
  intro i hi j hj hadj
  by_cases h₁ : i ≤ s <;> by_cases h₂ : j ≤ s
  · exact h i h₁ j h₂ (by simpa [extendPath, h₁, h₂] using hadj)
  · have he : i = s := by
      by_contra! he
      exact hx i (by omega) (by simpa [extendPath, h₁, h₂] using hadj)
    omega
  · have he : j = s := by
      by_contra! he
      exact hx j (by omega) (by simpa [extendPath, h₁, h₂] using hadj.symm)
    omega
  · simp [extendPath, h₁, h₂] at hadj

omit [DecidableEq V] in
private lemma aligned_parity [Fintype V] (hG : IsPerfect G) {a : V}
    {H J B C : Finset V} {s t : ℕ} (A : Arm G a H B s) (A' : Arm G a J C t)
    (hs : 0 < s) (ht : 0 < t)
    (hanti : ∀ p ∈ H, ∀ q ∈ J, ¬G.Adj p q)
    {x : V} (hxB : x ∈ B) (hxC : x ∈ C) : Even (s + t) := by
  by_contra hh
  rw [Nat.not_even_iff] at hh
  obtain ⟨p, hp, hpx⟩ := A.covered x hxB
  obtain ⟨q, hq, hqx⟩ := A'.covered x hxC
  obtain ⟨f, hf0, hfs, hfH, hfe, hfc, hfb⟩ := A.path p hp
  obtain ⟨g, hg0, hgt, hgJ, hge, hgc, hgb⟩ := A'.path q hq
  refine no_odd_join hG (s := s + 1) (t := t) (by omega) ht (by omega)
    (by rw [Nat.even_iff]; omega)
    (extendPath f s x) g (by simpa [extendPath] using hf0.trans hg0.symm)
    (extendPath_edges hfe (by rw [hfs]; exact hpx))
    hge (extendPath_chords hfc (fun i hi => hfb i hi x hxB)) hgc ?_ ?_
  · simpa [extendPath, hgt] using hqx.symm
  · intro i hi j hj hip hjp hadj
    by_cases hi' : i ≤ s
    · exact False.elim (hanti _ (hfH i hip hi') _ (hgJ j hjp hj)
        (by simpa [extendPath, hi'] using hadj))
    · have hj' : ¬j < t := fun hj' => hgb j hj' x hxC
        (by simpa [extendPath, hi'] using hadj.symm)
      omega

omit [DecidableEq V] in
private lemma ordered_neighbors [Fintype V] (hG : IsPerfect G) {a : V}
    {H J B C : Finset V} {s t : ℕ} (A : Arm G a H B s) (A' : Arm G a J C t)
    (hs : 0 < s) (ht : 0 < t) (he : Even (s + t))
    (hanti : ∀ p ∈ H, ∀ q ∈ J, ¬G.Adj p q)
    {x y p q : V} (hxB : x ∈ B) (hyB : y ∈ B) (hxC : x ∈ C) (hyC : y ∈ C)
    (hp : p ∈ A.parents) (hq : q ∈ A'.parents)
    (hpx : G.Adj p x) (hpy : ¬G.Adj p y) (hxy : G.Adj x y) (hqy : G.Adj q y) :
    G.Adj q x := by
  by_contra hqx
  obtain ⟨f, hf0, hfs, hfH, hfe, hfc, hfb⟩ := A.path p hp
  obtain ⟨g, hg0, hgt, hgJ, hge, hgc, hgb⟩ := A'.path q hq
  refine no_odd_join hG (s := s + 1) (t := t + 1) (by omega) (by omega) (by omega)
    (by rw [Nat.even_iff] at he ⊢; omega)
    (extendPath f s x) (extendPath g t y) (by simpa [extendPath] using hf0.trans hg0.symm)
    (extendPath_edges hfe (by rw [hfs]; exact hpx)) (extendPath_edges hge (by rw [hgt]; exact hqy))
    (extendPath_chords hfc (fun i hi => hfb i hi x hxB))
    (extendPath_chords hgc (fun i hi => hgb i hi y hyC)) ?_ ?_
  · simpa [extendPath] using hxy
  · intro i hi j hj hip hjp hadj
    by_cases hi' : i ≤ s <;> by_cases hj' : j ≤ t
    · exact False.elim (hanti _ (hfH i hip hi') _ (hgJ j hjp hj')
        (by simpa [extendPath, hi', hj'] using hadj))
    · have ha' : G.Adj (f i) y := by simpa [extendPath, hi', hj'] using hadj
      by_cases heq : i = s
      · rw [heq, hfs] at ha'
        exact False.elim (hpy ha')
      · exact False.elim (hfb i (by omega) y hyB ha')
    · have ha' : G.Adj (g j) x := by simpa [extendPath, hi', hj'] using hadj.symm
      by_cases heq : j = t
      · rw [heq, hgt] at ha'
        exact False.elim (hqx ha')
      · exact False.elim (hgb j (by omega) x hxC ha')
    · omega

private lemma no_sparse_coherent [Fintype V] (hG : IsPerfect G)
    {U : Finset V} {r t d m : ℝ} {k : ℕ}
    (h : Coherent G U t) (hr : 1 ≤ r) (ht : 0 < t) (hd : 0 ≤ d) (hm : 0 < m)
    (hk : t ≤ r ^ k) (hpow : d < r ^ k)
    (hsmall : d ≤ m / 4) (hbudget : r * t + 2 * t ≤ m / 2)
    (hn : 8 * ((2 * (k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1)) * (m + d) ≤ size U)
    (hdeg : ∀ x ∈ U, size (hood G U {x}) ≤ d) : False := by
  classical
  let n := size U
  have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hdn : 32 * d ≤ n := by
    have h1 : 4 ≤ (2 * (k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) := by
      have hh : 4 ≤ (2 * (k : ℝ) + 2) ^ 2 := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity)
        (sq_nonneg (2 * (k : ℝ) + 2))]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ m + d by linarith)]
  have hmn : 32 * m ≤ n := by
    have h1 : 4 ≤ (2 * (k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) := by
      have hh : 4 ≤ (2 * (k : ℝ) + 2) ^ 2 := by nlinarith
      nlinarith [mul_nonneg hk₀ (sq_nonneg (2 * (k : ℝ) + 2))]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ m + d by linarith)]
  have htn : r * t + 2 * t ≤ n / 32 := by linarith
  have ht' : t ≤ n / 32 := by nlinarith
  have hn' : 0 < n := by linarith
  obtain ⟨W, hWU, a₁, ha₁, hball⟩ :=
    exists_large_ball h Finset.Subset.rfl hr ht hk (show t + r * t + t ≤ n by linarith)
  have hlarge : n / 4 ≤ size (hood G U (ball G W a₁ k)) := by
    have hh := uncovered_lt h ((ball_subset ha₁ k).trans hWU) Finset.Subset.rfl hball
    linarith [size_sdiff_add U (hood G U (ball G W a₁ k))]
  obtain ⟨H, hHW, hH, hHN, hHN'⟩ := trimmed_heart hWU ha₁
    (show d < n / 4 by linarith) hdeg hlarge
  have hHU := hHW.trans hWU
  let R := U \ hood G U H
  have hR : R ⊆ U := Finset.sdiff_subset
  have hRsize : n - (n / 4 + d) ≤ size R := by
    linarith [size_sdiff_add U (hood G U H)]
  have htH : size H < t := by
    by_contra! hbig
    have hh := uncovered_lt h hHU Finset.Subset.rfl hbig
    change size R < t at hh
    linarith
  obtain ⟨Z, hZR, a₂, ha₂, hball₂⟩ :=
    exists_large_ball h hR hr ht hk (show t + r * t + t ≤ size R by linarith)
  let J := ball G Z a₂ k
  have hJR : J ⊆ R := (ball_subset ha₂ k).trans hZR
  have hJU := hJR.trans hR
  have hJ : Rooted G J a₂ k := ball_rooted ha₂ k
  have hanti (p : V) (hp : p ∈ H) (q : V) (hq : q ∈ J) : p ≠ q ∧ ¬G.Adj p q := by
    obtain ⟨hqU, hqN⟩ := Finset.mem_sdiff.mp (hJR hq)
    exact ⟨fun hpq => hqN (mem_hood.mpr ⟨hqU, p, hp, Or.inl hpq⟩),
      fun ha => hqN (mem_hood.mpr ⟨hqU, p, hp, Or.inr ha⟩)⟩
  let B₀ := hood G U H \ H
  have hB₀ : B₀ ⊆ U := Finset.sdiff_subset.trans (hood_subset _ _ _)
  let C := hood G B₀ J
  have hC : C ⊆ U := (hood_subset _ _ _).trans hB₀
  have hCsize : n / 4 - 2 * t ≤ size C := by
    have hh := uncovered_lt h hJU hB₀ hball₂
    linarith [size_sdiff_add B₀ C, size_sdiff_add (hood G U H) H]
  have hCH (x : V) (hx : x ∈ C) : x ∉ H ∧ ∃ p ∈ H, G.Adj p x := by
    obtain ⟨hx', -, -, -⟩ := mem_hood.mp hx
    obtain ⟨hxN, hxH⟩ := Finset.mem_sdiff.mp hx'
    obtain ⟨_, p, hpH, he | he⟩ := mem_hood.mp hxN
    · exact False.elim (hxH (he ▸ hpH))
    · exact ⟨hxH, p, hpH, he⟩
  have hCJ (x : V) (hx : x ∈ C) : x ∉ J ∧ ∃ p ∈ J, G.Adj p x := by
    obtain ⟨hxB, p, hpJ, hpx⟩ := mem_hood.mp hx
    have hxJ : x ∉ J := fun hh =>
      (Finset.mem_sdiff.mp (hJR hh)).2 (Finset.sdiff_subset hxB)
    exact ⟨hxJ, p, hpJ, hpx.resolve_left (fun he => hxJ (he ▸ hpJ))⟩
  have hneC : C.Nonempty := by
    by_contra! he
    simp [he, size] at hCsize
    linarith
  obtain ⟨a, ha⟩ := hneC
  obtain ⟨haH, p, hpH, hpa⟩ := hCH a ha
  obtain ⟨haJ, q, hqJ, hqa⟩ := hCJ a ha
  let B := C \ hood G U {a}
  have hBsize : n / 8 ≤ size B := by
    have hh := hdeg a (hC ha)
    linarith [size_sdiff_add C (hood G U {a})]
  have hBa (x : V) (hx : x ∈ B) : ¬G.Adj a x := by
    obtain ⟨hxC, hxa⟩ := Finset.mem_sdiff.mp hx
    exact fun he => hxa (mem_hood.mpr ⟨hC hxC, a, Finset.mem_singleton_self _, Or.inr he⟩)
  obtain ⟨B₁, hB₁, hB₁size, s, hs, ⟨A₁⟩⟩ := select_arm (reroot hH hpH hpa.symm) haH
    (fun x hx => (hCH x (Finset.sdiff_subset hx)).2) hBa
  obtain ⟨B₂, hB₂, hB₂size, u, hu, ⟨A₂⟩⟩ := select_arm (reroot hJ hqJ hqa.symm) haJ
    (fun x hx => (hCJ x (Finset.sdiff_subset (hB₁ hx))).2) (fun x hx => hBa x (hB₁ hx))
  have hB₂U : B₂ ⊆ U := hB₂.trans (hB₁.trans (Finset.sdiff_subset.trans hC))
  have hB₂mass : (k + 1 : ℝ) * (m + d) ≤ size B₂ := by
    push_cast at hB₁size hB₂size
    have hl : 0 ≤ 2 * (k : ℝ) + 2 := by positivity
    have hb := mul_le_mul_of_nonneg_left hB₂size hl
    have hbs : n / 8 ≤ (2 * (k : ℝ) + 2) ^ 2 * size B₂ := by linarith [hb]
    by_contra! hbad
    have hs := mul_lt_mul_of_pos_left hbad (show 0 < (2 * (k : ℝ) + 2) ^ 2 by positivity)
    nlinarith
  have hneB₂ : B₂.Nonempty := by
    by_contra! he
    have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    simp [he, size] at hB₂mass
    nlinarith
  obtain ⟨x, hx⟩ := hneB₂
  have heven := aligned_parity hG A₁ A₂ hs hu (fun p hp q hq => (hanti p hp q hq).2)
    (hB₂ hx) hx
  have hcov : hood G B₂ A₁.parents = B₂ := by
    apply Finset.Subset.antisymm (hood_subset _ _ _)
    intro y hy
    obtain ⟨p, hp, hpy⟩ := A₁.covered y (hB₂ hy)
    exact mem_hood.mpr ⟨hy, p, hp, Or.inr hpy⟩
  obtain ⟨F, hF, hstep⟩ := graded_blocks hB₂U
    (fun p hp => hdeg p (hHU (A₁.parent_subset hp))) hcov hm hd k hB₂mass
  let F' (j : ℕ) := F (min j k)
  have hF' (j : ℕ) : F' j ⊆ U ∧ m ≤ size (F' j) := by
    have hh := hF (min j k) (min_le_right _ _)
    exact ⟨hh.1.trans hB₂U, hh.2⟩
  -- Only transitions before k are used by the expansion induction.
  have hstep' (j : ℕ) (hj : j < k) : Disjoint (F' j) (F' (j + 1)) ∧
      ∀ x ∈ F' j, ∀ y ∈ F' (j + 1), ∀ p ∈ A₂.parents,
        G.Adj x y → G.Adj p y → G.Adj p x := by
    simp only [F', min_eq_left (Nat.le_of_lt hj), min_eq_left (Nat.succ_le_of_lt hj)]
    refine ⟨(hstep j hj).1, ?_⟩
    intro x hx y hy q hq hxy hqy
    have hx₂ := (hF j hj.le).1 hx
    have hy₂ := (hF (j + 1) (by omega)).1 hy
    obtain ⟨p, hp, hpx | hpx, hpy⟩ := (hstep j hj).2 x hx y hy
    · exact False.elim ((hCH x (Finset.sdiff_subset (hB₁ (hB₂ hx₂)))).1
        (by rw [← hpx]; exact A₁.parent_subset hp))
    · exact ordered_neighbors hG A₁ A₂ hs hu heven (fun p hp q hq => (hanti p hp q hq).2)
        (hB₂ hx₂) (hB₂ hy₂) hx₂ hy₂ hp hq hpx hpy hxy hqy
  obtain ⟨D, hD, hDsize, hDp⟩ := propagate h ht.le hr (show 0 ≤ m / 2 by linarith)
    (show m / 2 + r * t + t ≤ m - t by linarith)
    (fun q hq => hdeg q (hJU (A₂.parent_subset hq))) F' hF' k hstep'
  have hneD : D.Nonempty := by
    by_contra! he
    have hh : size (∅ : Finset V) = 0 := by simp [size]
    rw [he, hh] at hDsize
    nlinarith [(hF' k).2, mul_nonneg (show 0 ≤ r by linarith) ht.le]
  obtain ⟨z, hz⟩ := hneD
  have hzB : z ∈ B₂ := (hF _ (min_le_right _ _)).1 (hD hz)
  obtain ⟨v, hv, hvz⟩ := A₂.covered z hzB
  have hh := hDp {z} (Finset.singleton_subset_iff.mpr hz) v hv
    (fun y hy => (Finset.mem_singleton.mp hy).symm ▸ hvz)
  rw [size_singleton, mul_one] at hh
  exact (not_lt_of_ge hh) (lt_min (by linarith) hpow)

end Walks


section Density

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

private def ThinPair (G : SimpleGraph V) (A B : Finset V) (e : ℝ) : Prop :=
  ∀ x ∈ A, size (hood G B {x}) ≤ e * size B

omit [DecidableEq V] in
private lemma exists_blocks (U : Finset V) (l m : ℕ) (h : m * l ≤ U.card) :
    ∃ B : Fin m → Finset V, (∀ i, B i ⊆ U ∧ (B i).card = l) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) := by
  classical
  induction m generalizing U with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨A, hAU, hA⟩ := Finset.exists_subset_card_eq
      (show l ≤ U.card by rw [Nat.succ_mul] at h; omega)
    have hleft : m * l ≤ (U \ A).card := by
      rw [Finset.card_sdiff_of_subset hAU, hA]
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨B, hB, hdis⟩ := ih _ hleft
    refine ⟨Fin.cases A B, ?_, ?_⟩
    · intro i
      refine Fin.cases ⟨hAU, hA⟩ (fun j => ?_) i
      exact ⟨(hB j).1.trans Finset.sdiff_subset, (hB j).2⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j
        exact Finset.disjoint_left.mpr fun x hx hx' => (Finset.mem_sdiff.mp ((hB j).1 hx')).2 hx
      · refine Fin.cases (fun _ => ?_) (fun j h => hdis (fun e => h (congrArg Fin.succ e))) j
        exact Finset.disjoint_left.mpr fun x hx hx' => (Finset.mem_sdiff.mp ((hB i).1 hx)).2 hx'

private lemma hood_singleton_disjoint {G : SimpleGraph V} {B : Finset V} {x : V}
    (hx : x ∉ B) {y : V} :
    y ∈ hood G B {x} ↔ y ∈ B ∧ G.Adj x y := by
  simp only [mem_hood, Finset.mem_singleton, exists_eq_left]
  exact and_congr_right fun hy => or_iff_right (fun he => hx (he.symm ▸ hy))

private lemma induced_from_mixed {G : SimpleGraph V} {U : Finset V} {e threshold : ℝ}
    (he : 0 < e) (he' : e ≤ 1) (hthreshold : 0 < threshold)
    (hmix : ∀ A B : Finset V, A ⊆ U → B ⊆ U → Disjoint A B →
      threshold ≤ size A → threshold ≤ size B → ¬(ThinPair G A B e ∨ ThinPair Gᶜ A B e))
    {m : ℕ} (H : SimpleGraph (Fin m)) (B : Fin m → Finset V)
    (hB : ∀ i, B i ⊆ U) (hdis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hsize : ∀ i, (m : ℝ) * threshold ≤ e ^ m * size (B i)) :
    ∃ f : Fin m → V, (∀ i, f i ∈ B i) ∧ ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j := by
  classical
  induction m with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    have hlow (i : Fin (m + 1)) : (m + 1 : ℝ) * threshold ≤ size (B i) := by
      have hh := hsize i
      push_cast at hh
      exact hh.trans (mul_le_of_le_one_left (size_nonneg _) (pow_le_one₀ he.le he'))
    have hthresholdB (i : Fin (m + 1)) : threshold ≤ size (B i) := by
      have hh := hlow i
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    let K (i : Fin m) := if H.Adj 0 i.succ then G else Gᶜ
    let bad (i : Fin m) := (B 0).filter fun x =>
      size (hood (K i) (B i.succ) {x}) ≤ e * size (B i.succ)
    have hbad (i : Fin m) : size (bad i) < threshold := by
      by_contra! hh
      have hbad0 : bad i ⊆ B 0 := Finset.filter_subset _ _
      apply hmix (bad i) (B i.succ) (hbad0.trans (hB 0)) (hB i.succ)
        ((hdis (Fin.succ_ne_zero i).symm).mono_left hbad0) hh (hthresholdB i.succ)
      have ht : ThinPair (K i) (bad i) (B i.succ) e := fun x hx => (Finset.mem_filter.mp hx).2
      by_cases heq : H.Adj 0 i.succ
      · exact Or.inl (by simpa [K, heq] using ht)
      · exact Or.inr (by simpa [K, heq] using ht)
    let D := Finset.univ.biUnion bad
    have hD : size D ≤ m * threshold := by
      have hh : size D ≤ ∑ i : Fin m, size (bad i) := by
        unfold size
        exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := bad))
      exact hh.trans (by simpa using
        (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => (hbad i).le)))
    have hne : (B 0 \ D).Nonempty := by
      by_contra! hzero
      have hbound := size_sdiff_add (B 0) D
      rw [hzero] at hbound
      have hh : size (∅ : Finset V) = 0 := by simp [size]
      rw [hh, zero_add] at hbound
      nlinarith [hlow 0]
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxB, hxD⟩ := Finset.mem_sdiff.mp hx
    let B' (i : Fin m) := hood (K i) (B i.succ) {x}
    have hB'sub (i : Fin m) : B' i ⊆ B i.succ := hood_subset _ _ _
    have hB'size (i : Fin m) : e * size (B i.succ) ≤ size (B' i) := by
      by_contra! hlt
      exact hxD (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨hxB, hlt.le⟩⟩)
    have hstep (i : Fin m) : (m : ℝ) * threshold ≤ e ^ m * size (B' i) := by
      have hh := (hsize i.succ).trans (show e ^ (m + 1) * size (B i.succ) ≤
          e ^ m * size (B' i) by
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hB'size i) (pow_nonneg he.le _))
      push_cast at hh
      nlinarith
    obtain ⟨f, hf, hf'⟩ := ih (H.comap Fin.succ) B'
      (fun i => (hB'sub i).trans (hB i.succ))
      (fun i j hn => (hdis (Fin.succ_injective _ |>.ne hn)).mono (hB'sub i) (hB'sub j)) hstep
    have h0 (i : Fin m) : G.Adj x (f i) ↔ H.Adj 0 i.succ := by
      have heq : x ∉ B i.succ := fun hi => Finset.disjoint_left.mp
        (hdis (Fin.succ_ne_zero i).symm) hxB hi
      have ha := (hood_singleton_disjoint heq).mp (hf i)
      by_cases ht : H.Adj 0 i.succ
      · simp only [K, ht, ite_eq_left] at ha
        exact iff_of_true ha.2 ht
      · simp only [K, ht, ite_false, SimpleGraph.compl_adj] at ha
        exact iff_of_false ha.2.2 ht
    refine ⟨Fin.cases x f, ?_, ?_⟩
    · intro i
      refine Fin.cases hxB (fun j => hB'sub j (hf j)) i
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases (by simp) h0 j
      · refine Fin.cases ?_ (hf' i) j
        exact (G.adj_comm _ _).trans ((h0 i).trans (H.adj_comm _ _))

private lemma fiveCycle_adj : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j ↔
    i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val = 4) ∨ (j.val = 0 ∧ i.val = 4) := by
  decide

private lemma exists_thin_pair [Fintype V] {G : SimpleGraph V} (hG : IsPerfect G)
    {U : Finset V} {e : ℝ} (he : 0 < e) (he' : e ≤ 1) (hU : 10 ≤ size U) :
    ∃ A B : Finset V, A ⊆ U ∧ B ⊆ U ∧ Disjoint A B ∧
      e ^ 5 / 100 * size U ≤ size A ∧ e ^ 5 / 100 * size U ≤ size B ∧
      (ThinPair G A B e ∨ ThinPair Gᶜ A B e) := by
  classical
  by_contra! hno
  let l := U.card / 5
  obtain ⟨B, hB, hdis⟩ := exists_blocks U l 5 (Nat.mul_div_le _ _)
  let threshold := e ^ 5 / 100 * size U
  have hthreshold : 0 < threshold := mul_pos (by positivity) (by linarith)
  have hl : size U / 10 ≤ (l : ℝ) := by
    have hn : 10 ≤ U.card := by
      unfold size at hU
      exact_mod_cast hU
    have h₁ : U.card ≤ 10 * l := by dsimp [l]; omega
    unfold size
    have h₂ : (U.card : ℝ) ≤ 10 * (l : ℝ) := by exact_mod_cast h₁
    linarith
  have hsize (i : Fin 5) : (5 : ℝ) * threshold ≤ e ^ 5 * size (B i) := by
    unfold size
    rw [(hB i).2]
    dsimp [threshold]
    calc
      _ = e ^ 5 * (size U / 20) := by ring
      _ ≤ e ^ 5 * (l : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith [size_nonneg U]) (pow_nonneg he.le _)
  obtain ⟨f, _, hf⟩ := induced_from_mixed he he' hthreshold
    (fun A B ha hb hd hca hcb => not_or.mpr (hno A B ha hb hd hca hcb)) (SimpleGraph.cycleGraph 5) B
    (fun i => (hB i).1) hdis (by simpa using hsize)
  let g (i : ℕ) : V := f ⟨i % 5, Nat.mod_lt _ (by decide)⟩
  refine no_odd_cycle hG (k := 4) (by decide) (by decide) g ?_ ?_ ?_
  · intro i hi
    apply (hf _ _).mpr
    apply (fiveCycle_adj _ _).mpr
    exact Or.inl (by simp only [Nat.mod_eq_of_lt (show i < 5 by omega),
      Nat.mod_eq_of_lt (show i + 1 < 5 by omega)])
  · exact (hf _ _).mpr ((fiveCycle_adj _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · intro i hi j hj hj'
    have hh := (fiveCycle_adj _ _).mp ((hf _ _).mp hj')
    change i % 5 + 1 = j % 5 ∨ j % 5 + 1 = i % 5 ∨
      (i % 5 = 0 ∧ j % 5 = 4) ∨ (j % 5 = 0 ∧ i % 5 = 4) at hh
    simpa only [Nat.mod_eq_of_lt (show i < 5 by omega),
      Nat.mod_eq_of_lt (show j < 5 by omega)] using hh


private noncomputable def mass (G : SimpleGraph V) (A B : Finset V) : ℝ :=
  ∑ x ∈ A, size (hood G B {x})

private lemma mass_le_thin {G : SimpleGraph V} {A B : Finset V} {e : ℝ}
    (h : ThinPair G A B e) : mass G A B ≤ e * size A * size B := by
  unfold mass
  calc
    _ ≤ ∑ _ ∈ A, e * size B := Finset.sum_le_sum h
    _ = _ := by simp [size]; ring

open scoped Classical in
private lemma degree_indicator (G : SimpleGraph V) (B : Finset V) (x : V) :
    size (hood G B {x}) = ∑ y ∈ B, if x = y ∨ G.Adj x y then (1 : ℝ) else 0 := by
  classical
  rw [Finset.sum_boole]
  congr 1
  ext y
  simp [mem_hood]

private lemma mass_comm (G : SimpleGraph V) (A B : Finset V) :
    mass G A B = mass G B A := by
  classical
  unfold mass
  simp only [degree_indicator]
  calc
    _ = ∑ y ∈ B, ∑ x ∈ A, if x = y ∨ G.Adj x y then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      have he := or_congr (eq_comm (a := x) (b := y)) (G.adj_comm x y)
      by_cases h : x = y ∨ G.Adj x y
      · rw [ite_eq_left h, ite_eq_left (he.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]

private lemma mass_union (G : SimpleGraph V) {A B : Finset V} (hd : Disjoint A B) :
    mass G (A ∪ B) (A ∪ B) = mass G A A + mass G B B + 2 * mass G B A := by
  classical
  unfold mass
  simp only [degree_indicator]
  rw [Finset.sum_union hd]
  simp_rw [Finset.sum_union hd, Finset.sum_add_distrib]
  have hc : (∑ x ∈ A, ∑ y ∈ B, if x = y ∨ G.Adj x y then (1 : ℝ) else 0) =
      ∑ x ∈ B, ∑ y ∈ A, if x = y ∨ G.Adj x y then (1 : ℝ) else 0 := by
    simpa only [mass, degree_indicator] using mass_comm G A B
  linarith

private lemma many_low_degree {G : SimpleGraph V} {A B : Finset V} {a : ℝ}
    (ha : 0 < a) (h : mass G B A ≤ a * size B) :
    ∃ B' ⊆ B, size B ≤ 2 * size B' ∧
      ∀ x ∈ B', size (hood G A {x}) ≤ 2 * a := by
  classical
  let B' := B.filter fun x => size (hood G A {x}) ≤ 2 * a
  refine ⟨B', Finset.filter_subset _ _, ?_, fun x hx => (Finset.mem_filter.mp hx).2⟩
  let D := B \ B'
  have hD : 2 * a * size D ≤ mass G B A := by
    calc
      _ = ∑ _ ∈ D, 2 * a := by simp [size]; ring
      _ ≤ ∑ x ∈ D, size (hood G A {x}) := by
        apply Finset.sum_le_sum
        intro x hx
        have hh := Finset.mem_sdiff.mp hx
        exact le_of_lt (lt_of_not_ge fun he => hh.2 (Finset.mem_filter.mpr ⟨hh.1, he⟩))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => size_nonneg _)
  have hh := size_sdiff_add B B'
  change size B ≤ size D + size B' at hh
  have hle : 2 * size D ≤ size B := by nlinarith
  linarith

private noncomputable def densityBound (j : ℕ) : ℝ := (3 / 4) ^ j

private lemma densityBound_pos (j : ℕ) : 0 < densityBound j := by
  unfold densityBound
  positivity

private def Meets (G : SimpleGraph V) (j m : ℕ) (U : Finset V) : Prop :=
  ∃ A ⊆ U, A.card = 2 ^ j * m ∧ mass G A A ≤ densityBound j * size A ^ 2

private lemma meets_mono {G : SimpleGraph V} {j m : ℕ} {A U : Finset V}
    (h : A ⊆ U) : Meets G j m A → Meets G j m U :=
  fun ⟨B, hBA, hb, hd⟩ => ⟨B, hBA.trans h, hb, hd⟩

private lemma meets_zero (G : SimpleGraph V) {m : ℕ} {U : Finset V} (hm : (m : ℝ) ≤ size U) :
    Meets G 0 m U := by
  obtain ⟨A, hA, hc⟩ := Finset.exists_subset_card_eq
    (show m ≤ U.card by unfold size at hm; exact_mod_cast hm)
  refine ⟨A, hA, by simpa using hc, ?_⟩
  have h := mass_le_thin (G := G) (A := A) (B := A) (e := 1)
    (fun x _ => by simpa using size_mono (hood_subset G A {x}))
  simpa [densityBound, pow_two] using h

private lemma merge_sparse {H K : SimpleGraph V} {U A B : Finset V} {e : ℝ} {a b m : ℕ}
    (he : 0 < e) (he' : e ≤ densityBound (a + 1) / 4) (hm : 0 < m)
    (hA : A ⊆ U) (hB : B ⊆ U) (hd : Disjoint A B) (hthin : ThinPair H A B e)
    (ha : Meets H a m A ∨ Meets K b m A)
    (hb : ∀ C ⊆ B, size B ≤ 2 * size C → Meets H a m C ∨ Meets K b m C) :
    Meets H (a + 1) m U ∨ Meets K b m U := by
  rcases ha with ⟨A', hA', hca, hma⟩ | ha
  · have hsize : 0 < size A' := by
      unfold size
      exact_mod_cast (show 0 < A'.card by rw [hca]; positivity)
    have hmass := mass_le_thin (G := H) (A := A') (B := B) (e := e)
      (fun x hx => hthin x (hA' hx))
    rw [mass_comm H A' B] at hmass
    obtain ⟨C, hC, hCs, hCd⟩ := many_low_degree (mul_pos he hsize)
      (show mass H B A' ≤ (e * size A') * size B by nlinarith)
    rcases hb C hC hCs with ⟨B', hB', hcb, hmb⟩ | hb'
    · left
      have hd' : Disjoint A' B' := hd.mono hA' (hB'.trans hC)
      have heq : size B' = size A' := by simp [size, hca, hcb]
      have hu : size (A' ∪ B') = size A' + size B' := by
        simp [size, Finset.card_union_of_disjoint hd']
      have hcross := mass_le_thin (G := H) (A := B') (B := A') (e := 2 * e)
        (fun x hx => by have hh := hCd x (hB' hx); linarith)
      have hemul := mul_le_mul_of_nonneg_right he' (sq_nonneg (size A'))
      have hrel : densityBound a * 3 = densityBound (a + 1) * 4 := by
        simp only [densityBound, pow_succ]
        ring
      refine ⟨A' ∪ B', Finset.union_subset (hA'.trans hA) (hB'.trans (hC.trans hB)), ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hd', hca, hcb, pow_succ]
        ring
      · rw [mass_union H hd', hu, heq]
        rw [heq] at hmb hcross
        nlinarith [congrArg (fun x : ℝ => x * size A' ^ 2) hrel]
    · exact Or.inr (meets_mono (hC.trans hB) hb')
  · exact Or.inr (meets_mono hA ha)

private lemma low_density (a b : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (W : Type) [Fintype W] [DecidableEq W]
      (G : SimpleGraph W), IsPerfect G → ∀ U : Finset W, ∀ m : ℕ, 0 < m →
      (m : ℝ) ≤ δ * size U → Meets G a m U ∨ Meets Gᶜ b m U := by
  induction a generalizing b with
  | zero =>
    exact ⟨1, one_pos, le_rfl, fun _ _ _ G _ U m _ hb =>
      Or.inl (meets_zero G (by simpa using hb))⟩
  | succ a ia =>
    induction b with
    | zero =>
      exact ⟨1, one_pos, le_rfl, fun _ _ _ G _ U m _ hb =>
        Or.inr (meets_zero Gᶜ (by simpa using hb))⟩
    | succ b ib =>
      obtain ⟨δ₁, hδ₁, hδ₁', hI₁⟩ := ia (b + 1)
      obtain ⟨δ₂, hδ₂, hδ₂', hI₂⟩ := ib
      let e := min (densityBound (a + 1)) (densityBound (b + 1)) / 4
      have he : 0 < e := div_pos (lt_min (densityBound_pos _) (densityBound_pos _)) (by norm_num)
      have he' : e ≤ 1 := by
        have h : densityBound (a + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact (div_le_div_of_nonneg_right ((min_le_left _ _).trans h) (by norm_num)).trans
          (by norm_num)
      have h₁ : e ≤ densityBound (a + 1) / 4 :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have h₂ : e ≤ densityBound (b + 1) / 4 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      let w := e ^ 5 / 100
      have hw : 0 < w := by dsimp [w]; positivity
      have hw' : w ≤ 1 / 100 :=
        div_le_div_of_nonneg_right (pow_le_one₀ he.le he') (by norm_num)
      let δ := min δ₁ δ₂ * w / 2
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have hδ' : δ ≤ 1 / 10 := by
        have h : min δ₁ δ₂ ≤ 1 := (min_le_left _ _).trans hδ₁'
        dsimp [δ]
        nlinarith [mul_le_mul_of_nonneg_right h hw.le]
      refine ⟨δ, hδ, hδ'.trans (by norm_num), ?_⟩
      intro V _ _ G hG U m hm hmU
      have hm₀ : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hU : 10 ≤ size U := by
        have hh := mul_le_mul_of_nonneg_right hδ' (size_nonneg U)
        linarith
      obtain ⟨A, B, hA, hB, hd, ha, hb, hthin⟩ := exists_thin_pair hG he he' hU
      change w * size U ≤ size A at ha
      change w * size U ≤ size B at hb
      have htransfer (D : Finset V) (hD : w * size U ≤ 2 * size D) :
          (m : ℝ) ≤ δ₁ * size D ∧ (m : ℝ) ≤ δ₂ * size D := by
        have hx := mul_le_mul_of_nonneg_left hD (show 0 ≤ min δ₁ δ₂ by positivity)
        have hda := mul_le_mul_of_nonneg_right (min_le_left δ₁ δ₂) (size_nonneg D)
        have hdb := mul_le_mul_of_nonneg_right (min_le_right δ₁ δ₂) (size_nonneg D)
        dsimp [δ] at hmU
        constructor <;> nlinarith
      rcases hthin with hthin | hthin
      · exact merge_sparse he h₁ hm hA hB hd hthin
          (hI₁ V G hG A m hm (htransfer A (by linarith [size_nonneg A])).1)
          (fun D _ hD => hI₁ V G hG D m hm (htransfer D (by linarith)).1)
      · exact or_comm.mp (merge_sparse he h₂ hm hA hB hd hthin
          (Or.symm (hI₂ V G hG A m hm (htransfer A (by linarith [size_nonneg A])).2))
          (fun D _ hD => Or.symm (hI₂ V G hG D m hm (htransfer D (by linarith)).2)))


private lemma restricted_set {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (W : Type) [Fintype W] [DecidableEq W]
      (G : SimpleGraph W), IsPerfect G → ∀ U : Finset W, 1 / δ ≤ size U →
        ∃ A ⊆ U, δ * size U ≤ size A ∧
          (ThinPair G A A η ∨ ThinPair Gᶜ A A η) := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < η / 4 by positivity)
    (show (3 / 4 : ℝ) < 1 by norm_num)
  obtain ⟨δ, hδ, hδ', h⟩ := low_density j j
  refine ⟨δ / 4, by positivity, by linarith, ?_⟩
  intro V _ _ G hG U hU
  have hn : 4 ≤ δ * size U := by
    have hh := (div_le_iff₀ (show 0 < δ / 4 by positivity)).mp hU
    linarith
  let m := ⌊δ * size U⌋₊
  have hmu : (m : ℝ) ≤ δ * size U := Nat.floor_le (by linarith)
  have hm' : δ * size U < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm : 0 < m := by
    by_contra! hzero
    have he : m = 0 := by omega
    simp [he] at hm'
    linarith
  have hsparse (K : SimpleGraph V) (hK : Meets K j m U) :
      ∃ A ⊆ U, δ / 4 * size U ≤ size A ∧ ThinPair K A A η := by
    obtain ⟨A, hA, hcard, hmass⟩ := hK
    have hsize : (m : ℝ) ≤ size A := by
      unfold size
      have hh : m ≤ 2 ^ j * m := Nat.le_mul_of_pos_left m (by positivity)
      exact_mod_cast hcard ▸ hh
    have hp : 0 < size A := lt_of_lt_of_le (by exact_mod_cast hm) hsize
    obtain ⟨B, hB, hb, hBd⟩ := many_low_degree (mul_pos (densityBound_pos _) hp)
      (show mass K A A ≤ (densityBound j * size A) * size A by
        simpa [pow_two, mul_assoc] using hmass)
    refine ⟨B, hB.trans hA, by nlinarith, ?_⟩
    intro x hx
    have h₁ : size (hood K B {x}) ≤ size (hood K A {x}) :=
      size_mono fun y hy => mem_hood.mpr ⟨hB (mem_hood.mp hy).1, (mem_hood.mp hy).2⟩
    have hpos : 0 ≤ 2 * densityBound j := mul_nonneg (by norm_num) (densityBound_pos _).le
    have h₂ := mul_le_mul_of_nonneg_left hb hpos
    have h₃ : 4 * densityBound j ≤ η := by unfold densityBound; linarith
    linarith [hBd x hx, mul_le_mul_of_nonneg_right h₃ (size_nonneg B)]
  rcases h V G hG U m hm hmu with hG' | hG'
  · obtain ⟨A, hA, hs, ha⟩ := hsparse G hG'
    exact ⟨A, hA, hs, Or.inl ha⟩
  · obtain ⟨A, hA, hs, ha⟩ := hsparse Gᶜ hG'
    exact ⟨A, hA, hs, Or.inr ha⟩

end Density

/-- Fox's conjecture, as stated by Scott-Seymour-Spirkl: for every `c > 0` there is `ε > 0` such
that every perfect graph `G` with `n > 1` vertices has a pure pair `A, B` (disjoint vertex sets with
`A` complete or anticomplete to `B`, that is, a complete bipartite subgraph of `G` or of its
complement) with `|A|, |B| ≥ ε n^{1 - c}`. -/
def perfectGraphsHaveLargePurePairs : Prop :=
  ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted.IsPerfect G →
    1 < Fintype.card V → ∃ A B : Finset V, Disjoint A B ∧
      ε * (Fintype.card V : ℝ) ^ (1 - c) ≤ A.card ∧ ε * (Fintype.card V : ℝ) ^ (1 - c) ≤ B.card ∧
      ((∀ a ∈ A, ∀ b ∈ B, G.Adj a b) ∨ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)

/--
Resolved true: Scott, Seymour and Spirkl prove Fox's conjecture: for every `c > 0` there is `ε > 0`
such that every perfect graph with `n > 1` vertices has a pure pair `A, B` with
`|A|, |B| ≥ ε n^{1 - c}`, so `G` or its complement contains the complete bipartite graph with sides
`A` and `B`. Source: Open Problem Garden, Complete bipartite subgraphs of perfect graphs (node 826;
J. Fox), http://www.openproblemgarden.org/op/complete_bipartite_subgraphs_of_perfect_graphs;
resolution: A. Scott, P. Seymour and S. Spirkl, Pure pairs. V. Excluding some long subdivision,
Combinatorica 43 (2023), 571-593; arXiv:2105.03956, abstract: Fox proved that for all c > 0 there is
ε > 0 such that every comparability graph with n > 1 vertices has a pure pair A, B with |A|, |B| ≥ ε
n^(1-c), and conjectured the same for every perfect graph; 'We prove this conjecture and strengthen
it in several ways', https://doi.org/10.1007/s00493-023-00025-8.
-/
public theorem perfectGraphsHaveLargePurePairs_holds : perfectGraphsHaveLargePurePairs
 := by
  classical
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / c) 1)
  have hk₁ : (1 : ℝ) < k := (le_max_right _ _).trans_lt hk
  have hk₀ : (0 : ℝ) < k := by linarith
  have hk' : 1 / (k : ℝ) ≤ c := by
    apply (div_le_iff₀ hk₀).mpr
    have hh := (div_lt_iff₀ hc).mp ((le_max_left _ _).trans_lt hk)
    linarith
  let L : ℝ := 16 * ((2 * (k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1))
  have hL : 1 ≤ L := by
    dsimp [L]
    have h : 4 ≤ (2 * (k : ℝ) + 2) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hk₀.le]
  have hLp : 0 < L := by linarith
  let η : ℝ := 1 / (4 * L)
  let β : ℝ := 1 / (6 * L)
  have hη : 0 < η := by dsimp [η]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ' : β ≤ 1 := by
    dsimp [β]
    apply (div_le_iff₀ (by positivity : 0 < 6 * L)).mpr
    linarith
  obtain ⟨δ, hδ, hδ', hrestr⟩ := restricted_set hη
  refine ⟨β * δ, mul_pos hβ hδ, ?_⟩
  intro V _ G hG hV
  let U := (Finset.univ : Finset V)
  let N := size U
  have hN : N = (Fintype.card V : ℝ) := by simp [N, U, size]
  have hN₁ : 1 ≤ N := by rw [hN]; exact_mod_cast hV.le
  by_cases hlarge : 1 / δ ≤ N
  · obtain ⟨W, hWU, hWs, hW⟩ := hrestr V G hG U hlarge
    let n := size W
    have hn : 0 < n := (mul_pos hδ (by linarith)).trans_le hWs
    have hn₁ : 1 ≤ n := by
      have hh : 0 < W.card := by unfold n size at hn; exact_mod_cast hn
      unfold n size
      exact_mod_cast hh
    let r := n ^ (1 / (k : ℝ))
    let t := β * n ^ (1 - 1 / (k : ℝ))
    let m := n / L
    let d := η * n
    have hr : 1 ≤ r := Real.one_le_rpow hn₁ (by positivity)
    have ht : 0 < t := mul_pos hβ (Real.rpow_pos_of_pos hn _)
    have hm : 0 < m := div_pos hn hLp
    have hd : d = m / 4 := by
      dsimp [d, η, m]
      field_simp
    have hd₀ : 0 ≤ d := by linarith
    have hp : r ^ k = n := by
      dsimp [r]
      rw [← Real.rpow_mul_natCast hn.le, one_div_mul_cancel (ne_of_gt hk₀), Real.rpow_one]
    have hrt : r * t = m / 6 := by
      dsimp [t, r]
      rw [← mul_left_comm β, ← Real.rpow_add hn,
        show (1 : ℝ) / (k : ℝ) + (1 - 1 / (k : ℝ)) = 1 by ring, Real.rpow_one]
      dsimp [β, m]
      field_simp
    have ht' : t ≤ r * t := by nlinarith
    have hbudget : r * t + 2 * t ≤ m / 2 := by linarith
    have hmn : m ≤ n := by
      dsimp [m]
      exact (div_le_iff₀ hLp).mpr (by nlinarith)
    have hkn : 8 * ((2 * (k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1)) * (m + d) ≤ n := by
      calc
        _ = L * ((m + d) / 2) := by dsimp [L]; ring
        _ ≤ L * m := mul_le_mul_of_nonneg_left (by linarith) hLp.le
        _ = n := mul_div_cancel₀ _ hLp.ne'
    have htrans : β * δ * N ^ (1 - c) ≤ t := by
      have he : 0 ≤ 1 - 1 / (k : ℝ) := by
        have : (1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_iff₀ hk₀).mpr (by simpa using hk₁.le)
        linarith
      have hpowδ : δ ≤ δ ^ (1 - 1 / (k : ℝ)) := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_ge hδ hδ'
            (show 1 - 1 / (k : ℝ) ≤ 1 by linarith [one_div_nonneg.mpr hk₀.le]))
      have hn := Real.rpow_le_rpow (mul_nonneg hδ.le (by linarith : 0 ≤ N)) hWs he
      rw [Real.mul_rpow hδ.le (by linarith : 0 ≤ N)] at hn
      have hpowN := Real.rpow_le_rpow_of_exponent_le hN₁
        (show 1 - c ≤ 1 - 1 / (k : ℝ) by linarith)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hβ.le
      calc
        δ * N ^ (1 - c) ≤ δ ^ (1 - 1 / (k : ℝ)) * N ^ (1 - 1 / (k : ℝ)) :=
          mul_le_mul hpowδ hpowN (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hδ.le _)
        _ ≤ n ^ (1 - 1 / (k : ℝ)) := hn
    have no_coh (K : SimpleGraph V) (hK : IsPerfect K) (hth : ThinPair K W W η) :
        ¬ Coherent K W t := fun hC =>
      no_sparse_coherent hK hC hr ht hd₀ hm (by rw [hp]; linarith)
        (by rw [hp]; linarith) hd.le hbudget hkn hth
    have pairs (K : SimpleGraph V) (hK : ¬ Coherent K W t) :
        ∃ A B : Finset V, Disjoint A B ∧ t ≤ size A ∧ t ≤ size B ∧
          ∀ a ∈ A, ∀ b ∈ B, ¬ K.Adj a b := by
      unfold Coherent at hK
      push Not at hK
      obtain ⟨A, B, _, _, hA, hB, hp⟩ := hK
      refine ⟨A, B, Finset.disjoint_left.mpr ?_, hA, hB, ?_⟩
      · intro x hx hx'
        exact hp x hx' (mem_hood.mpr ⟨hx', x, hx, Or.inl rfl⟩)
      · intro x hx y hy hxy
        exact hp y hy (mem_hood.mpr ⟨hy, x, hx, Or.inr hxy⟩)
    rw [← hN]
    rcases hW with hW | hW
    · obtain ⟨A, B, hd, ha, hb, hanti⟩ := pairs G (no_coh G hG hW)
      exact ⟨A, B, hd, htrans.trans ha, htrans.trans hb, Or.inr hanti⟩
    · have hgc := (lovasz_weak_perfect_graph_general G).mp hG
      obtain ⟨A, B, hd, ha, hb, hc⟩ := pairs Gᶜ (no_coh Gᶜ hgc hW)
      refine ⟨A, B, hd, htrans.trans ha, htrans.trans hb, Or.inl ?_⟩
      intro a ha b hb
      by_contra h
      refine hc a ha b hb ((SimpleGraph.compl_adj G a b).mpr ⟨?_, h⟩)
      rintro rfl
      exact Finset.disjoint_left.mp hd ha hb
  · have hsmall : β * δ * N ^ (1 - c) ≤ 1 := by
      have hpow : N ^ (1 - c) ≤ N := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN₁
          (show 1 - c ≤ 1 by linarith)
      have hδN := (lt_div_iff₀ hδ).mp (lt_of_not_ge hlarge)
      calc
        _ ≤ β * (δ * N) := by
          rw [mul_assoc]
          gcongr
        _ ≤ 1 := by
          rw [mul_comm N δ] at hδN
          exact (mul_le_of_le_one_right hβ.le hδN.le).trans hβ'
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := U)
      (show 2 ≤ U.card by simpa [U] using (Nat.succ_le_of_lt hV))
    obtain ⟨a, b, hab, _⟩ := Finset.card_eq_two.mp hS
    rw [← hN]
    refine ⟨{a}, {b}, by simp [hab], ?_, ?_, ?_⟩
    · simpa using hsmall
    · simpa using hsmall
    · simpa using em (G.Adj a b)

end MathlibExt.GraphTheory.PerfectGraphPurePairOpenGardenProblem826Wanted
