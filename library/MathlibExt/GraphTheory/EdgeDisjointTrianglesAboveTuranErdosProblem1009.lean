/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge-disjoint triangles above the Turán number (Erdős Problem 1009)

For each `c > 0`, a graph on `n` vertices with at least `⌊n² / 4⌋ + k` edges, where `k < c n`,
contains at least `k - f(c)` edge-disjoint triangles for some `f(c)` independent of `n`.

Source: T. F. Bloom, Erdős Problems, Problem #1009, https://www.erdosproblems.com/1009 (status
PROVED). UnsolvedMath record UM-30007123 (`EP-1009`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GraphTheory.EdgeDisjointTrianglesAboveTuranErdosProblem1009Wanted

/-- Erdős Problem 1009: for every `c > 0` there is `f(c)` such that every graph on `n` vertices with
at least `⌊n² / 4⌋ + k` edges, where `k < c n`, has at least `k - f(c)` edge-disjoint triangles (a
family of `3`-cliques any two of which share at most one vertex). -/
@[expose] public def edgeDisjointTrianglesAboveTuran : Prop :=
  ∀ c : ℝ, 0 < c → ∃ f : ℕ, ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
    n ^ 2 / 4 + k ≤ G.edgeSet.ncard → (k : ℝ) < c * n →
      ∃ T : Finset (Finset (Fin n)), (∀ t ∈ T, G.IsNClique 3 t) ∧
        (T : Set (Finset (Fin n))).Pairwise (fun s t => (s ∩ t).card ≤ 1) ∧ k ≤ T.card + f

open Finset SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {A B E S : Finset V} {p t : ℕ}

private def Cap [DecidableEq V] (G : SimpleGraph V) (p : ℕ) : Prop :=
  ∀ T : Finset (Finset V), (∀ s ∈ T, G.IsNClique 3 s) →
    (T : Set (Finset V)).Pairwise (fun s u => #(s ∩ u) ≤ 1) → #T ≤ p

open Classical in
private noncomputable def deg (G : SimpleGraph V) (A : Finset V) (x : V) : ℕ :=
  #{y ∈ A | G.Adj x y}

private noncomputable def mass (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, deg G B x

-- Internal degree plus missing cross degree.
private noncomputable def defect (G : SimpleGraph V) (A B : Finset V) (x : V) : ℕ :=
  deg G A x + (#B - deg G B x)

private noncomputable def cost (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, defect G A B x

private lemma mass_univ [Fintype V] (G : SimpleGraph V) :
    mass G univ univ = 2 * G.edgeSet.ncard := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges]
  simp [mass, deg, degree, neighborFinset_eq_filter]

private lemma deg_le (G : SimpleGraph V) (A : Finset V) (x : V) : deg G A x ≤ #A := by
  classical
  exact card_filter_le _ _

private lemma mass_le (G : SimpleGraph V) (A B : Finset V) : mass G A B ≤ #A * #B := by
  simpa [mass] using sum_le_sum (s := A) (fun x _ => deg_le G B x)

private lemma mass_comm (G : SimpleGraph V) (A B : Finset V) : mass G A B = mass G B A := by
  classical
  simp only [mass, deg, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => if_congr (G.adj_comm x y) rfl rfl

private lemma mass_mono (h : H ≤ G) (A B : Finset V) : mass H A B ≤ mass G A B := by
  classical
  refine sum_le_sum fun x _ => card_le_card ?_
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1, h (mem_filter.mp hy).2⟩

private lemma cost_eq (G : SimpleGraph V) (A B : Finset V) :
    cost G A B + mass G A B = mass G A A + #A * #B := by
  have h : ∀ x : V, defect G A B x + deg G B x = deg G A x + #B := by
    intro x
    unfold defect
    have := deg_le G B x
    omega
  simp only [cost, mass, ← sum_add_distrib, h]
  simp [sum_add_distrib]

private lemma product_bound (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  rcases le_total a b with h | h <;> nlinarith [Nat.mul_le_mul h h]

variable [DecidableEq V]

private lemma deg_union (G : SimpleGraph V) (h : Disjoint A B) (x : V) :
    deg G (A ∪ B) x = deg G A x + deg G B x := by
  simp only [deg, card_filter, sum_union h]

private lemma mass_union (G : SimpleGraph V) (h : Disjoint A B) :
    mass G (A ∪ B) (A ∪ B) = mass G A A + mass G B B + 2 * mass G A B := by
  simp only [mass, sum_union h, deg_union G h, sum_add_distrib]
  have := mass_comm G A B
  unfold mass at this
  omega

-- Erase the edges spanned by S, keeping the ambient vertex set fixed.
private def trim (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬(x ∈ S ∧ y ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [DecidableEq V] in
private lemma trim_le (G : SimpleGraph V) (S : Finset V) : trim G S ≤ G :=
  fun _ _ h => h.1

private lemma trim_cap (h : Cap G p) (hs : G.IsNClique 3 S) :
    0 < p ∧ Cap (trim G S) (p - 1) := by
  have step : ∀ T : Finset (Finset V), (∀ u ∈ T, (trim G S).IsNClique 3 u) →
      (T : Set (Finset V)).Pairwise (fun u v => #(u ∩ v) ≤ 1) → #T + 1 ≤ p := by
    intro T hT hp
    have hi (u) (hu : u ∈ T) : #(S ∩ u) ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      obtain ⟨hx, hx'⟩ := mem_inter.mp hx
      obtain ⟨hy, hy'⟩ := mem_inter.mp hy
      by_contra hne
      exact ((hT u hu).1 hx' hy' hne).2 ⟨hx, hy⟩
    have hst : S ∉ T := by
      intro ht
      simpa [hs.2] using hi S ht
    rw [← card_insert_of_notMem hst]
    apply h
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hs
      · exact IsNClique.mono (trim_le G S) (hT u hu)
    · intro u hu v hv huv
      rcases mem_insert.mp hu with rfl | hu'
      · exact hi _ ((mem_insert.mp hv).resolve_left (Ne.symm huv))
      rcases mem_insert.mp hv with rfl | hv'
      · rw [inter_comm]; exact hi _ hu'
      · exact hp hu' hv' huv
  exact ⟨by have := step ∅ (by simp) (by simp); omega, fun T ht hp => by
    have := step T ht hp
    omega⟩

private lemma deg_trim (hs : G.IsNClique 3 S) (A : Finset V) (x : V) :
    deg (trim G S) A x + (if x ∈ S then #(A ∩ S) else 0) =
      deg G A x + (if x ∈ S ∧ x ∈ A then 1 else 0) := by
  classical
  by_cases hx : x ∈ S
  · have he : A ∩ S = A.filter (· ∈ S) := by ext; simp
    rw [ite_eq_left hx, he, show (if x ∈ S ∧ x ∈ A then 1 else 0 : ℕ) =
        ∑ y ∈ A, if y = x then 1 else 0 by simp [hx]]
    simp only [deg, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hxy : y = x
    · subst y; simp [trim, hx]
    by_cases hy : y ∈ S
    · have ha : G.Adj x y := hs.1 hx hy (Ne.symm hxy)
      simp [trim, hx, hy, ha, hxy]
    · simp [trim, hx, hy, hxy]
  · simp [deg, trim, hx]

private lemma mass_trim (hs : G.IsNClique 3 S) (A : Finset V) :
    mass (trim G S) A A + #(A ∩ S) * #(A ∩ S) = mass G A A + #(A ∩ S) := by
  have h := sum_congr (s₁ := A) rfl (fun x hx => deg_trim hs A x)
  have he : A.filter (· ∈ S) = A ∩ S := by ext; simp
  have he' : A.filter (fun x => x ∈ S ∧ x ∈ A) = A ∩ S := by ext; simp; tauto
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one, he, he'] at h
  exact h

-- Delete triangles until the neighbourhood of a maximum-degree vertex is independent.
private lemma find_cut [Fintype V] [Nonempty V] (hG : Cap G p) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = univ ∧
      mass G univ univ ≤ mass G X Y + #X * #Y + 6 * p := by
  classical
  induction p using Nat.strong_induction_on generalizing G with
  | ind p ih =>
    by_cases h : ∃ S, G.IsNClique 3 S
    · obtain ⟨S, hs⟩ := h
      obtain ⟨hp, hg⟩ := trim_cap hG hs
      obtain ⟨X, Y, hxy, hu, hle⟩ := ih _ (by omega : p - 1 < p) hg
      refine ⟨X, Y, hxy, hu, ?_⟩
      have hm := mass_trim hs univ
      rw [univ_inter, hs.2] at hm
      have := mass_mono (trim_le G S) X Y
      omega
    obtain ⟨v, _, hv⟩ := exists_max_image univ (deg G univ) univ_nonempty
    let X := univ.filter (G.Adj v)
    let Y := univ \ X
    have hxy : Disjoint X Y := disjoint_sdiff_self_right
    have hu : X ∪ Y = univ := union_sdiff_of_subset (subset_univ X)
    have hx : mass G X X = 0 := by
      refine sum_eq_zero fun x hx => ?_
      unfold deg
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun y hy hxy => h ⟨_, is3Clique_iff.mpr
        ⟨v, x, y, (mem_filter.mp hx).2, (mem_filter.mp hy).2, hxy, rfl⟩⟩
    have hy : mass G Y univ ≤ #Y * #X := by
      simpa [mass, X, deg] using sum_le_sum (s := Y) (fun x _ => hv x (mem_univ _))
    have he : mass G Y univ = mass G X Y + mass G Y Y := by
      rw [mass_comm, ← hu, mass, sum_union hxy]; rfl
    refine ⟨X, Y, hxy, hu, ?_⟩
    rw [← hu, mass_union G hxy, mul_comm #X #Y]
    omega

private lemma stable_cut {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 0 < n)
    (hG : Cap G p) (hd : n ^ 2 ≤ 2 * mass G univ univ) :
    ∃ X Y : Finset (Fin n), Disjoint X Y ∧ X ∪ Y = univ ∧
      n ^ 2 ≤ 4 * #X * #Y + 24 * p ∧ cost G X Y + cost G Y X ≤ 24 * p := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨X, Y, hxy, hu, h⟩ := find_cut hG
  have hs := card_union_of_disjoint hxy
  rw [hu, card_univ, Fintype.card_fin] at hs
  have hp := product_bound #X #Y
  rw [← hs] at hp
  have hw := mass_union G hxy
  rw [hu] at hw
  have hx := cost_eq G X Y
  have hy := cost_eq G Y X
  rw [mass_comm G Y X, mul_comm #Y #X] at hy
  have := mass_le G X Y
  rw [mul_assoc] at hp
  refine ⟨X, Y, hxy, hu, ?_, ?_⟩
  · rw [mul_assoc]; omega
  · omega

omit [DecidableEq V] in
private lemma defect_mono {X Y : Finset V} (G : SimpleGraph V) (ha : A ⊆ X) (hb : B ⊆ Y)
    (x : V) : defect G A B x ≤ defect G X Y x := by
  classical
  have h (U : Finset V) : #U - deg G U x = #{y ∈ U | ¬ G.Adj x y} := by
    have := card_filter_add_card_filter_not (s := U) (G.Adj x)
    unfold deg
    rw [← this, Nat.add_sub_cancel_left]
  rw [defect, defect, h, h]
  exact Nat.add_le_add (card_le_card (filter_subset_filter _ ha))
    (card_le_card (filter_subset_filter _ hb))

omit [DecidableEq V] in
private lemma discard_bound (G : SimpleGraph V) (X Y : Finset V) (t : ℕ) :
    (#X - #{x ∈ X | defect G X Y x ≤ t}) * t ≤ cost G X Y := by
  let D := X.filter (fun x => ¬ defect G X Y x ≤ t)
  have hd : #X - #{x ∈ X | defect G X Y x ≤ t} = #D := by
    have := card_filter_add_card_filter_not (s := X) (fun x => defect G X Y x ≤ t)
    unfold D
    omega
  rw [hd]
  calc
    _ = ∑ _ ∈ D, t := by simp
    _ ≤ ∑ x ∈ D, defect G X Y x := sum_le_sum fun _ hx => le_of_not_ge (mem_filter.mp hx).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

private lemma balanced {a b n p t : ℕ} (h : n = a + b) (ht : 0 < t) (hn : 100 * t ≤ n)
    (hp : p ≤ t ^ 2) (hd : n ^ 2 ≤ 4 * a * b + 24 * p) : 31 * t ≤ a := by
  by_contra! ha
  obtain ⟨d, eq⟩ := Nat.exists_eq_add_of_le (by omega : a + 30 * t ≤ b)
  subst n b
  nlinarith [Nat.mul_pos ht ht]

private lemma small_budget {n C p t : ℕ} (hn : 1000000 * C ≤ n) (hc : 0 < C)
    (ht : t = n / 100) (hp : p ≤ C * n) : p ≤ t ^ 2 := by
  have ht' : 10000 * C ≤ t := by omega
  have hn' : n ≤ 200 * t := by omega
  nlinarith [Nat.mul_le_mul_left C hn', Nat.mul_le_mul_right t ht']

private lemma prune {n C : ℕ} {G : SimpleGraph (Fin n)} {X Y : Finset (Fin n)}
    (hn : 1000000 * C ≤ n) (hc : 0 < C) (ht : t = n / 100) (hp : p ≤ C * n)
    (hxy : Disjoint X Y) (hu : X ∪ Y = univ) (hd : n ^ 2 ≤ 4 * #X * #Y + 24 * p)
    (hm : cost G X Y + cost G Y X ≤ 24 * p) :
    ∃ A B E : Finset (Fin n), Disjoint A B ∧ Disjoint E (A ∪ B) ∧ E ∪ (A ∪ B) = univ ∧
      #E ≤ 5000 * C ∧ 30 * t ≤ #A ∧ #A ≤ #B ∧
      (∀ x ∈ A, defect G A B x ≤ t) ∧ (∀ y ∈ B, defect G B A y ≤ t) := by
  let A := X.filter fun x => defect G X Y x ≤ t
  let B := Y.filter fun x => defect G Y X x ≤ t
  let E := univ \ (A ∪ B)
  have ha : A ⊆ X := filter_subset _ _
  have hb : B ⊆ Y := filter_subset _ _
  have hab := hxy.mono ha hb
  have he : Disjoint E (A ∪ B) := disjoint_sdiff_self_left
  have hu' : E ∪ (A ∪ B) = univ := sdiff_union_of_subset (subset_univ _)
  have hcard := card_union_of_disjoint hxy
  rw [hu, card_univ, Fintype.card_fin] at hcard
  have hcard' := card_union_of_disjoint he
  rw [hu', card_univ, Fintype.card_fin, card_union_of_disjoint hab] at hcard'
  have ht' : 0 < t := by omega
  have hlarge := balanced hcard ht' (by omega) (small_budget hn hc ht hp) hd
  have hlarge' := balanced (a := #Y) (b := #X) (by omega : n = #Y + #X) ht' (by omega)
    (small_budget hn hc ht hp) (by nlinarith only [hd])
  have hsmall : #E ≤ 5000 * C := by
    have hsum : #E = (#X - #A) + (#Y - #B) := by
      have := card_le_card ha
      have := card_le_card hb
      omega
    apply le_of_mul_le_mul_right _ ht'
    rw [hsum, add_mul]
    refine (Nat.add_le_add (discard_bound G X Y t) (discard_bound G Y X t)).trans (hm.trans ?_)
    have hn' : n ≤ 200 * t := by omega
    nlinarith only [hp, Nat.mul_le_mul_left C hn', Nat.zero_le (C * t)]
  have ha' : ∀ x ∈ A, defect G A B x ≤ t := fun x hx =>
    (defect_mono G ha hb x).trans (mem_filter.mp hx).2
  have hb' : ∀ x ∈ B, defect G B A x ≤ t := fun x hx =>
    (defect_mono G hb ha x).trans (mem_filter.mp hx).2
  have hax := card_le_card ha
  have hby := card_le_card hb
  rcases le_total #A #B with h | h
  · exact ⟨A, B, E, hab, he, hu', hsmall, by omega, h, ha', hb'⟩
  · rw [union_comm A B] at he hu'
    exact ⟨B, A, E, hab.symm, he, hu', hsmall, by omega, h, hb', ha'⟩

-- Keep enough capacity for another triangle at a vertex used as its third corner.
private def Room (G : SimpleGraph V) (A B : Finset V) (p t : ℕ) : Prop :=
  30 * t ≤ #A ∧ (∀ x ∈ A, defect G A B x ≤ 6 * t) ∧
    cost G A B + 2 * p ≤ #A * (2 * t) + 2 * t ^ 2

omit [DecidableEq V] in
private lemma initial_room (hp : p ≤ t ^ 2) (ha : 30 * t ≤ #A)
    (hd : ∀ x ∈ A, defect G A B x ≤ 2 * t) : Room G A B p t := by
  have h : cost G A B ≤ #A * (2 * t) := by simpa [cost] using sum_le_sum hd
  exact ⟨ha, fun x hx => by have := hd x hx; omega, by omega⟩

omit [DecidableEq V] in
private lemma common_corner (ht : 0 < t) (ha : Room G A B p t) (hb : Room G B A p t)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    ∃ z ∈ B, G.Adj x z ∧ G.Adj y z ∧ defect G B A z + 2 ≤ 6 * t := by
  classical
  let X := B.filter (G.Adj x)
  let Y := B.filter (G.Adj y)
  have hsize : #B ≤ #(X ∩ Y) + 12 * t := by
    have h₁ := ha.2.1 x hx
    have h₂ := ha.2.1 y hy
    unfold defect at h₁ h₂
    have h₃ := card_union_add_card_inter X Y
    have h₄ : #(X ∪ Y) ≤ #B := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    change #(X ∪ Y) + #(X ∩ Y) = deg G B x + deg G B y at h₃
    omega
  by_contra! h
  have he : #(X ∩ Y) * (5 * t) ≤ cost G B A := by
    calc
      _ = ∑ _ ∈ X ∩ Y, 5 * t := by simp
      _ ≤ ∑ z ∈ X ∩ Y, defect G B A z := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨hz₁, hz₂⟩ := mem_inter.mp hz
        obtain ⟨hzB, hxz⟩ := mem_filter.mp hz₁
        have := h z hzB hxz (mem_filter.mp hz₂).2
        omega
      _ ≤ _ := sum_le_sum_of_subset (inter_subset_left.trans (filter_subset _ _))
  nlinarith only [he, hb.2.2, Nat.mul_le_mul_right t hsize, Nat.mul_le_mul_right t hb.1,
    Nat.mul_pos ht ht, Nat.zero_le p]

private lemma trim_inside (hs : G.IsNClique 3 S) (hab : Disjoint A B)
    (ha : #(A ∩ S) = 2) (hb : #(B ∩ S) = 1) (h : Room G A B p t) :
    Room (trim G S) A B (p - 1) t := by
  have hle (v) (hv : v ∈ A) : defect (trim G S) A B v ≤ defect G A B v := by
    have hv' := disjoint_left.mp hab hv
    have h₁ := deg_trim hs A v
    have h₂ := deg_trim hs B v
    have h₃ := deg_le G B v
    unfold defect
    by_cases hvS : v ∈ S <;> simp [hvS, hv, hv', ha, hb] at h₁ h₂ <;> omega
  refine ⟨h.1, fun v hv => (hle v hv).trans (h.2.1 v hv), ?_⟩
  exact (Nat.add_le_add (sum_le_sum hle) (Nat.mul_le_mul_left 2 (Nat.sub_le p 1))).trans h.2.2

private lemma trim_outside (hs : G.IsNClique 3 S) (hab : Disjoint A B)
    (ha : #(A ∩ S) = 2) (hb : #(B ∩ S) = 1) (h : Room G B A p t) (hp : 0 < p)
    (hz : ∀ z ∈ B ∩ S, defect G B A z + 2 ≤ 6 * t) :
    Room (trim G S) B A (p - 1) t := by
  have hle (v) (hv : v ∈ B) :
      defect (trim G S) B A v ≤ defect G B A v + (if v ∈ S then 2 else 0) := by
    have hv' := disjoint_left.mp hab.symm hv
    have h₁ := deg_trim hs A v
    have h₂ := deg_trim hs B v
    have h₃ := deg_le G A v
    unfold defect
    by_cases hvS : v ∈ S <;> simp [hvS, hv, hv', ha, hb] at * <;> omega
  refine ⟨h.1, ?_, ?_⟩
  · intro v hv
    refine (hle v hv).trans ?_
    split
    · exact hz v (mem_inter.mpr ⟨hv, by assumption⟩)
    · exact h.2.1 v hv
  · have he : B.filter (· ∈ S) = B ∩ S := by ext; simp
    have hh := sum_le_sum hle
    rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, he, hb] at hh
    have hd := h.2.2
    unfold cost at hd ⊢
    omega

private lemma core_step (hG : Cap G p) (ht : 0 < t) (hab : Disjoint A B)
    (ha : Room G A B p t) (hb : Room G B A p t) {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : G.Adj x y) :
    0 < p ∧ ∃ H, Cap H (p - 1) ∧ Room H A B (p - 1) t ∧ Room H B A (p - 1) t ∧
      mass G A A + mass G B B = mass H A A + mass H B B + 2 := by
  obtain ⟨z, hz, hxz, hyz, hd⟩ := common_corner ht ha hb hx hy
  let S := ({x, y, z} : Finset V)
  have hs : G.IsNClique 3 S := is3Clique_iff.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have haa : A ∩ S = {x, y} := by
    have hn := disjoint_left.mp hab.symm hz
    ext v
    simp [S]
    grind
  have hbb : B ∩ S = {z} := by
    have hn := disjoint_left.mp hab hx
    have hm := disjoint_left.mp hab hy
    ext v
    simp [S]
    grind
  have h₁ : #(A ∩ S) = 2 := by simp [haa, hxy.ne]
  have h₂ : #(B ∩ S) = 1 := by simp [hbb]
  obtain ⟨hp, hcap⟩ := trim_cap hG hs
  refine ⟨hp, trim G S, hcap, trim_inside hs hab h₁ h₂ ha,
    trim_outside hs hab h₁ h₂ hb hp (by simpa [hbb] using hd), ?_⟩
  have hm := mass_trim hs A
  have hn := mass_trim hs B
  rw [h₁] at hm
  rw [h₂] at hn
  omega

private lemma core_bound (hG : Cap G p) (ht : 0 < t) (hab : Disjoint A B)
    (ha : Room G A B p t) (hb : Room G B A p t) : mass G A A + mass G B B ≤ 2 * p := by
  induction p using Nat.strong_induction_on generalizing G with
  | ind p ih =>
    by_cases h : ∃ x ∈ A, ∃ y ∈ A, G.Adj x y
    · obtain ⟨x, hx, y, hy, hxy⟩ := h
      obtain ⟨hp, H, hH, ha', hb', he⟩ := core_step hG ht hab ha hb hx hy hxy
      have := ih _ (by omega : p - 1 < p) hH ha' hb'
      omega
    by_cases h' : ∃ x ∈ B, ∃ y ∈ B, G.Adj x y
    · obtain ⟨x, hx, y, hy, hxy⟩ := h'
      obtain ⟨hp, H, hH, hb', ha', he⟩ := core_step hG ht hab.symm hb ha hx hy hxy
      have := ih _ (by omega : p - 1 < p) hH ha' hb'
      omega
    have hz (X : Finset V) (he : ¬∃ x ∈ X, ∃ y ∈ X, G.Adj x y) : mass G X X = 0 := by
      classical
      refine sum_eq_zero fun x hx => ?_
      unfold deg
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun y hy hxy => he ⟨x, hx, y, hy, hxy⟩
    rw [hz A h, hz B h']
    exact Nat.zero_le _

private lemma pack_core (hG : Cap G p) (ht : 0 < t) (hp : p ≤ t ^ 2) (hab : Disjoint A B)
    (ha : 30 * t ≤ #A) (hb : 30 * t ≤ #B)
    (ha' : ∀ x ∈ A, defect G A B x ≤ 2 * t) (hb' : ∀ y ∈ B, defect G B A y ≤ 2 * t) :
    mass G A A + mass G B B ≤ 2 * p := by
  exact core_bound hG ht hab (initial_room hp ha ha') (initial_room hp hb hb')

-- Hall's condition follows by looking at one vertex on either side of an empty rectangle.
omit [DecidableEq V] in
private lemma cross_matching (ha : 30 * t ≤ #A) (hb : #A ≤ #B)
    (ha' : ∀ x ∈ A, defect G A B x ≤ 2 * t) (hb' : ∀ y ∈ B, defect G B A y ≤ 2 * t) :
    ∃ f : V → V, Set.InjOn f A ∧ ∀ x ∈ A, f x ∈ B ∧ G.Adj x (f x) := by
  classical
  let N : A → Finset V := fun x => B.filter (G.Adj x.val)
  have hall : ∀ I : Finset A, #I ≤ #(I.biUnion N) := by
    intro I
    by_cases hi : I.Nonempty
    · obtain ⟨x, hx⟩ := hi
      have hxN : N x ⊆ I.biUnion N := fun y hy => mem_biUnion.mpr ⟨x, hx, hy⟩
      have hx' : deg G B x ≤ #(I.biUnion N) := card_le_card hxN
      have hd := ha' x x.property
      unfold defect at hd
      by_cases hfull : B ⊆ I.biUnion N
      · have hI : #I ≤ #A := by simpa using card_le_card (subset_univ I)
        exact hI.trans (hb.trans (card_le_card hfull))
      obtain ⟨y, hy, hny⟩ := not_subset.mp hfull
      have hy' := hb' y hy
      unfold defect at hy'
      have he : #I ≤ #{z ∈ A | ¬ G.Adj y z} := by
        apply card_le_card_of_injOn (fun z : A => z.val) _ Subtype.val_injective.injOn
        intro z hz
        exact mem_filter.mpr ⟨z.property, fun h =>
          hny (mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨hy, h.symm⟩⟩)⟩
      have hc := card_filter_add_card_filter_not (s := A) (G.Adj y)
      change deg G A y + _ = #A at hc
      omega
    · simp [not_nonempty_iff_eq_empty.mp hi]
  obtain ⟨g, hg, hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  let f (x : V) := if h : x ∈ A then g ⟨x, h⟩ else x
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy he
    change x ∈ A at hx
    change y ∈ A at hy
    simp only [f, hx, hy, dite_true] at he
    exact congrArg Subtype.val (hg he)
  · intro x hx
    simpa [f, hx, N] using hN ⟨x, hx⟩

private lemma star_pairs (hab : Disjoint A B) (ha : 30 * t ≤ #A) (hb : #A ≤ #B)
    (ha' : ∀ x ∈ A, defect G A B x ≤ 2 * t) (hb' : ∀ y ∈ B, defect G B A y ≤ 2 * t)
    (v : V) : ∃ (I : Finset V) (f : V → V), I ⊆ A ∧ Set.InjOn f I ∧
      (∀ x ∈ I, f x ∈ B ∧ G.Adj v x ∧ G.Adj v (f x) ∧ G.Adj x (f x)) ∧
      deg G (A ∪ B) v ≤ #I + #B := by
  classical
  obtain ⟨f, hf, hg⟩ := cross_matching ha hb ha' hb'
  let X := A.filter (G.Adj v)
  let I := X.filter fun x => G.Adj v (f x)
  let D := X.filter fun x => ¬ G.Adj v (f x)
  have hi : I ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  have hd : D ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  refine ⟨I, f, hi, hf.mono hi, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx', hfx⟩ := mem_filter.mp hx
    exact ⟨(hg x (hi hx)).1, (mem_filter.mp hx').2, hfx, (hg x (hi hx)).2⟩
  · have he : #D ≤ #{y ∈ B | ¬ G.Adj v y} := by
      apply card_le_card_of_injOn f _ (hf.mono hd)
      intro x hx
      exact mem_filter.mpr ⟨(hg x (hd hx)).1, (mem_filter.mp hx).2⟩
    have hx : #I + #D = deg G A v :=
      card_filter_add_card_filter_not (s := X) (fun x => G.Adj v (f x))
    have hy : deg G B v + #{y ∈ B | ¬ G.Adj v y} = #B :=
      card_filter_add_card_filter_not (s := B) (G.Adj v)
    rw [deg_union G hab]
    omega

omit [DecidableEq V] in
private lemma deg_eq {x : V} (h : H.Adj x = G.Adj x) (A : Finset V) :
    deg H A x = deg G A x := by
  unfold deg
  congr 1
  ext y
  simp [h]

private lemma star_defect {x : V} (hs : H.IsNClique 3 S) (h : A ∩ S = {x})
    (h' : #(B ∩ S) = 1) (hx : H.Adj x = G.Adj x)
    (hd : ∀ y ∈ A, defect H A B y ≤ defect G A B y + 1) :
    ∀ y ∈ A, defect (trim H S) A B y ≤ defect G A B y + 1 := by
  intro y hy
  have h₁ := deg_trim hs A y
  have h₂ := deg_trim hs B y
  by_cases hys : y ∈ S
  · have hey : y = x := mem_singleton.mp (h ▸ mem_inter.mpr ⟨hy, hys⟩ : y ∈ ({x} : Finset V))
    subst y
    simp [hys, hy, h, h', deg_eq hx] at h₁ h₂
    unfold defect
    split at h₂ <;> omega
  · simp only [hys, false_and, ↓reduceIte, add_zero] at h₁ h₂
    unfold defect
    rw [h₁, h₂]
    exact hd y hy

-- Remove a fan of triangles with centre v. Vertices outside the fan retain every edge.
private lemma trim_star {I : Finset V} {f : V → V} {v : V} (hG : Cap G p) (hab : Disjoint A B)
    (hv : v ∉ A ∪ B) (hi : I ⊆ A) (hf : Set.InjOn f I)
    (hg : ∀ x ∈ I, f x ∈ B ∧ G.Adj v x ∧ G.Adj v (f x) ∧ G.Adj x (f x)) :
    ∃ (H : SimpleGraph V) (q : ℕ), Cap H q ∧ q + #I = p ∧
      mass H A A = mass G A A ∧ mass H B B = mass G B B ∧
      (∀ x ∈ A, defect H A B x ≤ defect G A B x + 1) ∧
      (∀ y ∈ B, defect H B A y ≤ defect G B A y + 1) ∧
      ∀ u, u ≠ v → u ∉ I → u ∉ I.image f → H.Adj u = G.Adj u := by
  induction I using Finset.induction_on with
  | empty => exact ⟨G, p, hG, by simp, rfl, rfl, by simp, by simp, by simp⟩
  | @insert x I hx ih =>
    have hsub := subset_insert x I
    obtain ⟨H, q, hH, hq, hA, hB, ha, hb, hout⟩ :=
      ih (hsub.trans hi) (hf.mono hsub) (fun a h => hg a (hsub h))
    have hxA := hi (mem_insert_self x I)
    obtain ⟨hfB, hvx, hvf, hxf⟩ := hg x (mem_insert_self x I)
    have hvA : v ∉ A := fun h => hv (mem_union_left _ h)
    have hvB : v ∉ B := fun h => hv (mem_union_right _ h)
    have hxB := disjoint_left.mp hab hxA
    have hfA := disjoint_left.mp hab.symm hfB
    have ex : H.Adj x = G.Adj x := by
      apply hout x hvx.ne.symm hx
      intro h
      obtain ⟨y, hy, he⟩ := mem_image.mp h
      exact hxB (he ▸ (hg y (hsub hy)).1)
    have ef : H.Adj (f x) = G.Adj (f x) := by
      apply hout _ hvf.ne.symm (fun h => hfA (hi (hsub h)))
      intro h
      obtain ⟨y, hy, he⟩ := mem_image.mp h
      exact hx ((hf (hsub hy) (mem_insert_self x I) he) ▸ hy)
    let S := ({v, x, f x} : Finset V)
    have hs : H.IsNClique 3 S := is3Clique_iff.mpr ⟨v, x, f x,
      Adj.symm (by rw [ex]; exact hvx.symm), Adj.symm (by rw [ef]; exact hvf.symm),
      by rw [ex]; exact hxf, rfl⟩
    have heA : A ∩ S = {x} := by ext y; simp [S]; grind
    have heB : B ∩ S = {f x} := by ext y; simp [S]; grind
    obtain ⟨hq', hcap⟩ := trim_cap hH hs
    refine ⟨trim H S, q - 1, hcap, by rw [card_insert_of_notMem hx]; omega, ?_, ?_,
      star_defect hs heA (by simp [heB]) ex ha, star_defect hs heB (by simp [heA]) ef hb, ?_⟩
    · have := mass_trim hs A
      rw [heA, card_singleton] at this
      omega
    · have := mass_trim hs B
      rw [heB, card_singleton] at this
      omega
    · intro u huv hu huf
      rw [image_insert] at huf
      have hu' : u ∉ S := by simp [S] at *; tauto
      have he := hout u huv (fun h => hu (hsub h)) (fun h => huf (mem_insert_of_mem h))
      funext w
      simp [trim, hu', he]

private lemma pack_exceptional (hG : Cap G p) (ht : 0 < t) (hp : p ≤ t ^ 2)
    (hab : Disjoint A B) (he : Disjoint E (A ∪ B)) (ha : 30 * t ≤ #A) (hb : #A ≤ #B)
    (ha' : ∀ x ∈ A, defect G A B x + #E ≤ 2 * t)
    (hb' : ∀ y ∈ B, defect G B A y + #E ≤ 2 * t) :
    mass G A A + mass G B B + 2 * mass G E (A ∪ B) ≤ 2 * p + 2 * #E * #B := by
  induction E using Finset.induction_on generalizing G p with
  | empty =>
    have h := pack_core hG ht hp hab ha (ha.trans hb) (by simpa using ha') (by simpa using hb')
    simpa [mass] using h
  | @insert v E hv ih =>
    obtain ⟨hv', he'⟩ := disjoint_insert_left.mp he
    obtain ⟨I, f, hi, hf, hg, hsize⟩ := star_pairs (G := G) hab ha hb
      (fun x hx => by have := ha' x hx; omega) (fun y hy => by have := hb' y hy; omega) v
    obtain ⟨H, q, hH, hq, hA, hB, hdA, hdB, hout⟩ := trim_star hG hab hv' hi hf hg
    rw [card_insert_of_notMem hv] at ha' hb' ⊢
    have h := ih hH (by omega) he'
      (fun x hx => by have := ha' x hx; have := hdA x hx; omega)
      (fun y hy => by have := hb' y hy; have := hdB y hy; omega)
    have hE : mass H E (A ∪ B) = mass G E (A ∪ B) := by
      refine sum_congr rfl fun u hu => deg_eq (hout u ?_ ?_ ?_) _
      · exact fun h => hv (h ▸ hu)
      · exact fun hu' => disjoint_left.mp he' hu (mem_union_left _ (hi hu'))
      · intro hu'
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hu'
        exact disjoint_left.mp he' hu (mem_union_right _ (hg x hx).1)
    rw [hA, hB, hE] at h
    rw [show mass G (insert v E) (A ∪ B) = deg G (A ∪ B) v + mass G E (A ∪ B) from
      sum_insert hv]
    nlinarith only [h, hq, hsize]

private lemma count_edges {n : ℕ} {G : SimpleGraph (Fin n)} {A B E : Finset (Fin n)}
    (hab : Disjoint A B) (he : Disjoint E (A ∪ B)) (hu : E ∪ (A ∪ B) = univ)
    (h : mass G A A + mass G B B + 2 * mass G E (A ∪ B) ≤ 2 * p + 2 * #E * #B) :
    2 * mass G univ univ ≤ n ^ 2 + 4 * p + 2 * #E ^ 2 := by
  have hcard := card_union_of_disjoint he
  rw [hu, card_univ, Fintype.card_fin, card_union_of_disjoint hab] at hcard
  have hprod := product_bound (#E + #A) #B
  rw [add_assoc, ← hcard] at hprod
  have hw := mass_union G he
  rw [hu, mass_union G hab] at hw
  have hc := mass_le G A B
  have hE := mass_le G E E
  rw [mul_add, add_mul, mul_assoc, mul_assoc] at hprod
  rw [mul_assoc] at h
  rw [sq #E]
  omega

private lemma bound {n C : ℕ} {G : SimpleGraph (Fin n)} (hG : Cap G p)
    (hd : n ^ 2 ≤ 2 * mass G univ univ) (hc : 0 < C) (hp : p ≤ C * n)
    (hn : 1000000 * C ≤ n) :
    2 * mass G univ univ ≤ n ^ 2 + 4 * p + 2 * (5000 * C) ^ 2 := by
  let t := n / 100
  have ht : 10000 * C ≤ t := by unfold t; omega
  have hp' : p ≤ t ^ 2 := small_budget hn hc rfl hp
  obtain ⟨X, Y, hxy, hu, hsize, hm⟩ := stable_cut (by omega) hG hd
  obtain ⟨A, B, E, hab, he, hu', he', ha, hb, ha', hb'⟩ :=
    prune hn hc rfl hp hxy hu hsize hm
  have h := pack_exceptional hG (by omega : 0 < t) hp' hab he ha hb
    (fun x hx => by have := ha' x hx; omega) (fun y hy => by have := hb' y hy; omega)
  exact (count_edges hab he hu' h).trans (by gcongr)

/--
Resolved true: Győri proved the statement with `f(c) ≪ c²`, and `f(c) = 0` for `c < 2` (odd `n`) or
`c < 3/2` (even `n`); erdosproblems.com/1009 lists the problem as proved, with a formal proof in
plby/lean-proofs (`Erdos1009.lean`). Source: T. F. Bloom, Erdős Problems, Problem #1009,
https://www.erdosproblems.com/1009 (status PROVED); resolution: E. Győri, On the number of
edge-disjoint triangles in graphs of given size, in Combinatorics (Eger, 1987), Colloq. Math. Soc.
János Bolyai (1988), 267-276, affirmative answer with f(c) ≪ c² (erdosproblems.com/1009).
-/
public theorem edgeDisjointTrianglesAboveTuran_holds : edgeDisjointTrianglesAboveTuran := by
  intro c hc
  obtain ⟨C, hC⟩ := exists_nat_gt c
  have hc' : 0 < C := by exact_mod_cast hc.trans hC
  let f := (5000 * C) ^ 2
  refine ⟨f, ?_⟩
  intro n k G he hk
  have hk' : k ≤ C * n := by
    exact_mod_cast hk.le.trans (mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg n))
  by_cases hf : k ≤ f
  · exact ⟨∅, by simp, by simp, by simpa⟩
  have hn : 1000000 * C ≤ n := by
    by_contra! h
    have := Nat.mul_le_mul_left C h.le
    unfold f at hf
    nlinarith
  by_contra h
  let p := k - f - 1
  have hG : Cap G p := by
    intro T hT hpair
    have : ¬ k ≤ #T + f := fun ht => h ⟨T, hT, hpair, ht⟩
    unfold p
    omega
  have hd : n ^ 2 ≤ 2 * mass G univ univ := by rw [mass_univ]; omega
  have := bound hG hd hc' (by unfold p; omega : p ≤ C * n) hn
  rw [mass_univ] at this
  change 2 * (2 * G.edgeSet.ncard) ≤ n ^ 2 + 4 * p + 2 * f at this
  unfold p at this
  omega

end MathlibExt.GraphTheory.EdgeDisjointTrianglesAboveTuranErdosProblem1009Wanted
