/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LeafPowerRecognition.ReplicaGraph
import MathlibExt.Combinatorics.SimpleGraph.TreeHelly
import MathlibExt.Combinatorics.SimpleGraph.TreeMetric

/-! # Recovering the order from a leaf root by projecting anchor medians -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition.Reduction

open SimpleGraph MathlibExt.Biology.Phylogenetics.Buneman

variable {V : Type} {T : SimpleGraph V}

private def Via (T : SimpleGraph V) (x z y : V) := T.dist x y = T.dist x z + T.dist z y

private theorem Via.rev {x y z : V} (h : Via T x z y) : Via T y z x := by
  unfold Via at *
  rw [dist_comm, h, dist_comm (u := y), dist_comm (u := z) (v := x), add_comm]

private theorem path_dist (ht : T.IsTree) {x y : V} {p : T.Walk x y} (hp : p.IsPath) :
    T.dist x y = p.length := by
  obtain ⟨q, hq, he⟩ := ht.connected.exists_path_of_dist x y
  have eq : (⟨p, hp⟩ : T.Path x y) = ⟨q, hq⟩ := (ht.isAcyclic.subsingleton_path x y).elim _ _
  exact he.symm.trans (congrArg Walk.length (congrArg Subtype.val eq.symm))

private theorem via_support (ht : T.IsTree) {x y z : V} {p : T.Walk x y} (hp : p.IsPath)
    (hz : z ∈ p.support) : Via T x z y := by
  classical
  unfold Via
  rw [path_dist ht hp, path_dist ht (hp.takeUntil hz), path_dist ht (hp.dropUntil hz),
    ← Walk.length_append, Walk.take_spec]

private theorem median (ht : T.IsTree) (a b c : V) :
    ∃ m, Via T a m b ∧ Via T a m c ∧ Via T b m c := by
  classical
  obtain ⟨p, hp, -⟩ := ht.connected.exists_path_of_dist a b
  obtain ⟨q, hq, -⟩ := ht.connected.exists_path_of_dist a c
  obtain ⟨r, hr, -⟩ := ht.connected.exists_path_of_dist b c
  let A := {v | v ∈ p.support}
  let B := {v | v ∈ q.support}
  let C := {v | v ∈ r.support}
  let F : Finset (Set V) := {A, B, C}
  have mem (S : Set V) : S ∈ F ↔ S = A ∨ S = B ∨ S = C := by simp [F]
  have hc (S) (hS : S ∈ F) : (T.induce S).Connected := by
    rcases (mem S).mp hS with rfl | rfl | rfl
    · exact p.connected_induce_support
    · exact q.connected_induce_support
    · exact r.connected_induce_support
  have hi (S) (hS : S ∈ F) (R) (hR : R ∈ F) : (S ∩ R).Nonempty := by
    have ha : a ∈ A := p.start_mem_support
    have hb : b ∈ A := p.end_mem_support
    have ha' : a ∈ B := q.start_mem_support
    have hc' : c ∈ B := q.end_mem_support
    have hb' : b ∈ C := r.start_mem_support
    have hc'' : c ∈ C := r.end_mem_support
    rcases (mem S).mp hS with rfl | rfl | rfl <;> rcases (mem R).mp hR with rfl | rfl | rfl <;>
      first | exact ⟨a, by assumption, by assumption⟩ | exact ⟨b, by assumption, by assumption⟩
            | exact ⟨c, by assumption, by assumption⟩
  obtain ⟨z, hz⟩ := ht.exists_forall_mem_of_pairwise_inter_nonempty F hc hi
  exact ⟨z, via_support ht hp (hz A (by simp [F])), via_support ht hq (hz B (by simp [F])),
    via_support ht hr (hz C (by simp [F]))⟩

/-- `IsTreeMetric.fourPointCondition` with unit edge lengths on a finite tree. -/
private theorem four [Finite V] (ht : T.IsTree) (x y z t : V) :
    T.dist x y + T.dist z t ≤ T.dist x z + T.dist y t ∨
    T.dist x y + T.dist z t ≤ T.dist x t + T.dist y z := by
  let _ := Fintype.ofFinite V
  have h : IsTreeMetric (fun u v : V => (T.dist u v : ℝ)) := by
    refine ⟨V, inferInstance, T, ht, fun _ => 1, id, fun _ _ => zero_lt_one, ?_⟩
    intro a b p hp
    change (T.dist (id a) (id b) : ℝ) = _
    rw [path_dist ht hp]
    simp
  exact_mod_cast le_max_iff.mp (h.fourPointCondition x y z t)

private def MedianOf (T : SimpleGraph V) (a : ℕ → V) (m : V) :=
  Via T (a 0) m (a 1) ∧ Via T (a 0) m (a 2) ∧ Via T (a 1) m (a 2)

private def Safe (T : SimpleGraph V) (a : ℕ → V) (z : V) (i : ℕ) :=
  i < 3 ∧ ∃ j < 3, j ≠ i ∧ T.dist z (a j) ≤ T.dist z (a i)

private def Favors (T : SimpleGraph V) (a : ℕ → V) (i : ℕ) (w : V) :=
  ∀ j < 3, j ≠ i → T.dist w (a i) < T.dist w (a j)

private theorem safe_pair {a : ℕ → V} {m : V} (hm : MedianOf T a m) (z : V) :
    ∃ i j, Safe T a z i ∧ Safe T a z j ∧ Via T (a i) m (a j) := by
  by_cases h : T.dist z (a 0) ≤ T.dist z (a 1)
  · by_cases h' : T.dist z (a 0) ≤ T.dist z (a 2)
    · exact ⟨1, 2, ⟨by decide, 0, by decide, by decide, h⟩,
        ⟨by decide, 0, by decide, by decide, h'⟩, hm.2.2⟩
    · exact ⟨0, 1, ⟨by decide, 2, by decide, by decide, by omega⟩,
        ⟨by decide, 2, by decide, by decide, by omega⟩, hm.1⟩
  · by_cases h' : T.dist z (a 1) ≤ T.dist z (a 2)
    · exact ⟨0, 2, ⟨by decide, 1, by decide, by decide, by omega⟩,
        ⟨by decide, 1, by decide, by decide, h'⟩, hm.2.1⟩
    · exact ⟨0, 1, ⟨by decide, 2, by decide, by decide, by omega⟩,
        ⟨by decide, 2, by decide, by decide, by omega⟩, hm.1⟩

variable [Finite V]

private theorem select_end (ht : T.IsTree) {a : ℕ → V} {m z t : V} (hm : MedianOf T a m)
    (h : Via T m z t) : ∃ i, Safe T a z i ∧ Via T (a i) z t := by
  obtain ⟨i, j, hi, hj, he⟩ := safe_pair hm z
  unfold Via at *
  have hu := ht.connected.dist_triangle (u := a i) (v := m) (w := z)
  have hv := ht.connected.dist_triangle (u := a j) (v := m) (w := z)
  have hu' := ht.connected.dist_triangle (u := a i) (v := z) (w := t)
  have hv' := ht.connected.dist_triangle (u := a j) (v := z) (w := t)
  have hc : T.dist m (a j) = T.dist (a j) m := dist_comm
  rcases four ht (a i) (a j) m t with hq | hq
  · exact ⟨j, hj, by omega⟩
  · exact ⟨i, hi, by omega⟩

private theorem transfer (ht : T.IsTree) {a : ℕ → V} {z w t : V} {i : ℕ} (hi : Safe T a z i)
    (hw : Favors T a i w) (h : Via T (a i) z t) : Via T w z t := by
  obtain ⟨-, j, hj, hne, hsafe⟩ := hi
  have hpin := hw j hj hne
  have hj' := ht.connected.dist_triangle (u := w) (v := z) (w := a j)
  have htri := ht.connected.dist_triangle (u := w) (v := z) (w := t)
  unfold Via at *
  have h₁ : T.dist (a i) z = T.dist z (a i) := dist_comm
  have h₂ : T.dist (a i) w = T.dist w (a i) := dist_comm
  have h₃ : T.dist t z = T.dist z t := dist_comm
  have h₄ : T.dist t w = T.dist w t := dist_comm
  rcases four ht (a i) t w z with hq | hq <;> omega

private theorem select_pair (ht : T.IsTree) {a b : ℕ → V} {m n z : V}
    (hm : MedianOf T a m) (hn : MedianOf T b n) (h : Via T m z n) :
    ∃ i < 3, ∃ j < 3, ∀ u v, Favors T a i u → Favors T b j v → Via T u z v := by
  obtain ⟨i, hi, hu⟩ := select_end ht hm h
  obtain ⟨j, hj, hv⟩ := select_end ht hn hu.rev
  refine ⟨i, hi.1, j, hj.1, fun u v h₁ h₂ => ?_⟩
  exact transfer ht hi h₁ (transfer ht hj h₂ hv).rev

private def Displays (T : SimpleGraph V) (m : ℕ → V) (q : Quartet) :=
  ∀ z, Via T (m q.1) z (m q.2.1) → Via T (m q.2.2.1) z (m q.2.2.2) → False

private theorem order_of_display (ht : T.IsTree) {s : ℕ} {cs : List Triple} (m : ℕ → V)
    (hb : ∀ t ∈ cs, t.1 < s ∧ t.2.1 < s ∧ t.2.2 < s ∧ t.2.1 ≠ t.2.2)
    (hd : ∀ q ∈ quartets s cs, Displays T m q) : Ordered s cs := by
  -- The median of a species and the two end markers is its projection onto the spine.
  choose z hz using fun i => median ht (m 0) (m 1) (m i)
  let t (i : ℕ) := T.dist (m 0) (z i)
  have proj (i j : ℕ) (h : t i ≤ t j) : Via T (m 0) (z i) (m j) ∧ Via T (m 1) (z j) (m i) := by
    obtain ⟨h₀, h₁, h₂⟩ := hz i
    obtain ⟨h₃, h₄, h₅⟩ := hz j
    have he : T.dist (z i) (m 0) = t i := dist_comm
    have he' : T.dist (z j) (m 1) = T.dist (m 1) (z j) := dist_comm
    have hf : T.dist (z i) (m 1) = T.dist (m 1) (z i) := dist_comm
    have hf' : T.dist (z j) (m 0) = t j := dist_comm
    have hc : T.dist (m j) (m 0) = T.dist (m 0) (m j) := dist_comm
    have hc' : T.dist (m j) (m 1) = T.dist (m 1) (m j) := dist_comm
    have hg : T.dist (m i) (m 0) = T.dist (m 0) (m i) := dist_comm
    have hg' : T.dist (m i) (m 1) = T.dist (m 1) (m i) := dist_comm
    unfold Via at *
    dsimp only [t] at *
    constructor
    · have := ht.connected.dist_triangle (u := m 0) (v := z i) (w := m j)
      rcases four ht (z i) (m j) (m 0) (m 1) with hq | hq <;> omega
    · have := ht.connected.dist_triangle (u := m 1) (v := z j) (w := m i)
      rcases four ht (z j) (m i) (m 0) (m 1) with hq | hq <;> omega
  have segment (i j k : ℕ) (hij : t i < t j) (hik : t i ≤ t k) (hkj : t k ≤ t j) :
      Via T (m i) (z k) (m j) := by
    have h₁ := (proj k j hkj).1
    have h₂ := (proj i k hik).2
    obtain ⟨ha, hb', hc⟩ := hz i
    obtain ⟨hd', he, hf⟩ := hz j
    have hg := (hz k).1
    have hr (x : ℕ) : T.dist (z x) (m 1) = T.dist (m 1) (z x) := dist_comm
    have := hr i
    have := hr j
    have := hr k
    have h₃ : T.dist (m j) (m i) = T.dist (m i) (m j) := dist_comm
    have h₄ : T.dist (m j) (m 1) = T.dist (m 1) (m j) := dist_comm
    have h₅ : T.dist (m i) (z k) = T.dist (z k) (m i) := dist_comm
    have := ht.connected.dist_triangle (u := m i) (v := z k) (w := m j)
    unfold Via at *
    dsimp only [t] at *
    rcases four ht (m 0) (m j) (m 1) (m i) with hq | hq <;> omega
  have orient (i : ℕ) (hi : i < s) : t (left i) < t (right i) := by
    have hq := hd (0, left i, right i, 1)
      (by apply List.mem_append_left; apply List.mem_append_left
          exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    by_contra! hh
    exact hq (z (left i)) (hz _).2.1 (proj _ _ hh).2.rev
  let p := fun i => t (left i)
  have distinct (i j : ℕ) (hi : i < s) (hj : j < s) (hij : i < j) : p i ≠ p j := by
    intro he
    have hq := hd (left i, right i, left j, right j) (by
      apply List.mem_append_left
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
      exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by simp [hij]⟩)
    exact hq (z (left i)) (segment _ _ _ (orient i hi) le_rfl (orient i hi).le)
      (segment _ _ _ (orient j hj) he.ge (he.le.trans (orient j hj).le))
  have inj (i) (hi : i < s) (j) (hj : j < s) (hne : i ≠ j) : p i ≠ p j := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact distinct i j hi hj h
    · exact (distinct j i hj hi h).symm
  refine ⟨p, inj, ?_⟩
  intro u hu
  obtain ⟨hi, ha, hb', hab⟩ := hb u hu
  have he := inj _ ha _ hb' hab
  have hq := hd (left u.2.1, left u.2.2, left u.1, right u.1)
    (List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩))
  by_contra h
  apply hq (z (left u.1)) _ (segment _ _ _ (orient _ hi) le_rfl (orient _ hi).le)
  rcases lt_or_gt_of_ne he with h' | h'
  · exact segment _ _ _ h' (show p u.2.1 ≤ p u.1 by omega) (show p u.1 ≤ p u.2.2 by omega)
  · exact (segment _ _ _ h' (show p u.2.2 ≤ p u.1 by omega) (show p u.1 ≤ p u.2.1 by omega)).rev

omit [Finite V] in
private theorem no_cross {θ : ℕ} (ht : T.IsTree) {x y u v z : V}
    (hxy : Via T x z y) (huv : Via T u z v) (h₁ : T.dist x y ≤ θ) (h₂ : T.dist u v ≤ θ)
    (h₃ : ¬ T.dist x v ≤ θ) (h₄ : ¬ T.dist y u ≤ θ) : False := by
  have := ht.connected.dist_triangle (u := x) (v := z) (w := v)
  have := ht.connected.dist_triangle (u := y) (v := z) (w := u)
  have hy : T.dist y z = T.dist z y := dist_comm
  have hu : T.dist z u = T.dist u z := dist_comm
  unfold Via at *
  omega

private theorem displayed {a : ℕ} {qs : List Quartet} (ha : 0 < a)
    (hv : ∀ q ∈ qs, Valid a q) (ht : T.IsTree)
    (f : Fin (replicaGraph (3 * a) (tests qs)).1 → V) (θ : ℕ)
    (hadj : ∀ i j, i ≠ j → ((Graph (replicaGraph (3 * a) (tests qs))).Adj i j ↔
      T.dist (f i) (f j) ≤ θ)) : ∃ m, ∀ q ∈ qs, Displays T m q := by
  let ts := tests qs
  let A := 3 * a
  have valid : ∀ t ∈ ts, Valid A t := tests_valid hv
  let atIndex (s r : ℕ) : Fin A := ⟨replica s r % A, Nat.mod_lt _ (by unfold A; omega)⟩
  let b (s r : ℕ) := f (anchor ts (atIndex s r))
  have favors (s r : ℕ) (hs : s < a) (hr : r < 3) (x : Occ) (hx : x ∈ occurrences ts)
      (he : tag ts x = replica s r) : Favors T (b s) r (f (vertex A x hx)) := by
    have h (k : ℕ) (hk : k < 3) :
        T.dist (f (vertex A x hx)) (b s k) ≤ θ ↔ k = r := by
      have ne : anchor ts (atIndex s k) ≠ vertex A x hx := by
        apply Fin.ne_of_val_ne
        have hlt := (atIndex s k).isLt
        change (atIndex s k).val ≠ number A x
        unfold number; omega
      have hval : (atIndex s k).val = replica s k :=
        Nat.mod_eq_of_lt (by unfold A replica; omega)
      rw [dist_comm]
      change T.dist (f (anchor ts (atIndex s k))) _ ≤ _ ↔ _
      rw [← hadj _ _ ne, adj_anchor valid _ hx, he, hval]
      unfold replica
      omega
    exact fun j hj hne => lt_of_le_of_lt ((h r hr).mpr rfl)
      (lt_of_not_ge (mt (h j hj).mp hne))
  choose m hm using fun i => median ht (b i 0) (b i 1) (b i 2)
  have hmed (i : ℕ) : MedianOf T (b i) (m i) := hm i
  refine ⟨m, ?_⟩
  rintro ⟨a₁, a₂, a₃, a₄⟩ hq z h₁ h₂
  obtain ⟨r₁, hr₁, r₂, hr₂, hfirst⟩ := select_pair ht (hmed a₁) (hmed a₂) h₁
  obtain ⟨r₃, hr₃, r₄, hr₄, hlast⟩ := select_pair ht (hmed a₃) (hmed a₄) h₂
  have htest : (replica a₁ r₁, replica a₂ r₂, replica a₃ r₃, replica a₄ r₄) ∈ ts := by
    simp only [ts, tests, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨_, hq, _, hr₁, _, hr₂, _, hr₃, _, hr₄, rfl⟩
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp htest
  have ht₀ (j : ℕ) (hj : j < 4) : (i, j) ∈ occurrences ts := mem_occ.mpr ⟨hi, hj⟩
  let u (j : ℕ) (hj : j < 4) := f (vertex A (i, j) (ht₀ j hj))
  have edge (j k : ℕ) (hj : j < 4) (hk : k < 4) (hlt : j < k) :
      T.dist (u j hj) (u k hk) ≤ θ ↔ link ts (i, j) (i, k) = true := by
    have hnum : number A (i, j) < number A (i, k) := by dsimp [number]; omega
    exact (hadj _ _ (Fin.ne_of_val_ne hnum.ne)).symm.trans
      (adj_vertex valid (ht₀ j hj) (ht₀ k hk) hnum)
  have t₀ : tag ts (i, 0) = replica a₁ r₁ := by simp [tag, List.getElem?_eq_getElem hi, he]
  have t₁ : tag ts (i, 1) = replica a₂ r₂ := by simp [tag, List.getElem?_eq_getElem hi, he]
  have t₂ : tag ts (i, 2) = replica a₃ r₃ := by simp [tag, List.getElem?_eq_getElem hi, he]
  have t₃ : tag ts (i, 3) = replica a₄ r₄ := by simp [tag, List.getElem?_eq_getElem hi, he]
  obtain ⟨ha₁, ha₂, ha₃, ha₄, -, h₁₄, h₂₃, -⟩ := hv _ hq
  have hfirst' := hfirst _ _ (favors _ _ ha₁ hr₁ _ (ht₀ 0 (by decide)) t₀)
    (favors _ _ ha₂ hr₂ _ (ht₀ 1 (by decide)) t₁)
  have hlast' := hlast _ _ (favors _ _ ha₃ hr₃ _ (ht₀ 2 (by decide)) t₂)
    (favors _ _ ha₄ hr₄ _ (ht₀ 3 (by decide)) t₃)
  refine no_cross (θ := θ) ht hfirst' hlast' ?_ ?_ ?_ ?_
  · exact (edge 0 1 (by decide) (by decide) (by decide)).mpr (by simp [link, short])
  · exact (edge 2 3 (by decide) (by decide) (by decide)).mpr (by simp [link, short])
  · have hne : replica a₁ r₁ ≠ replica a₄ r₄ := by
      change a₁ ≠ a₄ at h₁₄
      unfold replica; omega
    exact mt (edge 0 3 (by decide) (by decide) (by decide)).mp (by simp [link, short, t₀, t₃, hne])
  · have hne : replica a₂ r₂ ≠ replica a₃ r₃ := by
      change a₂ ≠ a₃ at h₂₃
      unfold replica; omega
    exact mt (edge 1 2 (by decide) (by decide) (by decide)).mp (by simp [link, short, t₁, t₂, hne])

/-- Suppose every constraint has three indices below `s` and distinct endpoints, and every
generated quartet is valid on `2 + 2 * s` species. If the expanded replica graph has a leaf
root, the original constraints have a realizing order. -/
theorem ordered_of_feasible {s : ℕ} {cs : List Triple}
    (hv : ∀ q ∈ quartets s cs, Valid (species s) q)
    (hb : ∀ t ∈ cs, t.1 < s ∧ t.2.1 < s ∧ t.2.2 < s ∧ t.2.1 ≠ t.2.2)
    (hf : LeafPowerRecognitionFeasible (replicaGraph (3 * species s) (tests (quartets s cs)))) :
    Ordered s cs := by
  obtain ⟨n, G, f, θ, hacyc, hpre, -, -, hadj⟩ := hf
  have ha : 0 < species s := by unfold species; omega
  have : Nonempty (Fin n) := ⟨f (anchor _ ⟨0, by omega⟩)⟩
  have ht : G.IsTree := ⟨⟨hpre⟩, hacyc⟩
  obtain ⟨m, hm⟩ := displayed ha hv ht f θ hadj
  exact order_of_display ht m hb hm

end MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition.Reduction
