/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CommonSubtreeDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range

/-!
# SAT reduces to COMMON SUBTREE

The reduction goes through CLIQUE and INDEPENDENT SET. For a graph on `0, …, n - 1` and a bound `k`,
put `r = 2 * n + 5`. The instance asks for a common subtree with at least `2 * r + 1 + k` vertices
of the following trees.

* The base tree is a path `0, …, r` with a leaf at each of `1, …, n` and `r` leaves at `0`. The
  leaf at `i + 1` stands for vertex `i` of the graph.
* Each edge `(u, v)` gives a fork: two copies of the base tree that share vertex `0` and the `r`
  leaves at it, with the leaf for `u` in the first copy and the leaf for `v` in the second moved
  to the shared vertex.

These trees have such a common subtree exactly when the graph has an independent set of size `k`.
The construction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CommonSubtree

/-! ### Caterpillars -/

/-- The path `0, …, s` with a leaf `s + 1 + j` at `a j` for each `j < r`. -/
private def caterpillar (s r : ℕ) (a : ℕ → ℕ) : ℕ × List (ℕ × ℕ) :=
  (s + r + 1, (List.range (s + r)).map fun i => (if i < s then i else a (i - s), i + 1))

section Caterpillar

variable {s r : ℕ} {a : ℕ → ℕ}

private theorem caterpillar_adj (ha : ∀ j, a j ≤ s) {x y : Fin (s + r + 1)} :
    (Graph (caterpillar s r a)).Adj x y ↔
      (x.val ≤ s ∧ y.val ≤ s ∧ (x.val + 1 = y ∨ y.val + 1 = x)) ∨
        ∃ j < r, (x.val = a j ∧ y.val = s + 1 + j) ∨ (y.val = a j ∧ x.val = s + 1 + j) := by
  change x ≠ y ∧ ((x.val, y.val) ∈ (caterpillar s r a).2 ∨
    (y.val, x.val) ∈ (caterpillar s r a).2) ↔ _
  simp only [caterpillar, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨-, ⟨i, hi, h, h'⟩ | ⟨i, hi, h, h'⟩⟩ <;> split at h
    · exact .inl (by omega)
    · exact .inr ⟨i - s, by omega, .inl ⟨h.symm, by omega⟩⟩
    · exact .inl (by omega)
    · exact .inr ⟨i - s, by omega, .inr ⟨h.symm, by omega⟩⟩
  · rintro (⟨hx, hy, h | h⟩ | ⟨j, hj, ⟨h, h'⟩ | ⟨h, h'⟩⟩)
    · exact ⟨by omega, .inl ⟨x, by omega, ite_eq_left (by omega), h⟩⟩
    · exact ⟨by omega, .inr ⟨y, by omega, ite_eq_left (by omega), h⟩⟩
    all_goals have := ha j
    · exact ⟨by omega, .inl ⟨s + j, by omega, by simp [h], by omega⟩⟩
    · exact ⟨by omega, .inr ⟨s + j, by omega, by simp [h], by omega⟩⟩

/-- A vertex with two neighbours lies on the path. -/
private theorem caterpillar_inner (ha : ∀ j, a j ≤ s) {x y z : Fin (s + r + 1)}
    (hy : (Graph (caterpillar s r a)).Adj x y) (hz : (Graph (caterpillar s r a)).Adj x z)
    (hne : y ≠ z) : x.val ≤ s := by
  by_contra! hx
  have only {w : Fin (s + r + 1)} (hw : (Graph (caterpillar s r a)).Adj x w) :
      w.val = a (x - (s + 1)) := by
    obtain h | ⟨j, hj, h | ⟨h, h'⟩⟩ := (caterpillar_adj ha).mp hw
    · omega
    · have := ha j
      omega
    · rw [h, h', Nat.add_sub_cancel_left]
  exact hne (Fin.ext ((only hy).trans (only hz).symm))

/-- A set of vertices that contains the path induces a connected graph. -/
private theorem caterpillar_connected (ha : ∀ j, a j ≤ s) {V : Type*}
    (ι : V ↪ Fin (s + r + 1)) (hι : ∀ x : Fin (s + r + 1), x.val ≤ s → ∃ i, ι i = x) :
    ((Graph (caterpillar s r a)).comap ι).Connected := by
  obtain ⟨c, hc⟩ := hι 0 (Nat.zero_le _)
  have path (k : ℕ) (i : V) (hi : (ι i).val = k) (hk : k ≤ s) :
      ((Graph (caterpillar s r a)).comap ι).Reachable i c := by
    induction k generalizing i with
    | zero => rw [ι.injective ((Fin.ext hi).trans hc.symm)]
    | succ k ih =>
      obtain ⟨j, hj⟩ := hι ⟨k, by omega⟩ (Nat.le_of_succ_le hk)
      replace hj : (ι j).val = k := congrArg Fin.val hj
      refine (SimpleGraph.Adj.reachable ?_).trans (ih j hj (Nat.le_of_succ_le hk))
      exact (caterpillar_adj ha).mpr (.inl (by omega))
  have reach (i : V) : ((Graph (caterpillar s r a)).comap ι).Reachable i c := by
    by_cases hi : (ι i).val ≤ s
    · exact path _ i rfl hi
    · have hle := ha ((ι i).val - (s + 1))
      obtain ⟨j, hj⟩ := hι ⟨a ((ι i).val - (s + 1)), by omega⟩ hle
      replace hj := congrArg Fin.val hj
      refine (SimpleGraph.Adj.reachable ?_).trans (path _ j hj hle)
      exact (caterpillar_adj ha).mpr (.inr ⟨_, by omega, .inr ⟨hj, by omega⟩⟩)
  exact { preconnected := fun i j => (reach i).trans (reach j).symm, nonempty := ⟨c⟩ }

private theorem caterpillar_isTree (ha : ∀ j, a j ≤ s) :
    (Graph (caterpillar s r a)).IsTree := by
  let G : SimpleGraph (Fin (s + r + 1)) := Graph (caterpillar s r a)
  have conn : G.Connected := caterpillar_connected ha (.refl _) fun x _ => ⟨x, rfl⟩
  have edges : G.edgeSet ⊆ Set.range fun i : Fin (s + r) =>
      s(Fin.ofNat (s + r + 1) (if i.val < s then i else a (i - s)), i.succ) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨-, h | h⟩ := he <;> obtain ⟨i, hi, h⟩ := List.mem_map.mp h <;>
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h <;> refine ⟨⟨i, List.mem_range.mp hi⟩, ?_⟩ <;>
        dsimp only <;> rw [h₁, Fin.ofNat_val_eq_self, Sym2.eq_iff]
      · exact .inl ⟨rfl, Fin.ext h₂⟩
      · exact .inr ⟨rfl, Fin.ext h₂⟩
  have := (Nat.card_mono (Set.finite_range _) edges).trans (Finite.card_range_le _)
  rw [Nat.card_fin] at this
  exact SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨conn, le_antisymm ((Nat.succ_le_succ this).trans_eq (Nat.card_fin _).symm)
      conn.card_vert_le_card_edgeSet_add_one⟩

/-- A caterpillar is a well-formed tree of an instance. -/
private theorem caterpillar_wellFormed (ha : ∀ j, a j ≤ s) :
    let t := caterpillar s r a
    t.2.Nodup ∧ (∀ e ∈ t.2, e.1 < t.1 ∧ e.2 < t.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ t.2) ∧
      (Graph t).IsTree := by
  have lt {e : ℕ × ℕ} (he : e ∈ (caterpillar s r a).2) : e.1 < e.2 ∧ e.2 < s + r + 1 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have := List.mem_range.mp hi
    have := ha (i - s)
    grind
  exact ⟨List.nodup_range.map fun i j h => Nat.succ.inj (congrArg Prod.snd h), fun e he =>
    ⟨(lt he).1.trans (lt he).2, (lt he).2, (lt he).1.ne, fun h => (lt he).1.not_gt (lt h).1⟩,
    caterpillar_isTree ha⟩

end Caterpillar

/-- An injective homomorphism from a connected graph to an acyclic graph is an embedding. -/
private theorem embeds {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (hH : H.IsAcyclic) (f : G →g H) (hf : Function.Injective f) : Nonempty (G ↪g H) := by
  refine ⟨⟨⟨f, hf⟩, fun {x y} => ⟨fun h => ?_, f.map_rel⟩⟩⟩
  obtain ⟨p, hp⟩ := hG.exists_isPath x y
  have he := (hH.subsingleton_path _ _).elim ⟨p.map f, hp.map hf⟩ (.singleton h)
  exact SimpleGraph.Walk.adj_of_length_eq_one (p := p)
    (by simpa using congrArg (fun q => q.1.length) he)

/-! ### The trees of a graph -/

/-- The vertex of the path at which leaf number `j` of the base tree lies. -/
private def baseLeaf (n j : ℕ) : ℕ := if j < n then j + 1 else 0

/-- The path `0, …, r` with a leaf at each of `1, …, n` and `r` leaves at `0`. -/
private def base (n r : ℕ) := caterpillar r (n + r) (baseLeaf n)

/-- The vertex of the path at which leaf number `j` of the fork of `(u, v)` lies. -/
private def forkLeaf (n r u v j : ℕ) : ℕ :=
  if j < n then if j = u then r else r + 1 + j
  else if j < 2 * n then if j - n = v then r else r + n - (j + 1)
  else r

/-- The path `0, …, 2 * r`, seen as two arms from its centre `r`, with a leaf at each distance
`1, …, n` from the centre on either arm and `r` leaves at the centre, where the leaf at distance
`u + 1` on the upper arm and the leaf at distance `v + 1` on the lower arm are moved to the
centre. -/
private def fork (n r u v : ℕ) := caterpillar (2 * r) (2 * n + r) (forkLeaf n r u v)

/-- The instance for the graph on `0, …, n - 1` with edge list `es` and the bound `k`. -/
private def target (n k : ℕ) (es : List (ℕ × ℕ)) : CommonSubtreeInstance :=
  (base n (2 * n + 5) :: es.map fun e => fork n (2 * n + 5) e.1 e.2, 2 * (2 * n + 5) + 1 + k)

section Trees

open scoped Finset

variable {n r : ℕ}

private theorem baseLeaf_le (hr : 2 * n + 5 ≤ r) (j : ℕ) : baseLeaf n j ≤ r := by
  grind [baseLeaf]

private theorem forkLeaf_le (hr : 2 * n + 5 ≤ r) (u v j : ℕ) : forkLeaf n r u v j ≤ 2 * r := by
  grind [forkLeaf]

private theorem target_wellFormed (n k : ℕ) (es : List (ℕ × ℕ)) : WellFormed (target n k es) := by
  refine ⟨List.cons_ne_nil _ _, List.forall_mem_cons.mpr
    ⟨caterpillar_wellFormed (baseLeaf_le le_rfl), List.forall_mem_map.mpr fun e _ =>
      caterpillar_wellFormed (forkLeaf_le le_rfl e.1 e.2)⟩, ?_⟩
  unfold target
  omega

/-- An independent set gives a common subtree. -/
private theorem feasible_of_indep {k : ℕ} {es : List (ℕ × ℕ)} {S : Finset (Fin n)}
    (hS : #S = k) (hi : ∀ u ∈ S, ∀ v ∈ S, (u.val, v.val) ∉ es) :
    CommonSubtreeFeasible (target n k es) := by
  let r := 2 * n + 5
  have ha := baseLeaf_le (n := n) (r := r) le_rfl
  -- The common subtree is the base tree without the leaves of the vertices outside `S`.
  let leaf (i : Fin n) : Fin (r + (n + r) + 1) := ⟨r + 1 + i, by omega⟩
  let W := (Sᶜ.image leaf)ᶜ
  have hW : 2 * r + 1 + k ≤ #W := by
    have h₁ : #(Sᶜ.image leaf) + #W = _ := Finset.card_add_card_compl _
    have h₂ := Finset.card_add_card_compl S
    have h₃ := Finset.card_image_le (s := Sᶜ) (f := leaf)
    rw [Fintype.card_fin] at h₁ h₂
    omega
  let ι := (W.orderEmbOfFin rfl).toEmbedding
  have hι (i) (j : Fin n) (h : (ι i).val = r + 1 + j) : j ∈ S := by
    by_contra hj
    exact Finset.mem_compl.mp (W.orderEmbOfFin_mem rfl i)
      (Finset.mem_image.mpr ⟨j, Finset.mem_compl.mpr hj, (Fin.ext h).symm⟩)
  have conn : ((Graph (base n r)).comap ι).Connected := by
    refine caterpillar_connected ha ι fun x hx => ?_
    have : x ∈ W := by
      refine Finset.mem_compl.mpr fun h => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      simp only [leaf] at hx
      omega
    rwa [← Finset.mem_coe, ← W.range_orderEmbOfFin rfl] at this
  refine ⟨#W, hW, _, ⟨conn, (caterpillar_isTree ha).isAcyclic.of_comap ι⟩,
    List.forall_mem_cons.mpr ⟨⟨.comap ι _⟩, List.forall_mem_map.mpr fun ⟨u, v⟩ he => ?_⟩⟩
  have hb := forkLeaf_le (n := n) (r := r) le_rfl u v
  -- A map `F` of vertices and a map `g` of leaf numbers that place the common subtree in the fork.
  have arm {F g : ℕ → ℕ} (inj : Function.Injective F)
      (hF : ∀ x < r + (n + r) + 1, F x < 2 * r + (2 * n + r) + 1)
      (path : ∀ x < r, F x ≤ 2 * r ∧ F (x + 1) ≤ 2 * r ∧
        (F x + 1 = F (x + 1) ∨ F (x + 1) + 1 = F x))
      (leaf : ∀ j < n + r, (∀ h : j < n, ⟨j, h⟩ ∈ S) → g j < 2 * n + r ∧
        F (baseLeaf n j) = forkLeaf n r u v (g j) ∧ F (r + 1 + j) = 2 * r + 1 + g j) :
      Nonempty ((Graph (base n r)).comap ι ↪g Graph (fork n r u v)) := by
    refine embeds conn (caterpillar_isTree hb).isAcyclic
      ⟨fun i => ⟨F (ι i), hF _ (ι i).isLt⟩, fun {x y} h => (caterpillar_adj hb).mpr ?_⟩
      fun x y h => ι.injective (Fin.ext (inj (congrArg Fin.val h)))
    dsimp only
    obtain ⟨hx, hy, h | h⟩ | ⟨j, hj, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ := (caterpillar_adj ha).mp h
    · have := path (ι x) (by omega)
      rw [← h]
      exact .inl this
    · have := path (ι y) (by omega)
      rw [← h]
      exact .inl ⟨this.2.1, this.1, this.2.2.symm⟩
    · obtain ⟨h₁, h₂, h₃⟩ := leaf j hj fun h => hι y ⟨j, h⟩ hy
      rw [hx, hy]
      exact .inr ⟨g j, h₁, .inl ⟨h₂, h₃⟩⟩
    · obtain ⟨h₁, h₂, h₃⟩ := leaf j hj fun h => hι x ⟨j, h⟩ hx
      rw [hx, hy]
      exact .inr ⟨g j, h₁, .inr ⟨h₂, h₃⟩⟩
  -- One endpoint of the edge is outside `S`: use the arm that lacks its leaf.
  by_cases hu : ∃ h : u < n, ⟨u, h⟩ ∈ S
  · obtain ⟨hu, hu'⟩ := hu
    have hv (j : ℕ) (h : ∀ h : j < n, ⟨j, h⟩ ∈ S) (hj : j < n) : j ≠ v := by
      rintro rfl
      exact hi _ hu' _ (h hj) he
    exact arm (F := fun x => if x ≤ r then r - x else r + n + x) (g := fun j => n + j)
      (fun x y h => by grind) (fun x hx => by grind) (fun x hx => by grind)
      fun j hj h => by grind [baseLeaf, forkLeaf]
  · have hu (j : ℕ) (h : ∀ h : j < n, ⟨j, h⟩ ∈ S) (hj : j < n) : j ≠ u := by
      rintro rfl
      exact hu ⟨hj, h hj⟩
    exact arm (F := fun x => if x ≤ r + n then r + x else r + n + x)
      (g := fun j => if j < n then j else n + j) (fun x y h => by grind) (fun x hx => by grind)
      (fun x hx => by grind) fun j hj h => by grind [baseLeaf, forkLeaf]

/-! ### An independent set from a common subtree -/

/-- An injection of `m` points into `N` points misses at most `N - m` points of an interval. -/
private theorem hits {m N : ℕ} {f : Fin m → Fin N} (hf : Function.Injective f) {l h : ℕ}
    (hN : h ≤ N) : m + (h - l) ≤ N + #{x | l ≤ (f x).val ∧ (f x).val < h} := by
  have h₁ : #{x | ¬(l ≤ (f x).val ∧ (f x).val < h)} ≤ #(Finset.range N \ Finset.Ico l h) :=
    Finset.card_le_card_of_injOn (fun x => (f x).val) (fun x hx => by simpa using hx)
      fun _ _ _ _ h => hf (Fin.ext h)
  rw [Finset.card_sdiff_of_subset fun x hx => Finset.mem_range.mpr
    ((Finset.mem_Ico.mp hx).2.trans_le hN), Finset.card_range, Nat.card_Ico] at h₁
  have h₂ := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    fun x => l ≤ (f x).val ∧ (f x).val < h
  rw [Finset.card_fin] at h₂
  omega

section Converse

variable {m u v : ℕ} {H : SimpleGraph (Fin m)}

/-- A large subtree of the base tree contains vertex `0` and at least five of its neighbours. -/
private theorem exists_root [DecidableRel H.Adj] (hr : 2 * n + 5 ≤ r) (hm : 2 * r + 1 ≤ m)
    (hH : H.Connected) (φ : H ↪g Graph (base n r)) : ∃ c, (φ c).val = 0 ∧ 5 ≤ H.degree c := by
  let L : Finset (Fin m) := {x | r + n + 1 ≤ (φ x).val ∧ (φ x).val < r + (n + r) + 1}
  have hL : 5 ≤ #L := by
    have : m + (r + (n + r) + 1 - (r + n + 1)) ≤ r + (n + r) + 1 + #L := hits φ.injective le_rfl
    omega
  have leaf {x : Fin m} (hx : x ∈ L) := (Finset.mem_filter.mp hx).2
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hL)
  obtain ⟨c, hc⟩ := hH.preconnected.exists_adj_of_nontrivial x
  have h₀ : (φ c).val = 0 := by
    have := leaf hx
    obtain h | ⟨j, hj, h⟩ := (caterpillar_adj (baseLeaf_le hr)).mp (φ.map_adj_iff.mpr hc)
    · omega
    · unfold baseLeaf at h
      split_ifs at h <;> omega
  refine ⟨c, h₀, hL.trans (Finset.card_le_card fun y hy => (H.mem_neighborFinset c y).mpr ?_)⟩
  have := leaf hy
  refine φ.map_adj_iff.mp ((caterpillar_adj (baseLeaf_le hr)).mpr
    (.inr ⟨(φ y).val - (r + 1), by omega, .inl ⟨?_, by omega⟩⟩))
  rw [h₀, baseLeaf, ite_eq_right (by omega)]

/-- A large subtree of the base tree contains the first `n + 2` vertices of the path. -/
private theorem exists_path (hr : 2 * n + 5 ≤ r) (hm : 2 * r + 1 ≤ m) (hH : H.Connected)
    (φ : H ↪g Graph (base n r)) {c : Fin m} (hc : (φ c).val = 0) {i : ℕ} (hi : i ≤ n + 1) :
    ∃ x, (φ x).val = i := by
  obtain rfl | h₀ := i.eq_zero_or_pos
  · exact ⟨c, hc⟩
  have far : 0 < #{x | n + 1 ≤ (φ x).val ∧ (φ x).val < r + 1} := by
    have := hits (N := r + (n + r) + 1) (l := n + 1) (h := r + 1) φ.injective (by omega)
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp far
  have := (Finset.mem_filter.mp hz).2
  -- The only edge between the part of the tree from vertex `i` on and the rest starts at `i`.
  obtain ⟨w⟩ := hH.preconnected z c
  obtain ⟨d, -, hd, hd'⟩ := w.exists_boundary_dart
    {x | i ≤ (φ x).val ∧ (φ x).val ≤ r ∨ r + i ≤ (φ x).val ∧ (φ x).val ≤ r + n}
    (.inl ⟨by omega, by omega⟩) (by simp only [Set.mem_ofPred_eq]; omega)
  simp only [Set.mem_ofPred_eq] at hd hd'
  refine ⟨d.fst, ?_⟩
  obtain h | ⟨j, hj, h⟩ := (caterpillar_adj (baseLeaf_le hr)).mp (φ.map_adj_iff.mpr d.adj)
  · omega
  · unfold baseLeaf at h
    split_ifs at h <;> omega

/-- Only the centre of a fork has five neighbours. -/
private theorem centre [DecidableRel H.Adj] (hr : 2 * n + 5 ≤ r)
    (ψ : H ↪g Graph (fork n r u v)) {c : Fin m} (hc : 5 ≤ H.degree c) : (ψ c).val = r := by
  have hb := forkLeaf_le hr u v
  have adj {x : Fin m} (hx : x ∈ H.neighborFinset c) : (Graph (fork n r u v)).Adj (ψ c) (ψ x) :=
    ψ.map_adj_iff.mpr ((H.mem_neighborFinset c x).mp hx)
  by_contra hne
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hc)
  have hs := caterpillar_inner hb (adj hx) (adj hy) (ψ.injective.ne hxy)
  let w := (ψ c).val
  have : H.degree c ≤ #{w + 1, w - 1, w + r, 3 * r + n - w} := by
    refine Finset.card_le_card_of_injOn (fun x => (ψ x).val) (fun z hz => ?_)
      fun _ _ _ _ h => ψ.injective (Fin.ext h)
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, w]
    obtain h | ⟨j, hj, h | h⟩ := (caterpillar_adj hb).mp (adj hz)
    · omega
    · unfold forkLeaf at h
      split_ifs at h <;> omega
    · omega
  exact absurd (this.trans Finset.card_le_four) (by omega)

/-- The two vertices of a fork whose leaves were moved have neighbours only on the path. -/
private theorem tight (hr : 2 * n + 5 ≤ r) {x y : Fin (2 * r + (2 * n + r) + 1)}
    (h : (Graph (fork n r u v)).Adj x y) (hu : u < n)
    (hx : x.val = r + (u + 1) ∨ x.val + (v + 1) = r) : x.val + 1 = y ∨ y.val + 1 = x := by
  have := (caterpillar_adj (forkLeaf_le hr u v)).mp h
  grind [forkLeaf]

/-- A sequence of natural numbers with steps `±1` that never turns back runs up or down. -/
private theorem straight {b : ℕ → ℕ} {k r : ℕ} (h₀ : b 0 = r)
    (h₁ : ∀ i < k, b i + 1 = b (i + 1) ∨ b (i + 1) + 1 = b i)
    (h₂ : ∀ i, i + 1 < k → b i ≠ b (i + 2)) :
    (∀ i ≤ k, b i = r + i) ∨ ∀ i ≤ k, b i + i = r := by
  obtain rfl | hk := k.eq_zero_or_pos
  · exact .inl fun i hi => by rw [Nat.le_zero.mp hi, h₀]; rfl
  refine (h₁ 0 hk).imp (fun h i => ?_) fun h i => ?_ <;>
    induction i using Nat.twoStepInduction with grind

/-- A common subtree does not contain the leaves of both endpoints of an edge. -/
private theorem avoids (hr : 2 * n + 5 ≤ r) (hm : 2 * r + 1 ≤ m) (hH : H.Connected)
    (φ : H ↪g Graph (base n r)) (ψ : H ↪g Graph (fork n r u v)) (hu : u < n) (hv : v < n)
    {x y : Fin m} (hx : (φ x).val = r + (u + 1)) (hy : (φ y).val = r + (v + 1)) : False := by
  classical
  have ha := baseLeaf_le hr
  have hb := forkLeaf_le hr u v
  -- `τ i` is the preimage of vertex `i` of the path of the base tree.
  obtain ⟨c, hc, hd⟩ := exists_root hr hm hH φ
  have : Nonempty (Fin m) := ⟨c⟩
  choose! τ hτ using fun i (hi : i ≤ n + 1) => exists_path hr hm hH φ hc hi
  have ne {x y : Fin m} (h : (φ x).val ≠ (φ y).val) : (ψ x).val ≠ (ψ y).val := fun h' =>
    h (congrArg (fun x => (φ x).val) (ψ.injective (Fin.ext h')))
  have adj {i : ℕ} (hi : i ≤ n) : H.Adj (τ i) (τ (i + 1)) := by
    refine φ.map_adj_iff.mp ((caterpillar_adj ha).mpr (.inl ?_))
    rw [hτ i (by omega), hτ (i + 1) (by omega)]
    omega
  have turn {i : ℕ} (hi : i < n) : (ψ (τ i)).val ≠ (ψ (τ (i + 2))).val :=
    ne (by rw [hτ i (by omega), hτ (i + 2) (by omega)]; omega)
  -- In the fork the path starts at the centre and runs along one of the arms.
  have h₀ : (ψ (τ 0)).val = r := by
    rw [φ.injective (Fin.ext ((hτ 0 (by omega)).trans hc.symm)), centre hr ψ hd]
  have flat {i : ℕ} (hi : i ≤ n) : (ψ (τ i)).val ≤ 2 * r := by
    cases i with
    | zero => omega
    | succ i =>
      exact caterpillar_inner hb (ψ.map_adj_iff.mpr (adj (by omega)).symm)
        (ψ.map_adj_iff.mpr (adj hi)) fun h => turn hi (congrArg Fin.val h)
  have step (i : ℕ) (hi : i < n) : (ψ (τ i)).val + 1 = (ψ (τ (i + 1))).val ∨
      (ψ (τ (i + 1))).val + 1 = (ψ (τ i)).val := by
    have := flat hi.le
    have := flat (i := i + 1) hi
    obtain h | ⟨j, hj, h⟩ := (caterpillar_adj hb).mp (ψ.map_adj_iff.mpr (adj hi.le))
    · exact h.2.2
    · omega
  -- A vertex without a leaf in the fork has no room for a third neighbour.
  have full {i : ℕ} (hi : i < n) {x : Fin m} (hx : (φ x).val = r + (i + 1))
      (hb : (ψ (τ (i + 1))).val = r + (u + 1) ∨ (ψ (τ (i + 1))).val + (v + 1) = r) : False := by
    have near {y : Fin m} (hy : H.Adj (τ (i + 1)) y) := tight hr (ψ.map_adj_iff.mpr hy) hu hb
    have h₁ := near (adj hi.le).symm
    have h₂ := near (y := τ (i + 2)) (adj hi)
    have h₃ := near (y := x) (φ.map_adj_iff.mp ((caterpillar_adj ha).mpr (.inr ⟨i, by omega,
      .inl ⟨by rw [hτ (i + 1) (by omega), baseLeaf, ite_eq_left hi], by omega⟩⟩)))
    have h₄ := turn hi
    have h₅ := ne (x := τ i) (y := x) (by rw [hτ i (by omega)]; omega)
    have h₆ := ne (x := τ (i + 2)) (y := x) (by rw [hτ (i + 2) (by omega)]; omega)
    omega
  obtain h | h := straight h₀ step fun i hi => turn (i := i) (by omega)
  · exact full hu hx (.inl (h (u + 1) hu))
  · exact full hv hy (.inr (h (v + 1) hv))

end Converse

/-- A common subtree gives an independent set. -/
private theorem indep_of_feasible {k : ℕ} {es : List (ℕ × ℕ)}
    (h : CommonSubtreeFeasible (target n k es)) :
    ∃ S : Finset (Fin n), #S = k ∧ ∀ u ∈ S, ∀ v ∈ S, (u.val, v.val) ∉ es := by
  classical
  obtain ⟨m, hm, H, hH, hT⟩ := h
  let r := 2 * n + 5
  change 2 * r + 1 + k ≤ m at hm
  obtain ⟨φ⟩ : Nonempty (H ↪g Graph (base n r)) := hT _ List.mem_cons_self
  let S₀ : Finset (Fin n) := {i | ∃ x, (φ x).val = r + (i.val + 1)}
  have hk : k ≤ #S₀ := by
    have h₁ := hits (N := r + (n + r) + 1) (l := r + 1) (h := r + n + 1) φ.injective (by omega)
    have h₂ : #{x | r + 1 ≤ (φ x).val ∧ (φ x).val < r + n + 1} ≤
        #(S₀.image fun i => r + (i.val + 1)) := by
      refine Finset.card_le_card_of_injOn (fun x => (φ x).val) (fun x hx => ?_)
        fun _ _ _ _ h => φ.injective (Fin.ext h)
      have hx := (Finset.mem_filter.mp hx).2
      exact Finset.mem_image.mpr ⟨⟨(φ x).val - (r + 1), by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, by dsimp only; omega⟩, by dsimp only; omega⟩
    have := h₂.trans Finset.card_image_le
    omega
  obtain ⟨S, hS, hk⟩ := Finset.exists_subset_card_eq hk
  refine ⟨S, hk, fun u hu v hv huv => ?_⟩
  obtain ⟨ψ⟩ := hT _ (List.mem_cons_of_mem _ (List.mem_map_of_mem huv))
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hS hu)).2
  obtain ⟨y, hy⟩ := (Finset.mem_filter.mp (hS hv)).2
  exact avoids le_rfl (by omega) hH.connected φ ψ u.isLt v.isLt hx hy

end Trees

open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect in
private theorem feasible_iff {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) :
    CommonSubtreeFeasible (target n k (edgesOfBits n bits)) ↔
      ∃ S, (toGraph n bits).IsNIndepSet k S := by
  constructor
  · intro h
    obtain ⟨S, hk, hS⟩ := indep_of_feasible h
    refine ⟨S, fun u hu v hv _ huv => ?_, hk⟩
    rcases lt_or_gt_of_ne huv.ne with h | h
    · exact hS u hu v hv ((mem_edges hb h v.isLt).mpr huv.2)
    · exact hS v hv u hu ((mem_edges hb h u.isLt).mpr huv.symm.2)
  · rintro ⟨S, hS, hk⟩
    refine feasible_of_indep hk fun u hu v hv h => ?_
    have huv : u < v := (edge_increasing h).1
    exact hS hu hv huv.ne ⟨huv.ne, (mem_edges hb huv v.isLt).mp h⟩

/-! ### Writing the target instance in polynomial time -/

section Machine

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

private abbrev Word := List Bool

private theorem polyIf {p : Word → Prop} [DecidablePred p] {a b : Word → ℕ}
    (hp : IsPolyTime fun x => decide (p x)) (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount fun x => if p x then a x else b x := by
  unfold PolyCount at *
  convert polyIte hp ha hb using 2 with x
  by_cases h : p x <;> simp [h]

private theorem polyLt {a b : Word → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime fun x => decide (a x < b x) :=
  (ha.add (.const 1)).le hb

private theorem polySub {a b : Word → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount fun x => a x - b x := by
  unfold PolyCount at ha ⊢
  convert polyCountIterate polyTail (by simp) hb ha using 2 with x
  rw [List.tail_iterate, List.drop_replicate]

/-- The value of a binary string, cut off at a number given in unary, can be written in unary. -/
private theorem polyValue {n : Word → ℕ} {b : Word → Word} (hn : PolyCount n)
    (hb : IsPolyTime b) : PolyCount fun x => min (n x) (decodeNat (b x)) := by
  have ones (n m : ℕ) : (List.range n).flatMap (fun i => if i < m then [false] else []) =
      List.replicate (min n m) false := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih]
      by_cases h : n < m
      · simp [h, h.le, List.replicate_succ']
      · simp [h, show min (n + 1) m = min n m by omega]
  have h := polyFlatMapRange (f := fun x i => if i < decodeNat (b x) then [false] else []) hn (by
    simpa using polyIte (polyNatLt (PolyCount.length polyFirstFrame).binary
      (polyAfterFrame.comp hb)) (polyConst [false]) (polyConst []))
  simpa only [PolyCount, ones] using h

private theorem polyCaterpillar {s r : Word → ℕ} {a : Word → ℕ → ℕ} (hs : PolyCount s)
    (hr : PolyCount r) (ha : PolyCount fun w => a (afterFrame w) (firstFrame w).length) :
    IsPolyTime fun x => bitEncode (caterpillar (s x) (r x) (a x)) := by
  have hi : PolyCount fun w => (firstFrame w).length := .length polyFirstFrame
  have hs' : PolyCount fun w => s (afterFrame w) := polyAfterFrame.comp hs
  have ha' : PolyCount fun w => a (afterFrame w) ((firstFrame w).length - s (afterFrame w)) := by
    simpa [PolyCount, Function.comp_def] using (polyPack (polySub hi hs') polyAfterFrame).comp ha
  have he := polyFlatMapRange (f := fun x i => delimit (bitEncode
    ((if i < s x then i else a x (i - s x), i + 1) : ℕ × ℕ))) (hs.add hr)
    ((polyPack (polyIf (polyLt hi hs') hi ha').binary (hi.add (.const 1)).binary).comp polyDelimit)
  convert polyPack ((hs.add hr).add (.const 1)).binary he using 2 with x
  change delimit (bitEncode (s x + r x + 1)) ++ bitEncode (caterpillar (s x) (r x) (a x)).2 = _
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, caterpillar, List.flatMap_map]

private theorem polyBase {n r : Word → ℕ} (hn : PolyCount n) (hr : PolyCount r) :
    IsPolyTime fun x => bitEncode (base (n x) (r x)) :=
  have hj : PolyCount fun w => (firstFrame w).length := .length polyFirstFrame
  polyCaterpillar hr (hn.add hr)
    (polyIf (polyLt hj (polyAfterFrame.comp hn)) (hj.add (.const 1)) (.const 0))

private theorem polyFork {n r u v : Word → ℕ} (hn : PolyCount n) (hr : PolyCount r)
    (hu : PolyCount u) (hv : PolyCount v) :
    IsPolyTime fun x => bitEncode (fork (n x) (r x) (u x) (v x)) := by
  have hj : PolyCount fun w => (firstFrame w).length := .length polyFirstFrame
  have tail {f : Word → ℕ} (hf : PolyCount f) : PolyCount fun w => f (afterFrame w) :=
    polyAfterFrame.comp hf
  have h₂ := (PolyCount.const 2).mul hn
  exact polyCaterpillar ((PolyCount.const 2).mul hr) (h₂.add hr) (polyIf (polyLt hj (tail hn))
    (polyIf (hj.eq (tail hu)) (tail hr) (((tail hr).add (.const 1)).add hj))
    (polyIf (polyLt hj (tail h₂)) (polyIf ((polySub hj (tail hn)).eq (tail hv)) (tail hr)
      (polySub ((tail hr).add (tail hn)) (hj.add (.const 1)))) (tail hr)))

/-- The entries of a list of pairs of bounded numbers can be written in unary. -/
private theorem polyEntry {n : Word → ℕ} {es : Word → List (ℕ × ℕ)} (hn : PolyCount n)
    (he : IsPolyTime fun x => bitEncode (es x)) (hb : ∀ x, ∀ e ∈ es x, e.1 ≤ n x ∧ e.2 ≤ n x) :
    (PolyCount fun w => ((es (afterFrame w)).getD (firstFrame w).length (0, 0)).1) ∧
      PolyCount fun w => ((es (afterFrame w)).getD (firstFrame w).length (0, 0)).2 := by
  have hn' : PolyCount fun w => n (afterFrame w) := polyAfterFrame.comp hn
  have hf := polyFrameAt (PolyCount.length polyFirstFrame).binary (polyAfterFrame.comp he)
  have entry (x : Word) (i : ℕ) : let f := frameAt (bitEncode i) (bitEncode (es x))
      min (n x) (decodeNat (firstFrame f)) = ((es x).getD i (0, 0)).1 ∧
        min (n x) (decodeNat (afterFrame f)) = ((es x).getD i (0, 0)).2 := by
    have hd : frameAt (bitEncode i) (bitEncode (es x)) = ((es x).map bitEncode).getD i [] := by
      change frameAt (encodeNat i) (((es x).map bitEncode).map delimit).flatten = _
      simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
    dsimp only
    rw [hd]
    by_cases hi : i < (es x).length
    · have := hb x _ (List.getElem_mem hi)
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
        List.getD_eq_getElem _ _ hi]
      change min _ (decodeNat (firstFrame (delimit (encodeNat (es x)[i].1) ++ _))) = _ ∧
        min _ (decodeNat (afterFrame (_ ++ encodeNat (es x)[i].2))) = _
      rw [firstFrame_delimit, afterFrame_delimit, decode_encodeNat, decode_encodeNat]
      exact ⟨min_eq_right this.1, min_eq_right this.2⟩
    · rw [List.getD_eq_default _ _ (by simpa using hi),
        List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
      exact ⟨Nat.min_zero _, Nat.min_zero _⟩
  exact ⟨by simpa only [Function.comp_apply, entry] using polyValue hn' (hf.comp polyFirstFrame),
    by simpa only [Function.comp_apply, entry] using polyValue hn' (hf.comp polyAfterFrame)⟩

private theorem polyTarget {n k : Word → ℕ} {es : Word → List (ℕ × ℕ)} (hn : PolyCount n)
    (hk : PolyCount k) (he : IsPolyTime fun x => bitEncode (es x))
    (hb : ∀ x, ∀ e ∈ es x, e.1 ≤ n x ∧ e.2 ≤ n x) :
    IsPolyTime fun x => bitEncode (target (n x) (k x) (es x)) := by
  have hr : PolyCount fun x => 2 * n x + 5 := ((PolyCount.const 2).mul hn).add (.const 5)
  have hm : PolyCount fun x => (es x).length := by
    have h : IsPolyTime FrameMap.frameMarks := polyScan _ _ _
    convert PolyCount.length (he.comp h) using 2 with x
    change _ = (FrameMap.frameMarks (((es x).map bitEncode).map delimit).flatten).length
    rw [FrameMap.frameMarks_frames, List.length_replicate, List.length_map]
  obtain ⟨hu, hv⟩ := polyEntry hn he hb
  have ht := polyFlatMapRange (f := fun x i => delimit (bitEncode (fork (n x) (2 * n x + 5)
    ((es x).getD i (0, 0)).1 ((es x).getD i (0, 0)).2))) hm
    ((polyFork (polyAfterFrame.comp hn) (polyAfterFrame.comp hr) hu hv).comp polyDelimit)
  convert polyPack (polyAppend ((polyBase hn hr).comp polyDelimit) ht)
    ((((PolyCount.const 2).mul hr).add (.const 1)).add hk).binary using 2 with x
  have range (g : ℕ × ℕ → Word) (l : List (ℕ × ℕ)) :
      l.flatMap g = (List.range l.length).flatMap fun i => g (l.getD i (0, 0)) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.range_succ_eq_map, List.flatMap_map, ih]
  change delimit (delimit (bitEncode (base (n x) (2 * n x + 5))) ++
    bitEncode ((es x).map fun e => fork (n x) (2 * n x + 5) e.1 e.2)) ++ _ = _
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map, range]
  rfl

end Machine

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
  Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect FrameLoop in
/-- **SAT reduces to COMMON SUBTREE.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MAXIMUM COMMON SUBTREE; Akutsu and
Halldórsson (2000). -/
public theorem satDec_polyManyOneRed_commonSubtree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec commonSubtreeDec := by
  -- Every bit string reduces to the encoding of a graph and a bound for INDEPENDENT SET.
  have shape (x : List Bool) : ∃ k n bits, flipKG (reduceClique x) = encodeKG k n bits ∧
      bits.length = (pairs n).length := by
    unfold reduceClique
    split
    · exact ⟨_, _, _, by rw [toClique, flipKG, decodeKG_encodeKG], by simp [cliqueBits]⟩
    · exact ⟨1, 0, [], rfl, rfl⟩
  choose k n bits hx hb using shape
  have hp := isPolyTime_reduceClique.comp isPolyTime_flipKG
  have hc := hp.comp
    Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have fields (x : List Bool) : cliqueToDensest (flipKG (reduceClique x)) =
      delimit (bitEncode (n x)) ++ (delimit (bitEncode (edgesOfBits (n x) (bits x))) ++
        (delimit (bitEncode (k x)) ++ bitEncode ((k x).choose 2))) := by
    rw [hx, cliqueToDensest, decodeKG_encodeKG]
    simp only [hb, ite_true]
    rfl
  have size (x : List Bool) : n x + k x ≤ (flipKG (reduceClique x)).length := by
    simp only [hx, encodeKG, List.length_append, List.length_cons, List.length_replicate]
    omega
  have hn : PolyCount n := by
    convert polyValue (.length hp) (hc.comp polyFirstFrame) using 2 with x
    have := size x
    simp only [Function.comp_apply, fields, firstFrame_delimit, BinaryNatEncoding.bitEncode_nat,
      Computability.decode_encodeNat]
    omega
  have hk : PolyCount k := by
    convert polyValue (.length hp)
      (((hc.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame) using 2 with x
    have := size x
    simp only [Function.comp_apply, fields, firstFrame_delimit, afterFrame_delimit,
      BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]
    omega
  have he : IsPolyTime fun x => bitEncode (edgesOfBits (n x) (bits x)) := by
    simpa [Function.comp_def, fields] using (hc.comp polyAfterFrame).comp polyFirstFrame
  refine ⟨_, polyTarget hn hk he fun x e h => ?_, fun x => ?_⟩
  · have := edge_increasing h
    omega
  · rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG, hx, Bool.eq_iff_iff,
      indSetDec, kgDec_encodeKG_eq_true]
    simp only [commonSubtreeDec, bitDecode_bitEncode, decide_eq_true_eq, hb, target_wellFormed,
      feasible_iff (hb x), true_and]

end MetaMathlibExt.Complexity.NPComplete.CommonSubtree
