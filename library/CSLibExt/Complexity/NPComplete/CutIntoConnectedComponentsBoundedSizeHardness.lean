/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSizeDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE

Reduce from exact-size VERTEX COVER. The old vertices join two hubs. Each input edge
gets a new center joined to its endpoints. Give the first hub and each edge center a
star of size `n + 2`, counting its center. Pad the second hub so that the size bound
is the total size of the first stars plus `k`, exactly half the graph. A leaf cannot be
separated from its center, and there is too little spare room beside the second hub for
even one first star. Thus exactly `k` old vertices must connect the edge centers to the
first hub. This is impossible when `k > n`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open GraphColoring (Graph GraphColoringInstance)
open Finset

private abbrev Edges := List (ℕ × ℕ)

-- On a connected part, every predicate invariant along internal edges is constant.
private def ConstantOn (E : Edges) (S : Finset ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ c x, (c, x) ∈ E → c ∈ S → x ∈ S → (P c ↔ P x)) →
    ∀ a ∈ S, ∀ b ∈ S, P a ↔ P b

private theorem constantOn_iff {N k : ℕ} {E : Edges} (s : Finset (Fin N)) (hs : 0 < s.card) :
    ((Graph (N, E, k)).induce (s : Set (Fin N))).Connected ↔
      ConstantOn E (s.map Fin.valEmbedding) := by
  let G := (Graph (N, E, k)).induce (s : Set (Fin N))
  have mem (a : s) : a.val.val ∈ s.map Fin.valEmbedding := mem_map.mpr ⟨_, a.property, rfl⟩
  constructor
  · intro h P hp a ha b hb
    obtain ⟨u, hu, rfl⟩ := mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hb
    have step (x y : s) (hxy : G.Adj x y) : P x.val.val ↔ P y.val.val := by
      rcases hxy.2 with he | he
      · exact hp _ _ he (mem x) (mem y)
      · exact (hp _ _ he (mem y) (mem x)).symm
    have along (x y : s) (r : G.Reachable x y) : P x.val.val ↔ P y.val.val := by
      obtain ⟨p⟩ := r
      induction p with
      | nil => rfl
      | cons h _ ih => exact (step _ _ h).trans ih
    exact along ⟨u, hu⟩ ⟨v, hv⟩ (h.preconnected _ _)
  · intro h
    obtain ⟨u, hu⟩ := card_pos.mp hs
    rw [SimpleGraph.connected_iff]
    refine ⟨fun x y => ?_, ⟨⟨u, hu⟩⟩⟩
    let P (a : ℕ) := ∃ z : s, z.val.val = a ∧ G.Reachable x z
    have step (a b : ℕ) (he : (a, b) ∈ E) (ha : a ∈ s.map Fin.valEmbedding)
        (hb : b ∈ s.map Fin.valEmbedding) : P a ↔ P b := by
      obtain ⟨v, hv, rfl⟩ := mem_map.mp ha
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hb
      by_cases hne : v = w
      · rw [hne]
      have r : G.Reachable ⟨v, hv⟩ ⟨w, hw⟩ := SimpleGraph.Adj.reachable ⟨hne, Or.inl he⟩
      constructor
      · rintro ⟨z, hz, hr⟩
        obtain rfl : z = (⟨v, hv⟩ : s) := Subtype.ext (Fin.ext hz)
        exact ⟨_, rfl, hr.trans r⟩
      · rintro ⟨z, hz, hr⟩
        obtain rfl : z = (⟨w, hw⟩ : s) := Subtype.ext (Fin.ext hz)
        exact ⟨_, rfl, hr.trans r.symm⟩
    obtain ⟨z, hz, hr⟩ := (h P step _ (mem x) _ (mem y)).mp ⟨x, rfl, .rfl⟩
    exact (show z = y from Subtype.ext (Fin.ext hz)) ▸ hr

-- Orient the cut by keeping a specified vertex on the complement side.
private theorem balanced_iff {K b : ℕ} {E : Edges} (hk : 0 < K) (hb : b < 2 * K) :
    CutIntoConnectedComponentsBoundedSizeFeasible (2 * K, E, K) ↔
      ∃ S ⊆ range (2 * K), b ∉ S ∧ S.card = K ∧ ConstantOn E S ∧
        ConstantOn E (range (2 * K) \ S) := by
  have compl (s : Finset (Fin (2 * K))) :
      sᶜ.map Fin.valEmbedding = range (2 * K) \ s.map Fin.valEmbedding := by
    change (univ \ s).map Fin.valEmbedding = _
    rw [map_sdiff, Fin.map_valEmbedding_univ]
    ext
    simp
  constructor
  · rintro ⟨s, hs, ht, hc, hd⟩
    change s.card ≤ K at hs
    change sᶜ.card ≤ K at ht
    have hsum : s.card + sᶜ.card = 2 * K := by simp
    have side (t : Finset (Fin (2 * K))) (h : t.card = K)
        (ha : ((Graph (2 * K, E, K)).induce (t : Set (Fin (2 * K)))).Connected)
        (hz : ((Graph (2 * K, E, K)).induce (↑(tᶜ : Finset _) : Set (Fin (2 * K)))).Connected)
        (hn : (⟨b, hb⟩ : Fin (2 * K)) ∉ t) :
        ∃ S ⊆ range (2 * K), b ∉ S ∧ S.card = K ∧ ConstantOn E S ∧
          ConstantOn E (range (2 * K) \ S) := by
      refine ⟨t.map Fin.valEmbedding, ?_, ?_, by rwa [card_map],
        (constantOn_iff t (by omega)).mp ha, ?_⟩
      · intro x hx
        obtain ⟨v, _, rfl⟩ := mem_map.mp hx
        exact mem_range.mpr v.isLt
      · rintro hx
        obtain ⟨v, hv, he⟩ := mem_map.mp hx
        exact hn ((show v = ⟨b, hb⟩ from Fin.ext he) ▸ hv)
      · rw [← compl]
        exact (constantOn_iff _ (by rw [card_compl, Fintype.card_fin]; omega)).mp hz
    by_cases h : (⟨b, hb⟩ : Fin (2 * K)) ∈ s
    · exact side sᶜ (by omega) hd (by rwa [compl_compl]) (by simpa)
    · exact side s (by omega) hc hd h
  · rintro ⟨S, hS, _, hs, hc, hd⟩
    let s := S.attachFin (n := 2 * K) (fun _ hx => mem_range.mp (hS hx))
    have ha : s.card = K := by simp [s, hs]
    have hz : sᶜ.card = K := by rw [card_compl, Fintype.card_fin]; omega
    refine ⟨s, ha.le, hz.le, (constantOn_iff _ (by omega)).mpr ?_,
      (constantOn_iff _ (by omega)).mpr ?_⟩
    · simpa only [s, map_valEmbedding_attachFin] using hc
    · rw [compl, show s.map Fin.valEmbedding = S from map_valEmbedding_attachFin _]
      exact hd

-- List the old neighbors of the first hub and each edge center. The second hub
-- gets a separate star because its size depends on the desired cover size.
private def rows (n : ℕ) (es : Edges) :=
  List.range n :: (es.map fun e => [e.1, e.2])

private def center (n i : ℕ) := n + i * (n + 2)

private def half (n k m : ℕ) := m * (n + 2) + k

private def star (c l : ℕ) (xs : List ℕ) : Edges :=
  (xs ++ (List.range l).map (fun j => c + 1 + j)).map (c, ·)

private def links (n k : ℕ) (rs : List (List ℕ)) : Edges :=
  let b := center n rs.length
  rs.zipIdx.flatMap (fun p => star (center n p.2) (n + 1) p.1) ++
    star b (2 * half n k rs.length - (b + 1)) (List.range n)

private def target (n k : ℕ) (es : Edges) : GraphColoringInstance :=
  let K := half n k (rows n es).length
  (2 * K, links n k (rows n es), K)

variable {n k i j m x c l : ℕ} {es : Edges} {rs : List (List ℕ)}

private theorem mem_star {xs : List ℕ} {a : ℕ} :
    (c, x) ∈ star a l xs ↔ c = a ∧ (x ∈ xs ∨ a < x ∧ x < a + 1 + l) := by
  simp only [star, List.mem_map, List.mem_append, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨y, hy, rfl, rfl⟩
    exact ⟨rfl, hy.imp_right fun ⟨t, ht, he⟩ => by omega⟩
  · rintro ⟨rfl, h⟩
    exact ⟨x, h.imp_right fun hx => ⟨x - (c + 1), by omega, by omega⟩, rfl, rfl⟩

private theorem center_mono (n : ℕ) : StrictMono (center n) := by
  intro i j hij
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij (by omega)) _

private theorem center_succ (n i : ℕ) : center n (i + 1) = center n i + 1 + (n + 1) := by
  simp only [center, Nat.succ_mul]
  omega

private theorem bounds (n k : ℕ) (hm : 0 < m) :
    n + 2 ≤ half n k m ∧ center n m < 2 * half n k m := by
  have h := Nat.mul_le_mul_right (n + 2) hm
  unfold center half
  omega

private def Valid (n : ℕ) (rs : List (List ℕ)) : Prop :=
  ∀ xs ∈ rs, xs.Nodup ∧ ∀ x ∈ xs, x < n

private theorem mem_links : (c, x) ∈ links n k rs ↔
    (∃ i xs, (xs, i) ∈ rs.zipIdx ∧ c = center n i ∧
      (x ∈ xs ∨ c < x ∧ x < center n (i + 1))) ∨
    (c = center n rs.length ∧ (x < n ∨ c < x ∧ x < 2 * half n k rs.length)) := by
  simp only [links, List.mem_append, List.mem_flatMap, Prod.exists, mem_star, List.mem_range]
  constructor
  · rintro (⟨xs, i, hi, rfl, hx⟩ | ⟨rfl, hx⟩)
    · exact Or.inl ⟨i, xs, hi, rfl, by rwa [center_succ]⟩
    · exact Or.inr ⟨rfl, hx.imp_right fun h => by omega⟩
  · rintro (⟨i, xs, hi, rfl, hx⟩ | ⟨rfl, hx⟩)
    · exact Or.inl ⟨xs, i, hi, rfl, by rwa [center_succ] at hx⟩
    · exact Or.inr ⟨rfl, hx.imp_right fun h => by omega⟩

private theorem indexed {xs : List ℕ} (h : (xs, i) ∈ rs.zipIdx) :
    i < rs.length ∧ xs ∈ rs := by
  have he : rs[i]? = some xs := List.mem_zipIdx_iff_getElem?.mp h
  exact ⟨(List.getElem?_eq_some_iff.mp he).choose, List.mem_iff_getElem?.mpr ⟨_, he⟩⟩

private def block (n k m i : ℕ) : Finset ℕ :=
  Ico (center n i) (if i = m then 2 * half n k m else center n (i + 1))

private theorem block_first (k : ℕ) (hi : i < m) :
    block n k m i = Ico (center n i) (center n (i + 1)) := by
  simp [block, hi.ne]

private theorem block_last (n k m : ℕ) :
    block n k m m = Ico (center n m) (2 * half n k m) := by simp [block]

private theorem in_block (hm : 0 < m) (hi : i ≤ m) : center n i ∈ block n k m i := by
  rcases hi.eq_or_lt with rfl | h
  · rw [block_last]
    exact mem_Ico.mpr ⟨le_rfl, (bounds n k hm).2⟩
  · rw [block_first k h]
    exact mem_Ico.mpr ⟨le_rfl, center_mono n (Nat.lt_succ_self _)⟩

private theorem block_unique (hi : i ≤ m) (hj : j ≤ m)
    (hx : x ∈ block n k m i) (hy : x ∈ block n k m j) : i = j := by
  have order {a b} (hab : a < b) (hb : b ≤ m) (ha : x ∈ block n k m a)
      (hb' : x ∈ block n k m b) : False := by
    rw [block_first k (hab.trans_le hb)] at ha
    exact (mem_Ico.mp ha).2.not_ge ((center_mono n).monotone hab |>.trans (mem_Ico.mp hb').1)
  exact le_antisymm (le_of_not_gt fun h => order h hi hy hx)
    (le_of_not_gt fun h => order h hj hx hy)

private theorem locate (hx : x ∈ Ico n (center n m)) (k : ℕ) :
    ∃ i < m, x ∈ block n k m i := by
  obtain ⟨h, h'⟩ := mem_Ico.mp hx
  let i := (x - n) / (n + 2)
  have hi : i < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by unfold center at h'; omega)
  refine ⟨i, hi, ?_⟩
  rw [block_first k hi]
  have lo : i * (n + 2) ≤ x - n := Nat.div_mul_le_self _ _
  have up : x - n < (i + 1) * (n + 2) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self i)
  simp only [mem_Ico, center]
  omega

private theorem edge_shape (hv : Valid n rs) (he : (c, x) ∈ links n k rs) :
    ∃ i ≤ rs.length, c = center n i ∧ (x < n ∨ c < x ∧ x ∈ block n k rs.length i) := by
  rcases mem_links.mp he with ⟨i, xs, hi, rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨hl, hm⟩ := indexed hi
    refine ⟨i, hl.le, rfl, ?_⟩
    rw [block_first k hl]
    exact h.imp ((hv xs hm).2 x) fun h => ⟨h.1, mem_Ico.mpr ⟨h.1.le, h.2⟩⟩
  · refine ⟨_, le_rfl, rfl, ?_⟩
    rw [block_last]
    exact h.imp_right fun h => ⟨h.1, mem_Ico.mpr ⟨h.1.le, h.2⟩⟩

-- All edges meeting a star point out from its center.
private theorem touches (hv : Valid n rs) (hm : 0 < rs.length) (hi : i ≤ rs.length)
    (he : (c, x) ∈ links n k rs)
    (h : c ∈ block n k rs.length i ∨ x ∈ block n k rs.length i) : c = center n i := by
  obtain ⟨j, hj, rfl, hx⟩ := edge_shape hv he
  apply congrArg (center n)
  rcases h with hc | h'
  · exact block_unique hj hi (in_block hm hj) hc
  rcases hx with hx | hx
  · have : n ≤ center n i := Nat.le_add_right _ _
    exact (hx.not_ge (this.trans (mem_Ico.mp h').1)).elim
  · exact block_unique hj hi hx.2 h'

private theorem nodup_star {xs : List ℕ} (hd : xs.Nodup) (hx : ∀ x ∈ xs, x < c) (l : ℕ) :
    (star c l xs).Nodup := by
  apply List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2)
  refine List.nodup_append.mpr ⟨hd, List.nodup_range.map (fun a b h => Nat.add_left_cancel h), ?_⟩
  intro a ha b hb
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  have := hx a ha
  omega

private theorem nodup_links (hv : Valid n rs) (k : ℕ) : (links n k rs).Nodup := by
  have hd : (rs.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨?_, (List.pairwise_map.mp hd).imp ?_⟩,
    nodup_star List.nodup_range (fun _ hx => (List.mem_range.mp hx).trans_le
      (Nat.le_add_right _ _)) _, ?_⟩
  · rintro ⟨xs, i⟩ hi
    obtain ⟨hd', hb⟩ := hv xs (indexed hi).2
    exact nodup_star hd' (fun _ hx => (hb _ hx).trans_le (Nat.le_add_right _ _)) _
  · rintro ⟨xs, i⟩ ⟨ys, j⟩ (h : i ≠ j)
    apply List.disjoint_left.mpr
    rintro ⟨c, x⟩ h₁ h₂
    exact h ((center_mono n).injective ((mem_star.mp h₁).1.symm.trans (mem_star.mp h₂).1))
  · rintro ⟨c, x⟩ h₁ _ h₂ rfl
    obtain ⟨⟨xs, i⟩, hi, hh⟩ := List.mem_flatMap.mp h₁
    exact (center_mono n (indexed hi).1).ne ((mem_star.mp hh).1.symm.trans (mem_star.mp h₂).1)

private theorem wellFormed (hv : Valid n rs) (hm : 0 < rs.length) (k : ℕ) :
    WellFormed (2 * half n k rs.length, links n k rs, half n k rs.length) := by
  refine ⟨⟨nodup_links hv k, ?_⟩, le_rfl⟩
  rintro ⟨c, x⟩ he
  obtain ⟨i, hi, rfl, hx⟩ := edge_shape hv he
  have hb := (bounds n k hm).2
  have hl : n ≤ center n i := Nat.le_add_right _ _
  have hu := (center_mono n).monotone hi
  refine ⟨hu.trans_lt hb, ?_, ?_, ?_⟩
  · rcases hx with h | ⟨_, h⟩
    · exact h.trans_le (hl.trans (hu.trans hb.le))
    rcases hi.eq_or_lt with h' | h'
    · rw [h', block_last] at h
      exact (mem_Ico.mp h).2
    · rw [block_first k h'] at h
      exact (mem_Ico.mp h).2.trans_le (((center_mono n).monotone h').trans hb.le)
  · exact hx.elim (fun h => (h.trans_le hl).ne') fun h => h.1.ne
  · intro hr
    have h := touches hv hm hi (k := k) (c := x) (x := center n i) hr (.inr (in_block hm hi))
    exact hx.elim (fun h' => (h'.trans_le hl).ne h) fun h' => h'.1.ne' h

-- A leaf whose center is absent would be isolated in a part of size at least two.
private theorem center_mem (hv : Valid n rs) (hm : 0 < rs.length) {S : Finset ℕ}
    (hc : ConstantOn (links n k rs) S) (hs : 1 < S.card) (hi : i ≤ rs.length)
    (hx : x ∈ block n k rs.length i) (h : x ∈ S) : center n i ∈ S := by
  by_contra hn
  have step (a b : ℕ) (he : (a, b) ∈ links n k rs) (ha : a ∈ S) (_ : b ∈ S) :
      a = x ↔ b = x := by
    have hf (h' : a ∈ block n k rs.length i ∨ b ∈ block n k rs.length i) : False :=
      hn (touches hv hm hi he h' ▸ ha)
    exact iff_of_false (fun e => hf (.inl (e.symm ▸ hx))) (fun e => hf (.inr (e.symm ▸ hx)))
  apply hs.not_ge
  exact card_le_one.mpr fun a ha b hb =>
    ((hc (· = x) step x h a ha).mp rfl).trans ((hc (· = x) step x h b hb).mp rfl).symm

-- The last star leaves room for just `n - k` old vertices. No other star fits.
private theorem forced (hv : Valid n rs) (hm : 0 < rs.length) {S : Finset ℕ}
    (hS : S ⊆ range (2 * half n k rs.length)) (hb : center n rs.length ∉ S)
    (hs : S.card = half n k rs.length) (hc : ConstantOn (links n k rs) S)
    (hd : ConstantOn (links n k rs) (range (2 * half n k rs.length) \ S)) :
    S = (S ∩ range n) ∪ Ico n (center n rs.length) := by
  let T := range (2 * half n k rs.length) \ S
  have ht : T.card = half n k rs.length := by
    unfold T
    rw [card_sdiff_of_subset hS, card_range, hs]
    omega
  obtain ⟨hl, hu⟩ := bounds n k hm
  have last : block n k rs.length rs.length ⊆ T := by
    intro x hx
    have h := hx
    rw [block_last, mem_Ico] at h
    exact mem_sdiff.mpr ⟨mem_range.mpr h.2, fun h' =>
      hb (center_mem hv hm hc (by omega) le_rfl hx h')⟩
  have first : Ico n (center n rs.length) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := locate hx k
    by_contra h
    have hxt : x ∈ T := mem_sdiff.mpr ⟨mem_range.mpr ((mem_Ico.mp hx).2.trans hu), h⟩
    have hct := center_mem hv hm hd (by change 1 < T.card; omega) hi.le hix hxt
    have hsub : block n k rs.length i ⊆ T := by
      intro y hy
      refine mem_sdiff.mpr ⟨mem_range.mpr ?_, fun hy' => (mem_sdiff.mp hct).2
        (center_mem hv hm hc (by omega) hi.le hy hy')⟩
      rw [block_first k hi] at hy
      exact (mem_Ico.mp hy).2.trans_le (((center_mono n).monotone hi).trans hu.le)
    have hdis : Disjoint (block n k rs.length i) (block n k rs.length rs.length) :=
      disjoint_left.mpr fun _ ha hz => hi.ne (block_unique hi.le le_rfl ha hz)
    have hle := card_le_card (union_subset hsub last)
    rw [card_union_of_disjoint hdis, block_first k hi, block_last, Nat.card_Ico,
      Nat.card_Ico, center_succ, ht] at hle
    unfold center half at hle
    omega
  apply Subset.antisymm _ (union_subset inter_subset_left first)
  intro x hx
  by_cases h : x < n
  · exact mem_union_left _ (mem_inter.mpr ⟨hx, mem_range.mpr h⟩)
  refine mem_union_right _ (mem_Ico.mpr ⟨le_of_not_gt h, lt_of_not_ge fun he => ?_⟩)
  refine (mem_sdiff.mp (last (x := x) ?_)).2 hx
  rw [block_last]
  exact mem_Ico.mpr ⟨he, mem_range.mp (hS hx)⟩

private theorem center_edge {xs : List ℕ} (hi : (xs, i) ∈ rs.zipIdx) :
    (center n i, x) ∈ links n k rs ↔
      x ∈ xs ∨ center n i < x ∧ x < center n (i + 1) := by
  rw [mem_links]
  refine ⟨?_, fun h => .inl ⟨_, _, hi, rfl, h⟩⟩
  rintro (⟨j, ys, hj, he, hx⟩ | ⟨he, _⟩)
  · obtain rfl := (center_mono n).injective he
    have h₁ : rs[i]? = some xs := List.mem_zipIdx_iff_getElem?.mp hi
    have h₂ : rs[i]? = some ys := List.mem_zipIdx_iff_getElem?.mp hj
    rwa [Option.some.inj (h₁.symm.trans h₂)]
  · exact ((indexed hi).1.ne ((center_mono n).injective he)).elim

-- Without a selected endpoint, membership in this star would be constant along
-- internal edges, although the star contains its center but not the first hub.
private theorem hit (hv : Valid n rs) {S : Finset ℕ} (hc : ConstantOn (links n k rs) S)
    (ha : Ico n (center n rs.length) ⊆ S) {xs : List ℕ} (hi : (xs, i) ∈ rs.zipIdx)
    (hp : 0 < i) : ∃ v ∈ xs, v ∈ S := by
  have hl := (indexed hi).1
  have hn : n < center n i := by simpa [center] using center_mono n hp
  have hu := center_mono n hl
  by_contra! h
  let D := block n k rs.length i
  have step (a b : ℕ) (he : (a, b) ∈ links n k rs) (_ : a ∈ S) (hb : b ∈ S) :
      a ∈ D ↔ b ∈ D := by
    have hcenter := touches hv (hp.trans hl) hl.le he
    constructor
    · intro had
      obtain rfl := hcenter (.inl had)
      rcases (center_edge hi).mp he with h' | h'
      · exact (h b h' hb).elim
      · unfold D
        rw [block_first k hl]
        exact mem_Ico.mpr ⟨h'.1.le, h'.2⟩
    · intro hbd
      rw [hcenter (.inr hbd)]
      exact in_block (hp.trans hl) hl.le
  have hn' := (hc (· ∈ D) step _ (ha (mem_Ico.mpr ⟨hn.le, hu⟩)) n
    (ha (mem_Ico.mpr ⟨le_rfl, hn.trans hu⟩))).mp (in_block (hp.trans hl) hl.le)
  exact hn.not_ge (mem_Ico.mp hn').1

private def Ordered (n : ℕ) (es : Edges) : Prop :=
  ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

private theorem valid_rows (ho : Ordered n es) : Valid n (rows n es) := by
  intro xs hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨List.nodup_range, fun _ h => List.mem_range.mp h⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hu, hv⟩ := ho e he
  simp [hu.ne, hu.trans hv, hv]

private theorem first_connected {s : Finset ℕ} (hs : s ⊆ range n)
    (hh : ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s) (k : ℕ) :
    ConstantOn (links n k (rows n es)) (s ∪ Ico n (center n (rows n es).length)) := by
  intro P step a ha b hb
  let S := s ∪ Ico n (center n (rows n es).length)
  have hm : 0 < (rows n es).length := by simp [rows]
  have hn : n < center n (rows n es).length := by simpa [center] using center_mono n hm
  have root (v : ℕ) (hv : v ∈ s) : P n ↔ P v := by
    have hi : (List.range n, 0) ∈ (rows n es).zipIdx := by simp [rows]
    have he := (center_edge (n := n) (k := k) (x := v) hi).mpr
      (.inl (List.mem_range.mpr (mem_range.mp (hs hv))))
    rw [show center n 0 = n by simp [center]] at he
    exact step _ _ he (mem_union_right _ (mem_Ico.mpr ⟨le_rfl, hn⟩)) (mem_union_left _ hv)
  have all (v : ℕ) (hv : v ∈ S) : P n ↔ P v := by
    rcases mem_union.mp hv with h | h
    · exact root v h
    obtain ⟨i, hi, hvi⟩ := locate h k
    rw [block_first k hi, mem_Ico] at hvi
    have hc : center n i ∈ S := mem_union_right _
      (mem_Ico.mpr ⟨Nat.le_add_right _ _, center_mono n hi⟩)
    have hj : ((rows n es)[i], i) ∈ (rows n es).zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
    have base : P n ↔ P (center n i) := by
      cases i with
      | zero => simp [center]
      | succ i =>
        have hil : i < es.length := by simpa [rows] using hi
        have select : ∃ u ∈ (rows n es)[i + 1], u ∈ s := by
          simp only [rows, List.getElem_cons_succ, List.getElem_map, List.mem_cons,
            List.not_mem_nil, or_false]
          exact (hh es[i] (List.getElem_mem hil)).elim
            (fun e => ⟨_, .inl rfl, e⟩) (fun e => ⟨_, .inr rfl, e⟩)
        obtain ⟨u, hu, hus⟩ := select
        exact (root u hus).trans (step _ _ ((center_edge hj).mpr (.inl hu)) hc
          (mem_union_left _ hus)).symm
    rcases hvi.1.eq_or_lt with e | e
    · rwa [← e]
    exact base.trans (step _ _ ((center_edge hj).mpr (.inr ⟨e, hvi.2⟩)) hc hv)
  exact (all a ha).symm.trans (all b hb)

private theorem second_connected {S : Finset ℕ} (hb : center n rs.length ∉ S)
    (ha : Ico n (center n rs.length) ⊆ S) (hu : center n rs.length < 2 * half n k rs.length) :
    ConstantOn (links n k rs) (range (2 * half n k rs.length) \ S) := by
  intro P step a ha' b hb'
  have all (x : ℕ) (hx : x ∈ range (2 * half n k rs.length) \ S) :
      P (center n rs.length) ↔ P x := by
    by_cases he : center n rs.length = x
    · rw [he]
    refine step _ _ (mem_links.mpr (.inr ⟨rfl, ?_⟩)) (mem_sdiff.mpr ⟨mem_range.mpr hu, hb⟩) hx
    obtain ⟨h, h'⟩ := mem_sdiff.mp hx
    exact or_iff_not_imp_left.mpr fun hn => ⟨lt_of_le_of_ne (le_of_not_gt fun hlt =>
      h' (ha (mem_Ico.mpr ⟨le_of_not_gt hn, hlt⟩))) he, mem_range.mp h⟩
  exact (all a ha').symm.trans (all b hb')

private theorem count {s : Finset ℕ} (hs : s ⊆ range n) (m : ℕ) :
    (s ∪ Ico n (center n m)).card = s.card + m * (n + 2) := by
  rw [card_union_of_disjoint, Nat.card_Ico, center, Nat.add_sub_cancel_left]
  exact disjoint_left.mpr fun _ hx hy => (mem_range.mp (hs hx)).not_ge (mem_Ico.mp hy).1

private theorem feasible_iff (ho : Ordered n es) :
    CutIntoConnectedComponentsBoundedSizeFeasible (target n k es) ↔
      ∃ s ⊆ range n, s.card = k ∧ ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s := by
  have hm : 0 < (rows n es).length := by simp [rows]
  obtain ⟨hl, hu⟩ := bounds n k hm
  unfold target
  rw [balanced_iff (by omega) hu]
  constructor
  · rintro ⟨S, hS, hb, hs, hc, hd⟩
    have hv := valid_rows ho
    have eq := forced hv hm hS hb hs hc hd
    have ha : Ico n (center n (rows n es).length) ⊆ S := eq.symm ▸ subset_union_right
    refine ⟨S ∩ range n, inter_subset_right, ?_, fun e he => ?_⟩
    · have h := congrArg Finset.card eq
      rw [count inter_subset_right] at h
      unfold half at hs
      omega
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
      have hj : ([e.1, e.2], i + 1) ∈ (rows n es).zipIdx := by
        apply List.mem_zipIdx_iff_getElem?.mpr
        simp [rows, hi]
      obtain ⟨v, hv', hvs⟩ := hit hv hc ha hj (Nat.succ_pos _)
      have hvin := mem_inter.mpr ⟨hvs, mem_range.mpr ((hv _ (indexed hj).2).2 v hv')⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl
      · exact Or.inl hvin
      · exact Or.inr hvin
  · rintro ⟨s, hs, hk, hh⟩
    have hne : center n (rows n es).length ∉ s ∪ Ico n (center n (rows n es).length) := by
      simp only [mem_union, mem_Ico, lt_self_iff_false, and_false, or_false]
      exact fun h => (mem_range.mp (hs h)).not_ge (Nat.le_add_right _ _)
    refine ⟨_, ?_, hne, ?_, first_connected hs hh k, second_connected hne subset_union_right hu⟩
    · intro x hx
      apply mem_range.mpr
      rcases mem_union.mp hx with h | h
      · exact (mem_range.mp (hs h)).trans (by omega)
      · exact (mem_Ico.mp h).2.trans hu
    · rw [count hs, hk, half, add_comm]

private theorem cover_iff {bits : List Bool} (hb : bits.length = (pairs n).length) :
    (∃ t : Finset (Fin n), t.card = k ∧ (toGraph n bits).IsVertexCover (t : Set (Fin n))) ↔
      ∃ s ⊆ range n, s.card = k ∧ ∀ e ∈ edgesOfBits n bits, e.1 ∈ s ∨ e.2 ∈ s := by
  constructor
  · rintro ⟨t, ht, hc⟩
    refine ⟨t.map Fin.valEmbedding, ?_, by rwa [card_map], fun e he => ?_⟩
    · intro x hx
      obtain ⟨v, _, rfl⟩ := mem_map.mp hx
      exact mem_range.mpr v.isLt
    obtain ⟨hu, hv⟩ := edge_increasing he
    have ha : (toGraph n bits).Adj ⟨e.1, hu.trans hv⟩ ⟨e.2, hv⟩ :=
      ⟨fun eq => hu.ne (congrArg Fin.val eq), (mem_edges hb hu hv).mp he⟩
    rcases hc ha with h | h
    · exact .inl (mem_map.mpr ⟨_, h, rfl⟩)
    · exact .inr (mem_map.mpr ⟨_, h, rfl⟩)
  · rintro ⟨s, hs, hk, hh⟩
    refine ⟨s.attachFin (n := n) (fun _ h => mem_range.mp (hs h)), by simpa, ?_⟩
    have ordered (u v : Fin n) (h : u < v) (ha : (toGraph n bits).Adj u v) :
        u.val ∈ s ∨ v.val ∈ s := hh _ ((mem_edges hb h v.isLt).mpr ha.2)
    intro u v ha
    simp only [mem_coe, mem_attachFin]
    rcases lt_or_gt_of_ne ha.ne with h | h
    · exact ordered u v h ha
    · exact (ordered v u h ha.symm).symm

-- Reuse the pair-bit parser and its ordered edge list. The fourth field (a
-- density threshold) is irrelevant. Invalid input asks for one of zero vertices.
private abbrev Fields := ℕ × Edges × ℕ × ℕ

private def parse (x : List Bool) : Fields :=
  (bitDecode (α := Fields) (cliqueToDensest x)).elim (0, [], 1, 0) id

private def convert (x : List Bool) := target (parse x).1 (parse x).2.2.1 (parse x).2.1

private theorem parse_spec (x : List Bool) :
    (parse x = (0, [], 1, 0) ∧ vertexCoverDec x = false) ∨
    ∃ k n bits, x = encodeKG k n bits ∧ bits.length = (pairs n).length ∧
      parse x = (n, edgesOfBits n bits, k, k.choose 2) := by
  have bad (h : cliqueToDensest x = []) : parse x = (0, [], 1, 0) := by rw [parse, h]; rfl
  rcases hx : decodeKG x with _ | ⟨k, n, bits⟩
  · exact .inl ⟨bad (by simp [cliqueToDensest, hx]), kgDec_of_decodeKG_eq_none hx⟩
  obtain rfl := decodeKG_eq_some_iff.mp hx
  by_cases hb : bits.length = (pairs n).length
  · exact .inr ⟨k, n, bits, rfl, hb, by simp [parse, cliqueToDensest, hb, bitDecode_bitEncode]⟩
  · exact .inl ⟨bad (by simp [cliqueToDensest, hb]), Bool.eq_false_iff.mpr
      (fun h => hb (kgDec_encodeKG_eq_true.mp h).1)⟩

private theorem correct (x : List Bool) :
    vertexCoverDec x = cutIntoConnectedComponentsBoundedSizeDec (bitEncode (convert x)) := by
  have spec {n k : ℕ} {es : Edges} (ho : Ordered n es) :
      cutIntoConnectedComponentsBoundedSizeDec (bitEncode (target n k es)) = true ↔
        ∃ s ⊆ range n, s.card = k ∧ ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s := by
    have hw : WellFormed (target n k es) :=
      wellFormed (valid_rows ho) (by simp [rows]) k
    simp only [cutIntoConnectedComponentsBoundedSizeDec, bitDecode_bitEncode, decide_eq_true_eq,
      hw, true_and, feasible_iff ho]
  rw [Bool.eq_iff_iff, convert]
  rcases parse_spec x with ⟨hp, h⟩ | ⟨k, n, bits, rfl, hb, hp⟩
  · rw [hp, h, spec (n := 0) (es := []) (by simp [Ordered])]
    simp
  · rw [hp, spec (n := n) (es := edgesOfBits n bits) (fun _ he => edge_increasing he),
      vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb, cover_iff hb]

private theorem poly_parse : PolyRaw parse := by
  have hc : PolyCanonical Fields := by
    repeat' first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  have hd : FrameLoop.PolyDecodable Fields := by
    repeat' first
      | exact FrameLoop.polyDecodable_nat
      | apply FrameLoop.polyDecodable_prod
      | apply FrameLoop.polyDecodable_list
  exact PolyRaw.of_bits
    (Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest.comp
      (PolyRaw.decodeElim hc hd PolyRaw.id (0, [], 1, 0)))

private theorem poly_star {α : Type} [BitstringEncoding α] {c l : α → ℕ} {xs : α → List ℕ}
    (hc : PolyRaw c) (hl : PolyRaw (fun x => List.range (l x))) (hx : PolyRaw xs) :
    PolyRaw (fun x => star (c x) (l x) (xs x)) := by
  have ht := PolyRaw.listMap (f := fun x j => c x + 1 + j) hl
    ((PolyRaw.fst.comp (hc.comp PolyRaw.succ)).natAdd PolyRaw.snd)
  exact PolyRaw.listMap (f := fun x j => (c x, j)) (hx.append ht)
    ((PolyRaw.fst.comp hc).pair PolyRaw.snd)

-- The two unary fields and the number of edges are bounded by the original
-- input length (plus one for the fallback), not by their binary encodings.
private theorem poly_convert : PolyRaw convert := by
  let n := fun x => (parse x).1
  let k := fun x => (parse x).2.2.1
  let rs := fun x => rows (n x) (parse x).2.1
  have size (x : List Bool) : n x ≤ (bitEncode x).length ∧ k x ≤ (bitEncode x).length + 1 ∧
      (rs x).length ≤ (bitEncode x).length + 1 := by
    have he := PolyRaw.length_le_encode_list x
    rcases parse_spec x with ⟨hp, _⟩ | ⟨k', n', bits, rfl, hb, hp⟩
    · simp [rs, rows, n, k, hp]
    · have h := (edges_sublist n' bits).length_le
      simp only [rs, rows, n, k, hp, List.length_cons, List.length_map]
      simp only [encodeKG, List.length_append, List.length_replicate, List.length_cons] at he ⊢
      omega
  have hn : PolyRaw n := poly_parse.comp PolyRaw.fst
  have hk : PolyRaw k := poly_parse.comp (PolyRaw.snd_snd.comp PolyRaw.fst)
  have he := poly_parse.comp PolyRaw.snd_fst
  have hr := hn.range Polynomial.X fun x => by simpa using (size x).1
  have hrows : PolyRaw rs := hr.cons (PolyRaw.listMap (f := fun _ e => [e.1, e.2]) he
    (PolyRaw.snd_fst.cons PolyRaw.snd_snd.singleton))
  have hm := hrows.comp PolyRaw.length
  have hw := hn.natAdd (PolyRaw.const 2)
  have hK : PolyRaw (fun x => half (n x) (k x) (rs x).length) := (hm.natMul hw).natAdd hk
  have hN := (PolyRaw.const 2).natMul hK
  have hb : PolyRaw (fun x => center (n x) (rs x).length) := hn.natAdd (hm.natMul hw)
  have hl := (hn.comp PolyRaw.succ).range (Polynomial.X + 1) fun x => by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.succ_le_succ (size x).1
  have hlast := (hN.natSub (hb.comp PolyRaw.succ)).range
    (Polynomial.C 2 * ((Polynomial.X + 1) * (Polynomial.X + Polynomial.C 2) +
      (Polynomial.X + 1))) fun x => by
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one, half]
        obtain ⟨h₁, h₂, h₃⟩ := size x
        apply (Nat.sub_le _ _).trans
        gcongr
  refine hN.pair ((PolyRaw.append ?_ (poly_star hb hlast hr)).pair hK)
  refine PolyRaw.listFlatMapIdx (f := fun x p => star (center (n x) p.2) (n x + 1) p.1) hrows ?_
  exact poly_star ((PolyRaw.fst.comp hn).natAdd (PolyRaw.snd_snd.natMul (PolyRaw.fst.comp hw)))
    (PolyRaw.fst.comp hl) PolyRaw.snd_fst

/-- **SAT reduces to CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1982), problem [6] (Frieze); Dyer and Frieze
(1985), Theorem 2.2. -/
public theorem satDec_polyManyOneRed_cutIntoConnectedComponentsBoundedSize :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cutIntoConnectedComponentsBoundedSizeDec := by
  refine (satDec_polyManyOneRed_cliqueDec.trans
    (cliqueDec_polyManyOneRed_indSetDec.trans indSetDec_polyManyOneRed_vertexCoverDec)).trans ?_
  exact ⟨fun x => bitEncode (convert x), poly_convert.isPolyTime.comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, correct⟩

end MetaMathlibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize
