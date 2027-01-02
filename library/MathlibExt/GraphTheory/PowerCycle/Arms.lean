/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PowerCycle.Forest

/-!
# Private arms at the ends of a switch

Search first with both endpoints allowed. The second search avoids the spine of the
first one. If the spine meets a first-level mark, remove that whole level and test the
closed neighborhood against the second level instead. Otherwise a second-level mark
on the spine is just another forbidden contact.
-/

@[expose] public section

-- Arm and exception sizes involve powers through 5000.
set_option exponentiation.threshold 5000

open Finset SimpleGraph

namespace MathlibExt.GraphTheory.PowerCycle

variable {V : Type*} {G : SimpleGraph V} {X Y C H A B R P U Z : Finset V}
  {a b v : V} {k y n D N : ℕ} {e : ℝ}

/-- A switch in `X` with disjoint rooted arms of size `y^1000` and radius at most
`4y^30`, meeting its cycle reservation only at their own roots. The reservation has
at most `y^10` vertices and the shorter route uses at most `y^10` edges. -/
structure Device (G : SimpleGraph V) (X : Finset V) (y : ℕ) where
  a : V
  b : V
  k : ℕ
  C : Finset V
  A : Finset V
  B : Finset V
  switch : Switch G C a b k
  cost : k ≤ y ^ 10
  small : C.card ≤ y ^ 10
  cycle : C ⊆ X
  left : A ⊆ X
  right : B ⊆ X
  first : Rooted G A a (4 * y ^ 30)
  last : Rooted G B b (4 * y ^ 30)
  sizeA : A.card = y ^ 1000
  sizeB : B.card = y ^ 1000
  dis : Disjoint A B
  meetA : ∀ u ∈ A, u ∈ C → u = a
  meetB : ∀ u ∈ B, u ∈ C → u = b

variable [DecidableEq V]

private theorem pair_cover (h : Thin G X C k) (a b : V) (i : ℕ) :
    ∃ F : Finset V, F.card ≤ 2 * (k * (i + 1)) ∧
      ∀ z ∈ C, (∃ r ∈ ({a, b} : Finset V), Reach G X r z i) → z ∈ F := by
  obtain ⟨F, hF, hf⟩ := h a i
  obtain ⟨K, hK, hk⟩ := h b i
  refine ⟨F ∪ K, (card_union_le _ _).trans (by omega), ?_⟩
  rintro z hz ⟨r, hr, p⟩
  rw [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact mem_union_left _ (hf _ hz p)
  · exact mem_union_right _ (hk _ hz p)

omit [DecidableEq V] in
private theorem star (h : A ⊆ Y) (hy : 10000 ≤ y) (hs : (Y.card ≤ A.card + 20 * y ^ 1000))
    (ha : a ∈ A) (hv : Reach G A a v (y ^ 30)) (hd : y ^ 5000 ≤ (nbr G Y v).card) :
    ∃ B ⊆ A, B.card = y ^ 1000 ∧ Rooted G B a (y ^ 30 + 1) := by
  classical
  have sub : nbr G Y v ⊆ layer G A {a} (y ^ 30 + 1) ∪ (Y \ A) := by
    intro z hz
    obtain ⟨hzY, adj⟩ := mem_nbr.mp hz
    by_cases hzA : z ∈ A
    · exact mem_union_left _ (mem_layer.mpr ⟨hzA, a, by simp, hv.step adj hzA⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hzY, hzA⟩)
  have ge := (hd.trans (card_le_card sub)).trans (card_union_le _ _)
  have loss := card_sdiff_add_card_eq_card h
  have hp : 0 < y := by omega
  have hb := Nat.mul_le_mul_left (y ^ 1000) (by omega : 21 ≤ y)
  rw [← pow_succ] at hb
  have hb' := hb.trans (Nat.pow_le_pow_right hp (by decide : 1001 ≤ 5000))
  rw [mul_comm] at hb'
  obtain ⟨B, hB, e, p⟩ := (rooted_layer G ha (y ^ 30 + 1)).trim
    (show 0 < y ^ 1000 by positivity) (by omega)
  exact ⟨B, fun _ g => (mem_layer.mp (hB g)).1, e, p⟩

private theorem first_search (t : Domain G X H y) (hs : Switch G C a b k)
    (hc : C ⊆ t.Y \ (t.E ∪ t.T)) (ht : Thin G (t.Y \ (t.E ∪ t.T)) C 4)
    (eq : A = t.Y \ (C \ {a, b})) : Search G A {a, b} t.Y t.E (t.E ∪ t.T) y := by
  have sub : A ⊆ t.Y := eq ▸ sdiff_subset
  have out (z) (hz : z ∈ t.Y \ A) : z ∈ C := by
    rw [eq] at hz
    obtain ⟨h, g⟩ := mem_sdiff.mp hz
    by_contra e
    exact g (mem_sdiff.mpr ⟨h, fun g => e (mem_sdiff.mp g).1⟩)
  refine ⟨sub, ?_, by simp, t.first, subset_union_left, ?_, ?_⟩
  · rw [eq, insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (hc hs.left)).1, by simp⟩,
      mem_sdiff.mpr ⟨(mem_sdiff.mp (hc hs.right)).1, by simp⟩⟩
  · exact Finset.disjoint_left.mpr fun z g e =>
      (mem_sdiff.mp (hc (out z g))).2 (mem_union_left _ e)
  · intro i U clean
    obtain ⟨F, hf, reach⟩ := pair_cover ht a b (i + 1)
    refine ⟨F, by omega, ?_⟩
    intro x hx z hz adj
    obtain ⟨r, hr, p⟩ := clean x hx
    exact reach z (out _ hz) ⟨r, hr, (p.mono (sdiff_subset_sdiff sub Subset.rfl) le_rfl).step
      adj (hc (out _ hz))⟩

private theorem second_search (t : Domain G X H y) (hs : Switch G C a b k)
    (hc : C ⊆ t.Y \ (t.E ∪ t.T)) (ht : Thin G (t.Y \ (t.E ∪ t.T)) C 4)
    (eq : A = t.Y \ (C \ {a, b})) (hp : Thin G A P 2) (hb : b ∉ P)
    (hd : Disjoint P t.E ∨ Disjoint P t.T) (hB : B = t.Y \ ((C \ {b}) ∪ P)) :
    ∃ U ⊆ B, ∃ Y E, Search G U {b} Y E (t.E ∪ t.T) y := by
  have root := hc hs.right
  have hbY := (mem_sdiff.mp root).1
  have hbB : b ∈ B := by rw [hB]; exact mem_sdiff.mpr ⟨hbY, by simp [hb]⟩
  have sub : B ⊆ A := by
    rw [hB, eq]
    intro u hu
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hu ⊢
    tauto
  have one (Y E : Finset V) (hy : Y ⊆ t.Y) (hby : b ∈ Y) (hg : Growth G Y E y)
      (he : E ⊆ t.E ∪ t.T) (hpe : Disjoint P E) : Search G (B ∩ Y) {b} Y E (t.E ∪ t.T) y := by
    have out (z) (hz : z ∈ Y \ (B ∩ Y)) : z ∈ C ∨ z ∈ P := by
      obtain ⟨hzY, hz'⟩ := mem_sdiff.mp hz
      by_contra! g
      apply hz'
      rw [hB]
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hy hzY, by simp [g.1, g.2]⟩, hzY⟩
    refine ⟨inter_subset_right, singleton_subset_iff.mpr (mem_inter.mpr ⟨hbB, hby⟩),
      by simp, hg, he, Finset.disjoint_left.mpr ?_, ?_⟩
    · intro z hz hze
      rcases out z hz with g | g
      · exact (mem_sdiff.mp (hc g)).2 (he hze)
      exact Finset.disjoint_left.mp hpe g hze
    · intro i U clean
      obtain ⟨F, hF, reachC⟩ := ht b (i + 1)
      obtain ⟨K, hK, reachP⟩ := hp b (i + 1)
      refine ⟨F ∪ K, (card_union_le _ _).trans (by omega), ?_⟩
      intro x hx z hz adj
      obtain ⟨r, hr, p⟩ := clean x hx
      have e := mem_singleton.mp hr
      subst r
      by_cases hzC : z ∈ C
      · have hsub : (B ∩ Y) \ (t.E ∪ t.T) ⊆ t.Y \ (t.E ∪ t.T) :=
          sdiff_subset_sdiff (inter_subset_right.trans hy) Subset.rfl
        exact mem_union_left _ (reachC _ hzC ((p.mono hsub le_rfl).step adj (hc hzC)))
      have hzA : z ∈ A := by
        rw [eq]
        exact mem_sdiff.mpr ⟨hy (mem_sdiff.mp hz).1, by simp [hzC]⟩
      have ss : (B ∩ Y) \ (t.E ∪ t.T) ⊆ A := sdiff_subset.trans (inter_subset_left.trans sub)
      exact mem_union_right _ (reachP _ ((out z hz).resolve_left hzC)
        ((p.mono ss le_rfl).step adj hzA))
  -- Use the first pool whenever its marks are absent from the spine. A visible
  -- second-level mark on the spine is then charged as a contact, not deleted.
  rcases hd with h | h
  · exact ⟨_, inter_subset_left, _, _, one t.Y t.E Subset.rfl hbY t.first subset_union_left h⟩
  have hb' : b ∈ t.Y \ t.E := mem_sdiff.mpr ⟨hbY, fun g => (mem_sdiff.mp root).2
    (mem_union_left _ g)⟩
  exact ⟨_, inter_subset_left, _, _, one (t.Y \ t.E) t.T sdiff_subset hb' t.second
    subset_union_right h⟩

private theorem second_arm (t : Domain G X H y) (hy : 10000 ≤ y) (hn : X.card < 2 ^ (y ^ 2))
    (hs : Switch G C a b k) (hc : C ⊆ t.Y \ (t.E ∪ t.T)) (ht : Thin G (t.Y \ (t.E ∪ t.T)) C 4)
    (hsz : C.card ≤ y ^ 10) (eq : A = t.Y \ (C \ {a, b})) (hp : Thin G A P 2)
    (hb : b ∉ P) (hd : Disjoint P t.E ∨ Disjoint P t.T) (hP : P.card ≤ 4 * (y ^ 30 + 1)) :
    ∃ B ⊆ A, Rooted G B b (y ^ 30 + 1) ∧ B.card = y ^ 1000 ∧ Disjoint B P := by
  let K := t.Y \ ((C \ {b}) ∪ P)
  have sub : K ⊆ A := by
    rw [eq]
    intro u hu
    simp only [K, mem_sdiff, mem_union, mem_insert, mem_singleton] at hu ⊢
    tauto
  have dis : Disjoint K P := Finset.disjoint_left.mpr fun _ g h =>
    (mem_sdiff.mp g).2 (mem_union_right _ h)
  have hK : K ⊆ t.Y := sdiff_subset
  obtain ⟨U, hU, Y, E, search⟩ := second_search t hs hc ht eq hp hb hd (B := K) rfl
  have root := singleton_subset_iff.mp search.roots
  have hX := hU.trans (hK.trans (t.sub.trans sdiff_subset))
  have pos : 0 < y := by omega
  by_cases clear : Disjoint (layer G U {b} (y ^ 30)) (t.E ∪ t.T)
  · have ge := search.large pos ((card_le_card hX).trans_lt hn) clear
    have low := (Nat.pow_le_pow_right pos (by decide : 1000 ≤ 2100)).trans ge.le
    obtain ⟨B, hB, sz, hr⟩ := (rooted_layer G root (y ^ 30)).trim (by positivity) low
    have k : B ⊆ K := fun _ g => hU (mem_layer.mp (hB g)).1
    exact ⟨B, k.trans sub, ⟨hr.1, fun u g => (hr.2 u g).mono Subset.rfl (by omega)⟩,
      sz, dis.mono_left k⟩
  · obtain ⟨z, hz, mark⟩ := Finset.not_disjoint_iff.mp clear
    obtain ⟨hzU, r, hr, route⟩ := mem_layer.mp hz
    have := mem_singleton.mp hr
    subst r
    have size : t.Y.card ≤ K.card + 20 * y ^ 1000 := by
      have bound := (card_le_card_sdiff_add_card (s := t.Y) (t := (C \ {b}) ∪ P)).trans
        (Nat.add_le_add_left (card_union_le _ _) _)
      have small := (card_le_card (sdiff_subset : C \ {b} ⊆ C)).trans hsz
      have := Nat.pow_le_pow_right pos (by decide : 10 ≤ 1000)
      have := Nat.pow_le_pow_right pos (by decide : 30 ≤ 1000)
      have := Nat.one_le_pow 1000 _ pos
      unfold K
      omega
    obtain ⟨B, hB, sz, hr⟩ := star hK hy size (hU root) (route.mono hU le_rfl)
      (t.marked z (hK (hU hzU)) mark)
    exact ⟨B, hB.trans sub, hr, sz, dis.mono_left hB⟩

private theorem hit_arms (t : Domain G X H y) (hy : 10000 ≤ y) (hn : X.card < 2 ^ (y ^ 2))
    (hs : Switch G C a b k) (hc : C ⊆ t.Y \ (t.E ∪ t.T)) (ht : Thin G (t.Y \ (t.E ∪ t.T)) C 4)
    (hsz : C.card ≤ y ^ 10) (eq : A = t.Y \ (C \ {a, b})) (hv : v ∈ t.E ∪ t.T)
    (p : G.Walk a v) (hl : p.length ≤ y ^ 30)
    (sp : ∀ z ∈ p.support, z ∈ A ∧ (z ∈ t.E ∪ t.T → z = v))
    (opt : ∀ i, v ∈ layer G A {a, b} i → p.length ≤ i) :
    Separate G A a b (y ^ 1000) (3 * (y ^ 30 + 1)) := by
  let P := p.support.toFinset
  have hvA := (sp _ p.end_mem_support).1
  have stay (z) (hz : z ∈ p.support) := (sp z hz).1
  have hp : Thin G A P 2 := thin_path p stay fun i g =>
    opt i (mem_layer.mpr ⟨hvA, a, by simp, g⟩)
  have hb : b ∉ P := by
    intro g
    have h := List.mem_toFinset.mp g
    have bound := opt _ (mem_layer.mpr ⟨hvA, b, by simp,
      (show Reach G A b v (p.dropUntil b h).length from ⟨_, le_rfl,
        fun _ e => stay _ (p.support_dropUntil_subset_support h e)⟩)⟩)
    have len := congrArg Walk.length (p.take_spec h)
    rw [Walk.length_append] at len
    exact hs.ne (Walk.length_eq_zero_iff.mp (show (p.takeUntil b h).length = 0 by omega)).eq
  have hd : Disjoint P t.E ∨ Disjoint P t.T := by
    by_cases g : v ∈ t.E
    · right
      apply Finset.disjoint_left.mpr
      intro z hz hzt
      have h := (sp z (List.mem_toFinset.mp hz)).2 (mem_union_right _ hzt)
      exact Finset.disjoint_left.mp t.disjoint g (h ▸ hzt)
    left
    exact Finset.disjoint_left.mpr fun z hz hze =>
      g ((sp z (List.mem_toFinset.mp hz)).2 (mem_union_left _ hze) ▸ hze)
  have sz : P.card ≤ 4 * (y ^ 30 + 1) := by
    have hl' := p.support.toFinset_card_le
    rw [Walk.length_support] at hl'
    unfold P
    omega
  obtain ⟨B, sub, hr, size, dis⟩ := second_arm t hy hn hs hc ht hsz eq hp hb hd sz
  have incl : A ⊆ t.Y := by rw [eq]; exact sdiff_subset
  have f (z) (hz : z ∈ p.support) : z ∈ A \ B :=
    mem_sdiff.mpr ⟨stay z hz, Finset.disjoint_left.mp dis.symm (List.mem_toFinset.mpr hz)⟩
  have bound : t.Y.card ≤ (A \ B).card + 20 * y ^ 1000 := by
    have h₁ := card_le_card_sdiff_add_card (s := t.Y) (t := C \ {a, b})
    rw [← eq] at h₁
    have h₂ := (card_le_card (sdiff_subset : C \ {a, b} ⊆ C)).trans hsz
    have h₃ := card_sdiff_add_card_eq_card sub
    have := Nat.pow_le_pow_right (show 0 < y by omega) (by decide : 10 ≤ 1000)
    omega
  obtain ⟨D, hD, sd, rd⟩ := star (sdiff_subset.trans incl) hy bound (f _ p.start_mem_support)
    ⟨p, hl, f⟩ (t.marked v (incl hvA) hv)
  exact ⟨D, hD.trans sdiff_subset, B, sub, sd, size,
    ⟨rd.1, fun u g => (rd.2 u g).mono Subset.rfl (by omega)⟩,
    ⟨hr.1, fun u g => (hr.2 u g).mono Subset.rfl (by omega)⟩,
    Finset.disjoint_left.mpr fun _ g => (mem_sdiff.mp (hD g)).2⟩

private theorem arms (t : Domain G X H y) (hy : 10000 ≤ y) (hn : X.card < 2 ^ (y ^ 2))
    (hs : Switch G C a b k) (hc : C ⊆ t.Y \ (t.E ∪ t.T)) (ht : Thin G (t.Y \ (t.E ∪ t.T)) C 4)
    (hsz : C.card ≤ y ^ 10) (eq : A = t.Y \ (C \ {a, b})) :
    Separate G A a b (y ^ 1000) (3 * (y ^ 30 + 1)) := by
  have hr := first_search t hs hc ht eq
  have pos : 0 < y := by omega
  have flip : ({a, b} : Finset V) = {b, a} := by ext; simp [or_comm]
  have eq' : A = t.Y \ (C \ {b, a}) := by rw [← flip, eq]
  by_cases h : Disjoint (layer G A {a, b} (y ^ 30)) (t.E ∪ t.T)
  · have sub := hr.sub.trans (t.sub.trans sdiff_subset)
    have big := hr.large pos ((card_le_card sub).trans_lt hn) h
    have hb : 8 * (y ^ 1000) ^ 2 ≤ y ^ 2100 := by
      rw [← pow_mul, mul_comm]
      apply (Nat.mul_le_mul_left _ (by omega : 8 ≤ y)).trans
      rw [← pow_succ]
      exact Nat.pow_le_pow_right pos (by decide)
    obtain ⟨x, z, orient, P, hP, hz, thin, sep⟩ :=
      protect_one hs.ne (by positivity) (hb.trans big.le)
    have hd : Disjoint P t.E := (h.mono_left hP).mono_right subset_union_left
    have size : P.card ≤ 4 * (y ^ 30 + 1) := by
      obtain ⟨F, hf, reach⟩ := pair_cover thin a b (y ^ 30)
      have sub : P ⊆ F := fun u g => reach u g (mem_layer.mp (hP g)).2
      have := card_le_card sub
      omega
    rcases orient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨B, hB, root, e, hd'⟩ := second_arm t hy hn hs hc ht hsz eq thin hz (.inl hd) size
      exact sep B hB root e hd'
    · obtain ⟨B, hB, root, e, hd'⟩ :=
        second_arm t hy hn hs.symm hc ht hsz eq' thin hz (.inl hd) size
      exact (sep B hB root e hd').symm
  · obtain ⟨r, hr', v, hv, p, hl, sp, opt⟩ := first_hit h
    rw [mem_insert, mem_singleton] at hr'
    rcases hr' with rfl | rfl
    · exact hit_arms t hy hn hs hc ht hsz eq hv p hl sp opt
    rw [flip] at opt
    exact (hit_arms t hy hn hs.symm hc ht hsz eq' hv p hl sp opt).symm

/-- For a minimum-order violation with a scale, deleting at most `y^2000` vertices
leaves a short switch with private arms on the remaining vertices. -/
theorem Minimal.device (h : Minimal G X N D e) (s : Scale N X.card D e)
    (hh : H.card ≤ s.y ^ 2000) : Nonempty (Device G (X \ H) s.y) := by
  obtain ⟨t⟩ := h.domain s hh
  obtain ⟨d, hd⟩ := h.colored
  have hX := t.sub.trans (sdiff_subset : X \ H ⊆ X)
  obtain ⟨C, hc, hs, ht, a, b, k, hk, sw⟩ := short_switch t.inhabited t.degree
    ((card_le_card (sdiff_subset.trans hX)).trans_lt s.log) d hd
  have hy := s.big
  have hp : 0 < s.y := by omega
  have small : 2 * s.y ^ 2 + 1 ≤ s.y ^ 10 := by
    have h₁ := Nat.one_le_pow 2 s.y hp
    have h₂ := Nat.mul_le_mul_left (s.y ^ 2) (by omega : 3 ≤ s.y)
    rw [← pow_succ] at h₂
    have := h₂.trans (Nat.pow_le_pow_right hp (by decide : 3 ≤ 10))
    omega
  obtain ⟨A, hA, B, hB, ea, eb, ha, hb, dis⟩ := arms t hy s.log sw hc ht (hs.trans small) rfl
  have radius : 3 * (s.y ^ 30 + 1) ≤ 4 * s.y ^ 30 := by
    have := Nat.le_self_pow (by decide : 30 ≠ 0) s.y
    omega
  refine ⟨⟨a, b, k, C, A, B, sw, by omega, hs.trans small, hc.trans (sdiff_subset.trans t.sub),
    hA.trans (sdiff_subset.trans t.sub), hB.trans (sdiff_subset.trans t.sub),
    ⟨ha.1, fun z g => (ha.2 z g).mono Subset.rfl radius⟩,
    ⟨hb.1, fun z g => (hb.2 z g).mono Subset.rfl radius⟩, ea, eb, dis, ?_, ?_⟩⟩
  · intro z hz hz'
    have ne : z ≠ b := fun e => Finset.disjoint_left.mp dis hz (e.symm ▸ hb.1)
    by_contra g
    exact (mem_sdiff.mp (hA hz)).2 (mem_sdiff.mpr ⟨hz', by simp [g, ne]⟩)
  · intro z hz hz'
    have ne : z ≠ a := fun e => Finset.disjoint_left.mp dis.symm hz (e.symm ▸ ha.1)
    by_contra g
    exact (mem_sdiff.mp (hB hz)).2 (mem_sdiff.mpr ⟨hz', by simp [g, ne]⟩)

end MathlibExt.GraphTheory.PowerCycle
