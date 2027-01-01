/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Charging

/-!
# Cleaving a test subtree

Removing from a locally dense test subtree the leaves below a few vertices on its `ℓ`-levels
keeps it locally dense, with a larger allowance: each `ℓ`-vertex loses at most as many completed
descendants as there are removed vertices among them.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

/- The count of the pruned subtree, `0` when it is empty. -/
def cntS (S : Finset X) (t : RTree X) (j : ℕ) : ℕ := (prune S t).elim 0 fun P => cnt P j

theorem cntS_node_succ (S : Finset X) (a : ℝ) (l : RTree X) (b : ℝ) (r : RTree X) (j : ℕ) :
    cntS S (.node a l b r) (j + 1) = cntS S l j + cntS S r j := by
  unfold cntS
  simp only [prune]
  rcases prune S l with _ | L <;> rcases prune S r with _ | R <;> simp [cnt]

theorem cntS_zero (S : Finset X) (t : RTree X) :
    cntS S t 0 = if (prune S t).isSome then 1 else 0 := by
  unfold cntS
  rcases prune S t with _ | P <;> simp [cnt_zero]

theorem isSome_of_cntS_pos {S : Finset X} {t : RTree X} {j : ℕ} (h : 0 < cntS S t j) :
    (prune S t).isSome := by
  unfold cntS at h
  rcases hp : prune S t with _ | P
  · rw [hp] at h; simp at h
  · rfl

variable (ℓ : ℕ)

/- Local density of the subtree pruned to `S`, read on the full tree. -/
def DenseT (℘ : ℕ) (S : Finset X) : ℕ → RTree X → Prop
  | _, .leaf _ => True
  | r, .node a l b t =>
      ((prune S (.node a l b t)).isSome → r = ℓ → 2 ^ ℓ - ℘ ≤ cntS S (.node a l b t) ℓ) ∧
        DenseT ℘ S (nextR ℓ r) l ∧ DenseT ℘ S (nextR ℓ r) t

theorem denseT_of_none {℘ : ℕ} {S : Finset X} :
    ∀ {r : ℕ} {t : RTree X}, prune S t = none → DenseT ℓ ℘ S r t
  | _, .leaf _, _ => trivial
  | r, .node a l b t, h => by
    have both : prune S l = none ∧ prune S t = none := by
      simp only [prune] at h
      rcases hL : prune S l with _ | L <;> rcases hT : prune S t with _ | T <;>
        rw [hL, hT] at h <;> simp at h
      exact ⟨rfl, rfl⟩
    obtain ⟨hl, ht⟩ := both
    exact ⟨fun hs => by rw [h] at hs; simp at hs, denseT_of_none hl, denseT_of_none ht⟩

/- **Density on the full tree**: the pruned subtree is dense exactly when the full tree is. -/
theorem denseT_iff {℘ : ℕ} {S : Finset X} :
    ∀ {r : ℕ} {t : RTree X} {P : RTreeU X}, prune S t = some P →
      (DenseOff ℓ ℘ r P ↔ DenseT ℓ ℘ S r t)
  | r, .leaf x, P, h => by
    simp only [prune] at h; split_ifs at h; cases h; simp [DenseOff, DenseT]
  | r, .node a l b t, P, h => by
    have hc : cntS S (.node a l b t) ℓ = cnt P ℓ := by simp [cntS, h]
    simp only [prune] at h
    rcases hL : prune S l with _ | L <;> rcases hT : prune S t with _ | T <;>
      rw [hL, hT] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;> subst h
    · have iT := denseT_iff (℘ := ℘) (r := nextR ℓ r) hT
      simp only [DenseOff, DenseT, hc, prune, hL, hT, Option.isSome_some, forall_true_left]
      rw [iT]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, denseT_of_none ℓ hL, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    · have iL := denseT_iff (℘ := ℘) (r := nextR ℓ r) hL
      simp only [DenseOff, DenseT, hc, prune, hL, hT, Option.isSome_some, forall_true_left]
      rw [iL]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, denseT_of_none ℓ hT⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
    · have iL := denseT_iff (℘ := ℘) (r := nextR ℓ r) hL
      have iT := denseT_iff (℘ := ℘) (r := nextR ℓ r) hT
      simp only [DenseOff, DenseT, hc, prune, hL, hT, Option.isSome_some, forall_true_left]
      rw [iL, iT]

theorem denseT_congr {℘ : ℕ} {S₁ S₂ : Finset X} :
    ∀ {r : ℕ} {t : RTree X}, (∀ x ∈ rtreeLeafset t, x ∈ S₁ ↔ x ∈ S₂) →
      (DenseT ℓ ℘ S₁ r t ↔ DenseT ℓ ℘ S₂ r t)
  | _, .leaf _, _ => Iff.rfl
  | r, .node a l b t, h => by
    have hl : ∀ x ∈ rtreeLeafset l, x ∈ S₁ ↔ x ∈ S₂ := fun x hx => h x (by
      simp only [mem_rtreeLeafset, RTree.leaves, List.map_append, List.mem_append] at hx ⊢
      left; simpa using hx)
    have ht : ∀ x ∈ rtreeLeafset t, x ∈ S₁ ↔ x ∈ S₂ := fun x hx => h x (by
      simp only [mem_rtreeLeafset, RTree.leaves, List.map_append, List.mem_append] at hx ⊢
      right; simpa using hx)
    have hp := prune_congr h (t := .node a l b t)
    have hc : cntS S₁ (.node a l b t) ℓ = cntS S₂ (.node a l b t) ℓ := by unfold cntS; rw [hp]
    simp only [DenseT, hp, hc, denseT_congr hl, denseT_congr ht]

/- The leaves below a position. -/
def belowR (t : RTree X) (c : List Bool) : Finset X := (rsub t c).elim ∅ rtreeLeafset

/- The leaves of `S` not below any of the positions in `K`. -/
def cutS (S : Finset X) (t : RTree X) (K : Finset (List Bool)) : Finset X :=
  S.filter fun x => ∀ c ∈ K, x ∉ belowR t c

/- The positions of `K` below the child on side `b`, read from that child. -/
def shiftK (b : Bool) (K : Finset (List Bool)) : Finset (List Bool) :=
  (K.filter fun c => c.head? = some b).image List.tail

theorem mem_shiftK {b : Bool} {K : Finset (List Bool)} {c : List Bool} :
    c ∈ shiftK b K ↔ b :: c ∈ K := by
  simp only [shiftK, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨d, ⟨hd, hh⟩, rfl⟩
    rcases d with _ | ⟨e, d⟩
    · simp at hh
    · simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; simpa using hd
  · intro h; exact ⟨b :: c, ⟨h, rfl⟩, rfl⟩

theorem cutS_child {S : Finset X} {a b : ℝ} {l t : RTree X}
    (hnd : (rtreeLeafset l ∩ rtreeLeafset t) = ∅) {K : Finset (List Bool)} (hK : [] ∉ K) :
    (∀ x ∈ rtreeLeafset l, x ∈ cutS S (.node a l b t) K ↔ x ∈ cutS S l (shiftK false K)) ∧
      (∀ x ∈ rtreeLeafset t, x ∈ cutS S (.node a l b t) K ↔ x ∈ cutS S t (shiftK true K)) := by
  have disj : ∀ x, x ∈ rtreeLeafset l → x ∉ rtreeLeafset t := fun x hl ht => by
    have : x ∈ rtreeLeafset l ∩ rtreeLeafset t := Finset.mem_inter.mpr ⟨hl, ht⟩
    rw [hnd] at this; simp at this
  have belowSub : ∀ (u : RTree X) (c : List Bool), belowR u c ⊆ rtreeLeafset u := by
    intro u c
    induction u generalizing c with
    | leaf y => rcases c with _ | ⟨d, c⟩ <;> simp [belowR, rsub]
    | node a' l' b' t' ihl iht =>
      rcases c with _ | ⟨d, c⟩
      · simp [belowR, rsub]
      · intro x hx
        cases d
        · have := ihl c (by simpa [belowR, rsub] using hx)
          simp only [mem_rtreeLeafset, RTree.leaves, List.map_append, List.mem_append] at this ⊢
          left; simpa using this
        · have := iht c (by simpa [belowR, rsub] using hx)
          simp only [mem_rtreeLeafset, RTree.leaves, List.map_append, List.mem_append] at this ⊢
          right; simpa using this
  constructor
  · intro x hx
    simp only [cutS, Finset.mem_filter]
    refine and_congr_right fun _ => ⟨fun h c hc => ?_, fun h c hc => ?_⟩
    · have := h (false :: c) (mem_shiftK.mp hc); simpa [belowR, rsub] using this
    · rcases c with _ | ⟨d, c⟩
      · exact absurd hc hK
      · cases d
        · have := h c (mem_shiftK.mpr hc); simpa [belowR, rsub] using this
        · intro hb
          exact disj x hx (belowSub t c (by simpa [belowR, rsub] using hb))
  · intro x hx
    simp only [cutS, Finset.mem_filter]
    refine and_congr_right fun _ => ⟨fun h c hc => ?_, fun h c hc => ?_⟩
    · have := h (true :: c) (mem_shiftK.mp hc); simpa [belowR, rsub] using this
    · rcases c with _ | ⟨d, c⟩
      · exact absurd hc hK
      · cases d
        · intro hb
          exact disj x (belowSub l c (by simpa [belowR, rsub] using hb)) hx
        · have := h c (mem_shiftK.mpr hc); simpa [belowR, rsub] using this

theorem cutS_subset (S : Finset X) (t : RTree X) (K : Finset (List Bool)) : cutS S t K ⊆ S :=
  Finset.filter_subset _ _

theorem prune_isSome_mono {S S' : Finset X} (h : S' ⊆ S) {t : RTree X}
    (hs : (prune S' t).isSome) : (prune S t).isSome := by
  by_contra hn
  have h1 : prune S t = none := by simpa using hn
  have h2 : prune S' t ≠ none := by intro h0; rw [h0] at hs; simp at hs
  rw [prune_eq_none_iff] at h1
  apply h2; rw [prune_eq_none_iff]
  ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hx hxt
  have : x ∈ S ∩ rtreeLeafset t := Finset.mem_inter.mpr ⟨h hx, hxt⟩
  rw [h1] at this; simp at this

theorem card_shift_le (K : Finset (List Bool)) (P : List Bool → Prop) [DecidablePred P] :
    ((shiftK false K).filter fun c => P (false :: c)).card +
      ((shiftK true K).filter fun c => P (true :: c)).card ≤ (K.filter P).card := by
  classical
  have h1 := Finset.card_image_of_injective ((shiftK false K).filter fun c => P (false :: c))
    (f := (false :: ·)) List.cons_injective
  have h2 := Finset.card_image_of_injective ((shiftK true K).filter fun c => P (true :: c))
    (f := (true :: ·)) List.cons_injective
  rw [← h1, ← h2, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun c hc => ?_
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, mem_shiftK] at hc ⊢
    rcases hc with ⟨d, ⟨hd, hp⟩, rfl⟩ | ⟨d, ⟨hd, hp⟩, rfl⟩
    · exact ⟨hd, hp⟩
    · exact ⟨hd, hp⟩
  · rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨d, -, rfl⟩ := h1
    obtain ⟨e, -, he⟩ := h2
    simp at he

/- **Cleaving keeps a test subtree dense.** Removing the leaves below positions on the `ℓ`-levels
(strictly below the root) keeps the subtree locally dense with allowance raised by the largest
number of removed positions among the completed descendants of one `ℓ`-vertex. -/
theorem cut_dense (hℓ : 1 ≤ ℓ) {℘ k : ℕ} (hk : ℘ + k + 1 ≤ 2 ^ ℓ) :
    ∀ (t : RTree X) (r : ℕ) (S : Finset X) (K : Finset (List Bool)),
      (rlabels t).Nodup → 1 ≤ r → r ≤ ℓ →
      DenseT ℓ ℘ S r t →
      (∀ c ∈ K, c.length % ℓ = r % ℓ ∧ (r ≤ c.length ∨ (r = ℓ ∧ c = []))) →
      (∀ p : List Bool, ((p = [] ∧ r = ℓ) ∨ (p.length % ℓ = r % ℓ ∧ r ≤ p.length)) →
        (K.filter fun c => p <+: c ∧ c.length = p.length + ℓ).card ≤ k) →
      DenseT ℓ (℘ + k) (cutS S t K) r t ∧
        (r = ℓ → (prune S t).isSome → [] ∉ K → (prune (cutS S t K) t).isSome) ∧
        ([] ∉ K → cntS S t r ≤ cntS (cutS S t K) t r + (K.filter fun c => c.length = r).card) := by
  intro t
  induction t with
  | leaf x =>
    intro r S K _ hr1 _ _ hcut _
    have keep : [] ∉ K → (x ∈ cutS S (.leaf x) K ↔ x ∈ S) := by
      intro hK
      simp only [cutS, Finset.mem_filter, and_iff_left_iff_imp]
      intro _ c hc hx
      rcases c with _ | ⟨d, c⟩
      · exact hK hc
      · simp [belowR, rsub] at hx
    refine ⟨trivial, fun _ hs hK => ?_, fun hK => ?_⟩
    · simp only [prune] at hs ⊢
      by_cases h1 : x ∈ S
      · simp [(keep hK).mpr h1]
      · simp [h1] at hs
    · unfold cntS; simp only [prune]
      by_cases h1 : x ∈ S
      · simp [h1, (keep hK).mpr h1]
      · simp [h1]
  | node a l b u ihl ihu =>
    intro r S K hnd hr1 hrℓ hD hcut hbud
    have hnd' : (rlabels l ++ rlabels u).Nodup := by
      rw [← leaves_node_map_fst a l b u]; exact hnd
    rw [List.nodup_append] at hnd'
    obtain ⟨hndl, hndu, hdisj⟩ := hnd'
    have hndc : rtreeLeafset l ∩ rtreeLeafset u = ∅ := by
      ext x
      simp only [Finset.mem_inter, mem_rtreeLeafset, Finset.notMem_empty, iff_false, not_and]
      intro hl hu; exact hdisj x hl x hu rfl
    by_cases hK0 : [] ∈ K
    · have hnone : prune (cutS S (.node a l b u) K) (.node a l b u) = none := by
        rw [prune_eq_none_iff]
        ext x
        simp only [Finset.mem_inter, cutS, Finset.mem_filter, Finset.notMem_empty, iff_false,
          not_and]
        intro ⟨_, hx⟩ hxl
        exact hx [] hK0 (by simpa [belowR, rsub] using hxl)
      exact ⟨denseT_of_none ℓ hnone, fun _ _ h => absurd hK0 h, fun h => absurd hK0 h⟩
    obtain ⟨hcl, hcu⟩ := cutS_child hndc hK0 (S := S) (a := a) (b := b)
    have hr' := nextR_mem hℓ hr1 hrℓ
    -- the next offset
    have hnext : (r = 1 ∧ nextR ℓ r = ℓ) ∨ (2 ≤ r ∧ nextR ℓ r = r - 1) := by
      unfold nextR; split_ifs with h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨by omega, rfl⟩
    -- the offsets agree modulo `ℓ` one level down
    have hnm : nextR ℓ r % ℓ = (r - 1) % ℓ := by
      rcases hnext with ⟨hr, hn⟩ | ⟨hr, hn⟩
      · rw [hn, Nat.mod_self, hr]; simp
      · rw [hn]
    have down : ∀ m : ℕ, (m + 1) % ℓ = r % ℓ → m % ℓ = nextR ℓ r % ℓ := by
      intro m hm
      rw [hnm]
      have : m + 1 ≡ (r - 1) + 1 [MOD ℓ] := by
        unfold Nat.ModEq; rw [show r - 1 + 1 = r by omega]; exact hm
      exact Nat.ModEq.add_right_cancel' 1 this
    have up : ∀ m : ℕ, m % ℓ = nextR ℓ r % ℓ → (m + 1) % ℓ = r % ℓ := by
      intro m hm
      rw [hnm] at hm
      have : m + 1 ≡ (r - 1) + 1 [MOD ℓ] := Nat.ModEq.add_right 1 hm
      unfold Nat.ModEq at this; rwa [show r - 1 + 1 = r by omega] at this
    have shcut : ∀ b' : Bool, ∀ c ∈ shiftK b' K, c.length % ℓ = nextR ℓ r % ℓ ∧
        (nextR ℓ r ≤ c.length ∨ (nextR ℓ r = ℓ ∧ c = [])) := by
      intro b' c hc
      obtain ⟨h1, h2⟩ := hcut _ (mem_shiftK.mp hc)
      simp only [List.length_cons, List.cons_ne_nil, and_false, or_false] at h1 h2
      have hm := down _ h1
      refine ⟨hm, ?_⟩
      rcases hnext with ⟨hr, hn⟩ | ⟨hr, hn⟩
      · rw [hn] at hm ⊢
        rw [Nat.mod_self] at hm
        rcases c with _ | ⟨d, c⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl (Nat.le_of_dvd (by simp) (Nat.dvd_of_mod_eq_zero hm))
      · rw [hn]; exact Or.inl (by omega)
    have shbud : ∀ b' : Bool, ∀ p : List Bool,
        ((p = [] ∧ nextR ℓ r = ℓ) ∨ (p.length % ℓ = nextR ℓ r % ℓ ∧ nextR ℓ r ≤ p.length)) →
        ((shiftK b' K).filter fun c => p <+: c ∧ c.length = p.length + ℓ).card ≤ k := by
      intro b' p hp
      have hp' : ((b' :: p = [] ∧ r = ℓ) ∨
          ((b' :: p).length % ℓ = r % ℓ ∧ r ≤ (b' :: p).length)) := by
        right
        simp only [List.length_cons]
        rcases hp with ⟨rfl, hn⟩ | ⟨h1, h2⟩
        · refine ⟨up 0 (by rw [hn, Nat.mod_self]; simp), ?_⟩
          rcases hnext with ⟨hr, _⟩ | ⟨hr, hn'⟩
          · simp [hr]
          · rw [hn'] at hn; omega
        · refine ⟨up _ h1, ?_⟩
          rcases hnext with ⟨hr, _⟩ | ⟨hr, hn'⟩ <;> omega
      refine le_trans ?_ (hbud _ hp')
      rw [← Finset.card_image_of_injective _ (f := (b' :: ·)) List.cons_injective]
      refine Finset.card_le_card fun c hc => ?_
      simp only [Finset.mem_image, Finset.mem_filter, mem_shiftK] at hc ⊢
      obtain ⟨d, ⟨hd, h1, h2⟩, rfl⟩ := hc
      exact ⟨hd, (List.cons_prefix_cons.mpr ⟨rfl, h1⟩), by simp [h2]; omega⟩
    obtain ⟨Al, Bl, Cl⟩ := ihl (nextR ℓ r) S (shiftK false K) hndl hr'.1 hr'.2 hD.2.1
      (shcut false) (shbud false)
    obtain ⟨Au, Bu, Cu⟩ := ihu (nextR ℓ r) S (shiftK true K) hndu hr'.1 hr'.2 hD.2.2
      (shcut true) (shbud true)
    set S' := cutS S (.node a l b u) K
    have pl : prune S' l = prune (cutS S l (shiftK false K)) l := prune_congr hcl
    have pu : prune S' u = prune (cutS S u (shiftK true K)) u := prune_congr hcu
    have cl' : ∀ j, cntS S' l j = cntS (cutS S l (shiftK false K)) l j := fun j => by
      unfold cntS; rw [pl]
    have cu' : ∀ j, cntS S' u j = cntS (cutS S u (shiftK true K)) u j := fun j => by
      unfold cntS; rw [pu]
    -- the count at the next `ℓ`-level, counted from this vertex
    have hC : cntS S (.node a l b u) r ≤ cntS S' (.node a l b u) r +
        (K.filter fun c => c.length = r).card := by
      obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + 1 := ⟨r - 1, by omega⟩
      rw [cntS_node_succ, cntS_node_succ, cl', cu']
      have hsplit := card_shift_le K (fun c => c.length = r0 + 1)
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hsplit
      rcases hnext with ⟨hr, hn⟩ | ⟨hr, hn⟩
      · have hr0 : r0 = 0 := by omega
        subst hr0
        -- the children are on the next `ℓ`-level
        have side : ∀ (v : RTree X) (b' : Bool), ((prune S v).isSome →
            [] ∉ shiftK b' K → (prune (cutS S v (shiftK b' K)) v).isSome) →
            cntS S v 0 ≤ cntS (cutS S v (shiftK b' K)) v 0 +
              ((shiftK b' K).filter fun c => c.length = 0).card := by
          intro v b' hB
          rw [cntS_zero, cntS_zero]
          by_cases h0 : [] ∈ shiftK b' K
          · have : 1 ≤ ((shiftK b' K).filter fun c => c.length = 0).card :=
              Finset.card_pos.mpr ⟨[], Finset.mem_filter.mpr ⟨h0, rfl⟩⟩
            split_ifs <;> omega
          · by_cases hs : (prune S v).isSome
            · simp only [hB hs h0, ite_true]; split_ifs; omega
            · simp [hs]
        have k1 := side l false (Bl hn)
        have k2 := side u true (Bu hn)
        omega
      · have hn' : nextR ℓ (r0 + 1) = r0 := by rw [hn]; rfl
        rw [hn'] at Cl Cu
        have n1 : [] ∉ shiftK false K := fun h => by
          have := (hcut _ (mem_shiftK.mp h)).2; simp at this; omega
        have n2 : [] ∉ shiftK true K := fun h => by
          have := (hcut _ (mem_shiftK.mp h)).2; simp at this; omega
        have := Cl n1
        have := Cu n2
        omega
    refine ⟨⟨fun hs hrl => ?_, (denseT_congr ℓ hcl).mpr Al, (denseT_congr ℓ hcu).mpr Au⟩,
      fun hrl hs _ => ?_, fun _ => hC⟩
    · have dens : 2 ^ ℓ - ℘ ≤ cntS S (.node a l b u) ℓ :=
        hD.1 (prune_isSome_mono (cutS_subset _ _ _) hs) hrl
      rw [hrl] at hC
      have bud : (K.filter fun c => c.length = ℓ).card ≤ k :=
        le_trans (Finset.card_le_card fun c hc => by
          simp only [Finset.mem_filter] at hc ⊢; exact ⟨hc.1, List.nil_prefix, by simp [hc.2]⟩)
          (hbud [] (Or.inl ⟨rfl, hrl⟩))
      have d2 : 2 ^ ℓ ≤ cntS S (.node a l b u) ℓ + ℘ := Nat.sub_le_iff_le_add.mp dens
      change 2 ^ ℓ - (℘ + k) ≤ cntS S' (.node a l b u) ℓ
      rw [Nat.sub_le_iff_le_add]
      omega
    · have dens : 2 ^ ℓ - ℘ ≤ cntS S (.node a l b u) ℓ := hD.1 hs hrl
      rw [hrl] at hC
      have bud : (K.filter fun c => c.length = ℓ).card ≤ k :=
        le_trans (Finset.card_le_card fun c hc => by
          simp only [Finset.mem_filter] at hc ⊢; exact ⟨hc.1, List.nil_prefix, by simp [hc.2]⟩)
          (hbud [] (Or.inl ⟨rfl, hrl⟩))
      have d2 : 2 ^ ℓ ≤ cntS S (.node a l b u) ℓ + ℘ := Nat.sub_le_iff_le_add.mp dens
      exact isSome_of_cntS_pos (j := ℓ) (by omega)

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
