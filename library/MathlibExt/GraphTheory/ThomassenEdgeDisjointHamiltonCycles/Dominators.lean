/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.ThomassenEdgeDisjointHamiltonCycles.Linkage
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Short lists at the ends of the connectors

For each direction use the same low-degree seeds in every round. The other vertices
of the lists are all distinct. Starting with a seed, repeatedly halve the set of
vertices still beating none of the list. This bounds the exceptional set in terms
of a degree lower bound for vertices outside the seeds, separately in each direction.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.TournamentPaths

open MathlibExt.GraphTheory.TournamentStrongConnectivityShared
open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted
open Finset

variable {n k r d H f : ℕ} {T : Fin n → Fin n → Prop}

/-- Use the given direction for `false` (entry) and its reverse for `true` (exit). -/
def orient {V : Type*} (R : V → V → Prop) : Bool → V → V → Prop
  | false => R
  | true => flip R

/-- A list written from the seed towards a distinguished connector terminal. -/
structure Arm (V : Type*) where
  /-- All vertices except the terminal, in order. -/
  body : List V
  /-- The vertex shared by the list and its connector. -/
  tip : V

/-- All vertices of the arm, ending at the terminal. -/
def Arm.full {V : Type*} (a : Arm V) : List V := a.body ++ [a.tip]

/-- A set of arms in each of `k` rounds, with `r` arms per direction. Each full list is
a simple directed chain in its orientation. Only the first vertex may be shared between
rounds. A full list has length at most `d + 1`. In each direction, outside `bad`, vertices beat
a member of every list in that orientation. The exceptional set has size at most `n / 16`;
outside the seeds, the degree in that direction exceeds `16` times the exceptional set
size plus `100 * H`. -/
structure Fans (T : Fin n → Fin n → Prop) (k r d H : ℕ) where
  /-- The two lists for each connector in each round. -/
  arm : Fin k → Bool × Fin r → Arm (Fin n)
  /-- The vertices used as seeds. -/
  seeds : Finset (Fin n)
  /-- The exceptional vertices for each direction. -/
  bad : Bool → Finset (Fin n)
  chain : ∀ j i, (arm j i).full.IsChain (orient T i.1)
  simple : ∀ j i, (arm j i).full.Nodup
  length : ∀ j i, (arm j i).full.length ≤ d + 1
  seed : ∀ j x, x ∈ seeds ↔ ∃ i, (arm j i).full.head? = some x
  tip : ∀ j i, (arm j i).tip ∉ seeds
  first : ∀ j i x, x ∈ (arm j i).full → x ∈ seeds → (arm j i).full.head? = some x
  unique : ∀ j i j' i' x, x ∈ (arm j i).full → x ∈ (arm j' i').full →
    i = i' ∧ (j = j' ∨ x ∈ seeds)
  good : ∀ j b v, v ∉ bad b → ∀ i, ∃ x ∈ (arm j (b, i)).full, orient T b v x
  few : ∀ b, 16 * (bad b).card ≤ n
  many : ∀ b v, v ∉ seeds → ∃ N : Finset (Fin n),
    16 * (bad b).card + 100 * H < N.card ∧ ∀ x ∈ N, orient T b v x

private theorem lowest (g : Fin n → ℕ) (W : Finset (Fin n)) (r : ℕ) (hr : r ≤ W.card) :
    ∃ S ⊆ W, S.card = r ∧ ∀ x ∈ S, ∀ y ∈ W, y ∉ S → g x ≤ g y := by
  induction r with
  | zero => exact ⟨∅, by simp⟩
  | succ r ih =>
    obtain ⟨S, hS, he, hsmall⟩ := ih (by omega)
    have hne : (W \ S).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hS]; omega)
    obtain ⟨x, hx, hmin⟩ := exists_min_image _ g hne
    obtain ⟨hw, hn⟩ := mem_sdiff.mp hx
    refine ⟨insert x S, insert_subset hw hS, by rw [card_insert_of_notMem hn, he], ?_⟩
    intro y hy z hz hnz
    have hzS := fun h => hnz (mem_insert_of_mem h)
    rcases mem_insert.mp hy with rfl | hy
    · exact hmin _ (mem_sdiff.mpr ⟨hz, hzS⟩)
    · exact hsmall _ hy _ hz hzS

private theorem seeds (g : Bool → Fin n → ℕ) (hr : 0 < r) (hn : 2 * r ≤ n)
    (h : ∀ b v, f ≤ g b v ∧ g b v ≤ n) :
    ∃ (s : Bool × Fin r → Fin n) (a : Bool → ℕ), Function.Injective s ∧
      (∀ b, f ≤ a b ∧ a b ≤ n) ∧ (∀ i, g i.1 (s i) ≤ a i.1) ∧
      ∀ b v, v ∉ univ.image s → a b ≤ g b v := by
  obtain ⟨L, _, hl, hL⟩ := lowest (g false) univ r (by rw [card_fin]; omega)
  obtain ⟨R, hR, he, hR'⟩ := lowest (g true) (univ \ L) r
    (by rw [card_sdiff_of_subset (subset_univ _), card_fin, hl]; omega)
  let S : Bool → Finset (Fin n) := fun b => if b then R else L
  have hs (b) : (S b).card = r := by cases b <;> assumption
  let e (b) := (Finset.equivFinOfCardEq (hs b)).symm
  let s (i : Bool × Fin r) := (e i.1 i.2).val
  have mem (b i) : s (b, i) ∈ S b := (e b i).property
  have sub (b) : S b ⊆ univ.image s := by
    intro x hx
    obtain ⟨i, hi⟩ := (e b).surjective ⟨x, hx⟩
    exact mem_image.mpr ⟨(b, i), mem_univ _, congrArg Subtype.val hi⟩
  have hne (b) : (S b).Nonempty := card_pos.mp (by rw [hs]; exact hr)
  choose w hw hm using fun b => exists_max_image (S b) (g b) (hne b)
  refine ⟨s, fun b => g b (w b), ?_, fun b => h _ _, fun i => hm _ _ (mem _ _), ?_⟩
  · rintro ⟨b, i⟩ ⟨c, j⟩ hij
    by_cases hbc : b = c
    · subst c
      have eq := (e b).injective (show e b i = e b j from Subtype.ext hij)
      rw [eq]
    have sep (i j) (hij : s (false, i) = s (true, j)) : False :=
      (mem_sdiff.mp (hR (mem true j))).2 (hij ▸ mem false i)
    cases b <;> cases c
    · contradiction
    · exact (sep _ _ hij).elim
    · exact (sep _ _ hij.symm).elim
    · contradiction
  · intro b v hv
    have ho (b) : v ∉ S b := fun h => hv (sub b h)
    cases b
    · exact hL _ (hw false) v (mem_univ _) (ho false)
    · exact hR' _ (hw true) v (mem_sdiff.mpr ⟨mem_univ _, ho false⟩) (ho true)

private theorem halve (ht : IsTournament T) (W : Finset (Fin n)) (d : ℕ) :
    ∃ l : List (Fin n), l.Nodup ∧ l.IsChain T ∧ l.length ≤ d ∧
      (∀ x ∈ l, x ∈ W) ∧ (W.Nonempty → 0 < d → l ≠ []) ∧
      ∃ E : Finset (Fin n), E.card ≤ W.card / 2 ^ d ∧
        ∀ v ∈ W, v ∉ l → v ∉ E → ∃ x ∈ l, T v x := by
  classical
  induction d generalizing W with
  | zero => exact ⟨[], by simp, by simp, le_rfl, by simp, by simp, W, by simp⟩
  | succ d ih =>
    by_cases h : W.Nonempty
    · obtain ⟨x, hx, hd⟩ := half_degree ht h
      obtain ⟨l, hn, hc, hl, hm, _, E, hE, hg⟩ := ih (W.filter (T x))
      refine ⟨x :: l, ?_, hc.cons ?_, Nat.succ_le_succ hl, ?_, by simp, E, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨fun he => ht.1 x (mem_filter.mp (hm _ he)).2, hn⟩
      · exact fun y hy => (mem_filter.mp (hm y (List.mem_of_mem_head? hy))).2
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact (mem_filter.mp (hm _ hy)).1
      · have hh := Nat.div_le_div_right (c := 2 ^ d)
          (show (W.filter (T x)).card ≤ W.card / 2 by omega)
        rw [Nat.div_div_eq_div_mul, pow_succ'] at *
        exact hE.trans hh
      · intro v hv hn he
        by_cases e : T v x
        · exact ⟨x, by simp, e⟩
        have hvx : T x v := (ht.2 x v (by rintro rfl; simp at hn)).mpr e
        obtain ⟨u, hu, hu'⟩ := hg v (mem_filter.mpr ⟨hv, hvx⟩)
          (fun h => hn (List.mem_cons_of_mem _ h)) he
        exact ⟨u, List.mem_cons_of_mem _ hu, hu'⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨[], by simp, by simp, by simp, by simp, by simp, ∅, by simp⟩

private noncomputable def Miss (T : Fin n → Fin n → Prop) (l : List (Fin n)) : Finset (Fin n) :=
  open Classical in univ.filter fun v => ¬ ∃ x ∈ l, T v x

private theorem extend_seed [DecidableRel T] (ht : IsTournament T) (hd : 0 < d)
    {v : Fin n} {a : ℕ} {F : Finset (Fin n)} (hv : v ∈ F) (hF : F.card ≤ 2 * H)
    (hlo : 2 * H < (univ.filter (T v)).card) (hhi : (univ.filter (T v)).card ≤ a)
    (hs : d ≤ H) :
    ∃ l : List (Fin n), l ≠ [] ∧ l.Nodup ∧ (v :: l).IsChain T ∧
      (Miss T (v :: l)).card ≤ a / 2 ^ d + 3 * H ∧ l.length ≤ d ∧ ∀ x ∈ l, x ∉ F := by
  let W := (univ.filter (T v)) \ F
  have hn : W.Nonempty := card_pos.mp (lt_of_lt_of_le (by omega) (le_card_sdiff _ _))
  obtain ⟨l, hnd, hc, hl, hm, hne, E, hE, hg⟩ := halve ht W d
  refine ⟨l, hne hn hd, hnd, hc.cons ?_, ?_, hl, fun x hx => (mem_sdiff.mp (hm _ hx)).2⟩
  · exact fun x hx => (mem_filter.mp (mem_sdiff.mp (hm _ (List.mem_of_mem_head? hx))).1).2
  · have sub : Miss T (v :: l) ⊆ E ∪ (F ∪ l.toFinset) := by
      intro x hx
      simp only [Miss, mem_filter] at hx
      have miss := hx.2
      by_contra h
      simp only [mem_union, List.mem_toFinset, not_or] at h
      have e := (ht.2 v x (fun e => h.2.1 (e ▸ hv))).mpr
        (fun e => miss ⟨v, by simp, e⟩)
      have hxW : x ∈ W := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, e⟩, h.2.1⟩
      obtain ⟨y, hy, e'⟩ := hg x hxW h.2.2 h.1
      exact miss ⟨y, List.mem_cons_of_mem _ hy, e'⟩
    have hW : W.card ≤ a := (card_le_card sdiff_subset).trans hhi
    have hE' := hE.trans (Nat.div_le_div_right hW)
    have hlen := l.toFinset_card_le
    have := card_union_le F l.toFinset
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

private theorem estimates {a : ℕ} (ha : 10000 * (H + 1) ^ 2 ≤ a) (hkr : k * r ≤ H)
    (hb : 32 * (k * r) ≤ 2 ^ d) :
    16 * (k * r * (a / 2 ^ d + 3 * H)) + 100 * H < a := by
  have h₁ := (Nat.mul_le_mul_right (a / 2 ^ d) hb).trans (Nat.mul_div_le a _)
  have h₂ := Nat.mul_le_mul_right H hkr
  nlinarith

private theorem tails [∀ b, DecidableRel (orient T b)] (ht : IsTournament T)
    (hc : IsStronglyKConnectedOn T univ f) (hf : 10000 * (H + 1) ^ 2 ≤ f)
    (hd : 0 < d) (hs : d ≤ H) (h₁ : 2 * r ≤ H) (h₂ : k * (2 * r) * d ≤ H)
    (s : Bool × Fin r → Fin n) {a : Bool → ℕ}
    (hhi : ∀ i, (univ.filter (orient T i.1 (s i))).card ≤ a i.1) :
    ∃ l : Fin k × Bool × Fin r → List (Fin n),
      (∀ i, l i ≠ [] ∧ (l i).Nodup ∧ (s i.2 :: l i).IsChain (orient T i.2.1) ∧
        (Miss (orient T i.2.1) (s i.2 :: l i)).card ≤ a i.2.1 / 2 ^ d + 3 * H ∧
        (l i).length ≤ d ∧ ∀ x ∈ l i, x ∉ univ.image s) ∧
      Pairwise fun i j => (l i).Disjoint (l j) := by
  let P (i : Fin k × Bool × Fin r) (l : List (Fin n)) := l ≠ [] ∧ l.Nodup ∧
    (s i.2 :: l).IsChain (orient T i.2.1) ∧
    (Miss (orient T i.2.1) (s i.2 :: l)).card ≤ a i.2.1 / 2 ^ d + 3 * H ∧
    ∀ x ∈ l, x ∉ univ.image s
  have step (i : Fin k × Bool × Fin r) (F : Finset (Fin n))
      (hF : F.card ≤ Fintype.card (Fin k × Bool × Fin r) * d) :
      ∃ l, P i l ∧ l.length ≤ d ∧ ∀ x ∈ l, x ∉ F := by
    have hu : (univ.image s).card ≤ H := card_image_le.trans (by simpa using h₁)
    have he : F.card ≤ H := hF.trans (by simpa using h₂)
    have hT (b) : IsTournament (orient T b) := by
      cases b
      · exact ht
      · exact reverse_tournament ht
    have hC (b) : IsStronglyKConnectedOn (orient T b) univ f := by
      cases b
      · exact hc
      · exact reverse_connected hc
    obtain ⟨l, hn, hnd, hch, hm, hl, h⟩ := extend_seed (hT i.2.1) hd
      (mem_union_left F (mem_image_of_mem s (mem_univ i.2)))
      ((card_union_le _ _).trans (by omega : (univ.image s).card + F.card ≤ 2 * H))
      ((show 2 * H < f by nlinarith).trans_le (degree_ge (hC _) (mem_univ _))) (hhi i.2) hs
    exact ⟨l, ⟨hn, hnd, hch, hm, fun x hx he => h x hx (mem_union_left _ he)⟩,
      hl, fun x hx he => h x hx (mem_union_right _ he)⟩
  obtain ⟨l, hl, he⟩ := pack d P step
  exact ⟨l, fun i => by
    obtain ⟨⟨hn, hnd, hc, hm, h⟩, hl⟩ := hl i
    exact ⟨hn, hnd, hc, hm, hl, h⟩, he⟩

/-- In a strongly `f`-connected tournament, `k` rounds of `r` arms in each direction
exist with lists of length at most `d + 1`, assuming `d > 0`, `r > 0`,
`32 * k * r ≤ 2 ^ d`, `H` bounds `d`, `2 * r`, `k * (2 * r) * d` and `k * r`, and
`f ≥ 10000 * (H + 1) ^ 2`. The exceptional sets satisfy the bounds in `Fans`. -/
theorem fans_exist (ht : IsTournament T) (hc : IsStronglyKConnectedOn T univ f)
    (hf : 10000 * (H + 1) ^ 2 ≤ f) (hr : 0 < r) (hd : 0 < d) (hs : d ≤ H)
    (h₁ : 2 * r ≤ H) (h₂ : k * (2 * r) * d ≤ H) (hkr : k * r ≤ H)
    (hb : 32 * (k * r) ≤ 2 ^ d) : Nonempty (Fans T k r d H) := by
  classical
  let g (b) (v) := (univ.filter (orient T b v)).card
  have hg (b v) : f ≤ g b v ∧ g b v ≤ n := by
    have hh : IsStronglyKConnectedOn (orient T b) univ f := by
      cases b
      · exact hc
      · exact reverse_connected hc
    exact ⟨degree_ge hh (mem_univ _), (card_filter_le _ _).trans (by simp)⟩
  have hn : f < n := by simpa using hc.1
  obtain ⟨s, a, hi, ha, hup, hlo⟩ := seeds g hr (by nlinarith) hg
  obtain ⟨l, hl, hdis⟩ := tails ht hc hf hd hs h₁ h₂ s (a := a) hup
  have split (i) : ∃ (t : List (Fin n)) (z : Fin n), l i = t ++ [z] := by
    rcases List.eq_nil_or_concat (l i) with h | ⟨p, z, e⟩
    · exact ((hl i).1 h).elim
    · exact ⟨p, z, by simpa using e⟩
  choose t z he using split
  let A (j : Fin k) (i : Bool × Fin r) : Arm (Fin n) := ⟨s i :: t (j, i), z (j, i)⟩
  have eA (j i) : (A j i).full = s i :: l (j, i) := by simp [Arm.full, A, he (j, i)]
  let E (b) := (univ : Finset (Fin k × Fin r)).biUnion fun i =>
    Miss (orient T b) (A i.1 (b, i.2)).full
  have hE (b) : 16 * (E b).card + 100 * H < a b := by
    have he' : (E b).card ≤ k * r * (a b / 2 ^ d + 3 * H) := by
      have count : (univ : Finset (Fin k × Fin r)).card = k * r := by simp
      rw [← count]
      apply card_biUnion_le_card_mul
      intro i _
      rw [eA]
      exact (hl (i.1, b, i.2)).2.2.2.1
    have := estimates (hf.trans (ha b).1) hkr hb
    omega
  have hs' (j i) (x) (hx : x ∈ l (j, i)) := (hl (j, i)).2.2.2.2.2 x hx
  have first (j i x) (h : x ∈ (A j i).full) (hx : x ∈ univ.image s) : s i = x := by
    rw [eA] at h
    exact ((List.mem_cons.mp h).resolve_right fun e => hs' _ _ _ e hx).symm
  refine ⟨⟨A, univ.image s, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j i
    rw [eA]
    exact (hl (j, i)).2.2.1
  · intro j i
    rw [eA]
    exact List.nodup_cons.mpr ⟨fun h => hs' _ _ _ h (mem_image_of_mem _ (mem_univ _)),
      (hl (j, i)).2.1⟩
  · intro j i
    rw [eA, List.length_cons]
    exact Nat.succ_le_succ (hl (j, i)).2.2.2.2.1
  · intro j x
    simp [eA]
  · intro j i
    exact hs' j i (z (j, i)) (by rw [he]; simp)
  · intro j i x hx hu
    simp [eA, first j i x hx hu]
  · intro j i j' i' x hx hx'
    by_cases h : x ∈ univ.image s
    · exact ⟨hi ((first _ _ _ hx h).trans (first _ _ _ hx' h).symm), Or.inr h⟩
    rw [eA] at hx hx'
    have eq : (j, i) = (j', i') := by
      by_contra ne
      apply hdis ne
      · exact (List.mem_cons.mp hx).resolve_left fun e =>
          h (e.symm ▸ mem_image_of_mem s (mem_univ i))
      · exact (List.mem_cons.mp hx').resolve_left fun e =>
          h (e.symm ▸ mem_image_of_mem s (mem_univ i'))
    exact ⟨congrArg Prod.snd eq, Or.inl (congrArg Prod.fst eq)⟩
  · intro j b v hv i
    by_contra he
    exact hv (mem_biUnion.mpr ⟨(j, i), mem_univ _, mem_filter.mpr ⟨mem_univ _, he⟩⟩)
  · intro b
    have := hE b
    have := (ha b).2
    omega
  · intro b v hv
    exact ⟨univ.filter (orient T b v), (hE b).trans_le (hlo _ _ hv),
      fun x hx => (mem_filter.mp hx).2⟩

end MathlibExt.GraphTheory.TournamentPaths
