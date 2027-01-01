/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThreeDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.Nat.Periodic
import MathlibExt.Combinatorics.SimpleGraph.MatchingPolynomial

/-!
# SAT reduces to MINIMUM MAXIMAL MATCHING on bipartite graphs of maximum degree 3

This module proves `satDec_polyManyOneRed_minimumMaximalMatchingBipartiteDegreeThree`: SAT has a
polynomial-time many-one reduction to MINIMUM MAXIMAL MATCHING on bipartite graphs of maximum
degree 3.
-/

-- The reduction continues the one from SAT to 3-colorability of `GraphColoring.Hardness`. For a
-- graph with `m` edges, every vertex becomes a cycle of length `6 * m`. Six consecutive heights of
-- the cycles are reserved for each edge `(u, w)`: at each of them, a new claw has one leaf attached
-- to the cycle of `u`, one attached to the cycle of `w`, and one free. The bound allows `2 * m`
-- matching edges for each cycle and one for each claw. A maximal matching within the bound leaves
-- the heights of one residue class modulo 3 unmatched in each cycle, and this class is the color of
-- the vertex.

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThree

open Finset Function
open MinimumMaximalMatching (MinimumMaximalMatchingInstance MinimumMaximalMatchingFeasible Graph)
open Cslib.Complexity.Karp (ColProper edgeGraph)

/-! ### Maximal matchings as involutions -/

-- `μ` swaps the partners of a maximal matching and fixes the unmatched vertices.
private structure IsPairing {V : Type*} (G : SimpleGraph V) (μ : V → V) : Prop where
  involutive : Involutive μ
  adj {x : V} : μ x ≠ x → G.Adj x (μ x)
  maximal {x y : V} : G.Adj x y → μ x ≠ x ∨ μ y ≠ y

private theorem exists_matching_iff {V : Type*} [Finite V] {G : SimpleGraph V} {K : ℕ} :
    (∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard ≤ K ∧
      ∀ u v, G.Adj u v → ¬ M.Adj u v → ∃ w, M.Adj u w ∨ M.Adj v w) ↔
      ∃ μ, IsPairing G μ ∧ {x | μ x ≠ x}.ncard ≤ 2 * K := by
  classical
  constructor
  · rintro ⟨M, hM, hK, hmax⟩
    let μ x := if h : x ∈ M.verts then (hM h).choose else x
    have hin {x} (h : x ∈ M.verts) : M.Adj x (μ x) := by
      simpa only [μ, h, dite_true] using (hM h).choose_spec.1
    have hout {x} (h : x ∉ M.verts) : μ x = x := by simp [μ, h]
    have hiff x : μ x ≠ x ↔ x ∈ M.verts := ⟨not_imp_comm.1 hout, fun h => (hin h).adj_sub.ne'⟩
    refine ⟨μ, ⟨fun x => ?_, fun h => (hin ((hiff _).1 h)).adj_sub, fun {x y} h => ?_⟩, ?_⟩
    · by_cases h : x ∈ M.verts
      · exact hM.eq_of_adj_left (hin (hin h).snd_mem) (hin h).symm
      · rw [hout h, hout h]
    · rw [hiff, hiff]
      by_cases hxy : M.Adj x y
      · exact .inl hxy.fst_mem
      · obtain ⟨w, hw | hw⟩ := hmax x y h hxy
        exacts [.inl hw.fst_mem, .inr hw.fst_mem]
    · rw [show {x | μ x ≠ x} = M.verts from Set.ext hiff, hM.ncard_verts_eq_two_mul_ncard_edgeSet]
      omega
  · rintro ⟨μ, hμ, hK⟩
    let M : G.Subgraph :=
      { verts := {x | μ x ≠ x}
        Adj := fun x y => μ x ≠ x ∧ μ x = y
        adj_sub := by rintro x _ ⟨h, rfl⟩; exact hμ.adj h
        edge_vert := fun h => h.1
        symm := ⟨by rintro x _ ⟨h, rfl⟩; rw [hμ.involutive x]; exact ⟨h.symm, rfl⟩⟩ }
    have hM : M.IsMatching := fun x hx => ⟨μ x, ⟨hx, rfl⟩, fun y hy => hy.2.symm⟩
    refine ⟨M, hM, ?_, fun x y h _ => ?_⟩
    · have : {x | μ x ≠ x}.ncard = _ := hM.ncard_verts_eq_two_mul_ncard_edgeSet
      omega
    · exact (hμ.maximal h).elim (fun h => ⟨μ x, .inl ⟨h, rfl⟩⟩) fun h => ⟨μ y, .inr ⟨h, rfl⟩⟩

private theorem exists_pairing_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {B : ℕ}
    (e : G ≃g H) : (∃ μ, IsPairing G μ ∧ {x | μ x ≠ x}.ncard ≤ B) →
      ∃ μ, IsPairing H μ ∧ {x | μ x ≠ x}.ncard ≤ B := by
  rintro ⟨μ, hμ, hB⟩
  refine ⟨fun x => e (μ (e.symm x)), ⟨fun x => by simp [hμ.involutive _], fun {x} h => ?_,
    fun {x y} h => ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    simp only [RelIso.symm_apply_apply, ne_eq, e.injective.eq_iff] at h ⊢
    exact e.map_adj_iff.2 (hμ.adj h)
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    simpa using hμ.maximal (e.map_adj_iff.1 h)
  · rw [show {x | e (μ (e.symm x)) ≠ x} = e '' {x | μ x ≠ x} by
      ext x; obtain ⟨x, rfl⟩ := e.surjective x; simp, Set.ncard_image_of_injective _ e.injective]
    exact hB

/-! ### The gadget graph -/

variable {k T : ℕ}

-- The vertices form `k + 4` columns of height `T`.
private abbrev Vert (k T : ℕ) := (Fin k ⊕ Fin 4) × Fin T

-- The vertex of column `c` at height `q` gets the number `q + T * c`.
private def num : Vert k T ≃ Fin ((k + 4) * T) :=
  (finSumFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

private def numPair (p : Vert k T × Vert k T) : ℕ × ℕ := ((num p.1).val, (num p.2).val)

private theorem numPair_injective : Injective (numPair (k := k) (T := T)) := fun _ _ h =>
  Prod.ext (num.injective (Fin.ext (congrArg Prod.fst h)))
    (num.injective (Fin.ext (congrArg Prod.snd h)))

private theorem sum_vert (F : Vert k T → ℕ) :
    ∑ x, F x = ∑ v, ∑ q, F (.inl v, q) + ∑ q, ∑ s, F (.inr s, q) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, sum_comm (s := (univ : Finset (Fin 4)))]

private theorem ncard_moved (μ : Vert k T → Vert k T) :
    {x | μ x ≠ x}.ncard = ∑ x, if μ x = x then 0 else 1 := by
  rw [Set.ncard_eq_toFinset_card']
  simp [card_filter, ite_not]

variable [NeZero T] {u w : Fin T → Fin k}

-- Each column `inl v` is a cycle. The claw at height `q` has center `inr 0` and leaves `inr 1`,
-- `inr 2` and `inr 3`. The leaf `inr 1` is attached to the cycle `u q` and `inr 2` to `w q`.
private def Link (u w : Fin T → Fin k) : Vert k T → Vert k T → Prop
  | (.inl v, q), (.inl v', q') => v' = v ∧ q' = q + 1
  | (.inl v, q), (.inr s, q') => q' = q ∧ (s = 1 ∧ v = u q ∨ s = 2 ∧ v = w q)
  | (.inr s, q), (.inr s', q') => q' = q ∧ s = 0 ∧ s' ≠ 0
  | (.inr _, _), (.inl _, _) => False

private abbrev gadget (u w : Fin T → Fin k) : SimpleGraph (Vert k T) := .fromRel (Link u w)

private theorem add_one_mod {d : ℕ} (hd : d ∣ T) (q : Fin T) :
    (q + 1).val % d = (q.val + 1) % d := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_mod_of_dvd _ hd, Nat.add_mod, Nat.mod_mod_of_dvd _ hd,
    ← Nat.add_mod]

private theorem add_one_ne (h3 : 3 ∣ T) (q : Fin T) : q + 1 ≠ q := fun h => by
  have := add_one_mod h3 q
  rw [h] at this
  omega

private theorem Link.ne (h3 : 3 ∣ T) {x y : Vert k T} (h : Link u w x y) : x ≠ y := by
  rintro rfl
  obtain ⟨v | s, q⟩ := x
  · exact add_one_ne h3 q h.2.symm
  · exact h.2.2 h.2.1

private theorem Link.not_symm (h3 : 3 ∣ T) {x y : Vert k T} (h : Link u w x y) :
    ¬ Link u w y x := by
  obtain ⟨v | s, q⟩ := x <;> obtain ⟨v' | s', q'⟩ := y
  · obtain ⟨-, rfl⟩ := h
    rintro ⟨-, h⟩
    have h1 := add_one_mod h3 q
    have h2 := add_one_mod h3 (q + 1)
    rw [← h] at h2
    omega
  · exact id
  · exact h.elim
  · exact fun h' => h.2.2 h'.2.1

private theorem gadget_adj (h3 : 3 ∣ T) {x y : Vert k T} :
    (gadget u w).Adj x y ↔ Link u w x y ∨ Link u w y x := by
  rw [SimpleGraph.fromRel_adj, and_iff_right_iff_imp]
  exact fun h => h.elim (·.ne h3) fun h => (h.ne h3).symm

-- Every height lies in three triples of consecutive heights.
private theorem sum_three (F : Fin T → ℕ) :
    ∑ q, (F q + F (q + 1) + F (q + 1 + 1)) = 3 * ∑ q, F q := by
  have h (G : Fin T → ℕ) : ∑ q, G (q + 1) = ∑ q, G q := Equiv.sum_comp (Equiv.addRight 1) G
  rw [sum_add_distrib, sum_add_distrib, h, h fun q => F (q + 1), h]
  ring

/-! ### A coloring gives a small maximal matching -/

-- The heights in the residue class `f v` are unmatched in the cycle `v`. The center of the claw at
-- height `q` is matched to `inr 1` when the cycle `u q` is unmatched there, else to `inr 2`.
private def mate (u : Fin T → Fin k) (f : Fin k → Fin 3) : Vert k T → Vert k T
  | (.inl v, q) => (.inl v, if q.val % 3 = f v then q else
      if q.val % 3 = (f v + 1) % 3 then q + 1 else q - 1)
  | (.inr s, q) => (.inr (Equiv.swap 0 (if q.val % 3 = f (u q) then 1 else 2) s), q)

private theorem mate_inl (h3 : 3 ∣ T) {f : Fin k → Fin 3} {v : Fin k} {q : Fin T} :
    mate u f (.inl v, q) = (.inl v, q) ↔ q.val % 3 = f v := by
  refine ⟨fun h => by_contra fun h' => ?_, fun h => by simp [mate, h]⟩
  simp only [mate, h', ↓reduceIte, Prod.mk.injEq, true_and] at h
  split_ifs at h
  · exact add_one_ne h3 q h
  · exact add_one_ne h3 (q - 1) (by rw [sub_add_cancel, h])

private theorem isPairing_mate (h3 : 3 ∣ T) {f : Fin k → Fin 3}
    (hf : ∀ q : Fin T, q.val % 3 = f (u q) → q.val % 3 ≠ f (w q)) :
    IsPairing (gadget u w) (mate u f) where
  involutive := by
    rintro ⟨v | s, q⟩
    · have hs := add_one_mod h3 q
      have hp := add_one_mod h3 (q - 1)
      rw [sub_add_cancel] at hp
      by_cases h0 : q.val % 3 = f v
      · rw [(mate_inl h3).2 h0, (mate_inl h3).2 h0]
      by_cases h1 : q.val % 3 = (f v + 1) % 3
      · rw [mate, ite_eq_right h0, ite_eq_left h1, mate, ite_eq_right (by omega),
          ite_eq_right (by omega), add_sub_cancel_right]
      · rw [mate, ite_eq_right h0, ite_eq_right h1, mate, ite_eq_right (by omega),
          ite_eq_left (by omega), sub_add_cancel]
    · simp only [mate, Equiv.swap_apply_self]
  adj {x} h := by
    rw [gadget_adj h3]
    obtain ⟨v | s, q⟩ := x
    · rw [Ne, mate_inl h3] at h
      simp only [mate, h, ↓reduceIte]
      split_ifs
      exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, (sub_add_cancel q 1).symm⟩]
    · have swap : ∀ t s : Fin 4, t ≠ 0 → Equiv.swap 0 t s ≠ s →
          s = 0 ∧ Equiv.swap 0 t s ≠ 0 ∨ Equiv.swap 0 t s = 0 ∧ s ≠ 0 := by decide
      simp only [mate, ne_eq, Prod.mk.injEq, and_true, Sum.inr.injEq] at h
      exact (swap _ s (by split_ifs <;> decide) h).imp (.intro rfl) (.intro rfl)
  maximal {x y} h := by
    have key {x y} (h : Link u w x y) : mate u f x ≠ x ∨ mate u f y ≠ y := by
      obtain ⟨v | s, q⟩ := x <;> obtain ⟨v' | s', q'⟩ := y
      · obtain ⟨rfl, rfl⟩ := h
        rw [Ne, Ne, mate_inl h3, mate_inl h3, add_one_mod h3]
        omega
      · obtain ⟨rfl, h⟩ := h
        by_cases h' : q'.val % 3 = f (u q')
        · obtain ⟨rfl, -⟩ | ⟨rfl, rfl⟩ := h
          · exact .inr (by simp [mate, h'])
          · exact .inl ((mate_inl h3).not.2 (hf q' h'))
        · obtain ⟨rfl, rfl⟩ | ⟨rfl, -⟩ := h
          · exact .inl ((mate_inl h3).not.2 h')
          · exact .inr (by simp [mate, h'])
      · exact h.elim
      · obtain ⟨rfl, rfl, -⟩ := h
        exact .inl (by simp only [mate]; split_ifs <;> simp)
    exact ((gadget_adj h3).1 h).elim key fun h => (key h).symm

private theorem three_mul_ncard_mate (h3 : 3 ∣ T) (f : Fin k → Fin 3) :
    3 * {x | mate u f x ≠ x}.ncard = 2 * (k * T) + 6 * T := by
  have cycle (v : Fin k) :
      3 * ∑ q : Fin T, (if mate u f (.inl v, q) = (.inl v, q) then 0 else 1) = T * 2 := by
    simp only [mate_inl h3]
    rw [← sum_three, sum_congr rfl (g := fun _ => 2) fun q _ => ?_]
    · simp
    · have := add_one_mod h3 q
      have := add_one_mod h3 (q + 1)
      split_ifs <;> omega
  have claw (q : Fin T) : ∑ s, (if mate u f (.inr s, q) = (.inr s, q) then 0 else 1) = 2 := by
    have swap : ∀ t : Fin 4, t ≠ 0 → ∑ s, (if Equiv.swap 0 t s = s then 0 else 1) = 2 := by decide
    simpa [mate] using swap (if q.val % 3 = f (u q) then 1 else 2) (by split_ifs <;> decide)
  rw [ncard_moved, sum_vert, mul_add, mul_sum, sum_congr rfl fun v _ => cycle v,
    sum_congr rfl fun q _ => claw q]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-! ### A small maximal matching gives a coloring -/

-- A matched vertex of a cycle weighs 1 when its partner is on a cycle and 2 otherwise. A matched
-- vertex of a claw weighs 1 when its partner is in a claw and 0 otherwise. So the weights of two
-- partners add up to 2.
private def weight (μ : Vert k T → Vert k T) (x : Vert k T) : ℕ :=
  if μ x = x then 0 else
    if x.1.isLeft = (μ x).1.isLeft then 1 else if x.1.isLeft then 2 else 0

section

variable {μ : Vert k T → Vert k T} (h3 : 3 ∣ T) (hμ : IsPairing (gadget u w) μ)

include hμ

private theorem partner_ne {x : Vert k T} (h : μ x ≠ x) : μ (μ x) ≠ μ x := by
  rw [hμ.involutive x]
  exact h.symm

private theorem sum_weight : ∑ x, weight μ x = {x | μ x ≠ x}.ncard := by
  have shift (F : Vert k T → ℕ) : ∑ x, F (μ x) = ∑ x, F x :=
    Equiv.sum_comp (hμ.involutive.toPerm μ) F
  have pair x : weight μ x + weight μ (μ x) =
      (if μ x = x then 0 else 1) + if μ (μ x) = μ x then 0 else 1 := by
    by_cases h : μ x = x
    · simp [weight, h]
    · have h' := partner_ne hμ h
      rw [hμ.involutive x] at h'
      simp only [weight, h, h', hμ.involutive x, ↓reduceIte]
      cases x.1.isLeft <;> cases (μ x).1.isLeft <;> simp
  have := sum_congr (s₁ := univ) rfl fun x _ => pair x
  rw [sum_add_distrib, sum_add_distrib, shift, shift fun x => if μ x = x then 0 else 1] at this
  rw [ncard_moved]
  omega

include h3

private theorem link_partner {x : Vert k T} (h : μ x ≠ x) : Link u w x (μ x) ∨ Link u w (μ x) x :=
  (gadget_adj h3).1 (hμ.adj h)

private theorem matched_of_link {x y : Vert k T} (h : Link u w x y) : μ x ≠ x ∨ μ y ≠ y :=
  hμ.maximal ((gadget_adj h3).2 (.inl h))

private theorem partner_of_leaf {s : Fin 4} {q : Fin T} (hs : s ≠ 0)
    (h : μ (.inr s, q) ≠ (.inr s, q)) : μ (.inr s, q) = (.inr 0, q) ∨
      ∃ v, μ (.inr s, q) = (.inl v, q) ∧ (s = 1 ∧ v = u q ∨ s = 2 ∧ v = w q) := by
  have h' := link_partner h3 hμ h
  rcases hy : μ (.inr s, q) with ⟨v | s', q'⟩ <;> rw [hy] at h'
  · obtain h' | ⟨rfl, h'⟩ := h'
    exacts [h'.elim, .inr ⟨v, rfl, h'⟩]
  · obtain ⟨-, h', -⟩ | ⟨rfl, rfl, -⟩ := h'
    exacts [(hs h').elim, .inl rfl]

-- The free leaf forces the center of every claw to be matched in the claw.
private theorem partner_of_center (q : Fin T) : ∃ s, s ≠ 0 ∧ μ (.inr 0, q) = (.inr s, q) := by
  obtain h | h := matched_of_link h3 hμ (x := (.inr 0, q)) (y := (.inr 3, q)) ⟨rfl, rfl, by decide⟩
  · have h' := link_partner h3 hμ h
    rcases hy : μ (.inr 0, q) with ⟨v | s, q'⟩ <;> rw [hy] at h'
    · obtain h' | ⟨-, ⟨h', -⟩ | ⟨h', -⟩⟩ := h'
      exacts [h'.elim, absurd h' (by decide), absurd h' (by decide)]
    · obtain ⟨rfl, -, h'⟩ | ⟨-, -, h'⟩ := h'
      exacts [⟨s, h', rfl⟩, (h' rfl).elim]
  · obtain h' | ⟨v, -, ⟨h', -⟩ | ⟨h', -⟩⟩ := partner_of_leaf h3 hμ (by decide) h
    exacts [⟨3, by decide, by rw [← h', hμ.involutive]⟩, absurd h' (by decide),
      absurd h' (by decide)]

private theorem two_le_claw (q : Fin T) : 2 ≤ ∑ s, weight μ (.inr s, q) := by
  obtain ⟨s, hs, h⟩ := partner_of_center h3 hμ q
  have h' : μ (.inr s, q) = (.inr 0, q) := by rw [← h, hμ.involutive]
  refine le_of_eq_of_le ?_ (add_le_sum (f := fun s => weight μ (.inr s, q))
    (fun _ _ => Nat.zero_le _) (mem_univ s) (mem_univ 0) hs)
  simp [weight, h, h', hs, hs.symm]

private theorem two_le_cycle (v : Fin k) (q : Fin T) :
    2 ≤ weight μ (.inl v, q) + weight μ (.inl v, q + 1) + weight μ (.inl v, q + 1 + 1) := by
  have h1 := matched_of_link h3 hμ (x := (.inl v, q)) (y := (.inl v, q + 1)) ⟨rfl, rfl⟩
  have h2 := matched_of_link h3 hμ (x := (.inl v, q + 1)) (y := (.inl v, q + 1 + 1)) ⟨rfl, rfl⟩
  have pos {q} (h : μ (.inl v, q) ≠ (.inl v, q)) : 1 ≤ weight μ (.inl v, q) := by
    simp only [weight, h, ↓reduceIte, Sum.isLeft_inl]
    split_ifs <;> decide
  by_cases h0 : μ (.inl v, q) = (.inl v, q)
  · have h1 := h1.resolve_left (not_not.2 h0)
    have := pos h1
    by_cases h2 : μ (.inl v, q + 1 + 1) = (.inl v, q + 1 + 1)
    · -- Both neighbors on the cycle are unmatched, so the partner is in a claw.
      suffices weight μ (.inl v, q + 1) = 2 by omega
      have h := link_partner h3 hμ h1
      have h' := partner_ne hμ h1
      rcases hy : μ (.inl v, q + 1) with ⟨v' | s, q'⟩ <;> rw [hy] at h h'
      · obtain ⟨rfl, rfl⟩ | ⟨rfl, h⟩ := h
        · exact (h' h2).elim
        · obtain rfl := add_right_cancel h
          exact (h' h0).elim
      · simp [weight, hy]
    · have := pos h2
      omega
  · have := pos h0
    obtain h | h := h2 <;> have := pos h <;> omega

variable (hB : 3 * {x | μ x ≠ x}.ncard ≤ 2 * (k * T) + 6 * T)

include hB

-- The size bound makes `two_le_cycle` an equality everywhere.
private theorem two_eq_cycle (v : Fin k) (q : Fin T) :
    2 = weight μ (.inl v, q) + weight μ (.inl v, q + 1) + weight μ (.inl v, q + 1 + 1) := by
  have total : ∑ v, ∑ q, (weight μ (.inl v, q) + weight μ (.inl v, q + 1) +
      weight μ (.inl v, q + 1 + 1)) + 3 * ∑ q, ∑ s, weight μ (.inr s, q) =
        3 * {x | μ x ≠ x}.ncard := by
    rw [sum_congr rfl fun v _ => sum_three fun q => weight μ (.inl v, q), ← mul_sum, ← mul_add,
      ← sum_vert, sum_weight hμ]
  have claws : T * 2 ≤ ∑ q, ∑ s, weight μ (.inr s, q) := by
    simpa using card_nsmul_le_sum univ _ 2 fun q _ => two_le_claw h3 hμ q
  have twos : ∑ _v : Fin k, ∑ _q : Fin T, 2 = 2 * (k * T) := by simp; ring
  have cycle v := sum_le_sum fun q (_ : q ∈ (univ : Finset (Fin T))) => two_le_cycle h3 hμ v q
  have := (sum_eq_sum_iff_of_le fun v _ => cycle v).1
    ((sum_le_sum fun v _ => cycle v).antisymm (by omega)) v (mem_univ v)
  exact (sum_eq_sum_iff_of_le fun q _ => two_le_cycle h3 hμ v q).1 this q (mem_univ q)

private theorem exists_color (v : Fin k) :
    ∃ c : Fin 3, ∀ q : Fin T, q.val % 3 = c → μ (.inl v, q) = (.inl v, q) := by
  let g (n : ℕ) := weight μ (.inl v, Fin.ofNat T n)
  have succ n : Fin.ofNat T (n + 1) = Fin.ofNat T n + 1 := by
    ext
    simp [Fin.val_add, Nat.add_mod]
  have hg n : 2 = g n + g (n + 1) + g (n + 2) := by
    simpa only [g, succ] using two_eq_cycle h3 hμ hB v (Fin.ofNat T n)
  have periodic : Periodic g 3 := fun n => by
    have h1 := hg n
    have h2 : 2 = g (n + 1) + g (n + 2) + g (n + 3) := hg (n + 1)
    omega
  obtain ⟨c, hc⟩ : ∃ c : Fin 3, g c = 0 := by
    by_contra! h
    have h0 : g 0 ≠ 0 := h 0
    have h1 : g 1 ≠ 0 := h 1
    have h2 : g 2 ≠ 0 := h 2
    have : 2 = g 0 + g 1 + g 2 := hg 0
    omega
  refine ⟨c, fun q hq => by_contra fun h => ?_⟩
  rw [← hq, periodic.map_mod_nat] at hc
  simp only [g, Fin.ofNat_val_eq_self, weight, h, ↓reduceIte, Sum.isLeft_inl] at hc
  split_ifs at hc

private theorem exists_coloring :
    ∃ f : Fin k → Fin 3, ∀ q : Fin T, q.val % 3 = f (u q) → q.val % 3 ≠ f (w q) := by
  choose f hf using exists_color h3 hμ hB
  refine ⟨f, fun q hu hw => ?_⟩
  replace hu := hf _ _ hu
  replace hw := hf _ _ hw
  -- Both attached leaves would have to be matched to the center of the claw.
  have h1 := (matched_of_link h3 hμ (x := (.inl (u q), q)) (y := (.inr 1, q))
    ⟨rfl, .inl ⟨rfl, rfl⟩⟩).resolve_left (not_not.2 hu)
  have h2 := (matched_of_link h3 hμ (x := (.inl (w q), q)) (y := (.inr 2, q))
    ⟨rfl, .inr ⟨rfl, rfl⟩⟩).resolve_left (not_not.2 hw)
  have c1 := (partner_of_leaf h3 hμ (by decide) h1).resolve_right <| by
    rintro ⟨v, hv, ⟨-, rfl⟩ | ⟨h, -⟩⟩
    exacts [partner_ne hμ h1 (by rw [hv, hu]), absurd h (by decide)]
  have c2 := (partner_of_leaf h3 hμ (by decide) h2).resolve_right <| by
    rintro ⟨v, hv, ⟨h, -⟩ | ⟨-, rfl⟩⟩
    exacts [absurd h (by decide), partner_ne hμ h2 (by rw [hv, hw])]
  simpa using hμ.involutive.injective (c1.trans c2.symm)

end

/-! ### The gadget graph is bipartite of maximum degree 3 -/

private theorem isBipartite_gadget (h2 : 2 ∣ T) : (gadget u w).IsBipartite := by
  -- The color is the parity of the height, reversed on the leaves of the claws.
  let c (x : Vert k T) : Bool := (x.1.elim (fun _ => false) (· != 0)).xor (x.2.val % 2 = 0)
  have key {x y} (h : Link u w x y) : c x ≠ c y := by
    obtain ⟨v | s, q⟩ := x <;> obtain ⟨v' | s', q'⟩ := y
    · obtain ⟨rfl, rfl⟩ := h
      have := add_one_mod h2 q
      simp only [c, Sum.elim_inl, Bool.false_xor, ne_eq, decide_eq_decide]
      omega
    · obtain ⟨rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h <;> simp [c]
    · exact h.elim
    · obtain ⟨rfl, rfl, h⟩ := h
      simp [c, bne_iff_ne.2 h]
  refine (SimpleGraph.Coloring.mk c fun {x y} h => ?_).colorable
  exact h.2.elim key fun h => (key h).symm

private theorem degree_gadget_le (huw : ∀ q, u q ≠ w q) (x : Vert k T)
    [Fintype ((gadget u w).neighborSet x)] : (gadget u w).degree x ≤ 3 := by
  classical
  suffices ∃ a b c, ∀ y, (gadget u w).Adj x y → y ∈ ({a, b, c} : Finset (Vert k T)) by
    obtain ⟨a, b, c, h⟩ := this
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (card_le_card fun y hy => h y ((SimpleGraph.mem_neighborFinset _ _ _).1 hy)).trans
      card_le_three
  obtain ⟨v | s, q⟩ := x
  · refine ⟨(.inl v, q + 1), (.inl v, q - 1), (.inr (if v = u q then 1 else 2), q), ?_⟩
    rintro ⟨v' | s, q'⟩ ⟨-, h | h⟩
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;> simp [(huw _).symm]
    · exact h.elim
  by_cases hs : s = 0
  · refine ⟨(.inr 1, q), (.inr 2, q), (.inr 3, q), ?_⟩
    rintro ⟨v' | s', q'⟩ ⟨-, h | h⟩
    · exact h.elim
    · obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := h <;> simp [hs] at h
    · obtain ⟨rfl, -, h⟩ := h
      fin_cases s' <;> simp_all
    · exact (h.2.2 hs).elim
  · refine ⟨(.inr 0, q), (.inl (if s = 1 then u q else w q), q), (.inr 0, q), ?_⟩
    rintro ⟨v' | s', q'⟩ ⟨-, h | h⟩
    · exact h.elim
    · obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;> simp
    · exact (hs h.2.1).elim
    · obtain ⟨rfl, rfl, -⟩ := h
      simp

/-! ### The edge list -/

-- The edges from height `q`: one of every cycle, two attaching the claw and three of the claw.
private def edgesAt (u w : Fin T → Fin k) (q : Fin T) : List (Vert k T × Vert k T) :=
  (List.finRange k).map (fun v => ((.inl v, q), (.inl v, q + 1))) ++
    [((.inl (u q), q), (.inr 1, q)), ((.inl (w q), q), (.inr 2, q)),
      ((.inr 0, q), (.inr 1, q)), ((.inr 0, q), (.inr 2, q)), ((.inr 0, q), (.inr 3, q))]

private def edges (u w : Fin T → Fin k) : List (Vert k T × Vert k T) :=
  (List.finRange T).flatMap (edgesAt u w)

private theorem mem_edges {x y : Vert k T} : (x, y) ∈ edges u w ↔ Link u w x y := by
  constructor
  · intro h
    obtain ⟨q, -, h⟩ := List.mem_flatMap.1 h
    simp only [edgesAt, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at h
    obtain ⟨v, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    exacts [⟨rfl, rfl⟩, ⟨rfl, .inl ⟨rfl, rfl⟩⟩, ⟨rfl, .inr ⟨rfl, rfl⟩⟩, ⟨rfl, rfl, by decide⟩,
      ⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, by decide⟩]
  · intro h
    refine List.mem_flatMap.2 ⟨x.2, List.mem_finRange _, ?_⟩
    obtain ⟨v | s, q⟩ := x <;> obtain ⟨v' | s', q'⟩ := y
    · obtain ⟨rfl, rfl⟩ := h
      simp [edgesAt]
    · obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;> simp [edgesAt]
    · exact h.elim
    · obtain ⟨rfl, rfl, h⟩ := h
      fin_cases s' <;> simp_all [edgesAt]

private theorem nodup_edges : (edges u w).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun q _ => List.nodup_append.2
    ⟨(List.nodup_finRange k).map fun a b h => by simpa using h, by simp, by simp⟩, ?_⟩
  have height {x q} (h : x ∈ edgesAt u w q) : x.1.2 = q := by
    simp only [edgesAt, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at h
    obtain ⟨_, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl := h <;> rfl
  exact (List.nodup_finRange T).imp fun hab _ ha hb => hab ((height ha).symm.trans (height hb))

-- The numbers of the edges from height `q`, where the claw is attached to the ends of `e`.
private def rawEdgesAt (k T q : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  (List.range k).map (fun v => (q + T * v, (q + 1) % T + T * v)) ++
    [(q + T * e.1, q + T * (k + 1)), (q + T * e.2, q + T * (k + 2)), (q + T * k, q + T * (k + 1)),
      (q + T * k, q + T * (k + 2)), (q + T * k, q + T * (k + 3))]

-- `(es.drop (q / 6)).take 1` looks up the edge at position `q / 6`.
private def rawEdges (k T : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range T).flatMap fun q => ((es.drop (q / 6)).take 1).flatMap (rawEdgesAt k T q)

-- Height `q` is reserved for the edge at position `q / 6` of `es`, with ends `u q` and `w q`.
private def Reserved (es : List (ℕ × ℕ)) (u w : Fin T → Fin k) : Prop :=
  ∀ q : Fin T, es[q.val / 6]? = some ((u q).val, (w q).val)

private theorem rawEdges_eq {es : List (ℕ × ℕ)} (h : Reserved es u w) :
    rawEdges k T es = (edges u w).map numPair := by
  rw [rawEdges, edges, List.map_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun q _ => ?_
  simp [List.take_one, List.head?_drop, h q, edgesAt, rawEdgesAt, num, numPair,
    ← List.map_coe_finRange_eq_range, Fin.val_add, Function.comp_def]

/-! ### The instance -/

-- The instance for a graph with `k` vertices and edge list `es`.
private abbrev build (k : ℕ) (es : List (ℕ × ℕ)) : MinimumMaximalMatchingInstance :=
  ((k + 4) * (6 * es.length), rawEdges k (6 * es.length) es, 2 * es.length * (k + 3))

section

variable {es : List (ℕ × ℕ)} [NeZero (6 * es.length)] {u w : Fin (6 * es.length) → Fin k}
  (hes : Reserved es u w)

include hes

private theorem mem_rawEdges {x y : Vert k (6 * es.length)} :
    ((num x).val, (num y).val) ∈ rawEdges k (6 * es.length) es ↔ Link u w x y := by
  rw [rawEdges_eq hes, ← mem_edges]
  exact List.mem_map_of_injective (a := (x, y)) numPair_injective

private def gadgetIso : gadget u w ≃g Graph (build k es) where
  toEquiv := num
  map_rel_iff' := by
    simp only [Graph, edgeGraph, SimpleGraph.fromRel_adj, mem_rawEdges hes, ne_eq,
      EmbeddingLike.apply_eq_iff_eq, implies_true]

private theorem wellFormed_build (huw : ∀ q, u q ≠ w q) : WellFormed (build k es) := by
  have h3 : 3 ∣ 6 * es.length := ⟨2 * es.length, by ring⟩
  have hpos : 0 < es.length := Nat.pos_of_mul_pos_left (NeZero.pos (6 * es.length))
  have heq : rawEdges k (6 * es.length) es = _ := rawEdges_eq hes
  refine ⟨⟨⟨?_, fun e he => ?_⟩, ?_, ?_⟩, ?_, fun x => ?_⟩
  · change (rawEdges _ _ _).Nodup
    exact heq ▸ nodup_edges.map numPair_injective
  · change e ∈ rawEdges _ _ _ at he
    obtain ⟨⟨x, y⟩, h, rfl⟩ := List.mem_map.1 (heq ▸ he)
    rw [mem_edges] at h
    exact ⟨(num x).isLt, (num y).isLt, fun h' => h.ne h3 (num.injective (Fin.ext h')),
      fun h' => h.not_symm h3 ((mem_rawEdges hes).1 h')⟩
  · change 0 < 2 * es.length * (k + 3)
    positivity
  · change _ ≤ (rawEdges _ _ _).length
    rw [heq, List.length_map]
    simp only [edges, edgesAt, List.length_flatMap, List.length_append, List.length_map,
      List.length_finRange, List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
      smul_eq_mul]
    nlinarith
  · exact (isBipartite_gadget ⟨3 * es.length, by ring⟩).of_hom (gadgetIso hes).symm.toHom
  · classical
    rw [← (gadgetIso hes).symm.degree_eq]
    exact degree_gadget_le huw _

private theorem feasible_build_iff : MinimumMaximalMatchingFeasible (build k es) ↔
    ∃ f : Fin k → Fin 3, ∀ q : Fin (6 * es.length),
      q.val % 3 = f (u q) → q.val % 3 ≠ f (w q) := by
  have h3 : 3 ∣ 6 * es.length := ⟨2 * es.length, by ring⟩
  have hB : 3 * (2 * (build k es).2.2) = 2 * (k * (6 * es.length)) + 6 * (6 * es.length) := by
    change 3 * (2 * (2 * es.length * (k + 3))) = _
    ring
  rw [MinimumMaximalMatchingFeasible, exists_matching_iff]
  constructor
  · intro h
    obtain ⟨μ, hμ, h⟩ := exists_pairing_of_iso (gadgetIso hes).symm h
    exact exists_coloring h3 hμ (by omega)
  · rintro ⟨f, hf⟩
    refine exists_pairing_of_iso (gadgetIso hes) ⟨mate u f, isPairing_mate h3 hf, ?_⟩
    have := three_mul_ncard_mate (u := u) h3 f
    omega

end

private theorem build_correct {es : List (ℕ × ℕ)} (hne : es ≠ [])
    (hb : ∀ e ∈ es, e.1 < k ∧ e.2 < k ∧ e.1 ≠ e.2) :
    WellFormed (build k es) ∧ MinimumMaximalMatchingFeasible (build k es) ↔
      ∃ f, ColProper f es := by
  have : NeZero (6 * es.length) := ⟨by simpa using hne⟩
  have ends (q : Fin (6 * es.length)) : ∃ u w : Fin k, u ≠ w ∧
      es[q.val / 6]? = some (u.val, w.val) := by
    have hq : q.val / 6 < es.length := by omega
    obtain ⟨h1, h2, h3⟩ := hb _ (List.getElem_mem hq)
    exact ⟨⟨_, h1⟩, ⟨_, h2⟩, fun h => h3 (congrArg Fin.val h), List.getElem?_eq_getElem hq⟩
  choose u w huw hes using ends
  rw [and_iff_right (wellFormed_build hes huw), feasible_build_iff hes]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun v => if h : v < k then f ⟨v, h⟩ else 0, fun e he heq => ?_⟩
    obtain ⟨h1, h2, -⟩ := hb e he
    simp only [h1, h2, dite_true] at heq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    -- The height reserved for this edge in the residue class of the common color.
    let q : Fin (6 * es.length) := ⟨6 * i + f ⟨_, h1⟩, by omega⟩
    have hq := hes q
    rw [show q.val / 6 = i by simp only [q]; omega, List.getElem?_eq_getElem hi,
      Option.some_inj] at hq
    have hu : u q = ⟨_, h1⟩ := Fin.ext (congrArg Prod.fst hq).symm
    have hw : w q = ⟨_, h2⟩ := Fin.ext (congrArg Prod.snd hq).symm
    have hr : q.val % 3 = f ⟨_, h1⟩ := by simp only [q]; omega
    exact hf q (by rw [hr, hu]) (by rw [hr, hw, heq])
  · rintro ⟨f, hf⟩
    exact ⟨fun v => f v, fun q hu hw =>
      hf _ (List.mem_of_getElem? (hes q)) (Fin.ext (hu.symm.trans hw))⟩

-- The source graph `p.2` comes with a string `p.1` whose length bounds its vertices. An extra edge
-- on two new vertices makes the edge list nonempty.
private def reduce (p : List Bool × GraphColoring.GraphColoringInstance) :
    MinimumMaximalMatchingInstance :=
  build (p.1.length + 2) ((p.1.length, p.1.length + 1) :: p.2.2.1)

private theorem reduce_correct {p : List Bool × GraphColoring.GraphColoringInstance}
    (hb : ∀ e ∈ p.2.2.1, e.1 < p.1.length ∧ e.2 < p.1.length ∧ e.1 ≠ e.2) :
    WellFormed (reduce p) ∧ MinimumMaximalMatchingFeasible (reduce p) ↔
      ∃ f, ColProper f p.2.2.1 := by
  refine (build_correct (List.cons_ne_nil _ _) fun e he => ?_).trans
    ⟨fun ⟨f, hf⟩ => ⟨f, hf.mono (List.subset_cons_self _ _)⟩, fun ⟨f, hf⟩ =>
      ⟨fun v => if v < p.1.length then f v else if v = p.1.length then 0 else 1, fun e he => ?_⟩⟩
  · obtain rfl | he := List.mem_cons.1 he
    · exact ⟨by omega, by omega, by omega⟩
    · have := hb e he
      omega
  · obtain rfl | he := List.mem_cons.1 he
    · simp
    · simpa [(hb e he).1, (hb e he).2.1] using hf e he

/-! ### Polynomial time -/

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding

-- The input of `rawEdgesAt`: a list of length `k` and the edge list, the height, and its edge.
private abbrev EdgesAtInput := ((List Bool × List (ℕ × ℕ)) × ℕ) × ℕ × ℕ

private theorem polyRawEdgesAt : PolyRaw fun x : EdgesAtInput =>
    rawEdgesAt x.1.1.1.length (6 * x.1.1.2.length) x.1.2 x.2 := by
  have hq : PolyRaw fun x : EdgesAtInput => x.1.2 := .comp .fst .snd
  have hp : PolyRaw fun x : EdgesAtInput => x.1.1 := .comp .fst .fst
  have hks : PolyRaw fun x : EdgesAtInput => x.1.1.1 := .comp hp .fst
  have hT : PolyRaw fun x : EdgesAtInput => 6 * x.1.1.2.length :=
    .natMul (.const 6) (.comp (.comp hp .snd) .length)
  have vertex {c : EdgesAtInput → ℕ} (hc : PolyRaw c) :
      PolyRaw fun x : EdgesAtInput => x.1.2 + 6 * x.1.1.2.length * c x :=
    .natAdd hq (.natMul hT hc)
  have claw (i : ℕ) := vertex (.natAdd (.comp hks .length) (.const i))
  -- The cycle edges depend on the column as well.
  have hT' : PolyRaw fun y : EdgesAtInput × ℕ => 6 * y.1.1.1.2.length :=
    .comp (g := fun x : EdgesAtInput => 6 * x.1.1.2.length) .fst hT
  have next : PolyRaw fun y : EdgesAtInput × ℕ => (y.1.1.2 + 1) % (6 * y.1.1.1.2.length) :=
    .comp (.pair (.comp (.comp .fst hq) .succ) hT') BinaryNatArith.natMod_raw
  exact .append
    (.listMap (f := fun x v => (x.1.2 + 6 * x.1.1.2.length * v,
        (x.1.2 + 1) % (6 * x.1.1.2.length) + 6 * x.1.1.2.length * v))
      (.comp (g := fun l : List Bool => List.range l.length) hks .rangeLength)
      (.pair (.natAdd (.comp .fst hq) (.natMul hT' .snd)) (.natAdd next (.natMul hT' .snd))))
    (.cons (.pair (vertex (.comp .snd .fst)) (claw 1))
      (.cons (.pair (vertex (.comp .snd .snd)) (claw 2)) (.cons (.pair (claw 0) (claw 1))
        (.cons (.pair (claw 0) (claw 2)) (.singleton (.pair (claw 0) (claw 3)))))))

private theorem polyBuild : PolyRaw fun p : List Bool × List (ℕ × ℕ) => build p.1.length p.2 := by
  have hk : PolyRaw fun p : List Bool × List (ℕ × ℕ) => p.1.length := .comp .fst .length
  have hm : PolyRaw fun p : List Bool × List (ℕ × ℕ) => p.2.length := .comp .snd .length
  have hT : PolyRaw fun p : List Bool × List (ℕ × ℕ) => 6 * p.2.length := .natMul (.const 6) hm
  have edge : PolyRaw fun x : (List Bool × List (ℕ × ℕ)) × ℕ => (x.1.2.drop (x.2 / 6)).take 1 :=
    .comp (g := fun p : List (ℕ × ℕ) × ℕ => (p.1.drop p.2).take 1)
      (.pair (.comp .fst .snd) (.natDiv .snd (.const 6))) .dropTakeOne
  refine .pair (.natMul (.natAdd hk (.const 4)) hT) (.pair
    (.listFlatMap (h := fun p : List Bool × List (ℕ × ℕ) => List.range (6 * p.2.length))
      (f := fun p q => ((p.2.drop (q / 6)).take 1).flatMap
        (rawEdgesAt p.1.length (6 * p.2.length) q))
      (.range hT (.C 6 * .X) fun p => ?_)
      (.listFlatMap (f := fun x : (List Bool × List (ℕ × ℕ)) × ℕ =>
        rawEdgesAt x.1.1.length (6 * x.1.2.length) x.2) edge polyRawEdgesAt))
    (.natMul (.natMul (.const 2) hm) (.natAdd hk (.const 3))))
  have := PolyRaw.length_le_encode_list p.2
  simp only [PolyRaw.encode_prod, List.length_append, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega

private theorem polyReduce : PolyRaw reduce := by
  have hn : PolyRaw fun p : List Bool × GraphColoring.GraphColoringInstance => p.1.length :=
    .comp .fst .length
  exact .comp (f := fun p : List Bool × GraphColoring.GraphColoringInstance =>
      (true :: true :: p.1, (p.1.length, p.1.length + 1) :: p.2.2.1))
    (.pair (.cons (.const true) (.cons (.const true) .fst))
      (.cons (.pair hn (.comp hn .succ)) (.comp (.comp .snd .snd) .fst))) polyBuild

/-! ### The reduction from SAT -/

open Cslib.Complexity.Karp MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open Complexity.KeyTheorems.PHCollapse (polyEncode)
open GraphColoring.Hardness GraphColoring.Transducer

/-- **SAT reduces to MINIMUM MAXIMAL MATCHING on bipartite graphs of maximum degree 3.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT10]; Yannakakis and Gavril
(1980). -/
public theorem satDec_polyManyOneRed_minimumMaximalMatchingBipartiteDegreeThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumMaximalMatchingBipartiteDegreeThreeDec := by
  obtain ⟨F, hF, hFe⟩ := polyReduce
  have hr := isPolyTime_reduceCol
  refine ⟨fun x => F (delimit (bitEncode (reduceCol x ++ reduceCol x ++ reduceCol x)) ++
      convF (reduceCol x)),
    (polyPack ((polyAppend (polyAppend hr hr) hr).comp polyEncode)
      (hr.comp isPolyTime_convF)).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hlen : n + 3 * es.length ≤ (encodeE n es ++ encodeE n es ++ encodeE n es).length := by
    have : es.length ≤ (edgeBits es).length := by
      rw [edgeBits, List.length_flatMap]
      refine (List.length_map _).symm.trans_le (List.length_le_sum_of_one_le _ fun i hi => ?_)
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hi
      exact List.length_pos_iff.2 (by simp)
    simp only [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => by
      obtain ⟨h1, h2, h3, -⟩ := (wellFormed_target hb').2 e he
      exact ⟨h1, h2, h3⟩
  dsimp only
  rw [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE, ← PolyRaw.encode_pair, hFe]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right hb', ← colorable_target_iff hb]
  simp only [minimumMaximalMatchingBipartiteDegreeThreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine (colorable_iff_exists_colProper hg).trans
    (reduce_correct (p := (_, target n es)) fun e he => ?_).symm
  exact ⟨(hg e he).1.trans_le hlen, (hg e he).2.1.trans_le hlen, (hg e he).2.2⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThree
