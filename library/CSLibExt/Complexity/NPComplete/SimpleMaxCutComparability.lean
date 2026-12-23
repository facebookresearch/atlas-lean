/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutComparabilityMemNP
import CSLibExt.Complexity.NPComplete.MaxDirectedCutHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to SIMPLE MAX CUT on comparability graphs

`satDec_polyManyOneRed_simpleMaxCutComparability` composes the reduction to MAX DIRECTED CUT
with a constant-size gadget for each arc. The gadget has a transitive orientation and contributes
at most 18 crossing edges, plus two when the original arc crosses the directed cut. Every directed
cut attains this bound. The encoding uses polynomial-time list and binary-arithmetic operations.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutComparability

open BitstringEncoding Cslib.Complexity.Karp

private abbrev Edge := ℕ × ℕ

private instance instDecidableSourceWellFormed (i : MaxDirectedCut.MaxDirectedCutInstance) :
    Decidable (MaxDirectedCut.WellFormed i) := by
  unfold MaxDirectedCut.WellFormed
  infer_instance

private def cross (s : ℕ → Bool) (e : Edge) : Bool := s e.1 != s e.2

private def diamond (a u v : ℕ) : List Edge :=
  [(a, u), (a, a + 1), (a + 1, u), (a, a + 2), (a + 2, u), (a, v)]

private theorem diamond_bound (s : ℕ → Bool) (a u v : ℕ) :
    (diamond a u v).countP (cross s) ≤ 4 + (s u != s v).toNat := by
  simp only [diamond, List.countP_cons, List.countP_nil, cross]
  by_cases h₀ : s a = true <;> by_cases h₁ : s (a + 1) = true <;>
    by_cases h₂ : s (a + 2) = true <;> by_cases hu : s u = true <;>
    by_cases hv : s v = true <;> simp_all

private theorem diamond_full (s : ℕ → Bool) (a u v : ℕ)
    (h₀ : s a = s u) (h₁ : s (a + 1) = !s u) (h₂ : s (a + 2) = !s u) :
    (diamond a u v).countP (cross s) = 4 + (s u != s v).toNat := by
  simp only [diamond, List.countP_cons, List.countP_nil, cross, h₀, h₁, h₂]
  cases s u <;> cases s v <;> decide

private def port (v : ℕ) : ℕ := 32 * (v + 1) + 31

private def block (j : ℕ) (e : Edge) : List Edge :=
  diamond (32 * j) (port e.1) (port e.2) ++
    diamond (32 * j + 3) (port e.1) 31 ++
    diamond (32 * j + 6) (port e.2) (32 * j + 15) ++
    diamond (32 * j + 9) (32 * j + 15) 31

private def directed (s : ℕ → Bool) (e : Edge) : Bool := s e.1 && !s e.2

private def readCut (s : ℕ → Bool) (v : ℕ) : Bool := s (port v) != s 31

private theorem block_bound (s : ℕ → Bool) (j : ℕ) (e : Edge) :
    (block j e).countP (cross s) ≤ 18 + 2 * (directed (readCut s) e).toNat := by
  have h₀ := diamond_bound s (32 * j) (port e.1) (port e.2)
  have h₁ := diamond_bound s (32 * j + 3) (port e.1) 31
  have h₂ := diamond_bound s (32 * j + 6) (port e.2) (32 * j + 15)
  have h₃ := diamond_bound s (32 * j + 9) (32 * j + 15) 31
  simp only [block, List.countP_append]
  have h : (s (port e.1) != s (port e.2)).toNat + (s (port e.1) != s 31).toNat +
      (s (port e.2) != s (32 * j + 15)).toNat + (s (32 * j + 15) != s 31).toNat ≤
      2 + 2 * (directed (readCut s) e).toNat := by
    unfold directed readCut
    cases s (port e.1) <;> cases s (port e.2) <;> cases s (32 * j + 15) <;>
      cases s 31 <;> decide
  omega

private def edges (E : List Edge) : List Edge :=
  E.zipIdx.flatMap fun p => block p.2 p.1

private def target (i : MaxDirectedCut.MaxDirectedCutInstance) :
    SimpleMaxCutComparabilityInstance :=
  (32 * (i.1 + i.2.1.length + 2), edges i.2.1, 18 * i.2.1.length + 2 * i.2.2)

private theorem block_first {j : ℕ} {e p : Edge} (h : p ∈ block j e) :
    p.1 / 32 = j ∧ p.1 % 32 ≤ 11 := by
  rcases p with ⟨u, v⟩
  simp only [block, diamond, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  dsimp
  omega

private theorem block_second {j : ℕ} {e p : Edge} (h : p ∈ block j e) :
    p.2 / 32 = j ∨ p.2 % 32 = 31 := by
  rcases p with ⟨u, v⟩
  simp only [block, diamond, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, port] at h
  dsimp
  omega

private theorem block_irrefl {j u : ℕ} {e : Edge} : (u, u) ∉ block j e := by
  intro h
  simp only [block, diamond, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, port] at h
  omega

private theorem block_trans {j u v w : ℕ} {e : Edge}
    (h : (u, v) ∈ block j e) (h' : (v, w) ∈ block j e) : (u, w) ∈ block j e := by
  have hv := (block_first h').2
  simp only [block, diamond, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  rcases h with ((h | h) | h) | h <;> rcases h with h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp [port] at hv
  all_goals
    simp [block, diamond, port, Nat.add_assoc] at h' ⊢
    omega

private theorem edges_trans {E : List Edge} {u v w : ℕ}
    (h : (u, v) ∈ edges E) (h' : (v, w) ∈ edges E) : (u, w) ∈ edges E := by
  obtain ⟨⟨e, j⟩, hj, he⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨f, k⟩, hk, hf⟩ := List.mem_flatMap.mp h'
  have h₁ := block_second he
  have h₂ := block_first hf
  have hjk : j = k := by dsimp at h₁ h₂; omega
  subst k
  have hef : e = f := Option.some.inj
    ((List.mem_zipIdx_iff_getElem?.mp hj).symm.trans (List.mem_zipIdx_iff_getElem?.mp hk))
  subst f
  exact List.mem_flatMap.mpr ⟨(e, j), hj, block_trans he hf⟩

private theorem edges_irrefl {E : List Edge} {u : ℕ} : (u, u) ∉ edges E := by
  intro h
  obtain ⟨⟨e, j⟩, _, he⟩ := List.mem_flatMap.mp h
  exact block_irrefl he

private theorem edges_comparability (E : List Edge) (n : ℕ) :
    ∃ r : Fin n → Fin n → Prop, IsStrictOrder (Fin n) r ∧
      ∀ u v, (edgeGraph n (edges E)).Adj u v ↔ r u v ∨ r v u := by
  let r (u v : Fin n) := (u.val, v.val) ∈ edges E
  refine ⟨r, { irrefl := fun _ => edges_irrefl, trans := fun _ _ _ => edges_trans },
    fun u v => ?_⟩
  change (u ≠ v ∧ (r u v ∨ r v u)) ↔ r u v ∨ r v u
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  exact h.elim edges_irrefl edges_irrefl

private theorem block_nodup (j : ℕ) (e : Edge) (he : e.1 ≠ e.2) :
    (block j e).Nodup := by
  simp [block, diamond, port]
  omega

private theorem edges_nodup {E : List Edge} (he : ∀ e ∈ E, e.1 ≠ e.2) :
    (edges E).Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · rintro ⟨e, j⟩ hj
    have h := List.mem_zipIdx_iff_getElem?.mp hj
    exact block_nodup j e (he e (List.mem_of_getElem? h))
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij p hp hq
    simp only [List.getElem_zipIdx, Nat.zero_add] at hp hq
    have h₁ := block_first hp
    have h₂ := block_first hq
    omega

private theorem target_wellFormed {i : MaxDirectedCut.MaxDirectedCutInstance}
    (hi : MaxDirectedCut.WellFormed i) : WellFormed (target i) := by
  have hk := hi.2
  refine ⟨⟨edges_nodup (fun e he => (hi.1.2 e he).2.2), ?_⟩,
    edges_comparability _ _, by dsimp [target]; omega⟩
  intro p hp
  obtain ⟨⟨e, j⟩, hj, he⟩ := List.mem_flatMap.mp hp
  obtain ⟨hj', hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hj)
  have hm : e ∈ i.2.1 := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
  obtain ⟨hu, hv, _⟩ := hi.1.2 e hm
  have hb : p.1 < (target i).1 ∧ p.2 < (target i).1 := by
    rcases p with ⟨a, b⟩
    simp only [block, diamond, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, port] at he
    dsimp [target]
    dsimp at hj'
    omega
  refine ⟨hb.1, hb.2, ?_, ?_⟩
  · intro h
    have hp' : (p.1, p.2) ∈ edges i.2.1 := hp
    rw [h] at hp'
    exact edges_irrefl hp'
  · intro h
    exact edges_irrefl (edges_trans hp h)

private theorem edges_bound (s : ℕ → Bool) (E : List Edge) :
    (edges E).countP (cross s) ≤ 18 * E.length + 2 * E.countP (directed (readCut s)) := by
  have h (L : List (Edge × ℕ)) :
      (L.flatMap fun p => block p.2 p.1).countP (cross s) ≤
        18 * L.length + 2 * L.countP (fun p => directed (readCut s) p.1) := by
    induction L with
    | nil => simp
    | cons p L ih =>
      have hb := block_bound s p.2 p.1
      simp only [List.flatMap_cons, List.countP_append, List.length_cons, List.countP_cons]
      cases hd : directed (readCut s) p.1 <;> simp [hd] at hb ⊢ <;> omega
  have hc : E.zipIdx.countP (fun p => directed (readCut s) p.1) =
      E.countP (directed (readCut s)) := by
    simpa only [List.zipIdx_map_fst, Function.comp_def] using
      (List.countP_map (p := directed (readCut s)) (f := Prod.fst) (l := E.zipIdx)).symm
  simpa only [edges, List.length_zipIdx, hc] using h E.zipIdx

private def localColor (s : ℕ → Bool) (e : Edge) (k : ℕ) : Bool :=
  if k = 0 ∨ k = 3 then s e.1
  else if k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 then !s e.1
  else if k = 6 ∨ k = 10 ∨ k = 11 then s e.2
  else !s e.2

private def liftCut (E : List Edge) (s : ℕ → Bool) (v : ℕ) : Bool :=
  if v % 32 = 31 then if v / 32 = 0 then false else s (v / 32 - 1)
  else localColor s (E.getD (v / 32) (0, 0)) (v % 32)

private theorem liftCut_port (E : List Edge) (s : ℕ → Bool) (v : ℕ) :
    liftCut E s (port v) = s v := by
  have hd : port v / 32 = v + 1 := by unfold port; omega
  have hm : port v % 32 = 31 := by unfold port; omega
  simp [liftCut, hm, hd]

private theorem liftCut_block (E : List Edge) (s : ℕ → Bool) (j : ℕ) (e : Edge)
    (hj : E.getD j (0, 0) = e) :
    (block j e).countP (cross (liftCut E s)) = 18 + 2 * (directed s e).toNat := by
  have hd (k : ℕ) (hk : k < 32) : (32 * j + k) / 32 = j := by omega
  have hm (k : ℕ) (hk : k < 32) : (32 * j + k) % 32 = k := by omega
  have h₀ : liftCut E s 31 = false := by simp [liftCut]
  have hc (k : ℕ) (hk : k < 16) : liftCut E s (32 * j + k) = localColor s e k := by
    simp only [liftCut, hd k (by omega), hm k (by omega),
      ite_eq_right (show k ≠ 31 by omega), hj]
  have h₁₅ : liftCut E s (32 * j + 15) = !s e.2 := by
    simpa [localColor] using hc 15 (by decide)
  have d₀ := diamond_full (liftCut E s) (32 * j) (port e.1) (port e.2)
    (by simpa [localColor, liftCut_port] using hc 0 (by decide))
    (by simpa [localColor, liftCut_port] using hc 1 (by decide))
    (by simpa [localColor, liftCut_port] using hc 2 (by decide))
  have d₁ := diamond_full (liftCut E s) (32 * j + 3) (port e.1) 31
    (by simpa [localColor, liftCut_port] using hc 3 (by decide))
    (by simpa [localColor, liftCut_port, Nat.add_assoc] using hc 4 (by decide))
    (by simpa [localColor, liftCut_port, Nat.add_assoc] using hc 5 (by decide))
  have d₂ := diamond_full (liftCut E s) (32 * j + 6) (port e.2) (32 * j + 15)
    (by simpa [localColor, liftCut_port] using hc 6 (by decide))
    (by simpa [localColor, liftCut_port, Nat.add_assoc] using hc 7 (by decide))
    (by simpa [localColor, liftCut_port, Nat.add_assoc] using hc 8 (by decide))
  have d₃ := diamond_full (liftCut E s) (32 * j + 9) (32 * j + 15) 31
    (by simpa [localColor, h₁₅] using hc 9 (by decide))
    (by simpa [localColor, h₁₅, Nat.add_assoc] using hc 10 (by decide))
    (by simpa [localColor, h₁₅, Nat.add_assoc] using hc 11 (by decide))
  simp only [block, List.countP_append, d₀, d₁, d₂, d₃, liftCut_port, h₀, h₁₅]
  unfold directed
  cases s e.1 <;> cases s e.2 <;> decide

private theorem edges_full (E : List Edge) (s : ℕ → Bool) :
    (edges E).countP (cross (liftCut E s)) = 18 * E.length + 2 * E.countP (directed s) := by
  have h (L : List (Edge × ℕ)) (hL : ∀ p ∈ L, E.getD p.2 (0, 0) = p.1) :
      (L.flatMap fun p => block p.2 p.1).countP (cross (liftCut E s)) =
        18 * L.length + 2 * L.countP (fun p => directed s p.1) := by
    induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.flatMap_cons, List.countP_append, liftCut_block E s p.2 p.1 (hL p (by simp)),
        ih (fun p hp => hL p (by simp [hp]))]
      simp only [List.length_cons, List.countP_cons]
      cases directed s p.1 <;> simp <;> omega
  have hc : E.zipIdx.countP (fun p => directed s p.1) = E.countP (directed s) := by
    simpa only [List.zipIdx_map_fst, Function.comp_def] using
      (List.countP_map (p := directed s) (f := Prod.fst) (l := E.zipIdx)).symm
  have hg (p : Edge × ℕ) (hp : p ∈ E.zipIdx) : E.getD p.2 (0, 0) = p.1 := by
    rw [List.getD_eq_getElem?_getD, List.mem_zipIdx_iff_getElem?.mp hp]
    rfl
  simpa only [edges, List.length_zipIdx, hc] using h E.zipIdx hg

private theorem feasible_count {i : SimpleMaxCutComparabilityInstance}
    (hi : MaxCut.WellFormed i) :
    SimpleMaxCutComparabilityFeasible i ↔ ∃ s : ℕ → Bool, i.2.2 ≤ i.2.1.countP (cross s) := by
  classical
  constructor
  · rintro ⟨S, _, C, hC, hk, hs⟩
    let s := fun v => decide (v ∈ S)
    have hall : ∀ e ∈ C, cross s e = true := by
      intro e he
      rcases hs e he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [cross, s, h₁, h₂]
    have hc : C.countP (cross s) = C.length := List.countP_eq_length.mpr hall
    refine ⟨s, hk.trans ?_⟩
    rw [← hc, List.countP_eq_length_filter, List.countP_eq_length_filter]
    exact (hC.filter (cross s)).length_le
  · rintro ⟨s, hs⟩
    let S := (Finset.range i.1).filter fun v => s v
    refine ⟨S, fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1,
      i.2.1.filter (cross s), List.filter_sublist,
      by simpa only [List.countP_eq_length_filter] using hs, ?_⟩
    intro e he
    obtain ⟨he, hc⟩ := List.mem_filter.mp he
    obtain ⟨h₁, h₂, _⟩ := hi.2 e he
    simp only [S, Finset.mem_filter, Finset.mem_range, h₁, h₂, true_and]
    change (s e.1 != s e.2) = true at hc
    cases h₁ : s e.1 <;> cases h₂ : s e.2 <;> simp_all

private theorem directed_feasible_count {i : MaxDirectedCut.MaxDirectedCutInstance}
    (hi : MaxDirectedCut.WellFormed i) :
    MaxDirectedCut.MaxDirectedCutFeasible i ↔
      ∃ s : ℕ → Bool, i.2.2 ≤ i.2.1.countP (directed s) := by
  classical
  have count (V : Finset (Fin i.1)) (s : ℕ → Bool)
      (hs : ∀ v : Fin i.1, v ∈ V ↔ s v = true) :
      MaxDirectedCut.cutSize i V = i.2.1.countP (directed s) := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hi.1.1.filter (directed s))]
    unfold MaxDirectedCut.cutSize
    apply Finset.card_bij (fun p _ => (p.1.val, p.2.val))
    · intro p hp
      simp only [List.mem_toFinset, List.mem_filter, directed, Bool.and_eq_true,
        Bool.not_eq_true', ← Bool.not_eq_true, ← hs]
      exact (Finset.mem_filter.mp hp).2
    · intro p _ q _ hpq
      exact Prod.ext (Fin.ext (Prod.mk.inj hpq).1) (Fin.ext (Prod.mk.inj hpq).2)
    · intro e he
      have he' : e ∈ i.2.1 ∧ directed s e = true := by simpa using he
      obtain ⟨hu, hv, _⟩ := hi.1.2 e he'.1
      refine ⟨(⟨e.1, hu⟩, ⟨e.2, hv⟩), ?_, rfl⟩
      simpa [Finset.mem_filter, MaxDirectedCut.Graph, directed, hs] using he'
  constructor
  · rintro ⟨V, hV⟩
    let s := fun v => decide (∃ hv : v < i.1, (⟨v, hv⟩ : Fin i.1) ∈ V)
    have hs (v : Fin i.1) : v ∈ V ↔ s v = true := by simp [s]
    exact ⟨s, (count V s hs) ▸ hV⟩
  · rintro ⟨s, hs⟩
    let V := Finset.univ.filter fun v : Fin i.1 => s v
    have hV (v : Fin i.1) : v ∈ V ↔ s v = true := by simp [V]
    exact ⟨V, (count V s hV).symm ▸ hs⟩

private theorem target_feasible {i : MaxDirectedCut.MaxDirectedCutInstance}
    (hi : MaxDirectedCut.WellFormed i) :
    SimpleMaxCutComparabilityFeasible (target i) ↔ MaxDirectedCut.MaxDirectedCutFeasible i := by
  rw [feasible_count (target_wellFormed hi).1, directed_feasible_count hi]
  constructor
  · rintro ⟨s, hs⟩
    have hb := edges_bound s i.2.1
    refine ⟨readCut s, ?_⟩
    change 18 * i.2.1.length + 2 * i.2.2 ≤ (edges i.2.1).countP (cross s) at hs
    omega
  · rintro ⟨s, hs⟩
    refine ⟨liftCut i.2.1 s, ?_⟩
    change 18 * i.2.1.length + 2 * i.2.2 ≤ (edges i.2.1).countP (cross (liftCut i.2.1 s))
    rw [edges_full]
    omega

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory

private theorem polyDiamond {α : Type} [BitstringEncoding α] {a u v : α → ℕ}
    (ha : PolyRaw a) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun x => diamond (a x) (u x) (v x)) := by
  have h₁ := ha.natAdd (PolyRaw.const 1)
  have h₂ := ha.natAdd (PolyRaw.const 2)
  exact PolyRaw.cons (ha.pair hu) (PolyRaw.cons (ha.pair h₁)
    (PolyRaw.cons (h₁.pair hu) (PolyRaw.cons (ha.pair h₂)
      (PolyRaw.cons (h₂.pair hu) (PolyRaw.singleton (ha.pair hv))))))

private theorem polyBlock : PolyRaw (fun p : Edge × ℕ => block p.2 p.1) := by
  have hj : PolyRaw (fun p : Edge × ℕ => 32 * p.2) :=
    (PolyRaw.const 32).natMul PolyRaw.snd
  have hu : PolyRaw (fun p : Edge × ℕ => port p.1.1) :=
    ((PolyRaw.const 32).natMul
      ((PolyRaw.fst.comp PolyRaw.fst).natAdd (PolyRaw.const 1))).natAdd (PolyRaw.const 31)
  have hv : PolyRaw (fun p : Edge × ℕ => port p.1.2) :=
    ((PolyRaw.const 32).natMul
      ((PolyRaw.fst.comp PolyRaw.snd).natAdd (PolyRaw.const 1))).natAdd (PolyRaw.const 31)
  have hd := hj.natAdd (PolyRaw.const 15)
  exact (polyDiamond hj hu hv).append
    ((polyDiamond (hj.natAdd (PolyRaw.const 3)) hu (PolyRaw.const 31)).append
      ((polyDiamond (hj.natAdd (PolyRaw.const 6)) hv hd).append
        (polyDiamond (hj.natAdd (PolyRaw.const 9)) hd (PolyRaw.const 31))))

private theorem polyTarget : PolyRaw target := by
  have he : PolyRaw (fun i : MaxDirectedCut.MaxDirectedCutInstance => i.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have hl := he.comp PolyRaw.length
  have hn := (PolyRaw.const 32).natMul
    ((PolyRaw.fst.natAdd hl).natAdd (PolyRaw.const 2))
  have hk := ((PolyRaw.const 18).natMul hl).natAdd
    ((PolyRaw.const 2).natMul (PolyRaw.snd.comp PolyRaw.snd))
  have hb : PolyRaw (fun i : MaxDirectedCut.MaxDirectedCutInstance => edges i.2.1) :=
    PolyRaw.listFlatMapIdx he (PolyRaw.snd.comp polyBlock)
  exact hn.pair (hb.pair hk)

private def good (x : List Bool) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  (BanksWinner.nodupRaw false E && allF MinimumEquivalentDigraph.arcOkRaw N E) &&
    decide (0 < Computability.decodeNat K)

private theorem good_encode (i : MaxDirectedCut.MaxDirectedCutInstance) :
    good (bitEncode i) = decide (MaxDirectedCut.WellFormed i) := by
  obtain ⟨n, E, K⟩ := i
  have he : bitDecode (bitEncode E) = some E := bitDecode_bitEncode E
  have hn : Computability.decodeNat (bitEncode n) = n :=
    Option.some.inj (bitDecode_bitEncode n)
  have hk : Computability.decodeNat (bitEncode K) = K :=
    Option.some.inj (bitDecode_bitEncode K)
  have h := allF_decode he (fun a e ha => MinimumEquivalentDigraph.arcOkRaw_eq (bitEncode n) ha)
  simp only [PolyRaw.encode_pair, good, firstFrame_delimit, afterFrame_delimit,
    BanksWinner.nodupRaw_pair he, h, hn, hk]
  apply Bool.eq_iff_iff.mpr
  simp [MaxDirectedCut.WellFormed, List.all_eq_true, MinimumEquivalentDigraph.arcOk, and_assoc]

private theorem polyGood : IsPolyTime good := by
  have hN := polyFirstFrame
  have hE := polyAfterFrame.comp polyFirstFrame
  have hK := polyAfterFrame.comp polyAfterFrame
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (BanksWinner.polyNodupRaw false hE)
      (polyAllF MinimumEquivalentDigraph.polyArcOkRaw hN hE))
    (polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hK)

private theorem polyWellFormed :
    PolyRaw (fun i : MaxDirectedCut.MaxDirectedCutInstance =>
      decide (MaxDirectedCut.WellFormed i)) := by
  refine ⟨fun x => bitEncode (good x),
    polyGood.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun i => ?_⟩
  exact congrArg bitEncode (good_encode i)

private def checkedTarget (i : MaxDirectedCut.MaxDirectedCutInstance) :
    SimpleMaxCutComparabilityInstance :=
  if decide (MaxDirectedCut.WellFormed i) then target i else (0, [], 0)

private def reduction (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := MaxDirectedCut.MaxDirectedCutInstance) x).elim
    (0, [], 0) checkedTarget)

private theorem polyReduction : IsPolyTime reduction := by
  have hc := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have ht : PolyRaw checkedTarget :=
    polyWellFormed.ite polyTarget (PolyRaw.const (0, [], 0))
  exact (PolyRaw.decodeElim hc hd ht (0, [], 0)).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem reduction_correct (x : List Bool) :
    MaxDirectedCut.maxDirectedCutDec x = simpleMaxCutComparabilityDec (reduction x) := by
  classical
  unfold reduction MaxDirectedCut.maxDirectedCutDec simpleMaxCutComparabilityDec
  rw [bitDecode_bitEncode]
  cases hx : bitDecode (α := MaxDirectedCut.MaxDirectedCutInstance) x with
  | none => simp [WellFormed]
  | some i =>
    by_cases hi : MaxDirectedCut.WellFormed i
    · simp only [Option.elim_some, checkedTarget, decide_eq_true hi, ↓reduceIte,
        target_wellFormed hi, true_and]
      exact Bool.eq_iff_iff.mpr (by simpa [hi] using (target_feasible hi).symm)
    · simp [checkedTarget, hi, WellFormed]

/-- **SAT reduces to SIMPLE MAX CUT on comparability graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Pocai (2016), Theorem 2.3; Garey and Johnson (1979),
[ND16]. -/
public theorem satDec_polyManyOneRed_simpleMaxCutComparability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simpleMaxCutComparabilityDec
    := by
  exact MaxDirectedCut.satDec_polyManyOneRed_maxDirectedCut.trans
    ⟨reduction, polyReduction, reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutComparability
