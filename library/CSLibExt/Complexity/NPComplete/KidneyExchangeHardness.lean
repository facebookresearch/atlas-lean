/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KidneyExchangeDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Short cycle covers from dense SAT

The reduction from dense SAT produces instances with length bound three. Each variable
has a bidirectional even ring with two spare pairs and one pair per clause. The two
alternating matchings represent truth values. Clause vertices participate in directed
triangles with matched pairs representing satisfying literals.

Source for the underlying result: D. J. Abraham, A. Blum and T. Sandholm, *Clearing
algorithms for barter exchange markets: enabling nationwide kidney exchanges*, Proceedings
of the 8th ACM Conference on Electronic Commerce (EC 2007), 295–304,
doi:10.1145/1250910.1250954, Theorem 1 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.KidneyExchange

open Cslib.Complexity.DenseSAT

/-! ### Numbering the vertices of a short cycle cover -/

private def Covers {V : Type} (es : List (V × V)) (f : V → V) : Prop :=
  ∀ v, (v, f v) ∈ es ∧ (f (f v) = v ∨ f (f (f v)) = v)

private theorem Covers.bijective {V : Type} [Finite V] {es : List (V × V)} {f : V → V}
    (h : Covers es f) : Function.Bijective f := by
  have hs : Function.Surjective f := by
    intro v
    rcases (h v).2 with h₂ | h₃
    · exact ⟨_, h₂⟩
    · exact ⟨_, h₃⟩
  exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩

private def number {V : Type} {k : ℕ} (e : V ≃ Fin k) (p : V × V) : ℕ × ℕ :=
  ((e p.1).val, (e p.2).val)

private theorem numbered {V : Type} [Finite V] {k : ℕ} (e : V ≃ Fin k) (es : List (V × V))
    (hd : es.Nodup) (hl : ∀ p ∈ es, p.1 ≠ p.2) :
    WellFormed (k, es.map (number e), 3) ∧
      (KidneyExchangeFeasible (k, es.map (number e), 3) ↔ ∃ f, Covers es f) := by
  have hi : Function.Injective (number e) := by
    intro p q h
    exact Prod.ext (e.injective (Fin.ext (congrArg Prod.fst h)))
      (e.injective (Fin.ext (congrArg Prod.snd h)))
  have adj (x y : V) : (Graph (k, es.map (number e), 3)).Adj (e x) (e y) ↔ (x, y) ∈ es := by
    change number e (x, y) ∈ es.map (number e) ↔ _
    exact List.mem_map_of_injective hi
  constructor
  · refine ⟨hd.map hi, ?_, le_rfl⟩
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨(e q.1).isLt, (e q.2).isLt, fun h => hl q hq (e.injective (Fin.ext h))⟩
  constructor
  · rintro ⟨σ, hσ⟩
    let f (x : V) := e.symm (σ (e x))
    have hf (x : V) : e (f x) = σ (e x) := e.apply_symm_apply _
    refine ⟨f, fun x => ⟨(adj _ _).mp (by rw [hf]; exact (hσ _).1), ?_⟩⟩
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts (e x))
    have hle : Function.minimalPeriod σ (e x) ≤ 3 := (hσ _).2
    have hper := Function.isPeriodicPt_minimalPeriod σ (e x)
    rcases show Function.minimalPeriod σ (e x) = 1 ∨ Function.minimalPeriod σ (e x) = 2 ∨
        Function.minimalPeriod σ (e x) = 3 by omega with h | h | h <;> rw [h] at hper
    · have he : σ (e x) = e x := hper
      left
      apply e.injective
      rw [hf, hf, he, he]
    · exact Or.inl (e.injective (by rw [hf, hf]; exact hper))
    · exact Or.inr (e.injective (by rw [hf, hf, hf]; exact hper))
  · rintro ⟨f, hf⟩
    let σ := (e.symm.trans (Equiv.ofBijective f hf.bijective)).trans e
    have he (x : V) : σ (e x) = e (f x) := by simp [σ]
    refine ⟨σ, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective v
    refine ⟨by rw [he, adj]; exact (hf x).1, ?_⟩
    rcases (hf x).2 with h | h
    · have hp : Function.IsPeriodicPt σ 2 (e x) := by
        change σ (σ (e x)) = e x
        rw [he, he, h]
      exact (hp.minimalPeriod_le (by decide)).trans (by decide : 2 ≤ 3)
    · have hp : Function.IsPeriodicPt σ 3 (e x) := by
        change σ (σ (σ (e x))) = e x
        rw [he, he, he, h]
      exact hp.minimalPeriod_le (by decide : 0 < 3)

/-! ### Arcs in the literal rings and at the clause vertices -/

private abbrev Pair (n m : ℕ) := Fin n × Fin (m + 2)
private abbrev Vertex (n m : ℕ) := Pair n m ⊕ Pair n m ⊕ Fin m
private abbrev Matrix := ℕ → ℕ → Option Bool

variable {n m : ℕ}

private abbrev left (p : Pair n m) : Vertex n m := .inl p
private abbrev right (p : Pair n m) : Vertex n m := .inr (.inl p)
private abbrev clause (j : Fin m) : Vertex n m := .inr (.inr j)
private abbrev port (i : Fin n) (j : Fin m) : Pair n m := (i, j.castAdd 2)

private def shift (p : Pair n m) : Pair n m := (p.1, finRotate _ p.2)

private theorem shift_ne (p : Pair n m) : shift p ≠ p := by
  intro h
  have h' := congrArg (fun q : Pair n m => q.2.val) h
  simp only [shift, coe_finRotate] at h'
  split at h' <;> simp_all

private def mate (p : Pair n m) (b : Bool) := if b then shift p else p

private theorem mate_fst (p : Pair n m) (b : Bool) : (mate p b).1 = p.1 := by
  cases b <;> rfl

private def ring (p : Pair n m) : List (Vertex n m × Vertex n m) :=
  [(left p, right p), (right p, left p), (left p, right (shift p)), (right (shift p), left p)]

private def spokes (t : Matrix) (q : Fin n × Fin m) : List (Vertex n m × Vertex n m) :=
  (clause q.2, left (port q.1 q.2)) ::
    (t q.1 q.2).toList.map fun b => (right (mate (port q.1 q.2) b), clause q.2)

private def grid (a b : ℕ) := List.finRange a ×ˢ List.finRange b

private def arcs (n m : ℕ) (t : Matrix) :=
  (grid n (m + 2)).flatMap ring ++ (grid n m).flatMap (spokes t)

private theorem mem_arcs {t : Matrix} {x y : Vertex n m} : (x, y) ∈ arcs n m t ↔
    (∃ p, (x, y) ∈ ring p) ∨ (∃ i j, x = clause j ∧ y = left (port i j)) ∨
      ∃ (i : Fin n) (j : Fin m) (b : Bool),
        t i j = some b ∧ x = right (mate (port i j) b) ∧ y = clause j := by
  simp only [arcs, List.mem_append, List.mem_flatMap, grid, Prod.exists, List.mem_product,
    List.mem_finRange, true_and, spokes, List.mem_cons, List.mem_map, Option.mem_toList,
    Prod.mk.injEq, exists_or]
  simp only [eq_comm]

private theorem arcs_good (n m : ℕ) (t : Matrix) :
    (arcs n m t).Nodup ∧ ∀ p ∈ arcs n m t, p.1 ≠ p.2 := by
  have hd (a b : ℕ) : (grid a b).Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  constructor
  · apply List.Nodup.append
    · refine List.nodup_flatMap.mpr ⟨fun p _ => ?_, (hd _ _).imp ?_⟩
      · simp [ring, left, right, (shift_ne p).symm]
      · intro p q h e he he'
        simp only [ring, List.mem_cons, List.not_mem_nil, or_false, left, right] at he he'
        grind
    · refine List.nodup_flatMap.mpr ⟨fun q _ => ?_, (hd _ _).imp ?_⟩
      · cases h : t q.1 q.2 <;> simp [spokes, h, clause, right]
      · rintro ⟨i, j⟩ ⟨k, l⟩ h e he he'
        simp only [spokes, List.mem_cons, List.mem_map, clause, left, right] at he he'
        grind [mate_fst]
    · intro e he he'
      obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp he
      obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp he'
      simp only [ring, spokes, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        left, right, clause] at hp hq
      grind
  · rintro ⟨x, y⟩ h (he : x = y)
    subst y
    rcases mem_arcs.mp h with ⟨p, hp⟩ | ⟨i, j, h, h'⟩ | ⟨i, j, b, _, h, h'⟩
    · simp [ring, left, right] at hp
      grind
    · cases h.symm.trans h'
    · cases h.symm.trans h'

/-! ### Alternating matchings -/

private theorem mate_injective (p : Pair n m) : Function.Injective (mate p) := by
  intro b c h
  cases b <;> cases c <;> simp_all [mate, shift_ne, (shift_ne p).symm]

private def Satisfied (n m : ℕ) (t : Matrix) :=
  ∃ a : Fin n → Bool, ∀ j : Fin m, ∃ i : Fin n, t i j = some (a i)

private theorem cover_of_satisfied {t : Matrix} (hs : Satisfied n m t) :
    ∃ f, Covers (arcs n m t) f := by
  classical
  obtain ⟨a, ha⟩ := hs
  choose i hi using ha
  let sel (j : Fin m) := port (i j) j
  have inj : Function.Injective sel := by
    intro j k h
    exact Fin.ext (congrArg (fun p : Pair n m => p.2.val) h)
  let μ (p : Pair n m) := mate p (a p.1)
  have hμ : Function.Injective μ := by
    rintro ⟨u, j⟩ ⟨v, k⟩ h
    have huv : u = v := by simpa [μ, mate_fst] using congrArg Prod.fst h
    subst v
    change mate (u, j) (a u) = mate (u, k) (a u) at h
    cases hb : a u <;> simpa [mate, hb, shift] using h
  let M := Equiv.ofBijective μ ⟨hμ, Finite.injective_iff_surjective.mp hμ⟩
  -- The chosen occurrence returns through its clause, all other pairs return directly.
  let back (p : Pair n m) := if h : ∃ j, sel j = p then clause h.choose else left p
  have selected (j : Fin m) : back (sel j) = clause j := by
    have h : ∃ k, sel k = sel j := ⟨j, rfl⟩
    exact (dite_eq_left h).trans (congrArg clause (inj h.choose_spec))
  let f : Vertex n m → Vertex n m := Sum.elim (fun p => right (M p))
    (Sum.elim (fun q => back (M.symm q)) (fun j => left (sel j)))
  have hA (p) : f (left p) = right (M p) := rfl
  have hB (p) : f (right (M p)) = back p := congrArg back (M.symm_apply_apply p)
  have hC (j) : f (clause j) = left (sel j) := rfl
  have cycle (p) : back p = left p ∨ ∃ j, p = sel j ∧ back p = clause j := by
    by_cases h : ∃ j, sel j = p
    · obtain ⟨j, rfl⟩ := h
      exact .inr ⟨j, rfl, selected j⟩
    · exact .inl (dite_eq_right h)
  have pair (p) : (left p, right (M p)) ∈ ring p ∧ (right (M p), left p) ∈ ring p := by
    change (left p, right (mate p (a p.1))) ∈ ring p ∧ (right (mate p (a p.1)), left p) ∈ ring p
    cases a p.1 <;> simp [mate, ring]
  refine ⟨f, ?_⟩
  rintro (p | q | j)
  · change (left p, f (left p)) ∈ _ ∧ _
    refine ⟨mem_arcs.mpr (.inl ⟨p, (pair p).1⟩), ?_⟩
    rcases cycle p with h | ⟨j, rfl, h⟩
    · exact .inl ((hB p).trans h)
    · exact .inr (congrArg f ((hB _).trans h))
  · obtain ⟨p, rfl⟩ := M.surjective q
    change (right (M p), f (right (M p))) ∈ _ ∧ _
    rcases cycle p with h | ⟨j, rfl, h⟩
    · refine ⟨by rw [hB, h]; exact mem_arcs.mpr (.inl ⟨p, (pair p).2⟩), ?_⟩
      exact .inl (congrArg f ((hB _).trans h))
    · refine ⟨?_, .inr (congrArg (fun v => f (f v)) ((hB _).trans h))⟩
      rw [hB, h]
      exact mem_arcs.mpr (.inr (.inr ⟨i j, j, a (i j), hi j, rfl, rfl⟩))
  · refine ⟨mem_arcs.mpr (.inr (.inl ⟨i j, j, rfl, rfl⟩)), .inr ?_⟩
    change f (f (f (clause j))) = clause j
    rw [hC, hA, hB, selected]

private theorem satisfied_of_cover {t : Matrix} {f : Vertex n m → Vertex n m}
    (hf : Covers (arcs n m t) f) : Satisfied n m t := by
  have hm (p : Pair n m) : ∃ b, f (left p) = right (mate p b) := by
    rcases mem_arcs.mp (hf (left p)).1 with ⟨q, hq⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩
    · have hq' : (p = q ∧ f (left p) = right q) ∨
          (p = q ∧ f (left p) = right (shift q)) := by
        simpa [ring, left, right] using hq
      rcases hq' with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    · cases h
    · cases h
  choose b hb using hm
  -- Once a pair uses the shifted edge, the next pair cannot take that same endpoint.
  have next (p : Pair n m) (h : b p = true) : b (shift p) = true := by
    cases h' : b (shift p) with
    | true => rfl
    | false =>
      have he : f (left (shift p)) = f (left p) := by rw [hb, hb, h, h']; rfl
      exact (shift_ne p (Sum.inl.inj (hf.bijective.1 he))).elim
  have uniform (i : Fin n) (j k : Fin (m + 2)) (h : b (i, j) = true) : b (i, k) = true := by
    have run (r : ℕ) : b (i, (finRotate (m + 2))^[r] j) = true := by
      induction r with
      | zero => exact h
      | succ r ih => rw [Function.iterate_succ_apply']; exact next _ ih
    have hh := run (k - j).val
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel] at hh
    exact hh
  refine ⟨fun i => b (i, 0), fun j => ?_⟩
  have hc : ∃ i, f (clause j) = left (port i j) := by
    rcases mem_arcs.mp (hf (clause j)).1 with ⟨p, hp⟩ | ⟨i, k, h, h'⟩ | ⟨_, _, _, _, h, _⟩
    · simp [ring, left, right, clause] at hp
    · cases h
      exact ⟨i, h'⟩
    · cases h
  obtain ⟨i, hi⟩ := hc
  -- A return from the right side through this clause determines the literal's sign.
  have ret : f (right (mate (port i j) (b (port i j)))) = clause j := by
    have h := (hf (clause j)).2
    rw [hi, hb] at h
    exact h.resolve_left (by simp [right, clause])
  have hr := (hf (right (mate (port i j) (b (port i j))))).1
  rw [ret] at hr
  rcases mem_arcs.mp hr with ⟨p, hp⟩ | ⟨_, _, h, _⟩ | ⟨u, v, c, ht, he, hv⟩
  · simp [ring, left, right, clause] at hp
  · cases h
  · cases hv
    have hm' := Sum.inl.inj (Sum.inr.inj he)
    have hiu : i = u := by simpa only [mate_fst] using congrArg Prod.fst hm'
    subst u
    have heq : b (port i j) = b (i, 0) := Bool.eq_iff_iff.mpr
      ⟨uniform i _ _, uniform i _ _⟩
    exact ⟨i, by rw [ht, ← mate_injective _ hm', heq]⟩

private def labels (n m : ℕ) : Vertex n m ≃ Fin (n * (m + 2) + (n * (m + 2) + m)) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv

private abbrev Bits := List Bool

private def literal (w : Bits) (i j : ℕ) : Option Bool :=
  ((decodeCNF w)[j]?.getD [])[i]?.getD none

private def target (w : Bits) : KidneyExchangeInstance :=
  let n := w.length
  let m := (decodeCNF w).length
  (n * (m + 2) + (n * (m + 2) + m), (arcs n m (literal w)).map (number (labels n m)), 3)

private theorem satisfied_iff (w : Bits) :
    Satisfied w.length (decodeCNF w).length (literal w) ↔ SAT w := by
  have lit (j : Fin (decodeCNF w).length) (i : ℕ) (b : Bool) :
      literal w i j = some b ↔ (decodeCNF w)[j.val][i]? = some (some b) := by
    simp only [literal, List.getElem?_eq_getElem j.isLt, Option.getD_some]
    cases (decodeCNF w)[j.val][i]? <;> simp
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨List.ofFn a, fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨i, hi⟩ := ha ⟨j, hj⟩
    exact ⟨i, a i, (lit ⟨j, hj⟩ _ _).mp hi, by simp⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a[i.val]?.getD false, fun j => ?_⟩
    obtain ⟨i, b, hi, hb⟩ := ha _ (List.getElem_mem j.isLt)
    have hc := length_le_of_mem_decodeAux w [] _ (List.getElem_mem j.isLt)
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    have hw : i < w.length := hil.trans_le (by simpa using hc)
    exact ⟨⟨i, hw⟩, (lit j i _).mpr (by simpa [hb] using hi)⟩

private theorem correct (w : Bits) :
    WellFormed (target w) ∧ (KidneyExchangeFeasible (target w) ↔ SAT w) := by
  obtain ⟨hd, hl⟩ := arcs_good w.length (decodeCNF w).length (literal w)
  obtain ⟨hw, hf⟩ := numbered (labels _ _) _ hd hl
  exact ⟨hw, hf.trans ((Iff.intro (fun ⟨_, h⟩ => satisfied_of_cover h) cover_of_satisfied).trans
    (satisfied_iff w))⟩

/-! ### Reading a literal in polynomial time

For each polarity, a finite-state scan emits one framed bit mask per clause. Closing the
last frame unconditionally leaves one extra mask, which is excluded from the clause count.
This also handles unterminated clauses and dangling bits of the dense encoding.
-/

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polySize)

private def maskStep (b : Bool) : Option Bool → Bool → Option Bool × Bits
  | none, x => (some x, [])
  | some false, false => (none, [false])
  | some false, true => (none, [true, false])
  | some true, x => (none, [true, (!x) == b])

private def masks (b : Bool) := scan (maskStep b) (fun _ => [false]) none

private def mask (b : Bool) (c : Clause) := c.map (· == some b)

private theorem masks_spec (b : Bool) (w : Bits) :
    ∃ r, masks b w = (((decodeCNF w).map (mask b) ++ [r]).map delimit).flatten := by
  let pre (c : Clause) := (mask b c.reverse).flatMap fun x => [true, x]
  have close (c : Clause) : pre c ++ [false] = delimit (mask b c.reverse) := by
    suffices ∀ l : Bits, l.flatMap (fun x => [true, x]) ++ [false] = delimit l from this _
    intro l
    induction l <;> simp_all [delimit]
  suffices ∀ (v : Bits) (c : Clause), ∃ r, pre c ++ masks b v =
      (((decodeAux v c).map (mask b) ++ [r]).map delimit).flatten from this w []
  intro v c
  induction v, c using decodeAux.induct with
  | case1 v c ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r, ?_⟩
    change pre c ++ ([false] ++ masks b v) = _
    rw [← List.append_assoc, close, decodeAux]
    exact congrArg (delimit (mask b c.reverse) ++ ·) hr
  | case2 v c ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r, ?_⟩
    simpa [pre, mask, masks, maskStep, scan, decodeAux] using hr
  | case3 x v c ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r, ?_⟩
    simpa [pre, mask, masks, maskStep, scan, decodeAux] using hr
  | case4 v c h₁ h₂ h₃ =>
    refine ⟨mask b c.reverse, ?_⟩
    rw [decodeAux.eq_4 v c h₁ h₂ h₃]
    have hv : masks b v = [false] := by
      rcases v with _ | ⟨x, _ | ⟨y, v⟩⟩
      · rfl
      · rfl
      · cases x <;> cases y <;> grind
    simpa [hv] using close c

private theorem poly_count : IsPolyTime (fun w => List.replicate (decodeCNF w).length false) := by
  have hs : IsPolyTime (masks true) := polyScan _ _ _
  have hm : IsPolyTime (marks [false]) := polyBlocks _ _ _
  convert (hs.comp hm).comp polyTail using 2 with w
  obtain ⟨r, hr⟩ := masks_spec true w
  simp only [Function.comp_apply, hr, marks_frames, List.length_append, List.length_map,
    List.length_singleton, List.replicate_succ, List.flatten_cons, List.singleton_append,
    List.tail_cons]
  generalize (decodeCNF w).length = k
  induction k <;> simp_all [List.replicate_succ]

private def present (b : Bool) (w : Bits) (i j : ℕ) : Bool :=
  (frameAt (encodeNat i) (bitEncode (frameAt (encodeNat j) (masks b w)))).headD false

private theorem present_iff (b : Bool) (w : Bits) (i j : ℕ) (hj : j < (decodeCNF w).length) :
    present b w i j ↔ literal w i j = some b := by
  obtain ⟨r, hr⟩ := masks_spec b w
  have he : frameAt (encodeNat j) (masks b w) = mask b (decodeCNF w)[j] := by
    rw [hr, frameAt, undelimitBlocks_flatten_delimit]
    simp only [List.getD_eq_getElem?_getD, decode_encodeNat,
      List.getElem?_append_left (by simpa using hj : j < ((decodeCNF w).map (mask b)).length),
      List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  rw [present, he]
  change (frameAt _ (((mask b (decodeCNF w)[j]).map bitEncode).map delimit).flatten).headD _ = _ ↔ _
  simp only [literal, List.getElem?_eq_getElem hj, Option.getD_some, frameAt,
    undelimitBlocks_flatten_delimit, decode_encodeNat, List.getD_eq_getElem?_getD, mask,
    List.getElem?_map]
  cases (decodeCNF w)[j][i]? with
  | none => simp
  | some a => exact beq_iff_eq

/-! ### Emitting the two grids of arcs

All indices passed to the two nested loops are unary lengths. Only the output vertex
numbers and the indices for frame lookup require binary arithmetic.
-/

private def edgeCode (u v : ℕ) := delimit (delimit (encodeNat u) ++ encodeNat v)

private def ringCode (n m i j : ℕ) :=
  let k := n * (m + 2)
  let a := j + (m + 2) * i
  let b := k + a
  let c := k + ((if j = m + 1 then 0 else j + 1) + (m + 2) * i)
  edgeCode a b ++ (edgeCode b a ++ (edgeCode a c ++ edgeCode c a))

private def spokeCode (w : Bits) (i j : ℕ) :=
  let m := (decodeCNF w).length
  let k := w.length * (m + 2)
  let a := j + (m + 2) * i
  let c := k + (k + j)
  edgeCode c a ++ (if present true w i j then edgeCode (k + (j + 1 + (m + 2) * i)) c
    else if present false w i j then edgeCode (k + a) c else [])

private theorem grid_emit {a b : ℕ} (f : Fin a × Fin b → Bits) (g : ℕ → ℕ → Bits)
    (h : ∀ i j, f (i, j) = g i j) :
    (grid a b).flatMap f = (List.range a).flatMap fun i => (List.range b).flatMap (g i) := by
  rw [← List.map_coe_finRange_eq_range, ← List.map_coe_finRange_eq_range]
  change (List.product (List.finRange a) (List.finRange b)).flatMap f = _
  simp only [List.product, List.flatMap_assoc, List.flatMap_map, h]

private theorem encode_arcs (w : Bits) : bitEncode (target w).2.1 =
    ((List.range w.length).flatMap fun i => (List.range ((decodeCNF w).length + 2)).flatMap
      (ringCode w.length (decodeCNF w).length i)) ++
    ((List.range w.length).flatMap fun i => (List.range (decodeCNF w).length).flatMap
      (spokeCode w i)) := by
  let n := w.length
  let m := (decodeCNF w).length
  let emit (p : Vertex n m × Vertex n m) := delimit (bitEncode (number (labels n m) p))
  have he : bitEncode (target w).2.1 = (arcs n m (literal w)).flatMap emit := by
    change ((((arcs n m (literal w)).map (number (labels n m))).map bitEncode).map
      delimit).flatten = _
    simp only [List.map_map, List.flatMap_def, emit, Function.comp_def]
  rw [he, arcs, List.flatMap_append, List.flatMap_assoc, List.flatMap_assoc]
  congr 1
  · apply grid_emit
    intro i j
    have hr : (finRotate (m + 2) j).val = if j.val = m + 1 then 0 else j.val + 1 := by
      simp only [coe_finRotate, Fin.ext_iff, Fin.val_last]
    simp only [ring, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change _ ++ (_ ++ (edgeCode _ (n * (m + 2) + ((finRotate (m + 2) j).val + (m + 2) * i.val)) ++
      edgeCode (n * (m + 2) + ((finRotate (m + 2) j).val + (m + 2) * i.val)) _)) = _
    rw [hr]
    rfl
  · apply grid_emit
    intro i j
    have hr : (finRotate (m + 2) (j.castAdd 2)).val = j.val + 1 := by
      rw [coe_finRotate_of_ne_last]
      · rfl
      · intro h
        have : j.val = m + 1 := congrArg Fin.val h
        omega
    have hot (b : Bool) := present_iff b w i j j.isLt
    simp only [spokes, List.flatMap_cons, spokeCode, hot]
    cases h : literal w i j with
    | none => simp only [reduceCtorEq, ↓reduceIte]; rfl
    | some b =>
      cases b
      · simp only [↓reduceIte, Option.toList_some, List.map_singleton,
          List.flatMap_singleton]; rfl
      · simp only [↓reduceIte, Option.toList_some, List.map_singleton, List.flatMap_singleton]
        change _ ++ edgeCode (n * (m + 2) + ((finRotate (m + 2) (j.castAdd 2)).val +
          (m + 2) * i.val)) _ = _
        rw [hr]
        rfl

private def Binary (u : Bits → ℕ) := IsPolyTime (fun s => encodeNat (u s))

private theorem Binary.const (k : ℕ) : Binary (fun _ => k) := polyConst _

private theorem Binary.length {x : Bits → Bits} (hx : IsPolyTime x) :
    Binary (fun s => (x s).length) := by
  have h := (hx.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  have read (p : Bits) : firstFrame (delimit p) = p := by simpa using firstFrame_delimit p []
  simpa only [Binary, Function.comp_def, read] using h

private theorem Binary.count {x : Bits → Bits} (hx : IsPolyTime x) :
    Binary (fun s => (decodeCNF (x s)).length) := by
  simpa only [Function.comp_def, List.length_replicate] using Binary.length (hx.comp poly_count)

private theorem Binary.add {u v : Bits → ℕ} (hu : Binary u) (hv : Binary v) :
    Binary (fun s => u s + v s) := by
  unfold Binary at *
  simpa only [decode_encodeNat] using polyEncodeAdd hu hv

private theorem Binary.mul {u v : Bits → ℕ} (hu : Binary u) (hv : Binary v) :
    Binary (fun s => u s * v s) := by
  unfold Binary at *
  simpa only [decode_encodeNat] using polyEncodeMul hu hv

private theorem Binary.edge {u v : Bits → ℕ} (hu : Binary u) (hv : Binary v) :
    IsPolyTime (fun s => edgeCode (u s) (v s)) :=
  (polyPack hu hv).comp polyDelimit

private theorem poly_ring {n m i j : Bits → ℕ}
    (hn : Binary n) (hm : Binary m) (hi : Binary i) (hj : Binary j) :
    IsPolyTime (fun s => ringCode (n s) (m s) (i s) (j s)) := by
  have hs := hm.add (Binary.const 2)
  have hk := hn.mul hs
  have ha := hj.add (hs.mul hi)
  have hb := hk.add ha
  have hr : Binary (fun s => if j s = m s + 1 then 0 else j s + 1) := by
    have he := hm.add (Binary.const 1)
    unfold Binary at he hj
    have hp := polyIte (polyNatEq hj he) (polyConst (encodeNat 0))
      (Binary.add hj (Binary.const 1))
    simpa only [Binary, decode_encodeNat, decide_eq_true_eq, apply_ite encodeNat] using hp
  have hc := hk.add (hr.add (hs.mul hi))
  exact polyAppend (ha.edge hb) (polyAppend (hb.edge ha) (polyAppend (ha.edge hc) (hc.edge ha)))

private theorem poly_spoke {x : Bits → Bits} {i j : Bits → ℕ}
    (hx : IsPolyTime x) (hi : Binary i) (hj : Binary j) :
    IsPolyTime (fun s => spokeCode (x s) (i s) (j s)) := by
  have test (b : Bool) : IsPolyTime (fun s => present b (x s) (i s) (j s)) := by
    have hm : IsPolyTime (masks b) := polyScan _ _ _
    exact polyHead (polyFrameAt hi ((polyFrameAt hj (hx.comp hm)).comp polyEncode))
  have hs := (Binary.count hx).add (Binary.const 2)
  have hk := (Binary.length hx).mul hs
  have ha := hj.add (hs.mul hi)
  have hc := hk.add (hk.add hj)
  have hp := hk.add ((hj.add (Binary.const 1)).add (hs.mul hi))
  exact polyAppend (hc.edge ha) (polyIte (test true) (hp.edge hc)
    (polyIte (test false) ((hk.add ha).edge hc) (polyConst [])))

private theorem poly_target : IsPolyTime (fun w => bitEncode (target w)) := by
  have hx : IsPolyTime (fun w : Bits => w) := polyDecode polyEncode
  have hn : IsPolyTime (fun w : Bits => List.replicate w.length false) := by
    simpa using polySize Polynomial.X
  have hm := Binary.count hx
  have hk := (Binary.length hx).mul (hm.add (Binary.const 2))
  have hi := Binary.length (polyAfterFrame.comp polyFirstFrame)
  have hj := Binary.length polyFirstFrame
  have hw := polyAfterFrame.comp polyAfterFrame
  have he : IsPolyTime (fun w => bitEncode (target w).2.1) := by
    simp only [encode_arcs]
    apply polyAppend
    · apply polyFlatMapRange hn
      apply polyFlatMapRange _ (poly_ring (Binary.length hw) (Binary.count hw) hi hj)
      simp only [List.replicate_add]
      exact polyAppend (polyAfterFrame.comp poly_count) (polyConst [false, false])
    · apply polyFlatMapRange hn
      exact polyFlatMapRange (polyAfterFrame.comp poly_count) (poly_spoke hw hi hj)
  have hcode := polyPack (hk.add (hk.add hm)) (polyPack he (polyConst (bitEncode (3 : ℕ))))
  convert hcode using 2 with w
  rfl

/-- **SAT reduces to KIDNEY EXCHANGE (perfect cycle cover with cycles of length at most L).** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Abraham, Blum and Sandholm (2007), Theorem 1. -/
public theorem satDec_polyManyOneRed_kidneyExchange :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kidneyExchangeDec := by
  apply Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
  refine ⟨_, poly_target, fun w => ?_⟩
  obtain ⟨hw, hf⟩ := correct w
  rw [Bool.eq_iff_iff]
  simp [denseSatDec, kidneyExchangeDec, hw, hf]

end MetaMathlibExt.Complexity.NPComplete.KidneyExchange
