/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespanDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to unit flow shop makespan with precedence constraints

`satDec_polyManyOneRed_unitFlowShopPrecedenceMakespan` composes the reduction from SAT
to CLIQUE with a scheduling construction. Each vertex gets a block of source jobs.
Each ordered pair of vertices gets `L` sink jobs that wait for both blocks. If the pair
fails the adjacency test, one of those jobs must wait for every source job.

The makespan bound forces at least `k * k * L` sinks to start early. Their predecessors
can come from at most `k` complete blocks, so every sink for those blocks must start
early. This forces the corresponding vertices to form a clique. Conversely, scheduling
the clique blocks first and ordering sinks by their last required block meets the bound.

Polynomially bounded loops generate the unit processing times and precedence arcs.

For the companion NP-membership result, see
`CSLibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan.Membership`. A schedule’s per-job
machine start times bounded by `K` provide a polynomial-size certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan

open BitstringEncoding ComplexityTheory Finset
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Source (N B : ℕ) := Fin N × Fin B
private abbrev Sink (N L : ℕ) := (Fin N × Fin N) × Fin L
private abbrev Test := ℕ → ℕ → Bool

private def waits (ok : Test) (u v t a : ℕ) : Bool :=
  decide (a = u) || decide (a = v) || (decide (t = 0) && !ok u v)

private def arcs (N B L : ℕ) (ok : Test) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun u =>
  (List.range N).flatMap fun v =>
  (List.range L).flatMap fun t =>
  (List.range N).flatMap fun a =>
  (List.range B).flatMap fun b =>
    if waits ok u v t a then [(b + B * a, N * B + (t + L * (v + N * u)))] else []

private def shop (N B L d : ℕ) (ok : Test) : UnitFlowShopPrecedenceMakespanInstance :=
  let m := N * B + 1
  (m, List.replicate (N * B + N * N * L) (List.replicate m 1), arcs N B L ok,
    m + N * B + d + N * N * L)

private def numbering (N B L : ℕ) :
    Source N B ⊕ Sink N L ≃ Fin (N * B + N * N * L) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)).trans
      finSumFinEquiv

private def needs {N B L : ℕ} (ok : Test) (i : Source N B) (j : Sink N L) : Prop :=
  waits ok j.1.1 j.1.2 j.2 i.1 = true

private theorem arc_iff {N B L x y : ℕ} {ok : Test} :
    (x, y) ∈ arcs N B L ok ↔ ∃ i j, needs ok i j ∧
      (numbering N B L (.inl i)).val = x ∧ (numbering N B L (.inr j)).val = y := by
  simp only [arcs, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right,
    List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨u, hu, v, hv, t, ht, a, ha, b, hb, hw, rfl, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), ((⟨u, hu⟩, ⟨v, hv⟩), ⟨t, ht⟩), hw, rfl, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨⟨u, v⟩, t⟩, hw, rfl, rfl⟩
    exact ⟨u, u.isLt, v, v.isLt, t, t.isLt, a, a.isLt, b, b.isLt, hw, rfl, rfl⟩

private theorem ranks {α : Type} [Fintype α] {n : ℕ} (h : Fintype.card α = n)
    (key : α → ℕ) : ∃ r : α ≃ Fin n, ∀ a b, key a < key b → r a < r b := by
  let e := Fintype.equivFinOfCardEq h
  let f := key ∘ e.symm
  let r := e.trans (Tuple.sort f).symm
  refine ⟨r, fun a b hab => ?_⟩
  by_contra! hle
  have hh := Tuple.monotone_sort f hle
  exact hab.not_ge (by simpa [r, f] using hh)

private theorem jobCount (N B L d : ℕ) (ok : Test) :
    (shop N B L d ok).2.1.length = N * B + N * N * L :=
  List.length_replicate

private theorem valid (N B L d : ℕ) (ok : Test) : WellFormed (shop N B L d ok) := by
  rw [WellFormed, jobCount]
  dsimp only [shop]
  refine ⟨Nat.succ_pos _, ?_, ?_, ?_⟩
  · intro job hj
    obtain rfl := (List.mem_replicate.mp hj).2
    exact ⟨List.length_replicate, fun p hp => (List.mem_replicate.mp hp).2⟩
  · rintro ⟨x, y⟩ h
    obtain ⟨i, j, _, rfl, rfl⟩ := arc_iff.mp h
    exact ⟨Fin.isLt _, Fin.isLt _⟩
  · have step (x y : Fin (N * B + N * N * L)) (h : Prec (arcs N B L ok) x y) :
        x.val < y.val := by
      obtain ⟨i, j, _, hx, hy⟩ := arc_iff.mp h
      rw [← hx, ← hy]
      exact lt_of_lt_of_le (finProdFinEquiv i).isLt (Nat.le_add_right _ _)
    have path (x y : Fin (N * B + N * N * L))
        (h : Relation.TransGen (Prec (arcs N B L ok)) x y) : x.val < y.val := by
      induction h with
      | single h => exact step _ _ h
      | tail _ h ih => exact ih.trans (step _ _ h)
    exact fun j h => lt_irrefl _ (path j j h)

-- The first operation of a successor must lag that of its predecessor by at least m.
private theorem readTimes {N B L d : ℕ} {ok : Test}
    (h : UnitFlowShopPrecedenceMakespanFeasible (shop N B L d ok)) :
    ∃ f : Source N B → ℕ, ∃ g : Sink N L → ℕ, Function.Injective f ∧ Function.Injective g ∧
      (∀ j, g j < N * B + 1 + d + N * N * L) ∧
      ∀ i j, needs ok i j → f i + (N * B + 1) ≤ g j := by
  rw [UnitFlowShopPrecedenceMakespanFeasible, jobCount] at h
  dsimp only [shop] at h
  obtain ⟨σ, ⟨hinj, hnext, hprec⟩, hend⟩ := h
  let e := numbering N B L
  have progress (j) (t : ℕ) (ht : t < N * B + 1) : σ 0 j + t ≤ σ ⟨t, ht⟩ j := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      exact le_trans (Nat.succ_le_succ (ih (by omega))) (hnext ⟨t, by omega⟩ ht j)
  refine ⟨fun i => σ 0 (e (.inl i)), fun j => σ 0 (e (.inr j)),
    (hinj 0).comp (e.injective.comp Sum.inl_injective),
    (hinj 0).comp (e.injective.comp Sum.inr_injective), ?_, ?_⟩
  · intro j
    change σ 0 (e (.inr j)) < N * B + 1 + d + N * N * L
    have := progress (e (.inr j)) (N * B) (by omega)
    have := hend ⟨N * B, by omega⟩ (e (.inr j))
    omega
  · intro i j hij
    have arc : Prec (arcs N B L ok) (e (.inl i)) (e (.inr j)) :=
      arc_iff.mpr ⟨i, j, hij, rfl, rfl⟩
    exact le_trans (Nat.succ_le_succ (progress (e (.inl i)) (N * B) (by omega)))
      (hprec _ _ arc ⟨N * B, by omega⟩ 0)

-- Launch all sources first, then launch sinks in rank order with a delay of d.
private theorem schedule {N B L d : ℕ} {ok : Test}
    (f : Source N B ≃ Fin (N * B)) (g : Sink N L ≃ Fin (N * N * L))
    (h : ∀ i j, needs ok i j → (f i).val ≤ d + (g j).val) :
    UnitFlowShopPrecedenceMakespanFeasible (shop N B L d ok) := by
  rw [UnitFlowShopPrecedenceMakespanFeasible, jobCount]
  dsimp only [shop]
  let e := numbering N B L
  let start : Source N B ⊕ Sink N L → ℕ :=
    Sum.elim (fun i => (f i).val) (fun j => N * B + 1 + d + (g j).val)
  have hi : Function.Injective start := by
    rintro (i | i) (j | j) he <;> simp only [start, Sum.elim_inl, Sum.elim_inr] at he
    · exact congrArg Sum.inl (f.injective (Fin.ext he))
    · omega
    · omega
    · exact congrArg Sum.inr (g.injective (Fin.ext (by omega)))
  refine ⟨fun k x => start (e.symm x) + k.val, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun _ _ _ he => e.symm.injective (hi (Nat.add_right_cancel he))
  · intro k hk j
    exact le_rfl
  · intro x y hxy k k'
    obtain ⟨i, j, hij, hx, hy⟩ := arc_iff.mp hxy
    rw [← Fin.ext hx, ← Fin.ext hy]
    simp only [e, Equiv.symm_apply_apply, start, Sum.elim_inl, Sum.elim_inr]
    have := h i j hij
    omega
  · intro k x
    change start (e.symm x) + k.val + 1 ≤ _
    cases e.symm x with
    | inl i => simp only [start, Sum.elim_inl]; omega
    | inr j => simp only [start, Sum.elim_inr]; omega

private theorem countBelow {α : Type} (s : Finset α) (f : α → ℕ) (hf : Function.Injective f)
    {a b : ℕ} (h : ∀ i ∈ s, a ≤ f i ∧ f i < b) : s.card ≤ b - a := by
  rw [← Nat.card_Ico]
  exact card_le_card_of_injOn f (fun i hi => mem_Ico.mpr (h i hi)) hf.injOn

private def block (k L : ℕ) := 2 * k * L + 1
private def delay (k L : ℕ) := (k * k + 2 * k) * L + k

private theorem tight (k L : ℕ) :
    delay k L + k * k * L + 1 = (k + 1) * block k L := by
  unfold delay block
  ring

private def completeSet (N k : ℕ) (ok : Test) :=
  ∃ s : Finset (Fin N), s.card = k ∧ ∀ u ∈ s, ∀ v ∈ s, ok u v = true

private theorem extract {N k L : ℕ} {ok : Test} (hN : k < N) (hL : 0 < L)
    (h : UnitFlowShopPrecedenceMakespanFeasible (shop N (block k L) L (delay k L) ok)) :
    completeSet N k ok := by
  let B := block k L
  let d := delay k L
  let T := d + k * k * L
  have ht : T + 1 = (k + 1) * B := tight k L
  obtain ⟨f, g, hf, hg, hb, hp⟩ := readTimes h
  let s := univ.filter fun u : Fin N => ∀ b : Fin B, f (u, b) < T
  have hs : s.card ≤ k := by
    have hh := countBelow (s ×ˢ (univ : Finset (Fin B))) f hf (a := 0) (b := T)
      fun i hi => ⟨Nat.zero_le _, (mem_filter.mp (mem_product.mp hi).1).2 i.2⟩
    rw [card_product, card_univ, Fintype.card_fin, Nat.sub_zero] at hh
    by_contra! hlt
    have hmul : (k + 1) * B ≤ s.card * B := Nat.mul_le_mul_right B hlt
    exact (Nat.lt_succ_self T).not_ge (ht.le.trans (hmul.trans hh))
  let early := univ.filter fun j : Sink N L => g j < N * B + 1 + T
  have he : k * k * L ≤ early.card := by
    let late := univ.filter fun j : Sink N L => ¬g j < N * B + 1 + T
    have hl := countBelow late g hg (a := N * B + 1 + T) (b := N * B + 1 + d + N * N * L)
      fun j hj => ⟨le_of_not_gt (mem_filter.mp hj).2, hb j⟩
    have hc : early.card + late.card = N * N * L := by
      rw [show early.card + late.card = (univ : Finset (Sink N L)).card from
        card_filter_add_card_filter_not _]
      simp [Sink]
    have := Nat.mul_le_mul_right L (Nat.mul_le_mul hN.le hN.le)
    unfold T at hl
    omega
  have done (j) (hj : j ∈ early) (a : Fin N)
      (hw : waits ok j.1.1 j.1.2 j.2 a) : a ∈ s := by
    refine mem_filter.mpr ⟨mem_univ _, fun b => ?_⟩
    have hh : f (a, b) + (N * B + 1) ≤ g j := hp (a, b) j hw
    have := (mem_filter.mp hj).2
    omega
  have sub : early ⊆ (s ×ˢ s) ×ˢ (univ : Finset (Fin L)) := by
    intro j hj
    exact mem_product.mpr ⟨mem_product.mpr ⟨done j hj _ (by simp [waits]),
      done j hj _ (by simp [waits])⟩, mem_univ _⟩
  have hc := card_le_card sub
  rw [card_product, card_product, card_univ, Fintype.card_fin] at hc
  have hsk : s.card = k := by
    by_contra hne
    have hlt := lt_of_le_of_ne hs hne
    exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_self_lt_mul_self hlt) hL).not_ge (he.trans hc)
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_product, card_product, card_univ, Fintype.card_fin, hsk]
    exact he)
  refine ⟨s, hsk, fun u hu v hv => ?_⟩
  by_contra hbad
  have hall : (univ : Finset (Fin N)) ⊆ s := by
    intro a _
    apply done ((u, v), ⟨0, hL⟩)
    · rw [eq]
      exact mem_product.mpr ⟨mem_product.mpr ⟨hu, hv⟩, mem_univ _⟩
    · simp [waits, Bool.eq_false_iff.mpr hbad]
  have := card_le_card hall
  rw [card_univ, Fintype.card_fin, hsk] at this
  omega

-- Away from k, the quadratic surplus pays for one missing job per ordered pair.
private theorem slack {r k L : ℕ} (hne : r ≠ k) (hL : r * r + r < L) :
    (r + 1) * block k L ≤ delay k L + r * r * (L - 1) + 1 := by
  have hsq : 2 * r * k + 1 ≤ r * r + k * k := by
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show r + 1 ≤ k from h)
      rw [ha]
      nlinarith
    · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ r from h)
      rw [ha]
      nlinarith
  have hh := Nat.mul_le_mul_right L hsq
  have he : r * r * (L - 1) + r * r = r * r * L := by
    rw [← Nat.mul_succ, show (L - 1).succ = L by omega]
  unfold block delay
  linarith

private theorem orderVertices {N k : ℕ} {ok : Test} (h : completeSet N k ok) :
    ∃ p : Fin N ≃ Fin N, ∀ u v, (p u).val < k → (p v).val < k → ok u v = true := by
  obtain ⟨s, hs, ho⟩ := h
  obtain ⟨p, hp⟩ := ranks (Fintype.card_fin N) (fun u => if u ∈ s then 0 else 1)
  have mem (u) (hu : (p u).val < k) : u ∈ s := by
    by_contra hn
    have hle := countBelow s (fun v => (p v).val) (Fin.val_injective.comp p.injective)
      (a := 0) (b := (p u).val) fun v hv => ⟨Nat.zero_le _, hp v u (by simp [hv, hn])⟩
    omega
  exact ⟨p, fun u v hu hv => ho _ (mem u hu) _ (mem v hv)⟩

private def stage {N L : ℕ} (p : Fin N ≃ Fin N) (ok : Test) (j : Sink N L) :=
  if j.2.val = 0 ∧ ok j.1.1 j.1.2 = false then N - 1
  else max (p j.1.1).val (p j.1.2).val

private theorem stage_bound {N B L : ℕ} {ok : Test} (p : Fin N ≃ Fin N)
    (i : Source N B) (j : Sink N L) (h : needs ok i j) :
    (p i.1).val ≤ stage p ok j := by
  simp only [needs, waits, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  unfold stage
  split
  · omega
  · rename_i hn
    rcases h.resolve_right hn with he | he
    · rw [Fin.ext he]; exact le_max_left _ _
    · rw [Fin.ext he]; exact le_max_right _ _

private theorem prior {N L : ℕ} {ok : Test} {p : Fin N ≃ Fin N}
    {g : Sink N L ≃ Fin (N * N * L)}
    (hg : ∀ i j, stage p ok i < stage p ok j → g i < g j)
    (j : Sink N L) (r : ℕ) (hr : stage p ok j = r) (hrN : r < N)
    (copies : Finset (Fin L))
    (h : ∀ u v, (p u).val < r → (p v).val < r →
      ∀ t ∈ copies, t.val = 0 → ok u v = true) :
    r * r * copies.card ≤ (g j).val := by
  let vs := univ.filter fun u : Fin N => (p u).val < r
  have hc : vs.card = r := by
    conv_rhs => rw [← card_range r]
    apply card_bij (fun u _ => (p u).val)
    · exact fun u hu => mem_range.mpr (mem_filter.mp hu).2
    · exact fun _ _ _ _ he => p.injective (Fin.ext he)
    · intro b hb
      have hbr := mem_range.mp hb
      refine ⟨p.symm ⟨b, hbr.trans hrN⟩, ?_, by simp⟩
      simp [vs, hbr]
  have hh := countBelow ((vs ×ˢ vs) ×ˢ copies) (fun i => (g i).val)
    (Fin.val_injective.comp g.injective) (a := 0) (b := (g j).val) (by
      rintro ⟨⟨u, v⟩, t⟩ hi
      simp only [mem_product, vs, mem_filter, mem_univ, true_and] at hi
      refine ⟨Nat.zero_le _, hg _ _ ?_⟩
      rw [hr, stage, ite_eq_right, max_lt_iff]
      · exact hi.1
      · exact fun he => Bool.false_ne_true (he.2.symm.trans (h u v hi.1.1 hi.1.2 t hi.2 he.1)))
  simpa only [card_product, hc, Nat.sub_zero] using hh

private theorem realize {N k L : ℕ} {ok : Test} (hL : N * N + N < L)
    (h : completeSet N k ok) :
    UnitFlowShopPrecedenceMakespanFeasible (shop N (block k L) L (delay k L) ok) := by
  obtain ⟨p, hp⟩ := orderVertices h
  obtain ⟨g, hg⟩ := ranks (α := Sink N L) (n := N * N * L) (by simp [Sink]) (stage p ok)
  let B := block k L
  let f : Source N B ≃ Fin (N * B) :=
    (Equiv.prodCongr p (Equiv.refl _)).trans finProdFinEquiv
  refine schedule f g (fun i j hij => ?_)
  let r := stage p ok j
  have hr : r < N := by
    have := j.1.1.isLt
    unfold r stage
    split
    · omega
    · exact max_lt (Fin.isLt _) (Fin.isLt _)
  have hi : (f i).val < (r + 1) * B := by
    have hh := Nat.mul_le_mul_right B (stage_bound p i j hij)
    change i.2.val + B * (p i.1).val < (r + 1) * B
    rw [add_mul, one_mul, Nat.mul_comm B, Nat.add_comm (r * B)]
    exact Nat.add_lt_add_of_lt_of_le i.2.isLt hh
  have enough : (r + 1) * B ≤ delay k L + (g j).val + 1 := by
    by_cases he : r = k
    · have hprior := prior hg j r rfl hr univ
        (fun u v hu hv _ _ _ => hp u v (he ▸ hu) (he ▸ hv))
      rw [card_univ, Fintype.card_fin, he] at hprior
      rw [he, ← tight]
      omega
    · let z : Fin L := ⟨0, by omega⟩
      have hprior := prior hg j r rfl hr (univ.erase z) (by
        intro u v hu hv t ht hz
        exact ((mem_erase.mp ht).1 (Fin.ext hz)).elim)
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hprior
      have hrL := lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul hr.le hr.le) hr.le) hL
      exact le_trans (slack he hrL) (by omega)
  omega

private abbrev Bits := List Bool

-- The leading run of ones gives the requested size. Padding the vertex set to the
-- input length avoids having to special-case graphs with too few vertices.
private def marks : Bits → Bits :=
  scan (fun q b => (q && b, if q && b then [false] else [])) (fun _ => []) true

private theorem marks_eq (k : ℕ) (xs : Bits) :
    marks (List.replicate k true ++ false :: xs) = List.replicate k false := by
  have halt (ys : Bits) :
      scan (fun q b => (q && b, if q && b then [false] else [])) (fun _ => []) false ys = [] := by
    induction ys with
    | nil => rfl
    | cons b ys ih => simpa [scan] using ih
  unfold marks
  induction k with
  | zero => exact halt xs
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ]
    exact congrArg (List.cons false) ih

open Computability (decodeNat) in
private def matchesPair (q edge : Bits) : Bool :=
  decide (decodeNat (firstFrame edge) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame edge) = decodeNat (afterFrame q))

private def accepts (graph : Bits) : Test := fun u v =>
  decide (Computability.decodeNat (firstFrame graph) > u) &&
    (decide (v ≤ u) || anyF matchesPair (bitEncode (u, v)) (firstFrame (afterFrame graph)))

private theorem accepts_eq (n k : ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) :
    accepts (bitEncode (n, es, k, k.choose 2)) u v = true ↔
      u < n ∧ (v ≤ u ∨ (u, v) ∈ es) := by
  have hh : anyF matchesPair (bitEncode (u, v)) (bitEncode es) =
      es.any (fun e => decide (e.1 = u) && decide (e.2 = v)) := by
    apply anyF_decode (bitDecode_bitEncode es)
    rintro b ⟨a, c⟩ hb
    obtain ⟨ha, hc⟩ := decode_pair_fields hb
    change some (Computability.decodeNat (firstFrame b)) = some a at ha
    change some (Computability.decodeNat (afterFrame b)) = some c at hc
    unfold matchesPair
    change (decide (Computability.decodeNat (firstFrame b) =
      Computability.decodeNat (firstFrame (delimit (bitEncode u) ++ bitEncode v))) && _) = _
    simp only [Option.some.inj ha, Option.some.inj hc, firstFrame_delimit,
      BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]
    change (_ && decide (c = Computability.decodeNat
      (afterFrame (delimit (bitEncode u) ++ bitEncode v)))) = _
    simp
  unfold accepts
  change (decide (Computability.decodeNat (firstFrame (delimit (bitEncode n) ++
    (delimit (bitEncode es) ++ bitEncode (k, k.choose 2)))) > u) &&
    (decide (v ≤ u) || anyF matchesPair (bitEncode (u, v)) (firstFrame
      (afterFrame (delimit (bitEncode n) ++ (delimit (bitEncode es) ++
        bitEncode (k, k.choose 2))))))) = true ↔ _
  simp [hh, List.any_eq_true, Prod.exists]

private def convertInput (x : Bits) : Bits :=
  let N := x.length + 1
  let L := N * N + N + 1
  let k := (marks x).length
  bitEncode (shop N (block k L) L (delay k L) (accepts (cliqueToDensest x)))

private theorem translate {N n k : ℕ} {bits : Bits} (hn : n ≤ N)
    (hb : bits.length = (pairs n).length) :
    completeSet N k (accepts (bitEncode (n, edgesOfBits n bits, k, k.choose 2))) ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  rw [exists_natClique_iff]
  unfold completeSet
  simp only [accepts_eq]
  constructor
  · rintro ⟨s, hs, ho⟩
    refine ⟨s.map Fin.valEmbedding, ?_, by rw [card_map, hs], ?_⟩
    · intro u hu
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
      exact (ho a ha a ha).1
    · intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
      obtain ⟨b, hb', rfl⟩ := mem_map.mp hv
      exact (mem_edges hb huv (ho b hb' b hb').1).mp
        ((ho a ha b hb').2.resolve_left (not_le.mpr huv))
  · rintro ⟨s, hlt, hs, hadj⟩
    have bound (u) (hu : u ∈ s) := (hlt u hu).trans_le hn
    refine ⟨s.attachFin bound, by rw [card_attachFin, hs], ?_⟩
    intro u hu v hv
    have hu' := (mem_attachFin bound).mp hu
    have hv' := (mem_attachFin bound).mp hv
    refine ⟨hlt _ hu', ?_⟩
    rcases le_or_gt v.val u.val with h | h
    · exact Or.inl h
    · exact Or.inr ((mem_edges hb h (hlt _ hv')).mpr (hadj _ hu' _ hv' h))

private theorem convert_correct (k n : ℕ) (bits : Bits)
    (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) = unitFlowShopPrecedenceMakespanDec
      (convertInput (encodeKG k n bits)) := by
  let N := (encodeKG k n bits).length + 1
  have hn : n ≤ N := by simp [N, encodeKG]; omega
  have hk : k < N := by simp [N, encodeKG]
  have hm : (marks (encodeKG k n bits)).length = k := by simp [encodeKG, marks_eq]
  apply Bool.eq_iff_iff.mpr
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb, ← translate hn hb]
  simp only [convertInput, hm, cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte,
    unitFlowShopPrecedenceMakespanDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (valid _ _ _ _ _)]
  exact ⟨realize (Nat.lt_succ_self _), extract hk (Nat.succ_pos _)⟩

-- The edge list and the query both contain pairs of binary naturals.
private theorem polyAccepts {g : Bits → Bits} {u v : Bits → ℕ}
    (hg : IsPolyTime g) (hu : PolyCount u) (hv : PolyCount v) :
    IsPolyTime fun x => accepts (g x) (u x) (v x) := by
  have hpair : IsPolyTime fun x => matchesPair (firstFrame x) (afterFrame x) :=
    IsPolyTime.combine Bool.and
      (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyFirstFrame))
      (polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyAfterFrame))
  have hbound : IsPolyTime fun x => decide (u x < Computability.decodeNat (firstFrame (g x))) := by
    simpa only [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat,
      Function.comp_apply] using polyNatLt hu.binary (hg.comp polyFirstFrame)
  have hmem := polyAnyF (P := matchesPair) hpair (polyPack hu.binary hv.binary)
    ((hg.comp polyAfterFrame).comp polyFirstFrame)
  exact IsPolyTime.combine Bool.and hbound (IsPolyTime.combine Bool.or (hv.le hu) hmem)

-- One iteration emits either a single framed precedence arc or no bits.
private theorem polyArc {N B L u v t a b : Bits → ℕ} {g : Bits → Bits}
    (hN : PolyCount N) (hB : PolyCount B) (hL : PolyCount L) (hg : IsPolyTime g)
    (hu : PolyCount u) (hv : PolyCount v) (ht : PolyCount t) (ha : PolyCount a)
    (hb : PolyCount b) :
    IsPolyTime fun x => bitEncode
      (if waits (accepts (g x)) (u x) (v x) (t x) (a x) then
        [(b x + B x * a x, N x * B x + (t x + L x * (v x + N x * u x)))]
      else []) := by
  have hp := IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.or (ha.eq hu) (ha.eq hv))
    (IsPolyTime.combine Bool.and (ht.eq (PolyCount.const 0)) (polyNotB (polyAccepts hg hu hv)))
  have hi := hb.add (hB.mul ha)
  have hj := (hN.mul hB).add (ht.add (hL.mul (hv.add (hN.mul hu))))
  have emit (p : Bool) (e : ℕ × ℕ) :
      bitEncode (if p then [e] else []) = if p then delimit (bitEncode e) else [] := by
    cases p
    · rfl
    · exact List.append_nil _
  simp only [emit]
  exact polyIte hp ((polyPack hi.binary hj.binary).comp polyDelimit) (polyConst [])

-- Each loop prepends a frame containing its index in unary.
private theorem shiftCount {n : Bits → ℕ} (hn : PolyCount n) :
    PolyCount (fun x => n (afterFrame x)) :=
  polyAfterFrame.comp hn

private theorem polyArcs {N B L : Bits → ℕ} {g : Bits → Bits}
    (hN : PolyCount N) (hB : PolyCount B) (hL : PolyCount L) (hg : IsPolyTime g) :
    IsPolyTime fun x => bitEncode (arcs (N x) (B x) (L x) (accepts (g x))) := by
  simp only [arcs, PolyRaw.encode_flatMap]
  apply polyFlatMapRange hN
  apply polyFlatMapRange (shiftCount hN)
  apply polyFlatMapRange (shiftCount (shiftCount hL))
  apply polyFlatMapRange (shiftCount (shiftCount (shiftCount hN)))
  apply polyFlatMapRange (shiftCount (shiftCount (shiftCount (shiftCount hB))))
  have h₁ := polyAfterFrame
  have h₂ := h₁.comp polyAfterFrame
  have h₃ := h₂.comp polyAfterFrame
  have h₄ := h₃.comp polyAfterFrame
  have h₅ := h₄.comp polyAfterFrame
  have liftCount {n : Bits → ℕ} (hn : PolyCount n) :
      PolyCount (fun x => n (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame x)))))) :=
    h₅.comp hn
  exact polyArc (liftCount hN) (liftCount hB) (liftCount hL) (h₅.comp hg)
    (PolyCount.length (h₄.comp polyFirstFrame)) (PolyCount.length (h₃.comp polyFirstFrame))
    (PolyCount.length (h₂.comp polyFirstFrame)) (PolyCount.length (h₁.comp polyFirstFrame))
    (PolyCount.length polyFirstFrame)

private theorem polyCopies {α : Type} [BitstringEncoding α] {n : Bits → ℕ} {a : Bits → α}
    (hn : PolyCount n) (ha : IsPolyTime fun x => bitEncode (a x)) :
    IsPolyTime fun x => bitEncode (List.replicate (n x) (a x)) := by
  have copies (m : ℕ) (y : α) : bitEncode (List.replicate m y) =
      (List.range m).flatMap (fun _ => delimit (bitEncode y)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ', PolyRaw.encode_append, ih, List.range_succ, List.flatMap_append]
      simp only [PolyRaw.encode_cons, PolyRaw.encode_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
  simp only [copies]
  exact polyFlatMapRange (f := fun x _ => delimit (bitEncode (a x))) hn
    (polyAfterFrame.comp (ha.comp polyDelimit))

private theorem polyShop {N B L d : Bits → ℕ} {g : Bits → Bits}
    (hN : PolyCount N) (hB : PolyCount B) (hL : PolyCount L) (hd : PolyCount d)
    (hg : IsPolyTime g) :
    IsPolyTime fun x => bitEncode (shop (N x) (B x) (L x) (d x) (accepts (g x))) := by
  have sources := hN.mul hB
  have sinks := (hN.mul hN).mul hL
  have machines := sources.add (PolyCount.const 1)
  have row := polyCopies (a := fun _ => (1 : ℕ)) machines (polyConst _)
  have jobs := polyCopies (sources.add sinks) row
  have bound := ((machines.add sources).add hd).add sinks
  exact polyPack machines.binary (polyPack jobs (polyPack (polyArcs hN hB hL hg) bound.binary))

private theorem polyConvert : IsPolyTime convertInput := by
  have hm : IsPolyTime marks := by
    unfold marks
    exact polyScan _ _ _
  have hk := PolyCount.length hm
  have hN := (PolyCount.length polyId).add (PolyCount.const 1)
  have hL := ((hN.mul hN).add hN).add (PolyCount.const 1)
  have twice := (PolyCount.const 2).mul hk
  have hB := (twice.mul hL).add (PolyCount.const 1)
  have hd := (((hk.mul hk).add twice).mul hL).add hk
  exact polyShop hN hB hL hd isPolyTime_cliqueToDensest

/-- **SAT reduces to FLOW SHOP F|p_ij=1;prec|Cmax.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (strongly NP-hard),
citing Leung, Vornberger and Witthoff (1984) and Timkovsky (2003); membership in NP is the
certificate argument in the module docstring. -/
public theorem satDec_polyManyOneRed_unitFlowShopPrecedenceMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitFlowShopPrecedenceMakespanDec
    := by
  refine ⟨convertInput ∘ reduceClique, isPolyTime_reduceClique.comp polyConvert, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  split
  · rename_i φ _
    exact convert_correct φ.length (occs φ).length (cliqueBits φ) (by simp [cliqueBits])
  · exact convert_correct 1 0 [] rfl

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
